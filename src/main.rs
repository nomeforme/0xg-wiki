// 0xg.wiki: pages/*.txt and the version tree in tree/ -> out/, with a Lean proof of the result.
//
//   cargo run                          record changed pages as new versions and a new world, build, prove
//   cargo run serve [port]             preview and edit at 127.0.0.1 (default port 8421)
//   cargo run fork NAME PARENT AUTHOR  read text on stdin, add it as a version of NAME (PARENT `-` starts a page)
//   cargo run check FILE...            would these version files be admitted?
//   cargo run prove                    run Lean on the site as it stands and record the verdict in proofs/
//
// Everything is a version: tree/PAGE/ID.txt is the owner's, guests/PAGE/ID.txt came in through the door.
// The page called `world` is special. Each of its versions lists which version of which page makes up
// a whole site, and tree/world/main names the world the site shows.
use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::process::Command;
use std::sync::Mutex;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{env, fs, io, thread};
use wiki::{Found, esc, fnv, href, parse, render, slug};

const SITE: &str = "https://0xg.wiki";
const REPO: &str = "nomeforme/0xg-wiki";
const OWNER: &str = "0xg";
const SCRIPT: &str = include_str!("wiki.js");
/// The frame for a world that brings none of its own: plain, and nothing to do with how the main world looks.
const PLAIN: &str = include_str!("frame.html");
const WASM: &str = "target/wasm32-unknown-unknown/release/wiki.wasm";
/// Names the generator keeps for its own pages.
const GENERATED: [&str; 5] = ["agents", "all", "qed", "loom", "404"];
/// The generated pages that describe the site from outside, and are not part of what is proved.
const OUTSIDE: [&str; 3] = ["all", "qed", "loom"];
/// The parent of a first version.
const ROOT: &str = "0000000000000000";
/// Where the generative blocks are compared against Lean: (x, y, t, p, q, r, u, v).
const SAMPLES: [[u8; 8]; 6] = [[0; 8], [1, 2, 3, 4, 5, 6, 7, 8], [17, 5, 9, 130, 44, 0, 40, 30], [200, 100, 50, 77, 12, 190, 180, 210], [90, 61, 7, 120, 250, 3, 128, 130], [255; 8]];
static BUILD: Mutex<()> = Mutex::new(());
/// The frame around every page. It is itself a page, pages/template.txt, so the layout has versions too.
static FRAME: Mutex<String> = Mutex::new(String::new());
/// The worlds Lean has proved, for the loom to mark.
static PROVED: Mutex<Vec<String>> = Mutex::new(Vec::new());

/// One version of one page. The file is a header line, `PARENT TIME AUTHOR`, then the text.
/// ID is the hash of the whole file, so a version cannot change without changing name.
struct Node {
    page: String,
    id: String,
    parent: String,
    time: u64,
    by: String,
    body: String,
    raw: String,
    guest: bool,
}

#[derive(Clone)]
enum Proof {
    Proved,
    Rejected(String),
    Unchecked,
}

fn is_id(s: &str) -> bool {
    s.len() == 16 && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn usable(name: &str) -> bool {
    !name.is_empty() && slug(name) == name && !GENERATED.contains(&name)
}

fn date(time: u64) -> String {
    let days = (time / 86400) as i64 + 719468;
    let (era, doe) = (days.div_euclid(146097), days.rem_euclid(146097));
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let (d, m) = (doy - (153 * mp + 2) / 5 + 1, if mp < 10 { mp + 3 } else { mp - 9 });
    format!("{:04}-{m:02}-{d:02} {:02}:{:02}", yoe + era * 400 + (m <= 2) as i64, time % 86400 / 3600, time % 3600 / 60)
}

fn read_node(page: &str, path: &Path, guest: bool) -> Result<Node, String> {
    let raw = fs::read_to_string(path).map_err(|_| "not readable as utf-8 text".to_string())?;
    let (head, body) = raw.split_once('\n').unwrap_or((&raw, ""));
    let fields = head.split(' ').collect::<Vec<_>>();
    if fields.len() != 3 || !is_id(fields[0]) || fields[1].parse::<u64>().is_err() || slug(fields[2]) != fields[2] || fields[2].is_empty() {
        return Err("the first line should be `PARENT TIME AUTHOR`".into());
    }
    let id = fnv(raw.as_bytes());
    if path.file_name().is_none_or(|f| f.to_string_lossy() != format!("{id}.txt")) {
        return Err(format!("the file should be called {id}.txt, the hash of its contents"));
    }
    if page == "world" {
        entries(body)?;
    }
    let (parent, time, by) = (fields[0].to_string(), fields[1].parse().unwrap_or(0), fields[2].to_string());
    Ok(Node { page: page.to_string(), id, parent, time, by, body: body.to_string(), raw: raw.clone(), guest })
}

/// A world's text: one `PAGE ID` per line, the version of each page that the world is made of.
fn entries(body: &str) -> Result<Vec<(String, String)>, String> {
    let mut list: Vec<(String, String)> = vec![];
    for line in body.lines().filter(|l| !l.trim().is_empty()) {
        match line.split(' ').collect::<Vec<_>>()[..] {
            [name, id] if usable(name) && name != "world" && is_id(id) && !list.iter().any(|(n, _)| n == name) => list.push((name.to_string(), id.to_string())),
            _ => return Err(format!("a world is lines of `PAGE ID`, one per page; this is not: {line}")),
        }
    }
    Ok(list)
}

/// Every version on disk, oldest first within a page.
fn load(problems: &mut Vec<String>) -> Vec<Node> {
    let mut nodes: Vec<Node> = vec![];
    for (root, guest) in [("tree", false), ("guests", true)] {
        for dir in fs::read_dir(root).into_iter().flatten().flatten().map(|d| d.path()).filter(|p| p.is_dir()) {
            let page = dir.file_name().unwrap_or_default().to_string_lossy().to_string();
            if !usable(&page) {
                problems.push(format!("{root}/{page}: not a usable page name"));
                continue;
            }
            for file in fs::read_dir(&dir).into_iter().flatten().flatten().map(|f| f.path()).filter(|f| f.extension().is_some_and(|e| e == "txt")) {
                match read_node(&page, &file, guest) {
                    Ok(node) if nodes.iter().any(|m| m.page == node.page && m.id == node.id) => {}
                    Ok(node) => nodes.push(node),
                    Err(why) => problems.push(format!("{}: {why}", file.display())),
                }
            }
        }
    }
    nodes.sort_by(|a, b| (&a.page, a.time, &a.id).cmp(&(&b.page, b.time, &b.id)));
    nodes
}

fn find(nodes: &[Node], page: &str, id: &str) -> Option<usize> {
    nodes.iter().position(|n| n.page == page && n.id == id)
}

/// The world the site shows, and what it is made of.
fn main_world(nodes: &[Node]) -> (Option<usize>, BTreeMap<String, String>) {
    let id = fs::read_to_string("tree/world/main").unwrap_or_default();
    let world = find(nodes, "world", id.trim());
    (world, world.and_then(|k| entries(&nodes[k].body).ok()).into_iter().flatten().collect())
}

fn write_node(page: &str, parent: &str, by: &str, body: &str) -> io::Result<String> {
    let time = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);
    let raw = format!("{parent} {time} {by}\n{body}");
    let id = fnv(raw.as_bytes());
    let dir = Path::new(if by == OWNER { "tree" } else { "guests" }).join(page);
    fs::create_dir_all(&dir)?;
    fs::write(dir.join(format!("{id}.txt")), raw)?;
    Ok(id)
}

fn world_text(map: &BTreeMap<String, String>) -> String {
    map.iter().map(|(name, id)| format!("{name} {id}\n")).collect()
}

/// A new world made from `parent`, set as main.
fn crown(parent: &str, map: &BTreeMap<String, String>) -> io::Result<String> {
    let id = write_node("world", parent, OWNER, &world_text(map))?;
    fs::write("tree/world/main", &id)?;
    eprintln!("main is now world {id}");
    Ok(id)
}

/// The owner's pages as they stand in pages/, by name.
fn working() -> io::Result<BTreeMap<String, String>> {
    let mut pages = BTreeMap::new();
    for path in fs::read_dir("pages")?.flatten().map(|f| f.path()).filter(|p| p.extension().is_some_and(|e| e == "txt")) {
        let name = slug(&path.file_stem().unwrap_or_default().to_string_lossy());
        if usable(&name) && name != "world" {
            pages.insert(name, fs::read_to_string(&path)?);
        }
    }
    Ok(pages)
}

/// Record pages/ as it stands: a new version of each page whose text changed, and, if anything
/// changed, a new world on main made of them. Returns whether there was anything to record.
fn record() -> io::Result<bool> {
    let nodes = load(&mut vec![]);
    let (world, map) = main_world(&nodes);
    let mut next = BTreeMap::new();
    for (name, text) in working()? {
        let head = map.get(&name).and_then(|id| find(&nodes, &name, id));
        let id = match head {
            Some(k) if nodes[k].body == text => nodes[k].id.clone(),
            _ => write_node(&name, head.map_or(ROOT, |k| &nodes[k].id), OWNER, &text)?,
        };
        next.insert(name, id);
    }
    let changed = next != map || world.is_none();
    if changed {
        crown(world.map_or(ROOT, |k| &nodes[k].id), &next)?;
    }
    Ok(changed)
}

fn lean_string(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\\' => out += "\\\\",
            '"' => out += "\\\"",
            '\r' => out += "\\r",
            c if (c as u32) < 32 && c != '\n' && c != '\t' => out += &format!("\\x{:02x}", c as u32),
            c => out.push(c),
        }
    }
    out + "\""
}

fn list<T: ToString>(items: impl IntoIterator<Item = T>) -> String {
    items.into_iter().map(|i| i.to_string()).collect::<Vec<_>>().join(", ")
}

/// A world, worked out: the versions it is made of and what is true of it.
struct World {
    node: usize,
    /// (page, its version), with the index page first when there is one.
    made: Vec<(String, Option<usize>)>,
    /// Links between its pages, by position in `made`. A target of made.len() leads nowhere.
    edges: Vec<(usize, usize)>,
    closed: bool,
    connected: bool,
}

/// The theorems that are about one thing: a page ("p:NAME"), a version ("v:PAGE@ID") or a world ("w:ID").
type Local = BTreeMap<String, Vec<String>>;

/// The whole site as a Lean file: the link graph, the version tree, the worlds and the generative blocks.
/// An out-of-range number stands for something that does not exist, and breaks the theorem that needs it.
fn lean(names: &[String], edges: &[(usize, usize)], nodes: &[Node], main: Option<usize>, worlds: &[World], gens: &[String]) -> (String, Local) {
    let (n, count) = (names.len(), nodes.len());
    let mut trees = nodes.iter().map(|node| node.page.as_str()).collect::<Vec<_>>();
    trees.dedup();
    let tree_of = |page: &str| trees.iter().position(|t| *t == page).unwrap_or(trees.len());
    let parents = nodes.iter().map(|node| {
        if node.parent == ROOT {
            return count;
        }
        find(nodes, &node.page, &node.parent).or_else(|| nodes.iter().position(|m| m.id == node.parent)).unwrap_or(count + 1)
    });
    let mut local = Local::new();
    let mut out = format!(
        "/-
  0xg.wiki, as theorems about itself.
  Written by the site from its own files on every build, and checked by Lean
  before every deploy. Pages and versions are numbered in the order listed.
  The general theorems come first; after them, the same facts stated one page,
  one version and one world at a time.
-/
set_option maxRecDepth 100000

/-! ## The site: pages and the links between them -/

def pages : List String := [{pages}]
def n : Nat := {n}

/-- (a, b): page a links to page b. A target of n is a page that does not exist. -/
def links : List (Nat × Nat) := [{links}]

def step (links : List (Nat × Nat)) (seen : List Nat) : List Nat :=
  seen ++ (links.filter (fun l => seen.contains l.1)).map (·.2)

def reach (links : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, seen => seen
  | k + 1, seen => reach links k (step links seen)

theorem named : pages.length = n := rfl

/-- Every link lands on a page that exists. -/
theorem closed : ∀ l ∈ links, l.2 < n := by decide

/-- Every page can be reached from the index. -/
theorem connected : ∀ p ∈ List.range n, p ∈ reach links n [0] := by decide

/-! ## The loom: every version of every page -/

/-- The pages that have versions. -/
def trees : List String := [{trees}]
def t : Nat := {t}
def count : Nat := {count}

/-- The version each version was made from. count marks a first version; count + 1, a parent that is missing. -/
def parent : List Nat := [{parents}]

/-- The page each version belongs to, as a position in trees. -/
def home : List Nat := [{homes}]

def climb : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    let p := parent.getD k (count + 1)
    p == count || (decide (p < count) && climb fuel p)

/-- Every version descends from a first version, through versions that exist. -/
theorem rooted : ∀ k ∈ List.range count, climb count k = true := by decide

/-- A version's parent is a version of the same page. -/
theorem housed : ∀ k ∈ List.range count,
    parent.getD k 0 = count ∨ home.getD (parent.getD k 0) t = home.getD k t := by decide

/-- FNV-1a, 64 bits, over the bytes of a version's file. -/
def fnv (s : String) : Nat :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toNat) * 0x100000001b3 % 0x10000000000000000) 0xcbf29ce484222325

def ids : List Nat := [{ids}]

def texts : List String := [{texts}]

/-- Every version is named by the hash of its contents. -/
theorem intact : texts.map fnv = ids := by native_decide
",
        pages = list(names.iter().map(|n| format!("\"{n}\""))),
        links = list(edges.iter().map(|(a, b)| format!("({a}, {b})"))),
        trees = list(trees.iter().map(|t| format!("\"{t}\""))),
        t = trees.len(),
        parents = list(parents),
        homes = list(nodes.iter().map(|node| tree_of(&node.page))),
        ids = list(nodes.iter().map(|node| format!("0x{}", node.id))),
        texts = nodes.iter().map(|node| lean_string(&node.raw)).collect::<Vec<_>>().join(",\n"),
    );
    // A theorem about one thing: written into the file, and kept to show on that thing's own page.
    let mut state = |out: &mut String, key: String, name: String, claim: String, by: &str| {
        *out += &format!("theorem {name} : {claim} := by {by}\n");
        local.entry(key).or_default().push(format!("theorem {name} :\n    {claim}"));
    };

    out += "\n/-! ## Page by page -/\n";
    for (i, name) in names.iter().enumerate() {
        out += &format!("\n/-! {name} -/\n");
        state(&mut out, format!("p:{name}"), format!("p{i}_lands"), format!("∀ l ∈ links, l.1 = {i} → l.2 < n"), "decide");
        state(&mut out, format!("p:{name}"), format!("p{i}_reached"), format!("{i} ∈ reach links n [0]"), "decide");
    }
    out += "\n/-! ## Version by version -/\n";
    for (k, node) in nodes.iter().enumerate() {
        let key = format!("v:{}@{}", node.page, node.id);
        out += &format!("\n/-! {}@{} -/\n", node.page, node.id);
        state(&mut out, key.clone(), format!("v{k}_rooted"), format!("climb count {k} = true"), "decide");
        state(&mut out, key.clone(), format!("v{k}_housed"), format!("parent.getD {k} 0 = count ∨ home.getD (parent.getD {k} 0) t = home.getD {k} t"), "decide");
        state(&mut out, key, format!("v{k}_intact"), format!("(texts.map fnv).getD {k} 0 = 0x{}", node.id), "rw [intact]; first | done | decide");
    }

    out += "\n/-! ## World by world\n\nA world is a version of the page `world`: a list of which version of which page makes up a site.\nwoven: it is made only of versions that exist, each under its own page's name.\nclosed and connected are stated for a world only when they are true of it. -/\n";
    if let Some(k) = main {
        out += &format!("\n/-- The world the site shows. -/\ndef shown : Nat := {k}\n\ntheorem crowned : shown < count ∧ home.getD shown t = {} := by decide\n", tree_of("world"));
    }
    for world in worlds {
        let (id, size) = (&nodes[world.node].id, world.made.len());
        let key = format!("w:{id}");
        let weft = world.made.iter().map(|(page, version)| format!("({}, {})", tree_of(page), version.unwrap_or(count)));
        out += &format!("\n/-! world@{id} -/\ndef links_{id} : List (Nat × Nat) := [{}]\n", list(world.edges.iter().map(|(a, b)| format!("({a}, {b})"))));
        state(&mut out, key.clone(), format!("woven_{id}"), format!("∀ e ∈ [{}], e.2 < count ∧ home.getD e.2 t = e.1", list(weft)), "decide");
        if world.closed {
            state(&mut out, key.clone(), format!("closed_{id}"), format!("∀ l ∈ links_{id}, l.2 < {size}"), "decide");
        }
        if world.connected {
            state(&mut out, key, format!("connected_{id}"), format!("∀ p ∈ List.range {size}, p ∈ reach links_{id} {size} [0]"), "decide");
        }
    }

    if !gens.is_empty() {
        out += "\n/-! ## Generative blocks: each is a function of the cell (x, y), the frame t, the picture (p, q, r) and the place (u, v) -/\n";
    }
    for (i, src) in gens.iter().enumerate() {
        let Ok(expr) = parse(src) else { continue };
        let calls = SAMPLES.map(|vars| format!("gen{i} {}", vars.map(|v| v.to_string()).join(" ")));
        out += &format!("\ndef gen{i} (x y t p q r u v : Nat) : Nat := {}\n\n/-- The site's renderer and Lean agree on what this block computes. -/\n", expr.lean());
        state(&mut out, format!("g:{src}"), format!("gen{i}_runs"), format!("[{}] = [{}]", list(calls), list(SAMPLES.map(|vars| expr.eval(vars)))), "decide");
    }
    (out, local)
}

/// What Lean has said about a state of the site. A proof is about one exact state, and the proof
/// text is determined by that state, so the verdict is kept in proofs/ under the hash of the text.
/// It can be written long after the state was built: the state does not change, so it still holds.
fn verdict_on(proof: &str) -> Proof {
    match fs::read_to_string(format!("proofs/{}.txt", fnv(proof.as_bytes()))) {
        Ok(record) if record.starts_with("proved") => Proof::Proved,
        Ok(record) => Proof::Rejected(record.split_once("\n\n").map_or("", |(_, said)| said).to_string()),
        Err(_) => Proof::Unchecked,
    }
}

/// Run Lean on out/qed.lean and record what it says. Slow, and never part of building.
fn prove() -> io::Result<bool> {
    let proof = fs::read_to_string("out/qed.lean")?;
    if !matches!(verdict_on(&proof), Proof::Unchecked) {
        eprintln!("this state already has a verdict");
        return Ok(matches!(verdict_on(&proof), Proof::Proved));
    }
    let elan = format!("{}/.elan/bin/lean", env::var("HOME").unwrap_or_default());
    let Some(run) = ["lean", &elan].iter().find_map(|bin| Command::new(bin).arg("out/qed.lean").output().ok()) else {
        return Err(io::Error::other("lean is not installed"));
    };
    let version = ["lean", &elan].iter().find_map(|bin| Command::new(bin).arg("--version").output().ok());
    let version = version.map(|v| String::from_utf8_lossy(&v.stdout).trim().to_string()).unwrap_or_default();
    let world = fs::read_to_string("tree/world/main").unwrap_or_default();
    let time = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);
    let said = String::from_utf8_lossy(&run.stdout).to_string() + &String::from_utf8_lossy(&run.stderr);
    let verdict = if run.status.success() { "proved" } else { "rejected" };
    fs::create_dir_all("proofs")?;
    fs::write(format!("proofs/{}.txt", fnv(proof.as_bytes())), format!("{verdict}\nworld {}\ntime {time}\n{version}\n\n{said}", world.trim()))?;
    eprintln!("lean: {verdict}");
    Ok(run.status.success())
}

/// The worlds that were main in a state Lean has proved.
fn proved_worlds() -> Vec<String> {
    let records = fs::read_dir("proofs").into_iter().flatten().flatten().filter_map(|f| fs::read_to_string(f.path()).ok());
    records.filter(|r| r.starts_with("proved")).filter_map(|r| Some(r.lines().nth(1)?.strip_prefix("world ")?.to_string())).collect()
}

struct Page<'a> {
    path: &'a str,
    name: &'a str,
    kind: &'a str,
    node: &'a str,
    banner: &'a str,
    body: &'a str,
    foot: &'a str,
}

fn page_in(frame: &str, p: Page) -> String {
    let title = match p.path {
        "index" => "0xg.wiki".to_string(),
        "" => "new page · 0xg.wiki".to_string(),
        path => format!("{path} · 0xg.wiki"),
    };
    let banner = if p.banner.is_empty() { String::new() } else { format!("<nav>{}</nav>\n", p.banner) };
    frame
        .replace("%title%", &title)
        .replace("%path%", p.path)
        .replace("%name%", p.name)
        .replace("%kind%", p.kind)
        .replace("%node%", p.node)
        .replace("%repo%", REPO)
        .replace("%banner%", &banner)
        .replace("%foot%", p.foot)
        .replace("%body%", p.body)
}

fn page(p: Page) -> String {
    page_in(&FRAME.lock().unwrap(), p)
}

/// Where a world is entered: its index, or failing that its first page.
fn door(node: &Node) -> String {
    let made = entries(&node.body).unwrap_or_default();
    let first = made.iter().find(|(name, _)| name == "index").or(made.first());
    format!("{}~{}", node.id, first.map_or("index", |(name, _)| name))
}

/// A page's versions as a tree, each linked, oldest first.
fn weave(nodes: &[&Node], parent: Option<&Node>, prefix: &str, head: Option<&str>, out: &mut String) {
    let known = |id: &str| nodes.iter().any(|n| n.id == id);
    let children = nodes.iter().filter(|n| match parent {
        Some(p) => n.parent == p.id,
        None => !known(&n.parent),
    });
    let children = children.collect::<Vec<_>>();
    // The versions main has been before: the ones it descends from.
    let mut before = vec![];
    let mut at = head.and_then(|id| nodes.iter().find(|n| n.id == id));
    while let Some(node) = at {
        at = nodes.iter().find(|n| n.id == node.parent);
        before.extend(at.map(|n| n.id.as_str()));
    }
    for (i, node) in children.iter().enumerate() {
        let last = i + 1 == children.len();
        let (branch, below) = if last { ("└── ", "    ") } else { ("├── ", "│   ") };
        let mut note = String::new();
        if node.guest {
            note += "  guest";
        }
        if node.page == "world" {
            note += &format!("  <a href=\"{}\">enter</a>", if head == Some(node.id.as_str()) { "./".to_string() } else { door(node) });
        }
        if head == Some(node.id.as_str()) {
            note += "  <- main";
        }
        if before.contains(&node.id.as_str()) {
            note += "  was main";
        }
        if node.page == "world" && PROVED.lock().unwrap().contains(&node.id) {
            note += "  ∎";
        }
        if parent.is_none() && node.parent != ROOT {
            note += "  <- its parent is missing";
        }
        *out += &format!("{prefix}{branch}<a href=\"{0}@{1}\">{1}</a>  {2}  {3}{note}\n", node.page, node.id, date(node.time), node.by);
        weave(nodes, Some(node), &format!("{prefix}{below}"), head, out);
    }
}

fn build() -> io::Result<bool> {
    let out = Path::new("out");
    let _ = fs::remove_dir_all(out);
    for dir in ["media", "src", "tree"] {
        fs::create_dir_all(out.join(dir))?;
    }
    for f in fs::read_dir("media").into_iter().flatten().flatten().filter(|f| f.path().is_file()) {
        fs::copy(f.path(), out.join("media").join(f.file_name()))?;
    }
    // The scripts are asked for by a stamp of their contents, so a browser never pairs a new page with an old script.
    let stamp = fnv(&[SCRIPT.as_bytes(), &fs::read(WASM).unwrap_or_default()].concat());
    // Every page carries a stamp of everything it was built from. A page the browser kept from an
    // earlier build sees that the stamp has moved on, and fetches itself again.
    let mut problems = vec![];
    let nodes = load(&mut problems);
    let sources = format!("{stamp}{:?}{}{}", working()?, fs::read_to_string("tree/world/main").unwrap_or_default(), nodes.iter().map(|n| n.raw.as_str()).collect::<String>());
    let built = fnv(sources.as_bytes());
    fs::write(out.join("stamp.txt"), &built)?;
    // A frame is finished with two things from its world: the one word on the page called mode,
    // and the background blocks on the page called background, which go behind every page.
    let finished = |frame: &str, mode: &str, background: &str| {
        let word = mode.split_whitespace().next().filter(|w| w.bytes().all(|b| b.is_ascii_lowercase())).unwrap_or("dark");
        let mut blocks = String::new();
        let mut lines = background.lines();
        while let Some(line) = lines.next() {
            if line.starts_with("{{{bg") {
                blocks += &format!("{line}\n{}\n}}}}}}\n", lines.by_ref().take_while(|l| l.trim_end() != "}}}").collect::<Vec<_>>().join("\n"));
            }
        }
        let behind = render(&blocks, true, &|_| None, &mut Found::default());
        frame.replace("src=\"wiki.js\"", &format!("src=\"wiki.js?{stamp}\" data-build=\"{built}\"")).replace("%mode%", word).replace("%background%", &behind)
    };
    let own = |name: &str| fs::read_to_string(format!("pages/{name}.txt")).unwrap_or_default();
    let frame = finished(&own("template"), &own("mode"), &own("background"));
    *FRAME.lock().unwrap() = frame.clone();
    let (main, main_map) = main_world(&nodes);
    let main_id = main.map_or(ROOT, |k| &nodes[k].id);
    for node in &nodes {
        fs::create_dir_all(out.join("tree").join(&node.page))?;
        fs::write(out.join("tree").join(&node.page).join(format!("{}.txt", node.id)), &node.raw)?;
    }

    // What the site shows: (text, kind, the version it is). The owner's pages are whatever is in pages/
    // (`main`). A page that only guests have written joins the site too, showing its newest version (`version`).
    let mut live: BTreeMap<String, (String, &str, Option<usize>)> = BTreeMap::new();
    for (name, text) in working()? {
        let head = main_map.get(&name).and_then(|id| find(&nodes, &name, id));
        live.insert(name, (text, "main", head));
    }
    for (k, node) in nodes.iter().enumerate() {
        let guests_only = node.page != "world" && nodes.iter().filter(|m| m.page == node.page).all(|m| m.guest);
        if guests_only && live.get(&node.page).is_none_or(|(_, kind, _)| *kind == "version") {
            live.insert(node.page.clone(), (node.body.clone(), "version", Some(k)));
        }
    }
    live.entry("index".to_string()).or_insert((String::new(), "main", None));
    let mut agents = format!("# agents\n\npages left here by agents and guests. anyone may add a page, fork any page,\nor weave a whole world of their own, and lean checks it before it appears.\n[[{SITE}/llms.txt|llms.txt]] says how, and the [[loom]] shows everything there is.\n\n");
    for (name, _) in live.iter().filter(|(_, (_, kind, _))| *kind == "version") {
        agents += &format!("[[{name}]]\n");
    }
    live.insert("agents".to_string(), (agents, "", None));

    let mut names = vec!["index".to_string()];
    names.extend(live.keys().filter(|k| *k != "index").cloned());
    let n = names.len();
    let exists = |name: &str| (live.contains_key(name) || OUTSIDE.contains(&name)).then(|| href(name).to_string());
    // Where a page's own address is: the page if the site shows it, or else its tree of versions.
    let home = |page: &str| if live.contains_key(page) { href(page).to_string() } else { format!("{page}@tree") };

    // Render the site once, collecting the link graph and the generative blocks.
    let (mut edges, mut wanted, mut bodies, mut gens) = (vec![], vec![], vec![], Vec::<String>::new());
    let mut blocks: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (i, name) in names.iter().enumerate() {
        let (text, kind, _) = &live[name];
        let mut found = Found::default();
        bodies.push(render(text, *kind == "version", &exists, &mut found));
        problems.extend(found.errors.iter().filter(|_| *kind == "main").map(|e| format!("{name}: {e}")));
        blocks.insert(format!("p:{name}"), found.gens.clone());
        gens.extend(found.gens);
        for link in found.links.iter().filter(|l| !OUTSIDE.contains(&l.as_str())) {
            match names.iter().position(|x| x == link) {
                Some(j) => edges.push((i, j)),
                None => {
                    edges.push((i, n));
                    wanted.push(format!("[[{link}]]  <- wanted by [[{name}]]"));
                }
            }
        }
    }
    edges.sort();
    edges.dedup();
    let mut seen = vec![false; n];
    let mut stack = vec![0];
    seen[0] = true;
    while let Some(a) = stack.pop() {
        for &(_, b) in edges.iter().filter(|&&(x, b)| x == a && b < n && !seen[b]).collect::<Vec<_>>() {
            seen[b] = true;
            stack.push(b);
        }
    }

    // Every version on its own, in the site's frame.
    let mut versions = vec![];
    for node in &nodes {
        let mut found = Found::default();
        versions.push(if node.page == "world" {
            let made = entries(&node.body).unwrap_or_default();
            made.iter().map(|(name, id)| format!("<a href=\"{name}@{id}\">{name} {id}</a>\n")).collect()
        } else {
            render(&node.body, node.guest, &exists, &mut found)
        });
        blocks.insert(format!("v:{}@{}", node.page, node.id), found.gens.clone());
        gens.extend(found.gens);
    }
    gens.sort();
    gens.dedup();

    // Every world: its pages rendered with links that stay inside it, and its own link graph.
    let mut worlds = vec![];
    let mut world_pages = vec![];
    for (k, node) in nodes.iter().enumerate().filter(|(_, node)| node.page == "world") {
        let mut made = entries(&node.body).unwrap_or_default().into_iter().map(|(name, id)| (find(&nodes, &name, &id), name)).collect::<Vec<_>>();
        made.sort_by_key(|(_, name)| (name != "index", name.clone()));
        let made = made.into_iter().map(|(version, name)| (name, version)).collect::<Vec<_>>();
        let size = made.len();
        let within = |name: &str| {
            let here = made.iter().any(|(page, version)| page == name && version.is_some());
            if here { Some(format!("{}~{name}", node.id)) } else { OUTSIDE.contains(&name).then(|| name.to_string()) }
        };
        let (mut edges, mut pages) = (vec![], vec![]);
        for (i, (name, version)) in made.iter().enumerate() {
            let Some(v) = version else { continue };
            let mut found = Found::default();
            pages.push((name.clone(), *v, render(&nodes[*v].body, nodes[*v].guest, &within, &mut found)));
            for link in found.links.iter().filter(|l| !OUTSIDE.contains(&l.as_str())) {
                edges.push((i, made.iter().position(|(page, version)| page == link && version.is_some()).unwrap_or(size)));
            }
        }
        edges.sort();
        edges.dedup();
        let mut seen = vec![false; size];
        let mut stack = vec![];
        if made.first().is_some_and(|(name, version)| name == "index" && version.is_some()) {
            seen[0] = true;
            stack.push(0);
        }
        while let Some(a) = stack.pop() {
            for &(_, b) in edges.iter().filter(|&&(x, b)| x == a && b < size && !seen[b]).collect::<Vec<_>>() {
                seen[b] = true;
                stack.push(b);
            }
        }
        let woven = made.iter().all(|(_, version)| version.is_some());
        let closed = woven && edges.iter().all(|(_, b)| *b < size);
        let connected = size > 0 && seen.iter().all(|s| *s);
        worlds.push(World { node: k, made, edges, closed, connected });
        world_pages.push(pages);
    }

    let (proof, local) = lean(&names, &edges, &nodes, main, &worlds, &gens);
    fs::write(out.join("qed.lean"), &proof)?;
    for record in fs::read_dir("proofs").into_iter().flatten().flatten() {
        fs::create_dir_all(out.join("proofs"))?;
        fs::copy(record.path(), out.join("proofs").join(record.file_name()))?;
    }
    *PROVED.lock().unwrap() = proved_worlds();
    let result = verdict_on(&proof);
    // Building does not wait for Lean. What the generator can see for itself decides whether a build is
    // sound: no problems, no link that leads nowhere, no page out of reach, no world made of missing versions.
    let woven = worlds.iter().all(|world| world.made.iter().all(|(_, version)| version.is_some()));
    let ok = problems.is_empty() && wanted.is_empty() && seen.iter().all(|s| *s) && woven && !matches!(result, Proof::Rejected(_));
    let proved = ok && matches!(result, Proof::Proved);
    // The foot of a page: the verdict on the whole build, then the theorems about this one thing.
    let verdict = |keys: &[String], note: &str| {
        let mut own = keys.iter().flat_map(|key| local.get(key).cloned().unwrap_or_default()).collect::<Vec<_>>();
        for src in keys.iter().flat_map(|key| blocks.get(key).cloned().unwrap_or_default()) {
            own.extend(local.get(&format!("g:{src}")).cloned().unwrap_or_default());
        }
        own.dedup();
        match (&result, problems.len()) {
            (Proof::Rejected(_), _) => "<a class=\"new\" href=\"qed\">✗ lean rejects this build</a>".to_string(),
            (_, count @ 1..) => format!("<a class=\"new\" href=\"all\">✗ {count} problems</a>"),
            (Proof::Unchecked, _) => "<a href=\"qed\">… lean has not checked this state of the site yet</a>".to_string(),
            (Proof::Proved, _) if own.is_empty() => "<a href=\"qed\">∎ the site is proved in lean</a>".to_string(),
            (Proof::Proved, _) => format!(
                "<details><summary><a href=\"qed\">∎ the site is proved in lean</a>, and {} of its theorems are about this {note}</summary><span class=\"art\">{}</span></details>",
                own.len(),
                esc(&own.join("\n"))
            ),
        }
    };
    let _ = proved;

    for (j, (name, body)) in names.iter().zip(&bodies).enumerate() {
        let (text, kind, head) = &live[name];
        let versions = nodes.iter().filter(|node| node.page == *name).count();
        let mut foot = String::new();
        let back = edges.iter().filter(|(a, b)| *b == j && *a != j).map(|(a, _)| format!("<a href=\"{}\">{}</a>", href(&names[*a]), names[*a]));
        let back = back.collect::<Vec<_>>();
        if !back.is_empty() {
            foot += &format!("&lt;- {}<br>", back.join(" "));
        }
        if !kind.is_empty() {
            foot += &format!("<a href=\"#\" id=\"edit\">{}</a> · ", if *kind == "main" { "edit" } else { "fork" });
        }
        if versions > 0 {
            foot += &format!("<a href=\"{name}@tree\">versions ({versions})</a> · ");
        }
        let mut keys = vec![format!("p:{name}")];
        keys.extend(head.map(|k| format!("v:{}@{}", nodes[k].page, nodes[k].id)));
        foot += &format!("<a href=\"all\">all</a> · <a href=\"loom\">loom</a><br>{}", verdict(&keys, "page"));
        if *kind == "main" && head.is_none_or(|k| nodes[k].body != *text) {
            foot += "<br>draft: this text is not recorded as a version yet";
        }
        let node = format!("{} {main_id}", head.map_or(ROOT, |k| &nodes[k].id));
        let node = if *kind == "main" { node.as_str() } else { head.map_or(ROOT, |k| &nodes[k].id) };
        fs::write(out.join(format!("{name}.html")), page(Page { path: name, name, kind, node, banner: "", body, foot: &foot }))?;
        if *kind == "main" {
            fs::write(out.join("src").join(format!("{name}.txt")), text)?;
        }
    }

    for (k, (node, body)) in nodes.iter().zip(&versions).enumerate() {
        let link = |m: &Node| format!("<a href=\"{}@{}\">{}</a>", m.page, m.id, m.id);
        let mut banner = format!("version {} of <a href=\"{}\">{}</a> · {} · {}", node.id, home(&node.page), node.page, date(node.time), node.by);
        if node.guest {
            banner += " · guest";
        }
        if main == Some(k) || main_map.get(&node.page) == Some(&node.id) {
            banner += " · main";
        }
        if node.page == "world" {
            banner += &format!(" · <a href=\"{}\">enter this world</a>", if main == Some(k) { "./".to_string() } else { door(node) });
        }
        banner += &match find(&nodes, &node.page, &node.parent) {
            Some(parent) => format!("\nfrom {}", link(&nodes[parent])),
            None => "\nfirst version".to_string(),
        };
        let children = nodes.iter().filter(|m| m.parent == node.id && m.page == node.page).map(link).collect::<Vec<_>>();
        if !children.is_empty() {
            banner += &format!(" · forked into {}", children.join(" "));
        }
        let mut keys = vec![format!("v:{}@{}", node.page, node.id)];
        if node.page == "world" {
            keys.push(format!("w:{}", node.id));
        }
        let foot = format!("<a href=\"#\" id=\"edit\">fork</a> · <a href=\"{}@tree\">versions</a> · <a href=\"all\">all</a> · <a href=\"loom\">loom</a><br>{}", node.page, verdict(&keys, "version"));
        let path = format!("{}@{}", node.page, node.id);
        fs::write(out.join(format!("{path}.html")), page(Page { path: &path, name: &node.page, kind: "version", node: &node.id, banner: &banner, body, foot: &foot }))?;
    }

    // A world is a whole site: its pages in its own frame, at WORLD~PAGE. A frame is html that runs,
    // so a world gets its own only if the owner made that version. Otherwise it wears the plain frame,
    // never the main world's: how main looks belongs to main.
    for (world, pages) in worlds.iter().zip(&world_pages) {
        let node = &nodes[world.node];
        // The main world is the site itself, so its addresses lead to the site's own.
        if main == Some(world.node) {
            for (name, _, _) in pages {
                let to = href(name);
                let stub = format!("<!doctype html><meta charset=\"utf-8\"><link rel=\"canonical\" href=\"{to}\"><meta http-equiv=\"refresh\" content=\"0; url={to}\"><a href=\"{to}\">this world is the site itself</a>");
                fs::write(out.join(format!("{}~{name}.html", node.id)), stub)?;
            }
            continue;
        }
        let own = world.made.iter().find(|(name, _)| name == "template").and_then(|(_, version)| *version).filter(|v| !nodes[*v].guest);
        let part = |page: &str| world.made.iter().find(|(name, _)| name == page).and_then(|(_, version)| *version).map_or("", |v| nodes[v].body.as_str());
        let world_frame = finished(own.map_or(PLAIN, |v| nodes[v].body.as_str()), part("mode"), part("background"));
        let world_frame = world_frame.as_str();
        let mut said = vec![];
        let dangling = world.edges.iter().filter(|(_, b)| *b >= world.made.len()).count();
        if dangling > 0 {
            said.push(format!("{dangling} of its links lead nowhere"));
        }
        if !world.connected {
            said.push("not every page can be reached from its index".to_string());
        }
        let said = if said.is_empty() { String::new() } else { format!("<br>not claimed of this world: {}", said.join(", ")) };
        for (name, v, body) in pages {
            let mut banner = format!("world <a href=\"world@{0}\">{0}</a> · {1} · {2}", node.id, date(node.time), node.by);
            banner += if node.guest { " · guest" } else { "" };
            banner += if main == Some(world.node) { " · main" } else { "" };
            banner += &format!("\n<a href=\"./\">back to the site</a> · <a href=\"world@tree\">other worlds</a> · this page is <a href=\"{name}@{0}\">{name}@{0}</a>", nodes[*v].id);
            let keys = [format!("w:{}", node.id), format!("v:{}@{}", name, nodes[*v].id)];
            let foot = format!("<a href=\"#\" id=\"edit\">fork</a> · <a href=\"{name}@tree\">versions</a> · <a href=\"loom\">loom</a><br>{}{said}", verdict(&keys, "world and page"));
            let path = format!("{}~{name}", node.id);
            let both = format!("{} {}", nodes[*v].id, node.id);
            let html = page_in(world_frame, Page { path: &path, name, kind: "world", node: &both, banner: &banner, body, foot: &foot });
            fs::write(out.join(format!("{path}.html")), html)?;
        }
    }

    let plain_foot = format!("<a href=\"all\">all</a> · <a href=\"loom\">loom</a><br>{}", verdict(&[], ""));
    let grown = {
        let mut pages = nodes.iter().map(|node| node.page.clone()).collect::<Vec<_>>();
        pages.dedup();
        pages.sort_by_key(|page| (page != "world", page != "index", page.clone()));
        pages
    };
    let head_of = |page: &str| if page == "world" { main.map(|k| nodes[k].id.as_str()) } else { main_map.get(page).map(String::as_str) };
    for name in &grown {
        let own = nodes.iter().filter(|node| node.page == *name).collect::<Vec<_>>();
        let mut body = format!("<strong># {name} : versions</strong>\n\nevery version of <a href=\"{0}\">{name}</a>. open one to read it or fork it.\n\n<span class=\"art\"><a href=\"{0}\">{name}</a>\n", home(name));
        weave(&own, None, "", head_of(name), &mut body);
        body += "</span>";
        let path = format!("{name}@tree");
        fs::write(out.join(format!("{path}.html")), page(Page { path: &path, name, kind: "", node: "", banner: "", body: &body, foot: &plain_foot }))?;
    }

    // The whole loom: worlds first, then every page's tree, then every version in the order it was made.
    let mut loom = "<strong># loom</strong>\n\neverything here is a version of something, and nothing is overwritten.\na world is one choice of versions that makes a whole site: enter any of them.\n\n<span class=\"art\"><strong>$ tree loom</strong>\nloom\n".to_string();
    for (i, name) in grown.iter().enumerate() {
        let last = i + 1 == grown.len();
        loom += &format!("{}<a href=\"{}\">{name}</a>\n", if last { "└── " } else { "├── " }, home(name));
        let own = nodes.iter().filter(|node| node.page == *name).collect::<Vec<_>>();
        weave(&own, None, if last { "    " } else { "│   " }, head_of(name), &mut loom);
    }
    let some = |count: usize, what: &str| format!("{count} {what}{}", if count == 1 { "" } else { "s" });
    let (page_count, version_count) = (grown.len() - worlds.len().min(1), nodes.len() - worlds.len());
    loom += &format!("\n{}, {}, {}\n\n<strong>$ loom log</strong>\n", some(page_count, "page"), some(version_count, "version"), some(worlds.len(), "world"));
    let mut order = (0..nodes.len()).collect::<Vec<_>>();
    order.sort_by_key(|k| std::cmp::Reverse((nodes[*k].time, *k)));
    let width = nodes.iter().map(|node| node.page.len()).max().unwrap_or(0);
    for k in order {
        let node = &nodes[k];
        let is_main = main == Some(k) || main_map.get(&node.page) == Some(&node.id);
        loom += &format!("{}  <a href=\"{1}@{2}\">{1}@{2}</a>{3:4$}  {5}{6}\n", date(node.time), node.page, node.id, "", width - node.page.len(), node.by, if is_main { "  <- main" } else { "" });
    }
    loom += "</span>";

    let mut all = "# all\n\n".to_string();
    for (i, name) in names.iter().enumerate() {
        all += &format!("[[{name}]]{}\n", if seen[i] { "" } else { "  <- unreachable from index" });
    }
    if !wanted.is_empty() {
        all += &format!("\n# wanted\n\n{}\n", wanted.join("\n"));
    }
    if !problems.is_empty() {
        all += &format!("\n# problems\n\n{}\n", problems.join("\n"));
    }
    for line in all.lines().filter(|l| l.contains("<-")).chain(problems.iter().map(String::as_str)) {
        eprintln!("unproved: {line}");
    }
    let plain = |path: &str, body: &str| page(Page { path, name: path, kind: "", node: "", banner: "", body, foot: &plain_foot });
    fs::write(out.join("all.html"), plain("all", &render(&all, false, &exists, &mut Found::default())))?;
    fs::write(out.join("loom.html"), plain("loom", &loom))?;

    let state = match &result {
        Proof::Proved => "lean accepts every theorem below for the site as it is now.".to_string(),
        Proof::Unchecked => "lean has not checked this state of the site yet. the site does not wait for it: the proof\nis run afterwards, and its verdict is recorded against this exact state.".to_string(),
        Proof::Rejected(why) => format!("<span class=\"new\">lean rejects this build:\n\n{}</span>", esc(why)),
    };
    let qed = format!(
        "<strong># qed</strong>

this site, stated as theorems about itself. the file below is written from the
site's own files on every build. lean checks it afterwards, and its verdict is
kept under the hash of this text in <a href=\"proofs/\">proofs/</a>: a state of the site never changes,
so a proof of it made later is still a proof of it. in the <a href=\"loom\">loom</a>, ∎ marks the
worlds that were proved while they were main.

{state}

the general theorems:

closed      every link lands on a page that exists
connected   every page can be reached from the index
rooted      every version descends from a first version, through versions that exist
housed      a version's parent is a version of the same page
intact      every version is named by the hash of its contents
crowned     the world the site shows is a version of world

then the same facts one thing at a time. the foot of each page, version and
world shows the ones that are about it:

pN_lands, pN_reached            a page's links land, and it can be reached
vN_rooted, vN_housed, vN_intact a version has a history, a home and its own name
woven_ID                        a world is made only of versions that exist
closed_ID, connected_ID         stated for a world only when true of it
genN_runs                       a generative block is a total function, and the site's
                                renderer computes what lean computes at {} sample points

intact is checked by compiled evaluation (native_decide), which also trusts
lean's compiler. everything else is checked by lean's kernel.

<a href=\"qed.lean\">qed.lean</a>

<span class=\"art\">{}</span>",
        SAMPLES.len(),
        esc(&proof)
    );
    fs::write(out.join("qed.html"), plain("qed", &qed))?;
    let nowhere = format!("{ROOT} {main_id}");
    fs::write(out.join("404.html"), page(Page { path: "", name: "", kind: "new", node: &nowhere, banner: "", body: "this page does not exist yet.\n", foot: &plain_foot }))?;
    fs::write(out.join("wiki.js"), SCRIPT.replace("'wiki.wasm'", &format!("'wiki.wasm?{stamp}'")))?;
    fs::write(out.join("names.txt"), names.iter().map(String::as_str).chain(OUTSIDE).collect::<Vec<_>>().join("\n"))?;
    if fs::copy(WASM, out.join("wiki.wasm")).is_err() {
        eprintln!("no wasm at {WASM}: the editor and generative blocks will not run");
    }
    let mut llms = fs::read_to_string("llms.txt").unwrap_or_default();
    llms += &format!("\n## The site as it is now\n\nThe main world is [{main_id}]({SITE}/tree/world/{main_id}.txt). It is made of:\n\n");
    for (name, id) in &main_map {
        llms += &format!("- [{name} {id}]({SITE}/tree/{name}/{id}.txt)\n");
    }
    fs::write(out.join("llms.txt"), llms)?;
    Ok(ok)
}

/// Read one request: (method, decoded path, host header, body).
fn request(stream: &mut TcpStream) -> io::Result<(String, String, String, Vec<u8>)> {
    let (mut data, mut buf) = (vec![], [0; 8192]);
    let split = loop {
        if let Some(i) = data.windows(4).position(|w| w == b"\r\n\r\n") {
            break i + 4;
        }
        match stream.read(&mut buf)? {
            0 => return Err(io::Error::other("closed")),
            len => data.extend_from_slice(&buf[..len]),
        }
    };
    let head = String::from_utf8_lossy(&data[..split]).to_string();
    let header = |key: &str| {
        let line = head.lines().find(|l| l.to_lowercase().starts_with(key));
        line.and_then(|l| l.split_once(':')).map(|(_, v)| v.trim().to_string()).unwrap_or_default()
    };
    let length = header("content-length").parse::<usize>().unwrap_or(0).min(1 << 20);
    while data.len() < split + length {
        match stream.read(&mut buf)? {
            0 => break,
            len => data.extend_from_slice(&buf[..len]),
        }
    }
    let mut words = head.split_whitespace();
    let (method, raw) = (words.next().unwrap_or("GET"), words.next().unwrap_or("/"));
    let (mut path, mut it) = (vec![], raw.split('?').next().unwrap_or("/").trim_matches('/').bytes());
    while let Some(b) = it.next() {
        let hex = (b == b'%').then(|| [it.next(), it.next()]).and_then(|h| Some([h[0]?, h[1]?]));
        path.push(hex.and_then(|h| u8::from_str_radix(std::str::from_utf8(&h).ok()?, 16).ok()).unwrap_or(b));
    }
    Ok((method.to_string(), String::from_utf8_lossy(&path).to_string(), header("host"), data[split..].to_vec()))
}

/// The editor's writes. Each answers with the page to go to next.
///   save/NAME          the text becomes the page: a new version, and a new world on main
///   fork/WORLD/NAME    a new world beside WORLD, the same but for this page
///   leaf/NAME/PARENT   a new version of a page, in no world yet
///   pick/NAME/ID       a new world on main in which the page is an older version
///   main/WORLD         an existing world becomes the site
fn write(path: &str, body: &[u8]) -> io::Result<Option<String>> {
    let parts = path.split('/').collect::<Vec<_>>();
    let text = String::from_utf8_lossy(body);
    let nodes = load(&mut vec![]);
    let (main, main_map) = main_world(&nodes);
    let refuse = |why: String| Err(io::Error::other(why));
    // A world written by hand has to name versions that exist.
    let sound = |text: &str| match entries(text) {
        Ok(made) => made.iter().find(|(name, id)| find(&nodes, name, id).is_none()).map_or(Ok(()), |(name, id)| Err(format!("there is no version {name}@{id}"))),
        Err(why) => Err(why),
    };
    let drafts = working()?.iter().any(|(name, text)| main_map.get(name).and_then(|id| find(&nodes, name, id)).is_none_or(|k| nodes[k].body != *text));
    Ok(match parts[..] {
        ["save", name] if usable(name) && name != "world" => {
            fs::write(Path::new("pages").join(format!("{name}.txt")), text.as_bytes())?;
            record()?;
            Some(href(name).to_string())
        }
        ["fork", world, "world"] if find(&nodes, "world", world).is_some() => {
            if let Err(why) = sound(&text) {
                return refuse(why);
            }
            let id = write_node("world", world, OWNER, &text)?;
            Some(format!("world@{id}"))
        }
        ["fork", world, name] if usable(name) && find(&nodes, "world", world).is_some() => {
            let mut map: BTreeMap<String, String> = entries(&nodes[find(&nodes, "world", world).unwrap_or(0)].body).unwrap_or_default().into_iter().collect();
            let version = write_node(name, map.get(name).map_or(ROOT, String::as_str), OWNER, &text)?;
            map.insert(name.to_string(), version);
            Some(format!("{}~{name}", write_node("world", world, OWNER, &world_text(&map))?))
        }
        ["leaf", name, parent] if usable(name) && is_id(parent) => {
            if name == "world" {
                if let Err(why) = sound(&text) {
                    return refuse(why);
                }
            }
            Some(format!("{name}@{}", write_node(name, parent, OWNER, &text)?))
        }
        ["pick", name, id] if name != "world" && find(&nodes, name, id).is_some() => {
            if drafts {
                return refuse("save or discard your drafts in pages/ first".into());
            }
            let mut map = main_map.clone();
            map.insert(name.to_string(), id.to_string());
            fs::write(Path::new("pages").join(format!("{name}.txt")), &nodes[find(&nodes, name, id).unwrap_or(0)].body)?;
            crown(main.map_or(ROOT, |k| &nodes[k].id), &map)?;
            Some(href(name).to_string())
        }
        ["main", world] if find(&nodes, "world", world).is_some() => {
            let made = entries(&nodes[find(&nodes, "world", world).unwrap_or(0)].body).unwrap_or_default();
            if drafts {
                return refuse("save or discard your drafts in pages/ first".into());
            }
            if let Some((name, id)) = made.iter().find(|(name, id)| find(&nodes, name, id).is_none()) {
                return refuse(format!("that world needs {name}@{id}, which does not exist"));
            }
            // pages/ becomes that world, exactly: its pages written out, and the rest removed.
            for name in working()?.keys().filter(|name| !made.iter().any(|(n, _)| n == *name)) {
                fs::remove_file(Path::new("pages").join(format!("{name}.txt")))?;
            }
            for (name, id) in &made {
                fs::write(Path::new("pages").join(format!("{name}.txt")), &nodes[find(&nodes, name, id).unwrap_or(0)].body)?;
            }
            fs::write("tree/world/main", world)?;
            Some("./".to_string())
        }
        _ => None,
    })
}

fn handle(mut stream: TcpStream) -> io::Result<()> {
    let (method, path, host, body) = request(&mut stream)?;
    let _lock = BUILD.lock().unwrap();

    // Only this machine may write.
    if method == "PUT" {
        let here = host.starts_with("127.0.0.1:") || host.starts_with("localhost:");
        let (status, next) = match here.then(|| write(&path, &body)) {
            Some(Ok(Some(next))) => ("200 OK", next),
            Some(Err(e)) => ("409 Conflict", e.to_string()),
            _ => ("403 Forbidden", String::new()),
        };
        return write!(stream, "HTTP/1.1 {status}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{next}", next.len());
    }

    if !path.contains('.') {
        if let Err(e) = build() {
            eprintln!("build failed: {e}");
        }
    }
    let out = Path::new("out");
    let file = match path.as_str() {
        "" => "index.html".to_string(),
        p if p.contains("..") => String::new(),
        p if out.join(p).is_file() => p.to_string(),
        p => format!("{p}.html"),
    };
    let (status, file, body) = match fs::read(out.join(&file)) {
        Ok(body) => ("200 OK", file, body),
        Err(_) => ("404 Not Found", "404.html".to_string(), fs::read(out.join("404.html")).unwrap_or_default()),
    };
    let kind = match file.rsplit('.').next().unwrap_or("") {
        "html" => "text/html; charset=utf-8",
        "lean" | "txt" => "text/plain; charset=utf-8",
        "js" => "text/javascript",
        "wasm" => "application/wasm",
        "svg" => "image/svg+xml",
        "png" => "image/png",
        "jpg" | "jpeg" => "image/jpeg",
        "gif" => "image/gif",
        "webp" => "image/webp",
        "mp4" => "video/mp4",
        "webm" => "video/webm",
        _ => "application/octet-stream",
    };
    write!(stream, "HTTP/1.1 {status}\r\nContent-Type: {kind}\r\nContent-Length: {}\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n", body.len())?;
    stream.write_all(&body)
}

fn main() -> io::Result<()> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let args = args.iter().map(String::as_str).collect::<Vec<_>>();
    match args[..] {
        ["fork", name, parent, by] => {
            let parent = if parent == "-" { ROOT } else { parent };
            if !usable(name) || !is_id(parent) || slug(by) != by || by.is_empty() {
                return Err(io::Error::other("usage: fork NAME PARENT AUTHOR, with the text on stdin"));
            }
            let mut text = String::new();
            io::stdin().read_to_string(&mut text)?;
            let id = write_node(name, parent, by, &text)?;
            println!("{}/{name}/{id}.txt", if by == OWNER { "tree" } else { "guests" });
            return Ok(());
        }
        ["check", ref files @ ..] => {
            // What the door asks of a version file from outside: well formed, well named, and no broken blocks.
            let mut bad = false;
            for file in files {
                let path = Path::new(file);
                let page = path.parent().and_then(|p| p.file_name()).unwrap_or_default().to_string_lossy().to_string();
                let mut found = Found::default();
                let node = if usable(&page) { read_node(&page, path, true) } else { Err("not a usable page name".into()) };
                match node.map(|node| render(&node.body, true, &|_| Some(String::new()), &mut found)) {
                    Err(why) => found.errors.push(why),
                    Ok(_) => {}
                }
                for error in &found.errors {
                    eprintln!("{file}: {error}");
                    bad = true;
                }
            }
            std::process::exit(bad as i32);
        }
        _ => {}
    }

    // The browser's renderer is this crate's library built for wasm. Cargo skips the work when it is up to date.
    let wasm = Command::new("cargo").args(["build", "--quiet", "--release", "--lib", "--target", "wasm32-unknown-unknown"]).status();
    if !wasm.is_ok_and(|s| s.success()) {
        eprintln!("could not build the wasm renderer (try: rustup target add wasm32-unknown-unknown)");
    }
    if args.first() == Some(&"prove") {
        // Afterwards, and as slow as it likes: ask Lean about the state as it stands, and keep the answer.
        build()?;
        let proved = prove()?;
        build()?;
        std::process::exit(!proved as i32);
    }
    if args.first() != Some(&"serve") {
        record()?;
        let ok = build()?;
        std::process::exit(!ok as i32);
    }
    let addr = format!("127.0.0.1:{}", args.get(1).unwrap_or(&"8421"));
    let listener = TcpListener::bind(&addr)?;
    eprintln!("http://{addr}  (rebuilds on every page load)");
    for stream in listener.incoming().flatten() {
        thread::spawn(move || handle(stream));
    }
    Ok(())
}
