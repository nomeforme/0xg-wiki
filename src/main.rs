// 0xg.wiki: pages/*.txt and the version tree in tree/ -> out/, with a Lean proof of the result.
//
//   cargo run                          record changed pages as new versions, build, prove
//   cargo run serve [port]             preview and edit at 127.0.0.1 (default port 8421)
//   cargo run fork NAME PARENT AUTHOR  read text on stdin, add it as a version of NAME (PARENT `-` starts a page)
//   cargo run check FILE...            would these version files be admitted?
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
const WASM: &str = "target/wasm32-unknown-unknown/release/wiki.wasm";
/// Names the generator keeps for its own pages.
const GENERATED: [&str; 5] = ["agents", "all", "qed", "loom", "404"];
/// The generated pages that describe the site from outside, and are not part of what is proved.
const OUTSIDE: [&str; 3] = ["all", "qed", "loom"];
/// The parent of a first version.
const ROOT: &str = "0000000000000000";
/// Where the generative blocks are compared against Lean: (x, y, t).
const SAMPLES: [[u8; 3]; 5] = [[0, 0, 0], [1, 2, 3], [17, 5, 9], [200, 100, 50], [255, 255, 255]];
static BUILD: Mutex<()> = Mutex::new(());
/// The frame around every page. It is itself a page, pages/template.txt, so the layout has versions too.
static FRAME: Mutex<String> = Mutex::new(String::new());
static CHECKED: Mutex<Option<(String, Proof)>> = Mutex::new(None);

/// One version of one page: tree/PAGE/ID.txt. The file is a header line, `PARENT TIME AUTHOR`,
/// then the text. ID is the hash of the whole file, so a version cannot change without changing name.
struct Node {
    page: String,
    id: String,
    parent: String,
    time: u64,
    by: String,
    body: String,
    raw: String,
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

fn read_node(page: &str, path: &Path) -> Result<Node, String> {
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
    let (parent, time, by) = (fields[0].to_string(), fields[1].parse().unwrap_or(0), fields[2].to_string());
    Ok(Node { page: page.to_string(), id, parent, time, by, body: body.to_string(), raw: raw.clone() })
}

/// Every version on disk, oldest first within a page, and each page's `main` pointer.
fn load(problems: &mut Vec<String>) -> (Vec<Node>, BTreeMap<String, String>) {
    let (mut nodes, mut mains) = (vec![], BTreeMap::new());
    for dir in fs::read_dir("tree").into_iter().flatten().flatten().map(|d| d.path()).filter(|p| p.is_dir()) {
        let page = dir.file_name().unwrap_or_default().to_string_lossy().to_string();
        if !usable(&page) {
            problems.push(format!("tree/{page}: not a usable page name"));
            continue;
        }
        for file in fs::read_dir(&dir).into_iter().flatten().flatten().map(|f| f.path()) {
            if file.file_name().is_some_and(|f| f == "main") {
                mains.insert(page.clone(), fs::read_to_string(&file).unwrap_or_default().trim().to_string());
                continue;
            }
            match read_node(&page, &file) {
                Ok(node) => nodes.push(node),
                Err(why) => problems.push(format!("{}: {why}", file.display())),
            }
        }
    }
    nodes.sort_by(|a, b| (&a.page, a.time, &a.id).cmp(&(&b.page, b.time, &b.id)));
    (nodes, mains)
}

fn write_node(page: &str, parent: &str, by: &str, body: &str) -> io::Result<String> {
    let time = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);
    let raw = format!("{parent} {time} {by}\n{body}");
    let id = fnv(raw.as_bytes());
    fs::create_dir_all(Path::new("tree").join(page))?;
    fs::write(Path::new("tree").join(page).join(format!("{id}.txt")), raw)?;
    Ok(id)
}

/// Record every page in pages/ whose text differs from its main version as a new version on main.
fn record() -> io::Result<()> {
    let (nodes, mains) = load(&mut vec![]);
    for path in fs::read_dir("pages")?.flatten().map(|f| f.path()).filter(|p| p.extension().is_some_and(|e| e == "txt")) {
        let name = slug(&path.file_stem().unwrap_or_default().to_string_lossy());
        let text = fs::read_to_string(&path)?;
        let head = mains.get(&name).and_then(|id| nodes.iter().find(|n| n.page == name && n.id == *id));
        if usable(&name) && head.is_none_or(|h| h.body != text) {
            let id = write_node(&name, head.map_or(ROOT, |h| &h.id), OWNER, &text)?;
            fs::write(Path::new("tree").join(&name).join("main"), &id)?;
            eprintln!("recorded {name}@{id}");
        }
    }
    Ok(())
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

/// The whole site as a Lean file: the link graph, the version tree, and the generative blocks.
/// An out-of-range number stands for something that does not exist, and breaks the theorem that needs it.
fn lean(names: &[String], edges: &[(usize, usize)], nodes: &[Node], heads: &[(usize, usize)], gens: &[String]) -> String {
    let count = nodes.len();
    let page_of = |page: &str| names.iter().position(|n| n == page).unwrap_or(names.len());
    let parents = nodes.iter().map(|node| {
        if node.parent == ROOT {
            return count;
        }
        let same = nodes.iter().position(|m| m.id == node.parent && m.page == node.page);
        same.or_else(|| nodes.iter().position(|m| m.id == node.parent)).unwrap_or(count + 1)
    });
    let mut out = format!(
        "/-
  0xg.wiki, as theorems about itself.
  Written by the site from its own files on every build, and checked by Lean
  before every deploy. Pages and versions are numbered in the order listed.
-/
set_option maxRecDepth 100000

/-! ## The site: pages and the links between them -/

def pages : List String := [{pages}]
def n : Nat := {n}

/-- (a, b): page a links to page b. A target of n is a page that does not exist. -/
def links : List (Nat × Nat) := [{links}]

def step (seen : List Nat) : List Nat :=
  seen ++ (links.filter (fun l => seen.contains l.1)).map (·.2)

def reach : Nat → List Nat → List Nat
  | 0, seen => seen
  | k + 1, seen => reach k (step seen)

theorem named : pages.length = n := rfl

/-- Every link lands on a page that exists. -/
theorem closed : ∀ l ∈ links, l.2 < n := by decide

/-- Every page can be reached from the index. -/
theorem connected : ∀ p ∈ List.range n, p ∈ reach n [0] := by decide

/-! ## The loom: every version of every page -/

def count : Nat := {count}

/-- The version each version was made from. count marks a first version; count + 1, a parent that is missing. -/
def parent : List Nat := [{parents}]

/-- The page each version belongs to. -/
def home : List Nat := [{homes}]

/-- (page, version): the version each page currently shows. -/
def heads : List (Nat × Nat) := [{heads}]

def climb : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    let p := parent.getD k (count + 1)
    p == count || (decide (p < count) && climb fuel p)

/-- Every version descends from a first version, through versions that exist. -/
theorem rooted : ∀ k ∈ List.range count, climb count k = true := by decide

/-- A version's parent is a version of the same page. -/
theorem housed : ∀ k ∈ List.range count,
    parent.getD k 0 = count ∨ home.getD (parent.getD k 0) n = home.getD k n := by decide

/-- The version a page shows is one of its own. -/
theorem shown : ∀ h ∈ heads, h.2 < count ∧ home.getD h.2 n = h.1 := by decide

/-- FNV-1a, 64 bits, over the bytes of a version's file. -/
def fnv (s : String) : Nat :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toNat) * 0x100000001b3 % 0x10000000000000000) 0xcbf29ce484222325

def ids : List Nat := [{ids}]

def texts : List String := [{texts}]

/-- Every version is named by the hash of its contents. -/
theorem intact : texts.map fnv = ids := by native_decide
",
        pages = list(names.iter().map(|n| format!("\"{n}\""))),
        n = names.len(),
        links = list(edges.iter().map(|(a, b)| format!("({a}, {b})"))),
        parents = list(parents),
        homes = list(nodes.iter().map(|node| page_of(&node.page))),
        heads = list(heads.iter().map(|(p, k)| format!("({p}, {k})"))),
        ids = list(nodes.iter().map(|node| format!("0x{}", node.id))),
        texts = nodes.iter().map(|node| lean_string(&node.raw)).collect::<Vec<_>>().join(",\n"),
    );
    if !gens.is_empty() {
        out += "\n/-! ## Generative blocks: each is a function of the cell (x, y) and the frame t -/\n";
    }
    for (i, expr) in gens.iter().filter_map(|src| parse(src).ok()).enumerate() {
        let calls = SAMPLES.map(|[x, y, t]| format!("gen{i} {x} {y} {t}"));
        out += &format!(
            "\ndef gen{i} (x y t : Nat) : Nat := {}\n\n/-- The site's renderer and Lean agree on what this block computes. -/\ntheorem gen{i}_runs : [{}] = [{}] := by decide\n",
            expr.lean(),
            list(calls),
            list(SAMPLES.map(|vars| expr.eval(vars)))
        );
    }
    out
}

/// Run Lean on the proof. In the preview this is repeated only when the proof text changes.
fn prove(proof: &str) -> Proof {
    let mut checked = CHECKED.lock().unwrap();
    if let Some((text, result)) = checked.as_ref().filter(|(text, _)| text == proof) {
        let _ = text;
        return result.clone();
    }
    let elan = format!("{}/.elan/bin/lean", env::var("HOME").unwrap_or_default());
    let run = ["lean", &elan].iter().find_map(|bin| Command::new(bin).arg("out/qed.lean").output().ok());
    let result = match run {
        Some(run) if run.status.success() => Proof::Proved,
        Some(run) => Proof::Rejected(String::from_utf8_lossy(&run.stdout).to_string() + &String::from_utf8_lossy(&run.stderr)),
        None => Proof::Unchecked,
    };
    *checked = Some((proof.to_string(), result.clone()));
    result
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

fn page(p: Page) -> String {
    let title = match p.path {
        "index" => "0xg.wiki".to_string(),
        "" => "new page · 0xg.wiki".to_string(),
        path => format!("{path} · 0xg.wiki"),
    };
    let banner = if p.banner.is_empty() { String::new() } else { format!("<nav>{}</nav>\n", p.banner) };
    let frame = FRAME.lock().unwrap();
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

/// A page's versions as a tree, each linked, oldest first.
fn weave(nodes: &[&Node], parent: Option<&Node>, prefix: &str, head: Option<&str>, out: &mut String) {
    let known = |id: &str| nodes.iter().any(|n| n.id == id);
    let children = nodes.iter().filter(|n| match parent {
        Some(p) => n.parent == p.id,
        None => !known(&n.parent),
    });
    let children = children.collect::<Vec<_>>();
    for (i, node) in children.iter().enumerate() {
        let last = i + 1 == children.len();
        let (branch, below) = if last { ("└── ", "    ") } else { ("├── ", "│   ") };
        let mut note = String::new();
        if head == Some(node.id.as_str()) {
            note += "  <- main";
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
    *FRAME.lock().unwrap() = fs::read_to_string("pages/template.txt")?;
    let mut problems = vec![];
    let (nodes, mains) = load(&mut problems);
    for node in &nodes {
        fs::create_dir_all(out.join("tree").join(&node.page))?;
        fs::write(out.join("tree").join(&node.page).join(format!("{}.txt", node.id)), &node.raw)?;
    }

    // What each page shows: (text, kind, the version it is). Pages in pages/ are the owner's (`main`).
    // A page that exists only in the tree is a guest page (`version`), showing its main or latest version.
    let mut live: BTreeMap<String, (String, &str, Option<usize>)> = BTreeMap::new();
    let pointed = |page: &str| mains.get(page).and_then(|id| nodes.iter().position(|n| n.page == page && n.id == *id));
    for path in fs::read_dir("pages")?.flatten().map(|f| f.path()).filter(|p| p.extension().is_some_and(|e| e == "txt")) {
        let name = slug(&path.file_stem().unwrap_or_default().to_string_lossy());
        if usable(&name) {
            live.insert(name.clone(), (fs::read_to_string(&path)?, "main", pointed(&name)));
        }
    }
    for (k, node) in nodes.iter().enumerate() {
        if live.get(&node.page).is_none_or(|(_, kind, _)| *kind == "version") {
            let head = pointed(&node.page).unwrap_or(k);
            live.insert(node.page.clone(), (nodes[head].body.clone(), "version", Some(head)));
        }
    }
    live.entry("index".to_string()).or_insert((String::new(), "main", None));
    let mut agents = format!("# agents\n\npages left here by agents and guests. anyone may add one, or fork any page,\nand lean checks it before it appears. [[{SITE}/llms.txt|llms.txt]] says how.\n\n");
    for (name, _) in live.iter().filter(|(_, (_, kind, _))| *kind == "version") {
        agents += &format!("[[{name}]]\n");
    }
    live.insert("agents".to_string(), (agents, "", None));

    let mut names = vec!["index".to_string()];
    names.extend(live.keys().filter(|k| *k != "index").cloned());
    let n = names.len();
    let exists = |name: &str| live.contains_key(name) || OUTSIDE.contains(&name);

    // Render everything once, collecting the link graph and the generative blocks.
    let (mut edges, mut wanted, mut bodies, mut gens) = (vec![], vec![], vec![], Vec::<String>::new());
    for (i, name) in names.iter().enumerate() {
        let (text, kind, _) = &live[name];
        let mut found = Found::default();
        bodies.push(render(text, *kind == "version", &exists, &mut found));
        problems.extend(found.errors.iter().filter(|_| *kind == "main").map(|e| format!("{name}: {e}")));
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
    let mut versions = vec![];
    for node in &nodes {
        let mut found = Found::default();
        versions.push(render(&node.body, true, &exists, &mut found));
        gens.extend(found.gens);
    }
    edges.sort();
    edges.dedup();
    gens.sort();
    gens.dedup();
    let mut seen = vec![false; n];
    let mut stack = vec![0];
    seen[0] = true;
    while let Some(a) = stack.pop() {
        for &(_, b) in edges.iter().filter(|&&(x, b)| x == a && b < n && !seen[b]).collect::<Vec<_>>() {
            seen[b] = true;
            stack.push(b);
        }
    }

    let heads = names.iter().enumerate().filter_map(|(i, name)| Some((i, live[name].2?))).collect::<Vec<_>>();
    let proof = lean(&names, &edges, &nodes, &heads, &gens);
    fs::write(out.join("qed.lean"), &proof)?;
    let result = prove(&proof);
    let ok = problems.is_empty() && !matches!(result, Proof::Rejected(_));
    let verdict = match (&result, problems.len()) {
        (Proof::Rejected(_), _) => "<a class=\"new\" href=\"qed\">✗ lean rejects this build</a>".to_string(),
        (_, count @ 1..) => format!("<a class=\"new\" href=\"all\">✗ {count} problems</a>"),
        (Proof::Proved, _) => "<a href=\"qed\">∎ proved in lean</a>".to_string(),
        (Proof::Unchecked, _) => "<a href=\"qed\">? not checked: lean is not installed here</a>".to_string(),
    };
    let proved = ok && matches!(result, Proof::Proved);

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
        foot += &format!("<a href=\"all\">all</a> · <a href=\"loom\">loom</a><br>{verdict}");
        if proved {
            foot += ": its links land, it can be reached from the index";
            if versions > 0 {
                foot += &format!(", its {versions} version{} rooted and intact", if versions == 1 { " is" } else { "s are" });
            }
        }
        if *kind == "main" && head.is_none_or(|k| nodes[k].body != *text) {
            foot += "<br>draft: this text is not recorded as a version yet";
        }
        let node = head.map_or(ROOT, |k| &nodes[k].id);
        fs::write(out.join(format!("{name}.html")), page(Page { path: name, name, kind, node, banner: "", body, foot: &foot }))?;
        if *kind == "main" {
            fs::write(out.join("src").join(format!("{name}.txt")), text)?;
        }
    }

    // Every version has its own page, and every page its loom.
    for (k, (node, body)) in nodes.iter().zip(&versions).enumerate() {
        let link = |m: &Node| format!("<a href=\"{}@{}\">{}</a>", m.page, m.id, m.id);
        let mut banner = format!("version {} of <a href=\"{}\">{}</a> · {} · {}", node.id, href(&node.page), node.page, date(node.time), node.by);
        if heads.iter().any(|(_, h)| *h == k) {
            banner += " · main";
        }
        banner += &match nodes.iter().find(|m| m.id == node.parent && m.page == node.page) {
            Some(parent) => format!("\nfrom {}", link(parent)),
            None => "\nfirst version".to_string(),
        };
        let children = nodes.iter().filter(|m| m.parent == node.id && m.page == node.page).map(link).collect::<Vec<_>>();
        if !children.is_empty() {
            banner += &format!(" · forked into {}", children.join(" "));
        }
        let foot = format!("<a href=\"#\" id=\"edit\">fork</a> · <a href=\"{}@tree\">versions</a> · <a href=\"all\">all</a> · <a href=\"loom\">loom</a><br>{verdict}", node.page);
        let path = format!("{}@{}", node.page, node.id);
        fs::write(out.join(format!("{path}.html")), page(Page { path: &path, name: &node.page, kind: "version", node: &node.id, banner: &banner, body, foot: &foot }))?;
    }
    for name in names.iter().filter(|name| nodes.iter().any(|node| node.page == **name)) {
        let own = nodes.iter().filter(|node| node.page == *name).collect::<Vec<_>>();
        let head = live[name].2.map(|k| nodes[k].id.as_str());
        let mut body = format!("<strong># {name} : versions</strong>\n\nevery version of <a href=\"{0}\">{name}</a>. open one to read it or fork it.\n\n<span class=\"art\"><a href=\"{0}\">{name}</a>\n", href(name));
        weave(&own, None, "", head, &mut body);
        body += "</span>";
        let path = format!("{name}@tree");
        fs::write(out.join(format!("{path}.html")), page(Page { path: &path, name, kind: "", node: "", banner: "", body: &body, foot: &format!("<a href=\"all\">all</a> · <a href=\"loom\">loom</a><br>{verdict}") }))?;
    }

    let grown = names.iter().filter(|name| nodes.iter().any(|node| node.page == **name)).collect::<Vec<_>>();
    let mut loom = "<strong># loom</strong>\n\nevery version of every page, as a tree and then in the order they were made.\n\n<span class=\"art\"><strong>$ tree loom</strong>\nloom\n".to_string();
    for (i, name) in grown.iter().enumerate() {
        let last = i + 1 == grown.len();
        loom += &format!("{}<a href=\"{}\">{name}</a>\n", if last { "└── " } else { "├── " }, href(name));
        let own = nodes.iter().filter(|node| node.page == **name).collect::<Vec<_>>();
        weave(&own, None, if last { "    " } else { "│   " }, live[*name].2.map(|k| nodes[k].id.as_str()), &mut loom);
    }
    loom += &format!("\n{} pages, {} versions\n\n<strong>$ loom log</strong>\n", grown.len(), nodes.len());
    let mut order = (0..nodes.len()).collect::<Vec<_>>();
    order.sort_by_key(|k| std::cmp::Reverse((nodes[*k].time, *k)));
    let width = nodes.iter().map(|node| node.page.len()).max().unwrap_or(0);
    for k in order {
        let node = &nodes[k];
        let main = if heads.iter().any(|(_, h)| *h == k) { "  <- main" } else { "" };
        loom += &format!("{}  <a href=\"{1}@{2}\">{1}@{2}</a>{3:4$}  {5}{main}\n", date(node.time), node.page, node.id, "", width - node.page.len(), node.by);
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
    let foot = format!("<a href=\"all\">all</a> · <a href=\"loom\">loom</a><br>{verdict}");
    let plain = |path: &str, body: &str| page(Page { path, name: path, kind: "", node: "", banner: "", body, foot: &foot });
    fs::write(out.join("all.html"), plain("all", &render(&all, false, &exists, &mut Found::default())))?;
    fs::write(out.join("loom.html"), plain("loom", &loom))?;

    let state = match &result {
        Proof::Proved => "lean accepts every theorem below for the site as it is now.".to_string(),
        Proof::Unchecked => "lean is not installed here, so nothing below has been checked.".to_string(),
        Proof::Rejected(why) => format!("<span class=\"new\">lean rejects this build:\n\n{}</span>", esc(why)),
    };
    let qed = format!(
        "<strong># qed</strong>

this site, stated as theorems about itself. the file below is written from the
site's own pages on every build, and a build that lean rejects is not deployed.

{state}

closed      every link lands on a page that exists
connected   every page can be reached from the index
rooted      every version descends from a first version, through versions that exist
housed      a version's parent is a version of the same page
shown       the version a page shows is one of its own
intact      every version is named by the hash of its contents
genN_runs   each generative block is a total function, and the site's renderer
            computes what lean computes at {} sample points

all but one are checked by lean's kernel. intact is checked by compiled
evaluation (native_decide), which also trusts lean's compiler.

<a href=\"qed.lean\">qed.lean</a>

<span class=\"art\">{}</span>",
        SAMPLES.len(),
        esc(&proof)
    );
    fs::write(out.join("qed.html"), plain("qed", &qed))?;
    fs::write(out.join("404.html"), page(Page { path: "", name: "", kind: "new", node: ROOT, banner: "", body: "this page does not exist yet.\n", foot: &foot }))?;
    fs::write(out.join("wiki.js"), SCRIPT)?;
    fs::write(out.join("names.txt"), names.iter().map(String::as_str).chain(OUTSIDE).collect::<Vec<_>>().join("\n"))?;
    if fs::copy(WASM, out.join("wiki.wasm")).is_err() {
        eprintln!("no wasm at {WASM}: the editor and generative blocks will not run");
    }
    let mut llms = fs::read_to_string("llms.txt").unwrap_or_default();
    llms += "\n## Pages\n\nEach with the version it currently shows.\n\n";
    for (i, k) in &heads {
        llms += &format!("- [{}]({SITE}/tree/{}/{}.txt)\n", names[*i], names[*i], nodes[*k].id);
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

/// The editor's three writes. Each answers with the page to go to next.
///   save/NAME          the text becomes the page, recorded as a new version on main
///   fork/NAME/PARENT   the text becomes a new version beside main
///   main/NAME/ID       an existing version becomes the page
fn write(path: &str, body: &[u8]) -> io::Result<Option<String>> {
    let parts = path.split('/').collect::<Vec<_>>();
    let text = String::from_utf8_lossy(body);
    Ok(match parts[..] {
        ["save", name] if usable(name) => {
            fs::write(Path::new("pages").join(format!("{name}.txt")), text.as_bytes())?;
            record()?;
            Some(href(name).to_string())
        }
        ["fork", name, parent] if usable(name) && is_id(parent) => Some(format!("{name}@{}", write_node(name, parent, OWNER, &text)?)),
        ["main", name, id] if usable(name) && is_id(id) => {
            let node = read_node(name, &Path::new("tree").join(name).join(format!("{id}.txt"))).map_err(io::Error::other)?;
            fs::write(Path::new("pages").join(format!("{name}.txt")), &node.body)?;
            fs::write(Path::new("tree").join(name).join("main"), id)?;
            Some(href(name).to_string())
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
            Some(Err(e)) => ("500 Internal Server Error", e.to_string()),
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
            println!("tree/{name}/{}.txt", write_node(name, parent, by, &text)?);
            return Ok(());
        }
        ["check", ref files @ ..] => {
            // What the door asks of a version file from outside: well formed, well named, and no broken blocks.
            let mut bad = false;
            for file in files {
                let path = Path::new(file);
                let page = path.parent().and_then(|p| p.file_name()).unwrap_or_default().to_string_lossy().to_string();
                let mut found = Found::default();
                let node = if usable(&page) { read_node(&page, path) } else { Err("not a usable page name".into()) };
                match node.map(|node| render(&node.body, true, &|_| true, &mut found)) {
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
