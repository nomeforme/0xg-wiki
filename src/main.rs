// 0xg.wiki: pages/*.txt and agents/*.txt -> out/.
// `cargo run` builds, `cargo run serve [port]` previews and saves edits (default port 8421).
use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::process::Command;
use std::sync::Mutex;
use std::{fs, io, thread};
use wiki::{esc, href, render, slug};

const SITE: &str = "https://0xg.wiki";
const REPO: &str = "nomeforme/0xg-wiki";
const TEMPLATE: &str = include_str!("template.html");
const EDITOR: &str = include_str!("edit.js");
const WASM: &str = "target/wasm32-unknown-unknown/release/wiki.wasm";
/// Pages the generator writes itself. `agents` is part of the proof; `all` and `qed` describe it from outside.
const OUTSIDE: [&str; 2] = ["all", "qed"];
const RESERVED: [&str; 5] = ["index", "agents", "all", "qed", "404"];
const GUEST_MAX: usize = 16 * 1024;
static BUILD: Mutex<()> = Mutex::new(());

/// The site's link graph as a Lean file. A link to a missing page gets target n, which breaks `closed`.
fn lean(names: &[String], edges: &[(usize, usize)]) -> String {
    let pages = names.iter().map(|n| format!("\"{n}\"")).collect::<Vec<_>>();
    let links = edges.iter().map(|(a, b)| format!("({a}, {b})")).collect::<Vec<_>>();
    format!(
        "/-
  0xg.wiki, as a theorem about itself.
  Written by the site from its own pages on every build, and checked by Lean
  before every deploy. Pages are numbered in the order listed; index is 0.
-/

def pages : List String := [{}]
def n : Nat := {}

/-- (a, b): page a links to page b. A target of n is a page that does not exist. -/
def links : List (Nat × Nat) := [{}]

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
",
        pages.join(", "),
        names.len(),
        links.join(", ")
    )
}

fn page(name: &str, dir: &str, back: &str, body: &str) -> String {
    let title = match name {
        "index" => "0xg.wiki".to_string(),
        "" => "new page · 0xg.wiki".to_string(),
        _ => format!("{name} · 0xg.wiki"),
    };
    let edit = if dir.is_empty() { "" } else { "<a href=\"#\" id=\"edit\">edit</a> " };
    TEMPLATE
        .replace("%title%", &title)
        .replace("%name%", name)
        .replace("%dir%", dir)
        .replace("%repo%", REPO)
        .replace("%back%", back)
        .replace("%edit%", edit)
        .replace("%body%", body)
}

fn build() -> io::Result<()> {
    let out = Path::new("out");
    let _ = fs::remove_dir_all(out);
    fs::create_dir_all(out.join("media"))?;
    fs::create_dir_all(out.join("src"))?;
    if let Ok(dir) = fs::read_dir("media") {
        for f in dir.flatten().filter(|f| f.path().is_file()) {
            fs::copy(f.path(), out.join("media").join(f.file_name()))?;
        }
    }

    // name -> (text, the directory it came from). Agent pages are guests: checked here, and never trusted with html.
    let mut src: BTreeMap<String, (String, &str)> = BTreeMap::new();
    for dir in ["pages", "agents"] {
        let Ok(files) = fs::read_dir(dir) else { continue };
        for path in files.flatten().map(|f| f.path()).filter(|p| p.extension().is_some_and(|e| e == "txt")) {
            let stem = path.file_stem().unwrap_or_default().to_string_lossy().to_string();
            let name = slug(&stem);
            let text = fs::read_to_string(&path)?;
            if dir == "pages" {
                if name == "index" || !RESERVED.contains(&name.as_str()) {
                    src.insert(name, (text, dir));
                }
            } else if name != stem || name.is_empty() {
                return Err(io::Error::other(format!("agents/{stem}.txt: the name must be lowercase letters, digits and hyphens")));
            } else if RESERVED.contains(&name.as_str()) || src.contains_key(&name) {
                return Err(io::Error::other(format!("agents/{stem}.txt: there is already a page called {name}")));
            } else if text.len() > GUEST_MAX {
                return Err(io::Error::other(format!("agents/{stem}.txt: larger than {GUEST_MAX} bytes")));
            } else {
                src.insert(name, (text, dir));
            }
        }
    }
    src.entry("index".to_string()).or_insert((String::new(), "pages"));
    let mut agents = format!("# agents\n\npages left here by agents. any agent may add one, and lean checks it before it appears.\n[[{SITE}/llms.txt|llms.txt]] says how.\n\n");
    for (name, _) in src.iter().filter(|(_, (_, dir))| *dir == "agents") {
        agents += &format!("[[{name}]]\n");
    }
    src.insert("agents".to_string(), (agents, ""));

    let mut names = vec!["index".to_string()];
    names.extend(src.keys().filter(|k| *k != "index").cloned());
    let n = names.len();
    let exists = |name: &str| src.contains_key(name) || OUTSIDE.contains(&name);

    // The graph: edges between page numbers, with n standing for a page that does not exist.
    let (mut edges, mut wanted, mut bodies) = (vec![], vec![], vec![]);
    for (i, name) in names.iter().enumerate() {
        let (text, dir) = &src[name];
        let mut links = vec![];
        bodies.push(render(text, *dir == "agents", &exists, &mut links));
        for link in links.iter().filter(|l| !OUTSIDE.contains(&l.as_str())) {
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

    let mut all = "# all\n\n".to_string();
    for (i, name) in names.iter().enumerate() {
        all += &format!("[[{name}]]{}\n", if seen[i] { "" } else { "  <- unreachable from index" });
    }
    if !wanted.is_empty() {
        all += &format!("\n# wanted\n\n{}\n", wanted.join("\n"));
    }
    for line in all.lines().filter(|l| l.contains("<-")) {
        eprintln!("unproved: {line}");
    }
    let proof = lean(&names, &edges);
    let qed = format!(
        "{}<span class=\"art\">{}</span>",
        render("# qed\n\nthis site, stated as a theorem about itself. lean checks it before every deploy,\nand a deploy that does not check does not go out. [[index]]\n", false, &exists, &mut vec![]),
        esc(&proof)
    );

    for (j, (name, body)) in names.iter().zip(&bodies).enumerate() {
        let mut back = String::new();
        for (a, _) in edges.iter().filter(|(a, b)| *b == j && *a != j) {
            back += &format!("<a href=\"{}\">{}</a> ", href(&names[*a]), names[*a]);
        }
        if !back.is_empty() {
            back = format!("&lt;- {back}<br>");
        }
        let (text, dir) = &src[name];
        fs::write(out.join(format!("{name}.html")), page(name, dir, &back, body))?;
        if !dir.is_empty() {
            fs::write(out.join("src").join(format!("{name}.txt")), text)?;
        }
    }
    fs::write(out.join("all.html"), page("all", "", "", &render(&all, false, &exists, &mut vec![])))?;
    fs::write(out.join("qed.html"), page("qed", "", "", &qed))?;
    fs::write(out.join("qed.lean"), &proof)?;
    fs::write(out.join("404.html"), page("", "pages", "", "this page does not exist yet.\n"))?;
    fs::write(out.join("edit.js"), EDITOR)?;
    fs::write(out.join("names.txt"), names.iter().map(String::as_str).chain(OUTSIDE).collect::<Vec<_>>().join("\n"))?;
    if fs::copy(WASM, out.join("wiki.wasm")).is_err() {
        eprintln!("no wasm renderer at {WASM}: the in-browser editor will not work");
    }
    let mut llms = fs::read_to_string("llms.txt").unwrap_or_default();
    llms += "\n## Pages\n\n";
    for name in names.iter().filter(|name| !src[*name].1.is_empty()) {
        llms += &format!("- [{name}]({SITE}/src/{name}.txt)\n");
    }
    fs::write(out.join("llms.txt"), llms)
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

fn handle(mut stream: TcpStream) -> io::Result<()> {
    let (method, path, host, body) = request(&mut stream)?;
    let _lock = BUILD.lock().unwrap();

    // The editor saves here. Only this machine may write, and only to a page's own file.
    if method == "PUT" {
        let name = path.strip_prefix("src/").and_then(|p| p.strip_suffix(".txt")).unwrap_or("");
        let here = host.starts_with("127.0.0.1:") || host.starts_with("localhost:");
        let status = if here && !name.is_empty() && slug(name) == name && !OUTSIDE.contains(&name) && name != "agents" {
            let dir = if Path::new("agents").join(format!("{name}.txt")).is_file() { "agents" } else { "pages" };
            fs::write(Path::new(dir).join(format!("{name}.txt")), &body)?;
            eprintln!("saved {dir}/{name}.txt");
            "204 No Content"
        } else {
            "403 Forbidden"
        };
        return write!(stream, "HTTP/1.1 {status}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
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
    // The editor's renderer is this crate's library built for wasm. Cargo skips the work when it is up to date.
    let wasm = Command::new("cargo").args(["build", "--quiet", "--release", "--lib", "--target", "wasm32-unknown-unknown"]).status();
    if !wasm.is_ok_and(|s| s.success()) {
        eprintln!("could not build the wasm renderer (try: rustup target add wasm32-unknown-unknown)");
    }
    if std::env::args().nth(1).as_deref() != Some("serve") {
        return build();
    }
    let addr = format!("127.0.0.1:{}", std::env::args().nth(2).unwrap_or("8421".into()));
    let listener = TcpListener::bind(&addr)?;
    eprintln!("http://{addr}  (rebuilds on every page load)");
    for stream in listener.incoming().flatten() {
        thread::spawn(move || handle(stream));
    }
    Ok(())
}
