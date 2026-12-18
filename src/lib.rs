// The renderer, the generative-block language and the version hash.
// The generator uses them natively; the browser uses the same code as wasm.
use std::sync::Mutex;

pub fn slug(s: &str) -> String {
    let lower = s.to_lowercase();
    lower.split(|c: char| !c.is_ascii_alphanumeric()).filter(|w| !w.is_empty()).collect::<Vec<_>>().join("-")
}

pub fn esc(s: &str) -> String {
    s.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;").replace('"', "&quot;")
}

pub fn href(name: &str) -> &str {
    if name == "index" { "./" } else { name }
}

/// A version's name: the 64-bit FNV-1a hash of its bytes, as 16 hex digits.
pub fn fnv(bytes: &[u8]) -> String {
    let hash = bytes.iter().fold(0xcbf29ce484222325u64, |h, b| (h ^ *b as u64).wrapping_mul(0x100000001b3));
    format!("{hash:016x}")
}

// Generative blocks: one expression in 8-bit arithmetic over x, y (the cell), t (the frame), and u, v
// (the cell's place across and down the block, from 0 to 255 whatever the block's size). A block with a
// picture also has p (how far the picture stands out from the page at that cell), q (how near the cell
// is to the picture's marks) and r (q upside down: the picture's glow as a reflection). Without one they are 0.
// Every value is 0..=255 and every operation wraps, so an expression always terminates and
// always has a value. `lean` writes the same expression as a Lean definition.

pub enum Expr {
    Num(u8),
    Var(usize),
    Bin(&'static str, Box<Expr>, Box<Expr>),
}

/// Loosest binding first.
const OPS: [&[&str]; 7] = [&["|"], &["^"], &["&"], &["<", ">", "="], &["<<", ">>"], &["+", "-"], &["*", "/", "%"]];
pub const RAMP: &str = " ░▒▓█";
/// The variables, in the order `eval` takes them.
pub const VARS: &[u8; 8] = b"xytpqruv";

struct Parser<'a> {
    src: &'a [u8],
    at: usize,
    depth: usize,
}

impl Parser<'_> {
    fn space(&mut self) {
        while self.src.get(self.at).is_some_and(|c| c.is_ascii_whitespace()) {
            self.at += 1;
        }
    }

    fn level(&mut self, level: usize) -> Result<Expr, String> {
        if level == OPS.len() {
            return self.atom();
        }
        let mut left = self.level(level + 1)?;
        loop {
            self.space();
            let Some(op) = OPS[level].iter().find(|op| self.src[self.at..].starts_with(op.as_bytes())) else { return Ok(left) };
            self.at += op.len();
            left = Expr::Bin(op, Box::new(left), Box::new(self.level(level + 1)?));
        }
    }

    fn atom(&mut self) -> Result<Expr, String> {
        self.space();
        match self.src.get(self.at).copied() {
            Some(b'(') => {
                self.at += 1;
                self.depth += 1;
                if self.depth > 32 {
                    return Err("brackets nested too deep".into());
                }
                let inner = self.level(0)?;
                self.space();
                if self.src.get(self.at) != Some(&b')') {
                    return Err(format!("expected ) at character {}", self.at + 1));
                }
                self.at += 1;
                self.depth -= 1;
                Ok(inner)
            }
            Some(c) if VARS.contains(&c) => {
                self.at += 1;
                Ok(Expr::Var(VARS.iter().position(|v| *v == c).unwrap_or(0)))
            }
            Some(c) if c.is_ascii_digit() => {
                let start = self.at;
                while self.src.get(self.at).is_some_and(|c| c.is_ascii_digit()) {
                    self.at += 1;
                }
                let digits = std::str::from_utf8(&self.src[start..self.at]).unwrap_or("");
                digits.parse().map(Expr::Num).map_err(|_| format!("{digits} is larger than 255"))
            }
            Some(_) => Err(format!("unexpected character {}", self.at + 1)),
            None => Err("the expression stops early".into()),
        }
    }
}

pub fn parse(src: &str) -> Result<Expr, String> {
    if src.len() > 2048 {
        return Err("longer than 2048 characters".into());
    }
    let mut parser = Parser { src: src.as_bytes(), at: 0, depth: 0 };
    let expr = parser.level(0)?;
    parser.space();
    if parser.at < src.len() { Err(format!("unexpected character {}", parser.at + 1)) } else { Ok(expr) }
}

impl Expr {
    pub fn eval(&self, vars: [u8; 8]) -> u8 {
        match self {
            Expr::Num(n) => *n,
            Expr::Var(i) => vars[*i],
            Expr::Bin(op, a, b) => {
                let (a, b) = (a.eval(vars), b.eval(vars));
                match *op {
                    "+" => a.wrapping_add(b),
                    "-" => a.wrapping_sub(b),
                    "*" => a.wrapping_mul(b),
                    "/" => a.checked_div(b).unwrap_or(0),
                    "%" => a.checked_rem(b).unwrap_or(a),
                    "<<" => a.checked_shl(b as u32).unwrap_or(0),
                    ">>" => a.checked_shr(b as u32).unwrap_or(0),
                    "<" => (a < b) as u8,
                    ">" => (a > b) as u8,
                    "=" => (a == b) as u8,
                    "&" => a & b,
                    "^" => a ^ b,
                    _ => a | b,
                }
            }
        }
    }

    /// The same expression over Lean's natural numbers, kept below 256 at every step.
    pub fn lean(&self) -> String {
        match self {
            Expr::Num(n) => n.to_string(),
            Expr::Var(i) => (VARS[*i] as char).to_string(),
            Expr::Bin(op, a, b) => {
                let (a, b) = (a.lean(), b.lean());
                match *op {
                    "+" => format!("(({a} + {b}) % 256)"),
                    "-" => format!("(({a} + 256 - {b}) % 256)"),
                    "*" => format!("(({a} * {b}) % 256)"),
                    "/" => format!("({a} / {b})"),
                    "%" => format!("({a} % {b})"),
                    "<<" => format!("(({a} <<< {b}) % 256)"),
                    ">>" => format!("({a} >>> {b})"),
                    "<" => format!("(decide ({a} < {b})).toNat"),
                    ">" => format!("(decide ({a} > {b})).toNat"),
                    "=" => format!("(decide ({a} = {b})).toNat"),
                    "&" => format!("({a} &&& {b})"),
                    "^" => format!("({a} ^^^ {b})"),
                    _ => format!("({a} ||| {b})"),
                }
            }
        }
    }
}

/// One frame: each cell's value picks a character from the ramp, dark to bright.
/// `picture` is empty, or two numbers per cell: p for every cell, row by row, and then q for every cell.
/// `span` is how many cells wide a picture standing in the block is, or 0, and `mid` the column its middle
/// is on. With one, u is measured from the picture and not the block: 128 at its middle, 96 to its width.
pub fn frame(expr: &Expr, ramp: &str, picture: &[u8], span: u32, mid: i32, w: u32, h: u32, t: u32) -> String {
    let ramp: Vec<char> = if ramp.is_empty() { RAMP } else { ramp }.chars().collect();
    let mut out = String::new();
    let (w, h) = (w.clamp(1, 512), h.clamp(1, 512));
    for y in 0..h {
        if y > 0 {
            out.push('\n');
        }
        for x in 0..w {
            let (here, cells) = ((y * w + x) as usize, (w * h) as usize);
            let [p, q, r] = if picture.len() == cells * 2 { [picture[here], picture[cells + here], picture[cells + ((h - 1 - y) * w + x) as usize]] } else { [0; 3] };
            let v = y * 255 / (h - 1).max(1);
            let u = if span > 0 { (128 + (x as i64 - mid as i64) * 96 / span as i64).clamp(0, 255) as u32 } else { x * 255 / (w - 1).max(1) };
            out.push(ramp[expr.eval([x as u8, y as u8, t as u8, p, q, r, u as u8, v as u8]) as usize * ramp.len() / 256]);
        }
    }
    out
}

/// What a page turned out to contain, besides its html.
#[derive(Default)]
pub struct Found {
    pub links: Vec<String>,
    pub gens: Vec<String>,
    pub errors: Vec<String>,
}

/// One line of text: [[links]], ![[media]] and bare URLs become HTML, the rest is escaped.
fn inline(line: &str, place: &dyn Fn(&str) -> Option<String>, found: &mut Found) -> String {
    let mut out = String::new();
    let mut rest = line;
    while let Some(c) = rest.chars().next() {
        if let Some((file, after)) = rest.strip_prefix("![[").and_then(|s| s.split_once("]]")) {
            let (file, lower) = (esc(file.trim()), file.to_lowercase());
            if lower.ends_with(".mp4") || lower.ends_with(".webm") {
                out += &format!("<video src=\"media/{file}\" autoplay loop muted playsinline></video>");
            } else {
                out += &format!("<img src=\"media/{file}\" alt=\"{file}\">");
            }
            rest = after;
        } else if let Some((inner, after)) = rest.strip_prefix("[[").and_then(|s| s.split_once("]]")) {
            let (target, label) = inner.split_once('|').unwrap_or((inner, inner));
            if target.starts_with("http://") || target.starts_with("https://") {
                out += &format!("<a href=\"{}\">{}</a>", esc(target.trim()), esc(label));
            } else {
                let name = slug(target);
                match place(&name) {
                    Some(to) => out += &format!("<a href=\"{to}\">{}</a>", esc(label)),
                    None => out += &format!("<a href=\"{name}\" class=\"new\">{}</a>", esc(label)),
                }
                found.links.push(name);
            }
            rest = after;
        } else if rest.starts_with("http://") || rest.starts_with("https://") {
            let end = rest.find(|c: char| c.is_whitespace() || c == '<' || c == '"').unwrap_or(rest.len());
            let url = rest[..end].trim_end_matches(|c| ".,;:!?)]'".contains(c));
            out += &format!("<a href=\"{0}\">{0}</a>", esc(url));
            rest = &rest[url.len()..];
        } else {
            out += &esc(c.encode_utf8(&mut [0; 4]));
            rest = &rest[c.len_utf8()..];
        }
    }
    out
}

/// A page: text shown as typed, plus {{{art}}}, {{{anim}}}, {{{gen}}}, {{{bg}}} and {{{html}}} blocks.
/// Guest pages get no raw html: their html blocks are shown as text.
/// `place` says where a page name leads, or None if there is no such page.
pub fn render(text: &str, guest: bool, place: &dyn Fn(&str) -> Option<String>, found: &mut Found) -> String {
    let mut out = String::new();
    let mut lines = text.lines();
    while let Some(line) = lines.next() {
        if let Some(head) = line.strip_prefix("{{{") {
            let mut args = head.split_whitespace();
            let kind = args.next().unwrap_or("");
            let body = lines.by_ref().take_while(|l| l.trim_end() != "}}}").collect::<Vec<_>>();
            match kind {
                "html" if !guest => out += &body.join("\n"),
                "anim" => {
                    out += &format!("<span class=\"art anim\" data-ms=\"{}\">", args.next().and_then(|a| a.parse().ok()).unwrap_or(200));
                    for (i, frame) in body.join("\n").split("\n---\n").enumerate() {
                        let on = if i == 0 { " class=\"on\"" } else { "" };
                        out += &format!("<span{on}>{}</span>", esc(frame));
                    }
                    out += "</span>";
                }
                "gen" | "bg" => {
                    let size = (kind == "gen").then(|| args.next()).flatten().and_then(|a| a.split_once('x'));
                    let (w, h) = size.and_then(|(w, h)| Some((w.parse::<u32>().ok()?, h.parse::<u32>().ok()?))).unwrap_or((32, 16));
                    let (w, h) = if kind == "bg" { (160, 60) } else { (w.clamp(1, 256), h.clamp(1, 256)) };
                    let ms = args.next().and_then(|a| a.parse::<u32>().ok()).unwrap_or(100).max(30);
                    let ramp = args.next().unwrap_or(RAMP).replace('_', " ");
                    // A picture from media/, by plain file name: p is how far it stands out from the page at each cell.
                    let picture = args.next().filter(|f| f.bytes().all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))).unwrap_or("");
                    let src = body.join(" ").trim().to_string();
                    match parse(&src) {
                        Ok(expr) => {
                            let class = if kind == "bg" { "art gen bg" } else { "art gen" };
                            out += &format!(
                                "<span class=\"{class}\" data-w=\"{w}\" data-h=\"{h}\" data-ms=\"{ms}\" data-pic=\"{picture}\" data-ramp=\"{}\" data-expr=\"{}\">{}</span>",
                                esc(&ramp),
                                esc(&src),
                                esc(&frame(&expr, &ramp, &[], 0, 0, w, h, 0))
                            );
                            found.gens.push(src);
                        }
                        Err(why) => {
                            out += &format!("<span class=\"art new\">{}\n^ {kind}: {}</span>", esc(&src), esc(&why));
                            found.errors.push(format!("{kind} block `{src}`: {why}"));
                        }
                    }
                }
                _ => out += &format!("<span class=\"art\">{}</span>", esc(&body.join("\n"))),
            }
        } else if line.starts_with('#') && line.trim_start_matches('#').starts_with(' ') {
            out += &format!("<strong>{}</strong>\n", inline(line, place, found));
        } else {
            out += &inline(line, place, found);
            out.push('\n');
        }
    }
    out
}

// The wasm side. The page calls alloc, copies a string in, and passes it to one of the
// functions below. Each takes ownership of its strings and returns a 4-byte length
// followed by the result.

static OUT: Mutex<Vec<u8>> = Mutex::new(Vec::new());

#[unsafe(no_mangle)]
pub extern "C" fn alloc(len: usize) -> *mut u8 {
    Box::into_raw(vec![0u8; len].into_boxed_slice()) as *mut u8
}

unsafe fn take_bytes(ptr: *mut u8, len: usize) -> Box<[u8]> {
    unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(ptr, len)) }
}

unsafe fn take(ptr: *mut u8, len: usize) -> String {
    String::from_utf8_lossy(&unsafe { take_bytes(ptr, len) }).into_owned()
}

fn give(result: String) -> *const u8 {
    let mut out = OUT.lock().unwrap();
    *out = (result.len() as u32).to_le_bytes().to_vec();
    out.extend_from_slice(result.as_bytes());
    out.as_ptr()
}

/// `names` is the list of existing pages, one per line.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn render_page(text: *mut u8, text_len: usize, names: *mut u8, names_len: usize, guest: u32) -> *const u8 {
    let (text, names) = unsafe { (take(text, text_len), take(names, names_len)) };
    let place = |name: &str| names.lines().any(|l| l == name).then(|| href(name).to_string());
    give(render(&text, guest != 0, &place, &mut Found::default()))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn gen_frame(expr: *mut u8, expr_len: usize, ramp: *mut u8, ramp_len: usize, picture: *mut u8, picture_len: usize, span: u32, mid: i32, w: u32, h: u32, t: u32) -> *const u8 {
    let (expr, ramp, picture) = unsafe { (take(expr, expr_len), take(ramp, ramp_len), take_bytes(picture, picture_len)) };
    give(parse(&expr).map(|e| frame(&e, &ramp, &picture, span, mid, w, h, t)).unwrap_or_default())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn node_id(raw: *mut u8, len: usize) -> *const u8 {
    give(fnv(unsafe { take(raw, len) }.as_bytes()))
}
