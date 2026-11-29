// The renderer. The generator uses it natively; the in-browser editor uses the same code as wasm.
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

/// One line of text: [[links]], ![[media]] and bare URLs become HTML, the rest is escaped.
fn inline(line: &str, exists: &dyn Fn(&str) -> bool, links: &mut Vec<String>) -> String {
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
                let class = if exists(&name) { "" } else { " class=\"new\"" };
                out += &format!("<a href=\"{}\"{class}>{}</a>", href(&name), esc(label));
                links.push(name);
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

/// A page: text shown as typed, plus {{{art}}}, {{{anim ms}}} and {{{html}}} blocks.
/// Guest pages get no raw html: their html blocks are shown as text.
pub fn render(text: &str, guest: bool, exists: &dyn Fn(&str) -> bool, links: &mut Vec<String>) -> String {
    let mut out = String::new();
    let mut lines = text.lines();
    while let Some(line) = lines.next() {
        if let Some(head) = line.strip_prefix("{{{") {
            let (kind, arg) = head.trim().split_once(' ').unwrap_or((head.trim(), ""));
            let body = lines.by_ref().take_while(|l| l.trim_end() != "}}}").collect::<Vec<_>>().join("\n");
            match kind {
                "html" if !guest => out += &body,
                "anim" => {
                    out += &format!("<span class=\"art anim\" data-ms=\"{}\">", arg.trim().parse().unwrap_or(200));
                    for (i, frame) in body.split("\n---\n").enumerate() {
                        let on = if i == 0 { " class=\"on\"" } else { "" };
                        out += &format!("<span{on}>{}</span>", esc(frame));
                    }
                    out += "</span>";
                }
                _ => out += &format!("<span class=\"art\">{}</span>", esc(&body)),
            }
        } else if line.starts_with('#') && line.trim_start_matches('#').starts_with(' ') {
            out += &format!("<strong>{}</strong>\n", inline(line, exists, links));
        } else {
            out += &inline(line, exists, links);
            out.push('\n');
        }
    }
    out
}

// The wasm side. The page calls alloc, copies a string in, and hands it to render_page,
// which takes ownership of both strings and returns a 4-byte length followed by the html.

static OUT: Mutex<Vec<u8>> = Mutex::new(Vec::new());

#[unsafe(no_mangle)]
pub extern "C" fn alloc(len: usize) -> *mut u8 {
    Box::into_raw(vec![0u8; len].into_boxed_slice()) as *mut u8
}

unsafe fn take(ptr: *mut u8, len: usize) -> String {
    let bytes = unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(ptr, len)) };
    String::from_utf8_lossy(&bytes).into_owned()
}

/// `names` is the list of existing pages, one per line.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn render_page(text: *mut u8, text_len: usize, names: *mut u8, names_len: usize, guest: u32) -> *const u8 {
    let (text, names) = unsafe { (take(text, text_len), take(names, names_len)) };
    let html = render(&text, guest != 0, &|name| names.lines().any(|l| l == name), &mut vec![]);
    let mut out = OUT.lock().unwrap();
    *out = (html.len() as u32).to_le_bytes().to_vec();
    out.extend_from_slice(html.as_bytes());
    out.as_ptr()
}
