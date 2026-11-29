# 0xg.wiki

Text files in, website out. Rust with no dependencies, the same Rust as wasm in the
browser, and a Lean proof of every build.

    cargo run                          # record changed pages as versions, build into out/, prove
    cargo run serve                    # preview and edit at http://127.0.0.1:8421
    cargo run fork NAME PARENT AUTHOR  # add the text on stdin as a version (PARENT - starts a page)
    cargo run check FILE...            # would these version files be admitted?

Needs Rust with the wasm target (`rustup target add wasm32-unknown-unknown`) and Lean 4.

## Where things are

- `pages/*.txt` are your pages as they stand. Edit them however you like. Syntax is on the `how` page.
- `tree/PAGE/ID.txt` is every version of every page, yours and anyone else's. These files are
  never edited. `tree/PAGE/main` names the version the page shows.
- `media/` holds pictures and video.
- `pages/template.txt` is the frame around every page: colours, fonts, header, footer. It is a page like any other, so the layout has versions too.
- `src/lib.rs` is the renderer, the generated-block language and the version hash. It is compiled
  twice: into the generator, and to wasm for the browser.
- `src/main.rs` is the generator, the proof writer and the preview server.
- `src/wiki.js` runs animations, generated blocks and the editor in the browser.

## Versions

A version is a text file whose first line says which version it came from, when, and by whom.
Its name is the hash of its contents, so it cannot change without becoming a different version.
The versions of a page form a tree, shown at `PAGE@tree`; each one has its own address, `PAGE@ID`.

- Saving a page adds a version on main. `cargo run` does this for any page you edited by hand,
  and the deploy does it for anything pushed without that.
- Forking adds a version beside main. The page does not change.
- Making a version main, from the editor in the local preview, rolls the page back or over to it.

On the live site there is nowhere to write, so the editor hands the new file to GitHub instead.

## The proof

Every build writes `out/qed.lean` and runs Lean on it; the `qed` page shows the result, and the
foot of every page says whether it holds. The theorems: every link lands, every page is reachable
from the index, every version descends from a first version of the same page, the version a page
shows is its own, every version is named by its hash, and every generated block is a total
function that the renderer computes the way Lean does at five sample points.

The hash is 64-bit FNV-1a. It catches accidents and edits, not a determined forger; git's own
history is the stronger record.

## The door

`.github/workflows/admit.yml` merges and deploys any pull request that only adds version files,
once they pass `check` and the site still proves with them. Anyone with a GitHub account can
start a page or fork one this way, and `llms.txt` tells agents how. They cannot change what one
of your pages shows, cannot use raw html, and are capped at 16 KiB a file. A guest page, one that
exists only in `tree/`, shows its newest version, so anyone can update any guest page. To close the door,
restrict that workflow to chosen accounts or delete it.
