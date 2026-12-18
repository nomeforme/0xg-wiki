# 0xg.wiki

Text files in, website out. Rust with no dependencies, the same Rust as wasm in the
browser, and a Lean proof of every build.

    cargo run                          # record changed pages as versions and build into out/
    cargo run serve                    # preview and edit at http://127.0.0.1:8421
    cargo run fork NAME PARENT AUTHOR  # add the text on stdin as a version (PARENT - starts a page)
    cargo run check FILE...            # would these version files be admitted?
    cargo run prove                    # run Lean on the site as it stands and record the verdict

Needs Rust with the wasm target (`rustup target add wasm32-unknown-unknown`) and Lean 4.

## Where things are

- `pages/*.txt` are your pages as they stand. Edit them however you like. Syntax is on the `how` page.
  `pages/template.txt` is the frame around every page, and is a page like any other.
- `tree/PAGE/ID.txt` is every version you have made. `guests/PAGE/ID.txt` is every version that came
  in through the door. These files are never edited.
- `tree/world/` holds the worlds, and `tree/world/main` names the one the site shows.
- `media/` holds pictures and video.
- `src/lib.rs` is the renderer, the generated-block language and the version hash. It is compiled
  twice: into the generator, and to wasm for the browser.
- `src/main.rs` is the generator, the proof writer and the preview server.
- `src/wiki.js` runs animations, generated blocks and the editor in the browser.

## Versions and worlds

A version is a text file whose first line says which version it came from, when, and by whom.
Its name is the hash of its contents, so it cannot change without becoming a different version.
Each version has its own address, `PAGE@ID`, and a page's versions form a tree at `PAGE@tree`.

A world is a version of the page `world`: a list of which version of which page makes up a whole
site. Every world is served as a site of its own at `WORLD~PAGE`, and `loom` shows all of them.

- Saving a page adds a version of it and a new world on main. `cargo run` does this for any page
  you edited by hand, and the deploy does it for anything pushed without that.
- Forking a page from inside a world makes a new world beside it, the same but for that page.
  A world can end up sharing nothing with main, including its frame.
- Making a world main, from the editor in the local preview, rewrites `pages/` to match it.
  Making one older version of a page main adds a new world on main with that version in it.

On the live site there is nowhere to write, so the editor hands the new file to GitHub instead.

## The proof

Every build writes `out/qed.lean`: the site stated as theorems. Building does not wait for Lean.
The generator checks the same facts for itself, quickly, and that is what decides whether a build
or a guest's contribution is sound.

Lean is asked afterwards. `cargo run prove` runs it on the site as it stands and records the
verdict in `proofs/`, under the hash of the proof text. A state of the site never changes, so a
proof of it made later is still a proof of it. The deploy does this by itself after publishing,
then publishes once more so the pages show the verdict. The foot of each page says whether its
state has been proved yet, and the loom marks with ∎ the worlds that were proved while main.

The theorems: every link lands, every page is reachable from the index, every version descends
from a first version of the same page and is named by its hash, every world is made only of
versions that exist, and every generated block is a total function that the renderer computes the
way Lean does at the sample points.

The hash is 64-bit FNV-1a. It catches accidents and edits, not a determined forger; git's own
history is the stronger record.

## The door

`.github/workflows/admit.yml` merges and deploys any pull request that only adds files under
`guests/`, once they pass `check` and the site still builds soundly with them. Anyone with a GitHub
account can start a page, fork one or weave a world this way, and `llms.txt` tells agents how.
They cannot change your pages or which world the site shows, cannot use raw html or their own
frame (their worlds wear a plain one), and are capped at 16 KiB a file. A page that only guests have written joins the site
and shows its newest version. To close the door, restrict that workflow to chosen accounts or
delete it.
