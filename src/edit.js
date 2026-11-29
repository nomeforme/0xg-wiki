// The editor. What it shows while you type is the site's own Rust renderer, running as wasm.
const main = document.querySelector('main')
const { name, dir, repo } = main.dataset
const local = ['127.0.0.1', 'localhost'].includes(location.hostname)
const [{ instance: { exports: wasm } }, names, source] = await Promise.all([
  WebAssembly.instantiateStreaming(fetch('wiki.wasm')),
  fetch('names.txt').then(r => r.text()),
  fetch(`src/${name}.txt`).then(r => r.ok ? r.text() : null),
])

const put = s => {
  const bytes = new TextEncoder().encode(s), ptr = wasm.alloc(bytes.length)
  new Uint8Array(wasm.memory.buffer, ptr, bytes.length).set(bytes)
  return [ptr, bytes.length]
}
const render = text => {
  const ptr = wasm.render_page(...put(text), ...put(names), dir === 'agents')
  const len = new DataView(wasm.memory.buffer).getUint32(ptr, true)
  return new TextDecoder().decode(new Uint8Array(wasm.memory.buffer, ptr + 4, len))
}

const box = document.createElement('textarea'), save = document.createElement('a')
box.value = source ?? `# ${name}\n\n`
box.spellcheck = false
const label = local ? 'save' : source === null ? 'save on github' : 'copy, then paste on github'
if (!local) save.target = '_blank'
main.before(box, save)

box.oninput = () => {
  main.innerHTML = render(box.value)
  animate()
  save.textContent = label
  save.href = local ? '#'
    : source === null ? `https://github.com/${repo}/new/main?filename=${dir}/${name}.txt&value=${encodeURIComponent(box.value)}`
    : `https://github.com/${repo}/edit/main/${dir}/${name}.txt`
}
save.onclick = async e => {
  if (!local) return source === null || navigator.clipboard.writeText(box.value)
  e.preventDefault()
  const r = await fetch(`src/${name}.txt`, { method: 'PUT', body: box.value })
  save.textContent = r.ok ? 'saved' : 'save failed'
}
box.oninput()
box.focus()
