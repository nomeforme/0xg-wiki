// 0xg.wiki in the browser: animations, generative blocks and the editor.
// Rendering, generating and hashing are the site's own Rust, loaded as wasm only when a page needs it.
const main = document.querySelector('main')
const data = main.dataset
if (data.kind === 'new') data.name = location.pathname.split('/').pop()
const local = ['127.0.0.1', 'localhost'].includes(location.hostname)

let w
const wasm = async () => w ??= (await WebAssembly.instantiateStreaming(fetch('wiki.wasm'))).instance.exports
const put = s => {
  const bytes = new TextEncoder().encode(s), ptr = w.alloc(bytes.length)
  new Uint8Array(w.memory.buffer, ptr, bytes.length).set(bytes)
  return [ptr, bytes.length]
}
const put_bytes = bytes => {
  const ptr = w.alloc(bytes.length)
  new Uint8Array(w.memory.buffer, ptr, bytes.length).set(bytes)
  return [ptr, bytes.length]
}
const get = ptr => {
  const len = new DataView(w.memory.buffer).getUint32(ptr, true)
  return new TextDecoder().decode(new Uint8Array(w.memory.buffer, ptr + 4, len))
}

// How many characters fill the window, for background blocks.
const cells = block => {
  const probe = document.createElement('span')
  probe.className = 'art'
  probe.style.cssText = 'position:absolute;visibility:hidden;display:inline-block'
  probe.textContent = 'M'.repeat(10) + '\nM'
  block.after(probe)
  const box = probe.getBoundingClientRect()
  probe.remove()
  return [Math.ceil(innerWidth / (box.width / 10)), Math.ceil(innerHeight / (box.height / 2))]
}

const load = src => new Promise(done => {
  const img = new Image()
  img.onload = () => done(img)
  img.onerror = () => done(null)
  img.src = src
})

// A picture as one brightness per cell, row by row.
const brightness = (img, cols, rows) => {
  const canvas = Object.assign(document.createElement('canvas'), { width: cols, height: rows })
  const ctx = canvas.getContext('2d')
  ctx.drawImage(img, 0, 0, cols, rows)
  const rgba = ctx.getImageData(0, 0, cols, rows).data
  return Uint8Array.from({ length: cols * rows }, (_, i) => (rgba[i * 4] * 3 + rgba[i * 4 + 1] * 6 + rgba[i * 4 + 2]) / 10)
}

async function animate() {
  const every = (el, step) => {
    el.dataset.on = 1
    const timer = setInterval(() => el.isConnected ? step() : clearInterval(timer), +el.dataset.ms || 200)
  }
  for (const anim of document.querySelectorAll('.anim:not([data-on])')) {
    let i = 0, frames = anim.children
    every(anim, () => { frames[i].className = ''; i = (i + 1) % frames.length; frames[i].className = 'on' })
  }
  const gens = [...document.querySelectorAll('.gen:not([data-on])')]
  if (gens.length) await wasm()
  for (const gen of gens) {
    const bg = gen.classList.contains('bg'), picture = gen.dataset.pic && await load(`media/${gen.dataset.pic}`)
    // A background stands behind the whole page, so it leaves the text it was written in.
    if (bg) document.body.prepend(gen)
    // A block with a picture takes its colours from it: the picture shows through the characters.
    if (picture) Object.assign(gen.style, {
      backgroundImage: `url(media/${gen.dataset.pic})`, backgroundSize: '100% 100%', imageRendering: 'pixelated',
      webkitBackgroundClip: 'text', backgroundClip: 'text', color: 'transparent', width: 'max-content',
    })
    // A background picture keeps its shape: 128 by 64 characters is square, as tall as the window, centred.
    if (bg && picture) Object.assign(gen.style, { inset: 'auto', top: 0, left: '50%', transform: 'translateX(-50%)', overflow: 'visible' })
    let t = 0, seen = {}
    every(gen, () => {
      const [cols, rows] = bg && picture ? [128, 64] : bg ? cells(gen) : [+gen.dataset.w, +gen.dataset.h]
      if (bg && picture) gen.style.fontSize = `${innerHeight / (rows * 1.2)}px`
      const light = picture ? seen[[cols, rows]] ??= brightness(picture, cols, rows) : new Uint8Array(0)
      gen.textContent = get(w.gen_frame(...put(gen.dataset.expr), ...put(gen.dataset.ramp), ...put_bytes(light), cols, rows, ++t))
    })
  }
}

async function edit() {
  if (document.querySelector('textarea')) return
  await wasm()
  const { name, kind, repo } = data
  // A page knows the version it shows and, when it belongs to one, the world it is shown in.
  const [node, world] = data.node.split(' ')
  const github = `https://github.com/${repo}`
  const names = await fetch('names.txt').then(r => r.text())
  const source = kind === 'new' ? `# ${name}\n\n`
    : kind === 'main' ? await fetch(`src/${name}.txt`).then(r => r.text())
    : (await fetch(`tree/${name}/${node}.txt`).then(r => r.text())).replace(/^.*\n/, '')
  const parent = kind === 'new' ? '0'.repeat(16) : node
  const time = Math.floor(Date.now() / 1000)

  const box = document.createElement('textarea'), bar = document.createElement('nav'), who = document.createElement('input')
  box.value = source
  box.spellcheck = false
  who.placeholder = 'your name'
  // A version is one header line (parent, time, author) and then the text. Its name is the hash of all of it.
  const version = () => `${parent} ${time} ${who.value.toLowerCase().replace(/[^a-z0-9]+/g, '-').replace(/^-|-$/g, '') || 'anon'}\n${box.value}`
  const put_to = async (url, body) => {
    const r = await fetch(url, { method: 'PUT', body })
    r.ok ? location.href = await r.text() : bar.append('failed ')
  }
  // Saving moves main forward. Forking from a world makes a new world beside it, with this page changed.
  // Forking a lone version adds a version and nothing else.
  const actions = local ? [
    (kind === 'main' || kind === 'new') && ['save', () => put_to(`save/${name}`, box.value)],
    world ? ['fork into a new world', () => put_to(`fork/${world}/${name}`, box.value)]
      : ['fork', () => put_to(`leaf/${name}/${parent}`, box.value)],
    kind === 'world' && ['make this world main', () => put_to(`main/${world}`, '')],
    kind === 'version' && ['make this version main', () => put_to(name === 'world' ? `main/${node}` : `pick/${name}/${node}`, '')],
  ] : [
    kind === 'main' && ['save on github (copies the text, paste it there)', () => (navigator.clipboard.writeText(box.value), `${github}/edit/main/pages/${name}.txt`)],
    kind === 'new' && ['save on github', () => `${github}/new/main?filename=pages/${name}.txt&value=${encodeURIComponent(box.value)}`],
    [kind === 'new' ? 'add as a guest page on github' : 'fork on github',
      () => `${github}/new/main?filename=guests/${name}/${get(w.node_id(...put(version())))}.txt&value=${encodeURIComponent(version())}`],
  ]
  if (!local) bar.append(who, ' ')
  for (const [label, act] of actions.filter(Boolean)) {
    const a = document.createElement('a')
    a.textContent = label
    a.href = '#'
    a.onclick = async e => { e.preventDefault(); const url = await act(); if (url) open(url, '_blank') }
    bar.append(a, '  ')
  }
  main.before(box, bar)
  box.oninput = () => {
    main.innerHTML = get(w.render_page(...put(box.value), ...put(names), kind !== 'main'))
    animate()
  }
  box.oninput()
  box.focus()
}

// A page the browser kept from before the last build replaces itself with the current one, once.
const built = document.querySelector('script[data-build]')?.dataset.build
fetch('stamp.txt', { cache: 'no-store' }).then(r => r.ok ? r.text() : built).then(async now => {
  if (!built || now === built || sessionStorage.refreshed === now) return
  sessionStorage.refreshed = now
  await fetch(location.href, { cache: 'reload' })
  location.reload()
})

animate()
document.getElementById('edit')?.addEventListener('click', e => { e.preventDefault(); edit() })
if (data.kind === 'new' && /^[a-z0-9-]+$/.test(data.name)) edit()
