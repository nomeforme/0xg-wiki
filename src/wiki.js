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

// How many characters fill the window, for background blocks, and how much taller than wide one is.
const cells = block => {
  const probe = document.createElement('span')
  probe.className = 'art'
  probe.style.cssText = 'position:absolute;visibility:hidden;display:inline-block'
  probe.textContent = 'M'.repeat(10) + '\nM'
  block.after(probe)
  const box = probe.getBoundingClientRect()
  probe.remove()
  const [wide, tall] = [box.width / 10, box.height / 2]
  return [Math.ceil(innerWidth / wide), Math.ceil(innerHeight / tall), tall / wide]
}

const load = src => new Promise(done => {
  const img = new Image()
  img.onload = () => done(img)
  img.onerror = () => done(null)
  img.src = src
})

// The page behind the block: how bright it is at a point across it, 0 to 255, and where its split is.
// A page is one colour, or two with a left-to-right split somewhere across it (0 to 1).
const paper = () => {
  const style = getComputedStyle(document.body), image = style.backgroundImage
  const tones = (image.match(/rgb\([^)]*\)/g) || [style.backgroundColor]).map(c => {
    const [r, g, b] = c.match(/[\d.]+/g).map(Number)
    return (r * 3 + g * 6 + b) / 10
  })
  // The first stop says where the split is: a percentage, a length, or one plus or minus the other.
  const stop = (image.match(/rgb\([^)]*\)\s*(calc\([^)]*\)|[-\d.]+(?:%|px))/) || [])[1] || '50%'
  const part = unit => { const m = stop.match(new RegExp('([-+]?)\\s*([\\d.]+)' + unit)); return m ? (m[1] === '-' ? -1 : 1) * m[2] : 0 }
  const split = tones.length > 1 ? Math.max(0, Math.min(1, part('%') / 100 + part('px') / innerWidth)) : 0.5
  return { split, tone: across => tones[tones.length > 1 && across >= split ? 1 : 0] }
}

// A picture as two numbers per cell, all of the first and then all of the second.
// The first, p, is how far it stands out from the page behind it there.
// So a picture is drawn by its marks, whether the page is dark, light or both. A mark is whatever
// differs from the picture around it, and the more it differs, and the more colour it has, the further
// it is pushed from its surroundings: thin lines stay distinct on a busy or a bright ground.
// `shape` is how much taller than wide a cell is. Given one, the picture keeps its own shape: it stands
// as tall as the block, with its middle on the page's split, so its dark half lies on the dark and its
// light half on the light.
const standing_out = (img, cols, rows, shape) => {
  let span = 0, mid = 0
  const page = paper()
  const sheet = (wide, tall) => Object.assign(document.createElement('canvas'), { width: wide, height: tall })
  const canvas = sheet(cols, rows), ctx = canvas.getContext('2d')
  if (shape) {
    // Beyond the picture, each side carries on as plain ground, in the tone of the picture's own edge there.
    const wide = rows * shape * img.width / img.height, left = page.split * cols - wide / 2
    span = Math.round(wide)
    mid = Math.round(page.split * cols)
    const edge = sheet(2, 1), tone = edge.getContext('2d')
    tone.drawImage(img, 0, 0, img.width / 16, img.height, 0, 0, 1, 1)
    tone.drawImage(img, img.width * 15 / 16, 0, img.width / 16, img.height, 1, 0, 1, 1)
    ctx.imageSmoothingEnabled = false
    ctx.drawImage(edge, 0, 0, 1, 1, 0, 0, mid, rows)
    ctx.drawImage(edge, 1, 0, 1, 1, mid, 0, cols - mid, rows)
    ctx.imageSmoothingEnabled = true
    ctx.drawImage(img, left, 0, wide, rows)
  } else ctx.drawImage(img, 0, 0, cols, rows)
  // The surroundings of each cell: the same drawing, halved three times and brought back up.
  let small = canvas
  for (let i = 0; i < 3; i++) {
    const half = sheet(Math.ceil(small.width / 2), Math.ceil(small.height / 2))
    half.getContext('2d').drawImage(small, 0, 0, half.width, half.height)
    small = half
  }
  const soft = sheet(cols, rows)
  soft.getContext('2d').drawImage(small, 0, 0, cols, rows)
  const here = ctx.getImageData(0, 0, cols, rows).data, around = soft.getContext('2d').getImageData(0, 0, cols, rows).data
  const light = (d, i) => (d[i] * 3 + d[i + 1] * 6 + d[i + 2]) / 10, behind = page.tone
  const cells = cols * rows, out = new Uint8Array(cells * 2), ink = ctx.createImageData(cols, rows)
  for (let cell = 0; cell < cells; cell++) {
    const i = cell * 4, tone = behind((cell % cols) / cols)
    const ground = Math.abs(light(around, i) - tone), colour = Math.max(here[i], here[i + 1], here[i + 2]) - Math.min(here[i], here[i + 1], here[i + 2])
    // The grain of the paper is not a mark: a cell that barely differs from its surroundings is ground.
    const apart = Math.abs(light(here, i) - tone) - ground, mark = Math.abs(apart) < 44 && colour < 40 ? 0 : apart
    out[cell] = Math.max(0, Math.min(255, ground + 2 * mark + (mark && (mark < 0 ? -1 : 1) * colour / 2)))
    ink.data.set([255, 255, 255, mark ? Math.min(255, 2 * Math.abs(mark) + colour) : 0], i)
  }
  // q, how near a cell is to the marks: the marks alone, spread out at every scale and laid over one another.
  // It falls away from each shape in that shape's own outline.
  let level = sheet(cols, rows)
  level.getContext('2d').putImageData(ink, 0, 0)
  const near = sheet(cols, rows), spread = near.getContext('2d')
  spread.globalCompositeOperation = 'lighter'
  // Each wider spread is fainter by itself, so it is given more weight: the field reaches far and thins slowly.
  for (let weight = 0.3; level.width > 2 && level.height > 2; weight = Math.min(1, weight * 1.6)) {
    const half = sheet(Math.ceil(level.width / 2), Math.ceil(level.height / 2))
    half.getContext('2d').drawImage(level, 0, 0, half.width, half.height)
    spread.globalAlpha = weight
    spread.drawImage(level = half, 0, 0, cols, rows)
  }
  const glow = spread.getImageData(0, 0, cols, rows).data
  for (let cell = 0; cell < cells; cell++) out[cells + cell] = glow[cell * 4 + 3]
  return [out, span, mid]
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
  // The same background twice, as on the page that defines it, is drawn once.
  const same = new Set()
  for (const bg of document.querySelectorAll('.bg')) {
    const key = bg.dataset.expr + bg.dataset.ramp + bg.dataset.pic
    same.has(key) ? bg.remove() : same.add(key)
  }
  const gens = [...document.querySelectorAll('.gen:not([data-on])')]
  if (gens.length) await wasm()
  for (const gen of gens) {
    const bg = gen.classList.contains('bg'), picture = gen.dataset.pic && await load(`media/${gen.dataset.pic}`)
    // A background stands behind the whole page, so it leaves the text it was written in.
    if (bg) document.body.prepend(gen)
    let t = 0, seen = {}
    every(gen, () => {
      const [cols, rows, shape] = bg ? cells(gen) : [+gen.dataset.w, +gen.dataset.h]
      const [marks, span, mid] = picture ? seen[[cols, rows, getComputedStyle(document.body).background]] ??= standing_out(picture, cols, rows, shape) : [new Uint8Array(0), 0, 0]
      gen.textContent = get(w.gen_frame(...put(gen.dataset.expr), ...put(gen.dataset.ramp), ...put_bytes(marks), span, mid, cols, rows, ++t))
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
