/* VGM-Tree Explorer: search the corpus and draw one piece's tree and its simpler views on one bar axis.
   Data: data/index.js and data/pieces/NNN.js, written by scripts/site/build_explorer.py from the open record
   with the release loader (game_music_structure). This file computes no rule of the annotation: it lays out
   and draws what the loader gave (Tree.segments, themes, flat, sections) and the metadata rows. */
(function () {
  'use strict';

  // ---------- constants
  const FUNCS = {   // the six functions in PIMEPT order: name, what the segment does
    pr: ['preparation', 'leads into what follows, such as an introduction'],
    it: ['initiation', 'states the idea'],
    mi: ['middle', 'pushes the idea on'],
    en: ['ending', 'draws the idea to a close'],
    po: ['postlude', 'settles after what came before, such as a coda'],
    tr: ['transition', 'connects its parent to the segment after the parent'],
  };
  const CORE = new Set(['it', 'mi', 'en']);
  const FUNC_RULE = { it: '3.1', mi: '3.2', en: '3.3', pr: '3.4', po: '3.5', tr: '3.6' };   // each function's rule
  // Conventional names of the framing functions, as [code, name], by place: a pr or po that is a child of the whole
  // piece (depth 1) is by rule its introduction or coda (rules 3.4(a), 3.5(a), 3.8(b)); a pr inside the body
  // is a lead-in (rule 3.4, note), a po inside it a codetta, the small coda that closes one idea (author
  // 12-12; tag, the songwriters' word, reads as "label" in a dataset). Two-letter codes like the functions';
  // in and ou as in the section labels of the early prompts (v4.x). tr keeps its code (SALAMI's transition);
  // the core functions have none (paper, Supplement S5.2). The page's own mapping, not the loader's.
  function convName(f, d) {
    if (f === 'pr') return d === 1 ? ['in', 'intro'] : ['li', 'lead-in'];
    if (f === 'po') return d === 1 ? ['ou', 'outro'] : ['cd', 'codetta'];
    return null;
  }
  function fnLabel(f, d) {   // tooltip head: code, name and conventional name
    const cn = convName(f, d);
    return '<b>' + esc(f) + '</b> ' + esc(FUNCS[f] ? FUNCS[f][0] : f) + (cn ? ' \u00b7 <b>' + cn[0] + '</b> ' + cn[1] : '');
  }
  const DOT = '\u00b7';   // the loader's function of a unit inside an undivided segment
  // Unit letters, a, b, c, ...: a-c take the paper's Figure 1 hues (make_tree_fig.PAPER_LC), d-i hues of the
  // project's dendro() palette (make_tree_fig.LC). Checked with the dataviz palette validator: a-e pass the
  // normal-vision and colour-blind gates on every pair, and each letter against the next one up to i. Every
  // unit prints its letter, so colour is never the only cue; letters after i are drawn outlined.
  const LETTER = [['#3A5A9E', '#fff'], ['#C4761F', '#fff'], ['#00897B', '#fff'], ['#EDC948', '#222'],
    ['#FF9DA7', '#222'], ['#B07AA1', '#fff'], ['#F28E2B', '#222'], ['#4E79A7', '#fff'], ['#E15759', '#fff']];
  const OFF = { fill: '#E2E4E9', ink: '#5F5F5F' };        // theme view: not a theme unit (paper's SINGLE)
  const SPLIT_NAMES = { tune: 'tune set', test: 'test set', stability: 'stability set', scaleup: 'scale-up set' };
  const MODEL_NAMES = { 'claude-opus-5-5': 'Claude Opus 5.5', 'gpt-6.1-sol': 'GPT Sol 6.1' };
  const MODEL_SETS = new Set(['model', 'opus', 'sol']);   // label sets made by a model
  const FALLBACK = {
    clean: 'valid as the model wrote it',
    repaired: 'made valid by the mechanical repair',
    'repair-call': 'made valid by one more call with the checker\u2019s messages',
  };
  const ZOOM_STEP = 1.5, ZOOM_MIN = 0.25, ZOOM_MAX = 160;   // pixels per bar
  const G = { LM: 100, RM: 18, TOP: 8, ROW: 31, PH: 18, PW: 26, UNIT_H: 26, LANE_H: 24, MIN_PPB: 4, MAX_PPB: 44 };

  // ---------- state
  const S = {
    idx: null, rows: [], byId: new Map(), shards: {}, loading: {},
    q: '', filter: 'all', shown: 600, groups: [], list: [],
    id: null, set: null, mode: 'tree', by: 'height', level: 'all', fw: 'pimept', bars: 'sheet', zoom: null, ppb: 0, entry: null, req: 0,
    tips: [], drawnWidth: 0,
  };
  const $ = (id) => document.getElementById(id);
  const $q = $('q'), $results = $('results'), $count = $('count'), $home = $('home'), $piece = $('piece'), $rules = $('rules');
  const $chartHost = $('chartHost'), $tip = $('tip');

  // ---------- helpers
  const ESC = { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' };
  function esc(s) { return String(s == null ? '' : s).replace(/[&<>"']/g, (c) => ESC[c]); }
  function norm(s) {
    return String(s).normalize('NFD').replace(/[\u0300-\u036f]/g, '').toLowerCase().replace(/[^a-z0-9]+/g, ' ').trim();
  }
  const fmt = (n) => Number(n).toLocaleString('en-GB');
  const r1 = (v) => Math.round(v * 10) / 10;
  function bars(a, b) {
    return a === b ? 'bar ' + a + ' (1 bar)' : 'bars ' + a + '\u2013' + b + ' (' + (b - a + 1) + ' bars)';
  }
  // Bar numbers on the sheet: e.sb (from dataset/bar_map.csv) gives one per bar where the piece's numbering differs
  // from the sheet's ('' where no sheet bar matched, X1, X2, ... for a bar the sheet leaves unnumbered).
  function sheetAt(b) {
    const e = S.entry;
    return e && e.sb ? e.sb[b - e.ls[S.set].bars[0]] || '' : '';
  }
  const onSheet = () => !!(S.entry && S.entry.sb) && S.bars === 'sheet';
  function sheetRuns(a, b) {
    const out = [];
    let run = null;
    const put = () => { if (run) out.push(run[0] === run[1] ? String(run[0]) : run[0] + '\u2013' + run[1]); };
    for (let k = a; k <= b; k++) {
      const v = sheetAt(k);
      const n = /^[0-9]+$/.test(v) ? Number(v) : null;
      if (n !== null && run && n === run[1] + 1) { run[1] = n; continue; }
      put();
      run = n !== null ? [n, n] : null;
      const t = v ? 'unnumbered' : 'unmatched';
      if (n === null && out[out.length - 1] !== t) out.push(t);
    }
    put();
    return (out.length === 1 && /^[0-9]+$/.test(out[0]) ? 'bar ' : 'bars ') + out.join(', ');
  }
  // A span's bars in the chosen numbering, then the other one after sep ('<br>' in a tip, '; ' in plain text).
  function barTxt(a, b, sep) {
    const e = S.entry;
    if (!e || !e.sb) return bars(a, b);
    const n = b - a + 1;
    const count = ' (' + n + (n === 1 ? ' bar)' : ' bars)');
    const wr = a === b ? 'bar ' + a : 'bars ' + a + '\u2013' + b;
    return S.bars === 'sheet' ? sheetRuns(a, b) + count + sep + 'written out: ' + wr
      : wr + count + sep + 'on the sheet: ' + sheetRuns(a, b);
  }
  function runs(letters) {
    const out = [];
    for (const l of letters) {
      if (out.length && out[out.length - 1][0] === l) out[out.length - 1][1]++;
      else out.push([l, 1]);
    }
    return out.map(([l, n]) => (n === 1 ? l : l + '\u00d7' + n)).join(' ');
  }
  function letterStyle(l) {
    const i = l.charCodeAt(0) - 97;
    return i >= 0 && i < LETTER.length ? { fill: LETTER[i][0], ink: LETTER[i][1] } : { fill: '#fff', ink: '#222', out: true };
  }
  function safeUrl(u) { return /^https?:\/\//i.test(u || '') ? u : null; }
  function link(u, text) {
    const s = safeUrl(u);
    return s ? '<a href="' + esc(s) + '" target="_blank" rel="noopener">' + esc(text) + '</a>' : esc(text);
  }
  function setName(ls, prov) {
    if (ls === 'expert1') return 'Expert 1';
    if (ls === 'expert2') return 'Expert 2';
    if (ls === 'opus') return 'Claude Opus 5.5';
    if (ls === 'sol') return 'GPT Sol 6.1';
    if (ls === 'model') return (prov && MODEL_NAMES[prov.model]) || 'Model';
    return ls;
  }
  function tagFor(r) {
    return r.split === 'scaleup' ? '<span class="tag tag-model">scale-up</span>' : '<span class="tag tag-exp">expert</span>';
  }

  // ---------- data loading (script files, so that the page also works from disk)
  window.VGMT = {
    index(d) { onIndex(d); },
    shard(n, d) { S.shards[n] = d; },
    rules(d) { S.rules = d; },
  };
  function loadScript(src) {
    return new Promise((resolve, reject) => {
      const s = document.createElement('script');
      s.src = src;
      s.onload = () => { s.remove(); resolve(); };
      s.onerror = () => { s.remove(); reject(new Error('Could not load ' + src)); };
      document.head.appendChild(s);
    });
  }
  function getEntry(id) {
    const row = S.byId.get(id);
    if (!row) return Promise.reject(new Error('No piece with id ' + id));
    const n = Math.floor(row.pos / S.idx.shard);
    if (S.shards[n]) return Promise.resolve(S.shards[n][id]);
    if (!S.loading[n]) {
      S.loading[n] = loadScript('data/pieces/' + String(n).padStart(3, '0') + '.js?v=' + encodeURIComponent(S.idx.built))
        .then(() => { if (!S.shards[n]) throw new Error('Data file ' + n + ' is empty'); })
        .catch((e) => { delete S.loading[n]; throw e; });
    }
    return S.loading[n].then(() => S.shards[n][id]);
  }

  function onIndex(d) {
    S.idx = d;
    S.rows = d.pieces.map((p, pos) => {
      const r = { id: p[0], title: p[1], game: d.games[p[2]], series: d.series[p[3]], console: d.consoles[p[4]],
        split: d.splits[p[5]], sets: d.labelSets[p[6]], bars: p[7], pos: pos };
      r.h = { t: norm(r.title), g: norm(r.game), s: norm(r.series), c: norm(r.console) };
      S.byId.set(r.id, r);
      return r;
    });
    renderHome();
    const h = readHash();
    if (h.q) { S.q = h.q; $q.value = h.q; }
    updateList();
    route();
  }

  // ---------- search
  // Matches are grouped by game: each game once, the game with the best match first, and inside a game the
  // best matches, then by title. With no query, games run by series and name.
  function search() {
    const toks = norm(S.q).split(' ').filter(Boolean);
    const exact = S.q.trim().toLowerCase();   // a whole sheet id, also one with a part number such as 1239-2
    const out = [];
    for (const r of S.rows) {
      if (S.filter === 'pool' && r.split === 'scaleup') continue;
      if (S.filter === 'scaleup' && r.split !== 'scaleup') continue;
      if (r.id === exact) { out.push([100, r]); continue; }
      let score = 0;
      let ok = true;
      for (const t of toks) {
        const h = r.h;
        let s;
        if (r.id === t) s = 20;
        else if (h.t.includes(t)) s = (h.t.startsWith(t) || h.t.includes(' ' + t)) ? 4 : 3;
        else if (h.g.includes(t)) s = (h.g.startsWith(t) || h.g.includes(' ' + t)) ? 2.5 : 2;
        else if (h.s.includes(t)) s = 1.5;
        else if (h.c.includes(t)) s = 0.5;
        else if (r.id.startsWith(t)) s = 1;
        else { ok = false; break; }
        score += s;
      }
      if (ok) out.push([score, r]);
    }
    const groups = new Map();
    for (const [s, r] of out) {
      let g = groups.get(r.game);
      if (!g) groups.set(r.game, g = { game: r.game, series: r.series, console: r.console, best: s, items: [] });
      g.best = Math.max(g.best, s);
      g.items.push([s, r]);
    }
    const list = [...groups.values()];
    for (const g of list) {
      g.items.sort((a, b) => b[0] - a[0] || a[1].title.localeCompare(b[1].title) || a[1].pos - b[1].pos);
      g.items = g.items.map((x) => x[1]);
    }
    list.sort((a, b) => b.best - a.best || a.series.localeCompare(b.series) || a.game.localeCompare(b.game));
    return list;
  }
  function updateList() {
    S.groups = search();
    S.list = S.groups.flatMap((g) => g.items);
    S.shown = 600;
    renderResults();
  }
  function renderResults() {
    const html = [];
    let n = 0;
    for (const g of S.groups) {
      if (n >= S.shown) break;
      html.push('<li class="gh"><span>' + esc(g.game) + '</span> <span class="gc">' + esc(g.console) + ' \u00b7 '
        + g.items.length + '</span></li>');
      for (const r of g.items) {
        html.push('<li><button type="button" class="res" data-id="' + esc(r.id) + '"'
          + (r.id === S.id ? ' aria-current="true"' : '') + ' title="' + esc(r.title + ' \u2013 ' + r.game + ' (' + r.console + ')') + '">'
          + '<span class="res-title">' + esc(r.title) + '</span>' + tagFor(r) + '</button></li>');
        n++;
      }
    }
    const left = S.list.length - n;
    if (left > 0) {
      html.push('<li class="more"><button type="button" class="btn" data-more="1">Show more (' + fmt(left) + ' left)</button></li>');
    }
    $results.innerHTML = html.join('');
    const what = S.filter === 'pool' ? ' of the expert pool' : S.filter === 'scaleup' ? ' of the scale-up pool' : '';
    const games = S.groups.length === 1 ? '1 game' : fmt(S.groups.length) + ' games';
    const total = S.list.length;
    if (!S.q.trim()) $count.textContent = fmt(total) + ' pieces' + what + ' in ' + games;
    else $count.textContent = total ? fmt(total) + (total === 1 ? ' piece' : ' pieces') + what + ' in ' + games
      + ' match \u201c' + S.q.trim() + '\u201d' : 'No piece' + what + ' matches \u201c' + S.q.trim() + '\u201d';
  }
  function markCurrent() {
    let cur = null;
    for (const b of $results.querySelectorAll('.res')) {
      if (b.dataset.id === S.id) { b.setAttribute('aria-current', 'true'); cur = b; } else b.removeAttribute('aria-current');
    }
    if (cur) {   // keep the open piece in sight in the list, without scrolling the page
      const r = cur.getBoundingClientRect();
      const c = $results.getBoundingClientRect();
      if (r.top < c.top + 28 || r.bottom > c.bottom) $results.scrollTop += r.top - c.top - c.height / 3;
    }
  }

  // ---------- routing: #id=2244&set=expert1&view=theme&by=height&level=2&fw=convention&bars=written&q=zelda (by: depth or height;
  // level: all or a number)
  function readHash() {
    const p = new URLSearchParams(location.hash.replace(/^#/, ''));
    return { id: p.get('id'), set: p.get('set'), view: p.get('view'), by: p.get('by'), level: p.get('level'), fw: p.get('fw'), bars: p.get('bars'), names: p.get('names'), flat: p.get('flat'), q: p.get('q'), rules: p.get('rules') };
  }
  function hashNow() {
    const p = new URLSearchParams();
    if (S.id) {
      p.set('id', S.id);
      if (S.set) p.set('set', S.set);
      if (S.mode !== 'tree') p.set('view', S.mode);
      if (S.by !== 'height' || S.level !== 'all') p.set('by', S.by);
      if (S.level !== 'all') p.set('level', S.level);
      if (S.fw !== 'pimept') p.set('fw', S.fw);
      if (S.bars !== 'sheet') p.set('bars', S.bars);
    }
    if (S.q.trim()) p.set('q', S.q.trim());
    return '#' + p.toString();
  }
  function replaceHash() {
    const h = hashNow();
    history.replaceState(null, '', h === '#' ? location.pathname + location.search : h);
  }
  function go(id, set) {
    if (!set && id === S.id) set = S.set;
    const p = new URLSearchParams();
    p.set('id', id);
    if (set) p.set('set', set);
    if (S.mode !== 'tree') p.set('view', S.mode);
    if (S.by !== 'height' || S.level !== 'all') p.set('by', S.by);
    if (S.level !== 'all') p.set('level', S.level);
    if (S.fw !== 'pimept') p.set('fw', S.fw);
    if (S.bars !== 'sheet') p.set('bars', S.bars);
    if (S.q.trim()) p.set('q', S.q.trim());
    const h = '#' + p.toString();
    if (location.hash === h) route(); else location.hash = h;
  }
  function route() {
    if (!S.idx) return;
    const h = readHash();
    const q = (h.q || '').trim();   // back, forward and pasted links also bring back the search
    if (q !== S.q.trim()) { S.q = q; $q.value = q; updateList(); }
    S.mode = h.view === 'theme' ? 'theme' : 'tree';   // a link without view or flat means the defaults
    // by: rows and levels by height (the default) or by depth; level: all or a number. Older links say level=h2,
    // level=d3 or flat=2 (a height).
    const lv = h.level || (h.flat ? 'h' + h.flat : 'all');
    const old = /^([hd])([1-9][0-9]?)$/.exec(lv);
    // A piece opens by height (12-13); links written before then gave a level number without by, which meant depth.
    S.by = h.by === 'height' || (old && old[1] === 'h') ? 'height'
      : h.by === 'depth' || old || /^[1-9][0-9]?$/.test(lv) ? 'depth' : 'height';
    S.level = old ? old[2] : /^[1-9][0-9]?$/.test(lv) ? lv : 'all';
    S.fw = h.fw === 'convention' || h.names === 'common' ? 'convention' : 'pimept';   // older links say names=common
    S.bars = h.bars === 'written' ? 'written' : 'sheet';
    if (h.rules !== null) showRules(h.rules);   // #rules, or #rules=3.8 for one rule
    else if (h.id && S.byId.has(h.id)) openPiece(h.id, h.set);
    else if (h.id) showMessage('No piece with id \u201c' + h.id + '\u201d in this version of the dataset.');
    else showHome();
  }
  window.addEventListener('hashchange', route);

  // ---------- landing view
  function renderHome() {
    const c = S.idx.counts;
    const tiles = [
      [c.pieces, 'pieces of game music, arranged for piano'],
      [c.pool, 'pieces in the expert pool, each labelled by two experts (test and stability pieces also by two models)'],
      [c.scaleup, 'pieces in the scale-up pool, labelled by Claude Opus 5.5'],
      [c.series, 'series'],
      [c.games, 'games'],
      [c.consoles, 'consoles'],
      [c.bars, 'bars in all'],
      [c.units, 'units in ' + fmt(c.labelFiles) + ' label files'],
    ];
    $('stats').innerHTML = tiles.map(([n, l]) => '<div class="stat"><div class="n">' + fmt(n) + '</div><div class="l">'
      + esc(l) + '</div></div>').join('');
    $('homeLead').innerHTML = 'VGM-Tree describes the form of ' + fmt(c.pieces) + ' pieces of video game music arranged for'
      + ' piano by the NinSheetMusic community. Each piece has a tree: units of a few bars at the bottom, grouped step by'
      + ' step into larger segments up to the whole piece. Search on the left, or start with one of these.';
    $('featured').innerHTML = S.idx.featured.map((id) => S.byId.get(id)).filter(Boolean).map((r) =>
      '<button type="button" class="pick" data-id="' + esc(r.id) + '"><span class="t">' + esc(r.title) + '</span>'
      + '<span class="g">' + esc(r.game) + '</span>' + tagFor(r) + '</button>').join('');
    $('series').innerHTML = S.idx.topSeries.map(([name, n]) => '<button type="button" class="chip" data-series="'
      + esc(name) + '">' + esc(name) + '<b>' + fmt(n) + '</b></button>').join('');
    $('functionKey').innerHTML = Object.keys(FUNCS).map((f) => '<dt><span class="kpill ' + (CORE.has(f) ? 'pc' : 'pf')
      + '">' + f + '</span></dt><dd><b>' + FUNCS[f][0] + '</b>: ' + esc(FUNCS[f][1])
      + ' <a class="rule-ref" href="#rules=' + FUNC_RULE[f] + '">rule ' + FUNC_RULE[f] + '</a></dd>').join('');
  }
  function showHome() {
    S.id = null;
    S.entry = null;
    S.req++;
    $piece.hidden = true;
    $rules.hidden = true;
    $home.hidden = false;
    document.title = 'VGM-Tree Explorer';
    markCurrent();
  }
  function showMessage(text) {
    showHome();
    $count.textContent = text;
  }

  // ---------- the annotation rules (data/rules.js: the record's rules file, word for word, as HTML)
  function showRules(num) {
    S.id = null;
    S.entry = null;
    S.req++;
    $home.hidden = true;
    $piece.hidden = true;
    $rules.hidden = false;
    document.title = 'Annotation rules – VGM-Tree Explorer';
    markCurrent();
    const ready = S.rules ? Promise.resolve() : loadScript('data/rules.js?v=' + encodeURIComponent(S.idx.built));
    ready.then(() => {
      if (!S.rules) throw new Error('The rules file is empty');
      renderRules();
      focusRule(num);
    }).catch((e) => {
      $('rulesBody').innerHTML = '<p class="msg">' + esc(e.message) + '. Build the data with <code>py scripts/site/build_explorer.py</code>.</p>';
    });
  }
  function renderRules() {
    const body = $('rulesBody');
    if (body.dataset.done) return;
    const r = S.rules;
    $('rulesLead').innerHTML = 'Every label file of VGM-Tree follows these rules, and the models read them word for word'
      + ' in their prompt. This is the full text of <code>' + esc(r.file) + '</code> in the dataset release ('
      + fmt(r.words) + ' words, ' + r.rules.length + ' numbered rules). A well-formedness rule (WFR) says what a valid'
      + ' annotation must be; a preference rule (PR) says which valid reading to prefer. A link to one rule ends in'
      + ' <code>#rules=3.8</code>.';
    $('rulesToc').innerHTML = r.rules.map(([n, name]) => '<a href="#rules=' + esc(n) + '"><b>' + esc(n) + '</b> '
      + esc(name) + '</a>').join('');
    body.innerHTML = r.html;
    body.dataset.done = '1';
  }
  function focusRule(num) {
    for (const el of $rules.querySelectorAll('.hit')) el.classList.remove('hit');
    const el = num ? document.getElementById('rule-' + num) : null;
    if (el) {
      el.classList.add('hit');
      el.scrollIntoView({ block: 'start' });
    } else {
      $rules.scrollIntoView({ block: 'start' });
    }
  }

  // ---------- one piece
  async function openPiece(id, set) {
    const token = ++S.req;
    const row = S.byId.get(id);
    if (S.id !== id) S.zoom = null;
    $home.hidden = true;
    $rules.hidden = true;
    $piece.hidden = false;
    renderHead(row, null);
    if (S.id !== id) { $chartHost.innerHTML = '<p class="msg">Loading\u2026</p>'; $('legend').innerHTML = ''; }
    let entry;
    try {
      entry = await getEntry(id);
    } catch (e) {
      if (token === S.req) $chartHost.innerHTML = '<p class="msg">' + esc(e.message) + '. Build the data with <code>py scripts/site/build_explorer.py</code>.</p>';
      return;
    }
    if (token !== S.req) return;
    S.id = id;
    S.entry = entry;
    const sets = Object.keys(entry.ls);
    S.set = sets.includes(set) ? set : sets[0];
    document.title = row.title + ' \u2013 VGM-Tree Explorer';
    renderPiece();
    markCurrent();
    if (window.innerWidth <= 900) $piece.scrollIntoView({ block: 'start' });   // the list sits above the piece
  }
  // A piece cut from a sheet that holds several cues: what the part is (part_role, as in the datasheet) and how many
  // pieces of this dataset come from the same sheet.
  const ROLE = {
    separate: 'one of several tracks on this sheet',
    version: 'one of several versions of the same music on this sheet (day and night, rain and snow); the game plays one of them',
    base: 'the track on this sheet that its substitute passages are swapped into',
    substitute: 'a passage the game plays instead of some bars of its base',
    layer: 'a layer the game plays together with the other layers of its group',
  };
  function cutNote(m) {
    if (!m || !m.cut_from) return null;
    const n = S.rows.filter((r) => r.id.split('-')[0] === String(m.cut_from)).length;
    return { bars: (m.cut_bars || '').replace('-', '–'), role: ROLE[m.part_role] || '', n: n };
  }
  function renderHead(row, entry) {
    const m = entry ? entry.m : null;
    $('pKicker').textContent = row.series + ' \u00b7 ' + row.console + ' \u00b7 sheet ' + row.id;
    $('pTitle').textContent = row.title;
    $('pGame').innerHTML = esc(row.game) + (m && m.arranger ? ' \u00b7 arranged by ' + link(m.arranger_page, m.arranger) : '');
    const facts = [row.split === 'scaleup'
      ? '<span class="tag tag-model">scale-up set \u00b7 model labels</span>'
      : '<span class="tag tag-exp">' + esc(SPLIT_NAMES[row.split]) + ' \u00b7 two experts' + (row.sets.length > 2 ? ' and two models' : '') + '</span>',
    '<span class="tag tag-plain">' + fmt(row.bars) + ' bars</span>'];
    if (m && m.loop_start && m.loop_end) facts.push('<span class="tag tag-plain">game loop ' + esc(m.loop_start) + '\u2013' + esc(m.loop_end) + '</span>');
    const cut = cutNote(m);
    if (cut) {
      facts.push('<span class="tag tag-cut" title="' + esc('Only part of sheet ' + m.cut_from + (cut.bars ? ', bars ' + cut.bars : '') + ': '
        + cut.role + '.') + '">only part of sheet ' + esc(m.cut_from) + (cut.bars ? ' \u00b7 bars ' + esc(cut.bars) : '') + '</span>');
    }
    $('pFacts').innerHTML = facts.join('');
    $('pFeedback').hidden = !entry;   // shown once the labels are loaded: the link names the label set
  }
  // Visitor feedback: a new issue in the public repository, from the form .github/ISSUE_TEMPLATE/piece-feedback.yml
  // (source: site/explorer-github/), with the piece and the label set on screen filled in (log 2026-12-14 (cont. 4)).
  const FEEDBACK_URL = 'https://github.com/ShxLuo-Saxon/vgm-tree/issues/new';
  // The tree goes into the link too ("Your reading", own_labels) when the link stays short enough: GitHub opened
  // links of 6,000 characters and failed at 7,000 (tested 2026-12-14). A longer tree is copied to the clipboard instead.
  const FEEDBACK_MAX = 5500;
  function feedbackUrl(row, setLabel, tree) {
    const p = new URLSearchParams();
    p.set('template', 'piece-feedback.yml');
    p.set('title', 'Feedback: ' + row.id + ' ' + row.title);
    p.set('piece_id', row.id);
    p.set('piece_title', row.title);
    p.set('labels_shown', setLabel);
    const short = FEEDBACK_URL + '?' + p.toString();
    if (tree) {
      p.set('own_labels', tree);
      const full = FEEDBACK_URL + '?' + p.toString();
      if (full.length <= FEEDBACK_MAX) return { url: full, filled: true };
    }
    return { url: short, filled: false };
  }
  function updateFeedback() {
    const row = S.byId.get(S.id);
    if (!row || !S.entry || !S.entry.ls[S.set]) return null;
    const f = feedbackUrl(row, setName(S.set, S.entry.ls[S.set].p), S.copyText);
    $('pFeedback').href = f.url;
    $('feedbackNote').hidden = true;
    return f;
  }
  function renderPiece() {
    const row = S.byId.get(S.id);
    const e = S.entry;
    renderHead(row, e);
    updateFeedback();
    $('setSwitch').innerHTML = Object.keys(e.ls).map((ls) => '<button type="button" data-set="' + esc(ls) + '"'
      + (MODEL_SETS.has(ls) ? ' class="model"' : '') + ' aria-pressed="' + (ls === S.set) + '">'
      + esc(setName(ls, e.ls[ls].p)) + '</button>').join('');
    renderLevels();
    syncMode();
    for (const b of $('fwSwitch').querySelectorAll('button')) b.setAttribute('aria-pressed', String(b.dataset.fw === S.fw));
    syncBars();
    drawChart();
    renderInfo();
  }

  // ---------- level choice: the whole tree, or one level by height (from the units) or by depth (from the top)
  // The chosen level's number: a label set with fewer levels than the link asks for shows its last one.
  function levelNum(d) {
    const o = S.by === 'height' ? d.flat : d.dep;
    return o[S.level] ? S.level : String(Math.max(...Object.keys(o).map(Number)));
  }
  // The finest level, height 1 or the deepest depth, draws the whole tree (so for every released label file,
  // checked 12-12): its button stands for the whole tree ('all'), which a piece opens on.
  function fullLevel(d) {
    return S.by === 'height' ? '1' : String(Math.max(...Object.keys(d.dep).map(Number)));
  }
  function levelRows(d) {
    if (S.level === 'all' || levelNum(d) === fullLevel(d)) return null;
    return (S.by === 'height' ? d.flat : d.dep)[levelNum(d)];
  }
  function levelName(lv, d) {
    if (lv === 'all') return 'whole tree';
    return S.by + ' ' + levelNum(d);
  }
  // The tree cut at a level: each segment of the level (rows: first bar, last bar, ...) becomes a leaf that
  // shows the letter it inherits (n.l); the segments above it stay, those below it are not drawn.
  function cutTree(tree, rows) {
    const lv = new Set(rows.map((r) => r[0] + '-' + r[1]));
    let maxPill = 1;
    function cut(n) {
      const fold = n.d > 0 && lv.has(n.a + '-' + n.b);   // a segment of the level
      const c = Object.assign({}, n);
      c.kids = fold ? [] : n.kids.map((k) => cut(k, false));
      c.cut = fold;
      c.lu = letterUnit(n).a;   // Theme: a folded segment is a theme where the unit that gives its letter is one
      if (c.d > 0 && c.f !== DOT) maxPill = Math.max(maxPill, c.d);
      return c;
    }
    const root = cut(tree);
    root.units = tree.units;
    root.maxPill = maxPill;
    // The level's letters are renamed in order of first appearance, as the units' letters are (a, b, c, ...):
    // the i-th new letter at the level takes the i-th letter of the piece's units. n.l0 keeps the inherited one.
    const seq = [...new Set(tree.units.map((u) => u.l))];
    const ren = new Map();
    for (const n of leavesOf(root)) {
      if (!ren.has(n.l)) ren.set(n.l, seq[ren.size]);
      n.l0 = n.l;
      n.l = ren.get(n.l);
    }
    return root;
  }
  function leavesOf(n) { return n.kids.length ? n.kids.flatMap(leavesOf) : [n]; }
  // The unit that gives a segment its letter (tree.letter): its it child's, down to a unit.
  function letterUnit(n) {
    while (n.kids.length) n = n.kids.find((k) => k.f === 'it') || n.kids[0];
    return n;
  }
  function syncMode() {
    for (const b of $('modeSwitch').querySelectorAll('button')) b.setAttribute('aria-pressed', String(b.dataset.mode === S.mode));
  }
  // First Height or Depth, which sets both the chart's rows and how levels count; then All or one level.
  function renderLevels() {
    const d = S.entry.ls[S.set];
    for (const b of $('bySwitch').querySelectorAll('button')) b.setAttribute('aria-pressed', String(b.dataset.by === S.by));
    const byH = S.by === 'height';
    const full = fullLevel(d);
    const cur = S.level === 'all' || levelNum(d) === full ? 'all' : levelNum(d);
    const btn = (lv, text, title) => '<button type="button" data-level="' + lv + '" aria-pressed="'
      + (lv === cur) + '" data-say="' + esc(title) + '">' + text + '</button>';   // data-say: this level, in the help
    const nums = Object.keys(byH ? d.flat : d.dep).map(Number).sort((a, b) => a - b);
    $('levelSwitch').innerHTML = nums.map((n) => btn(String(n) === full ? 'all' : String(n), String(n), (byH
      ? (n === 1 ? 'height 1: the units' : 'height ' + n + ': ' + (n - 1) + (n === 2 ? ' level' : ' levels') + ' up from the units')
      : 'depth ' + n + ': ' + n + (n === 1 ? ' step' : ' steps') + ' down from the whole piece')
      + (String(n) === full ? ' (the whole tree)' : ''))).join('');
  }

  // ---------- the chart: tree (or theme), the chosen level and the sections over one bar axis
  function buildTree(d) {
    const root = { d: 0, f: '', a: d.bars[0], b: d.bars[1], kids: [], units: [], maxPill: 1 };
    const stack = [root];
    for (const s of d.seg) {
      const n = { d: s[0], f: s[1], a: s[2], b: s[3], nu: s[4], l: s[5], kids: [] };
      while (stack[stack.length - 1].d >= n.d) stack.pop();
      stack[stack.length - 1].kids.push(n);
      stack.push(n);
      if (n.nu === 1) root.units.push(n);
      if (n.f !== DOT) root.maxPill = Math.max(root.maxPill, n.d);
    }
    // Height as in the rules (tree.height): a unit is 1, any other segment 1 + its highest child.
    (function ht(n) { n.h = n.kids.length ? 1 + Math.max(...n.kids.map(ht)) : 1; return n.h; })(root);
    return root;
  }
  function lettersIn(tree, n) { return tree.units.filter((u) => u.a >= n.a && u.b <= n.b).map((u) => u.l); }

  function drawChart() {
    const e = S.entry;
    const d = e.ls[S.set];
    const m = e.m;
    const tree = buildTree(d);
    const theme = new Set(d.th);
    const a0 = d.bars[0];
    const nb = d.bars[1] - a0 + 1;
    const hostW = $chartHost.clientWidth || 900;
    S.drawnWidth = hostW;
    // On a wide screen (a projector) the whole chart is drawn up to 1.5 times larger, text included.
    const scale = Math.min(1.5, Math.max(1, hostW / 1100));
    // Pixels per bar (before scale): by default the piece fills the width, but no bar is narrower than MIN_PPB
    // (a long piece scrolls); Fit shows the whole piece however narrow; + and - step from what is drawn.
    const fit = Math.min((hostW / scale - G.LM - G.RM - 2) / nb, G.MAX_PPB);
    const ppb = S.zoom === 'fit' ? Math.max(fit, 0.25) : typeof S.zoom === 'number' ? S.zoom : Math.max(fit, G.MIN_PPB);
    S.ppb = ppb;
    const X = (b) => G.LM + (b - a0) * ppb;
    const W = Math.ceil(G.LM + nb * ppb + G.RM);
    // A chosen level: the tree cut at that level, so its segments stand at the bottom and the levels above
    // show how they group; nothing below the level is drawn. Else the whole tree.
    const lvRows = levelRows(d);
    const lvName = levelName(S.level, d);
    const themeOn = S.mode === 'theme';
    const shown = lvRows ? cutTree(tree, lvRows) : tree;
    // Rows from the top: the whole piece, then one row per depth (1, 2, ...) or per height (highest first), so
    // the segments of one depth, or of one height, share a row.
    const byH = S.by === 'height';
    let low = Infinity;   // the lowest height that carries a pill
    (function lo(n) { if (n.d > 0 && n.f !== DOT) low = Math.min(low, n.h); n.kids.forEach(lo); })(shown);
    const Dp = byH ? (low === Infinity ? 1 : shown.h - low) : shown.maxPill;
    const rowOf = (n) => (byH ? shown.h - n.h : n.d);
    const yRow = (k) => G.TOP + G.PH / 2 + k * G.ROW;
    const unitTop = yRow(Dp) + G.PH / 2 + 12;
    const unitBot = unitTop + G.UNIT_H;
    const axisY = unitBot + 14;
    let H = axisY + 24;   // a second row of bar numbers adds to it (the bar axis below)
    const tips = [];
    const tip = (a, b, html) => { tips.push({ a: a, b: b, html: html }); return tips.length - 1; };
    const lines = [];
    const blocks = [];
    const pills = [];
    const labels = [];

    function block(cls, x0, x1, y, h, st, text, t) {
      const w = Math.max(0.5, x1 - x0 - 2);
      let s = '<g class="blk ' + cls + (st.out ? ' out' : '') + '" data-t="' + t + '"><rect x="' + r1(x0 + 1) + '" y="' + r1(y)
        + '" width="' + r1(w) + '" height="' + h + '" rx="3" fill="' + st.fill + '"/>';
      if (text && w >= text.length * 7.2 + 3) {
        s += '<text x="' + r1((x0 + x1) / 2) + '" y="' + r1(y + h / 2) + '" dy=".35em" fill="' + st.ink + '">' + esc(text) + '</text>';
      }
      return s + '</g>';
    }
    // Pills are laid out after the tree, row by row (layoutPills), so a conventional name may reach past its segment
    // into free space on its row.
    const specs = [];
    function pill(cx, cy, f, t, w, dd) {
      specs.push({ cx: cx, cy: cy, f: f, t: t, w: w, dd: dd });
    }
    function layoutPills() {
      const rows = new Map();
      for (const p of specs) {
        if (!rows.has(p.cy)) rows.set(p.cy, []);
        rows.get(p.cy).push(p);
      }
      for (const row of rows.values()) {
        row.sort((a, b) => a.cx - b.cx);
        for (const p of row) {   // the smallest form: the code in a pill where the segment is wide enough, else a dot
          if (p.f === 'whole') { p.label = p.w > 100 ? 'whole piece' : 'piece'; p.pw = p.label.length * 6.3 + 16; } else {
            p.label = p.w >= G.PW + 3 ? p.f : null;
            p.pw = p.label ? G.PW : 9;
          }
        }
        if (S.fw !== 'convention') continue;
        row.forEach((p, i) => {   // the conventional name where it fits between its neighbours, left to right
          const cn = convName(p.f, p.dd);
          if (!cn) return;
          const cw = cn[0].length * 6.4 + 12;
          const left = i ? row[i - 1].cx + row[i - 1].pw / 2 + 3 : G.LM - 8;
          const right = i < row.length - 1 ? row[i + 1].cx - row[i + 1].pw / 2 - 3 : W - 2;
          if (p.cx - cw / 2 >= left && p.cx + cw / 2 <= right) { p.label = cn[0]; p.pw = Math.max(cw, G.PW); }
        });
      }
      for (const p of specs) {
        const cls = p.f === 'whole' ? 'proot' : CORE.has(p.f) ? 'pc' : 'pf';
        if (!p.label) {
          pills.push('<circle class="' + cls + '" cx="' + r1(p.cx) + '" cy="' + r1(p.cy) + '" r="4.5" stroke-width="1.1" data-t="' + p.t + '"/>');
        } else {
          pills.push('<g class="pill ' + cls + '" data-t="' + p.t + '"><rect x="' + r1(p.cx - p.pw / 2) + '" y="' + r1(p.cy - G.PH / 2)
            + '" width="' + r1(p.pw) + '" height="' + G.PH + '" rx="' + G.PH / 2 + '"/><text x="' + r1(p.cx) + '" y="' + r1(p.cy)
            + '" dy=".35em">' + esc(p.label) + '</text></g>');
        }
      }
    }
    function segTip(n) {
      if (n.d === 0) {
        return '<b>Whole piece</b><br>' + barTxt(n.a, n.b, '<br>') + '<br>' + tree.units.length + ' units, ' + d.depth
          + (d.depth === 1 ? ' level' : ' levels') + ' of segments';
      }
      return fnLabel(n.f, n.d) + ' <span class="dim">\u00b7 depth ' + n.d + ', height ' + n.h + '</span><br>' + barTxt(n.a, n.b, '<br>')
        + '<br>' + n.nu + ' units: ' + esc(runs(lettersIn(tree, n)));
    }
    function unitTip(n, isTheme) {
      let s = n.f === DOT ? '<b>Unit</b> <span class="dim">inside an undivided segment</span>'
        : fnLabel(n.f, n.d) + ' <span class="dim">\u00b7 unit at depth ' + n.d + '</span>';
      s += '<br>' + barTxt(n.a, n.b, '<br>') + '<br>letter <b>' + esc(n.l) + '</b>';
      if (themeOn) s += isTheme ? '<br>theme: its letter returns in the core' : '<br><span class="dim">not a theme: framing material or heard once</span>';
      return s;
    }

    // Tree lane: each segment on the row of its depth, units at the bottom (the paper's Figure 1 layout).
    function place(n) {
      if (!n.kids.length) {
        const x0 = X(n.a);
        const x1 = X(n.b + 1);
        const cx = (x0 + x1) / 2;
        const isTheme = theme.has(n.lu != null ? n.lu : n.a);
        const st = themeOn && !isTheme ? OFF : letterStyle(n.l);
        const t = tip(n.a, n.b, n.cut ? levelTip(n.a, n.b, n.l, n.f, n.d, isTheme, n.h, n.l0) : unitTip(n, isTheme));
        blocks.push(block('unit', x0, x1, unitTop, G.UNIT_H, st, n.l, t));
        if (n.f === DOT) return { cx: cx, top: unitTop };
        const y = yRow(rowOf(n));
        if (y + G.PH / 2 < unitTop - 1) {
          lines.push('<line class="drop" x1="' + r1(cx) + '" y1="' + r1(y + G.PH / 2) + '" x2="' + r1(cx) + '" y2="' + r1(unitTop) + '"/>');
        }
        pill(cx, y, n.f, t, x1 - x0, n.d);
        return { cx: cx, top: y - G.PH / 2 };
      }
      const ch = n.kids.map(place);
      const y = yRow(rowOf(n));
      const cx = (ch[0].cx + ch[ch.length - 1].cx) / 2;
      for (const c of ch) lines.push('<line class="stem" x1="' + r1(c.cx) + '" y1="' + r1(c.top) + '" x2="' + r1(c.cx) + '" y2="' + r1(y) + '"/>');
      if (ch.length > 1) {
        lines.push('<line class="stem" x1="' + r1(ch[0].cx) + '" y1="' + r1(y) + '" x2="' + r1(ch[ch.length - 1].cx) + '" y2="' + r1(y) + '"/>');
      }
      pill(cx, y, n.d === 0 ? 'whole' : n.f, tip(n.a, n.b, segTip(n)), X(n.b + 1) - X(n.a), n.d);
      return { cx: cx, top: y - G.PH / 2 };
    }
    function levelTip(a, b, l, f, dd, isTheme, hh, l0) {
      const n = { a: a, b: b };
      const lets = lettersIn(tree, n);
      let s;
      if (f === 'whole') s = '<b>Whole piece</b>';
      else if (f === DOT) s = '<b>Unit</b> <span class="dim">inside an undivided segment \u00b7 depth ' + dd + '</span>';
      else s = fnLabel(f, dd) + ' <span class="dim">\u00b7 depth ' + dd + ', height ' + hh + '</span>';
      s += '<br>' + barTxt(a, b, '<br>') + '<br>' + (lets.length === 1 ? '1 unit' : lets.length + ' units') + ': ' + esc(runs(lets));
      if (lets.length > 1 || l0 !== l) {
        s += '<br>letter at this level <b>' + esc(l) + '</b>' + (l0 !== l ? ', renamed from the inherited <b>' + esc(l0) + '</b>' : '');
      }
      if (themeOn && f !== 'whole') {
        s += isTheme ? '<br>theme: ' + (lets.length > 1 ? 'the unit that gives its letter is a theme unit' : 'its letter returns in the core')
          : '<br><span class="dim">not a theme: ' + (lets.length > 1 ? 'the unit that gives its letter is framing material or heard once'
            : 'framing material or heard once') + '</span>';
      }
      return s;
    }

    place(shown);
    layoutPills();
    for (let k = 1; k <= Dp; k++) labels.push(lab(yRow(k), byH ? 'height ' + (shown.h - k) : 'depth ' + k));
    labels.push(lab(unitTop + G.UNIT_H / 2, 'parts'));
    labels.push(lab(axisY + 10, 'bar'));
    function lab(y, text) {
      return '<text class="lab" x="' + (G.LM - 12) + '" y="' + r1(y) + '" dy=".35em" text-anchor="end">' + esc(text) + '</text>';
    }

    // Bar axis: the first bar of every unit (every boundary of every lane is one of them), numbered as chosen, on the
    // first row. On the sheet, the numbers are bold where they jump (a repeat written out there). A jump inside a part
    // is only a hint: a faint short tick and a small grey number on a second row, with a tip, so it never hides or
    // competes with a part's first bar.
    const axis = ['<line class="axis" x1="' + r1(X(a0)) + '" y1="' + axisY + '" x2="' + r1(X(d.bars[1] + 1)) + '" y2="' + axisY + '"/>'];
    const sheet = onSheet();
    const num = (b) => (/^[0-9]+$/.test(sheetAt(b)) ? Number(sheetAt(b)) : null);
    const jumpAt = (b) => num(b) !== null && num(b - 1) !== null && num(b - 1) + 1 !== num(b);
    const starts = new Set((lvRows ? leavesOf(shown) : tree.units).map((u) => u.a));   // a cut tree: what it shows
    const inner = [];
    if (sheet) for (let b = a0 + 1; b <= d.bars[1]; b++) if (jumpAt(b) && !starts.has(b)) inner.push(b);
    let lastEnd = -1e9;
    for (const b of [...starts].sort((p, q) => p - q)) {
      const x = X(b);
      axis.push('<line class="tick" x1="' + r1(x) + '" y1="' + axisY + '" x2="' + r1(x) + '" y2="' + (axisY + 4) + '"/>');
      const t = sheet ? (num(b) === null ? '' : String(num(b))) : String(b);   // unnumbered or unmatched: no number
      if (t && x + 1 > lastEnd + 5) {
        axis.push('<text class="ticklab' + (sheet && jumpAt(b) ? ' jump' : '') + '" x="' + r1(x + 1.5) + '" y="' + (axisY + 6)
          + '" dy=".8em">' + t + '</text>');
        lastEnd = x + 1.5 + t.length * 6.2;
      }
    }
    const ROW2 = 11;
    lastEnd = -1e9;
    for (const b of inner) {
      const x = X(b), t = String(num(b)), p = num(b - 1);
      const how = num(b) < p ? 'jumps back from bar ' + p + ' to bar ' + num(b) + ': the sheet repeats these bars, written out here'
        : 'skips from bar ' + p + ' to bar ' + num(b) + ': the bars between are not heard here (often a first ending)';
      const k = tip(b, b, '<b>Sheet bar ' + t + '</b> <span class="dim">· written out: bar ' + b + '</span><br>The sheet’s numbering '
        + how + '.<br><span class="dim">Inside a part, so not a boundary at this level.</span>');
      const lab = '(' + t + ')', w = 3 + t.length * 5.4;   // in brackets: a side note, not a boundary
      const show = x - 1 > lastEnd + 4;
      axis.push('<g class="inner" data-t="' + k + '"><rect class="hit" fill="transparent" x="' + r1(x - 3) + '" y="' + axisY + '" width="' + (show ? 4 + w : 6)
        + '" height="' + (6 + ROW2 + 2) + '"/><line class="tick" x1="' + r1(x) + '" y1="' + axisY + '" x2="' + r1(x) + '" y2="' + (axisY + 3) + '"/>'
        + (show ? '<text class="ticklab" x="' + r1(x - 1) + '" y="' + (axisY + 4 + ROW2) + '" dy=".8em">' + lab + '</text>' : '') + '</g>');
      if (show) lastEnd = x - 1 + w;
    }
    if (inner.length) H += ROW2;

    // The game loop: a band over the chart (the legend names it).
    const loop = m.loop_start && m.loop_end ? [Number(m.loop_start), Number(m.loop_end)] : null;
    const back = [];
    if (loop && loop[1] >= loop[0]) {
      const lx0 = X(Math.max(loop[0], a0));
      const lx1 = X(Math.min(loop[1], d.bars[1]) + 1);
      back.push('<rect class="loopband" x="' + r1(lx0) + '" y="0" width="' + r1(lx1 - lx0) + '" height="' + (axisY + 2) + '"/>');
      for (const x of [lx0, lx1]) back.push('<line class="loopedge" x1="' + r1(x) + '" y1="0" x2="' + r1(x) + '" y2="' + (axisY + 2) + '"/>');
      const t = tip(loop[0], loop[1], '<b>Game loop</b><br>' + barTxt(loop[0], loop[1], '<br>') + '<br>the game repeats these bars; they appear once here');
      back[0] = back[0].replace('<rect class="loopband"', '<rect class="loopband" data-t="' + t + '"');
    }

    S.tips = tips;
    const row = S.byId.get(S.id);
    const aria = setName(S.set, d.p) + '\u2019s tree of ' + row.title + ': ' + bars(d.bars[0], d.bars[1]) + ', ' + tree.units.length
      + ' units, ' + d.depth + ' levels' + (lvRows ? '; shown: the ' + lvRows.length + ' segments at ' + lvName : '')
      + '. The text view below the chart lists every segment.';
    $chartHost.innerHTML = '<svg class="chart" xmlns="http://www.w3.org/2000/svg" width="' + Math.floor(W * scale) + '" height="'
      + Math.ceil(H * scale) + '" viewBox="0 0 ' + W + ' ' + H + '" role="img" aria-label="' + esc(aria) + '">'
      + back.join('') + lines.join('') + blocks.join('') + pills.join('') + axis.join('') + labels.join('')
      + '<rect class="hl" id="hl" x="0" y="0" width="0" height="' + (axisY + 2) + '" visibility="hidden"/>'
      + '</svg>';
    S.geom = { X: X };
    renderLegend(tree, theme, loop, lvRows ? leavesOf(shown).map((n) => [n.a, n.b, n.l, theme.has(n.lu != null ? n.lu : n.a)]) : null, themeOn);
    $('pOutline').textContent = outlineText(tree);
    S.copyText = copyText(tree, row);
    updateFeedback();   // the link carries this tree (and bar numbering) where it fits
    if ($('copyBox')) $('copyBox').hidden = true;   // a copy of another tree or bar numbering
    $('copyNote').textContent = 'For feedback: paste it into the form and change the lines you read differently.';
  }

  // The legend's functions as [shown code, function, name, title]: the six codes, or under Framework: Convention
  // each framing function split by place, in reading order (in, li before the core; cd, ou after it).
  function fnKeys() {
    const keys = [];
    for (const f of Object.keys(FUNCS)) {
      const top = convName(f, 1);
      if (S.fw !== 'convention' || !top) { keys.push([f, f, FUNCS[f][0], FUNCS[f][1]]); continue; }
      const two = [[top, 'of the whole piece'], [convName(f, 2), 'inside the body']];
      if (f === 'po') two.reverse();
      for (const [cn, where] of two) keys.push([cn[0], f, cn[1], 'a ' + f + ' (' + FUNCS[f][0] + ') ' + where]);
    }
    return keys;
  }

  function renderLegend(tree, theme, loop, lvRows, themeOn) {
    const order = [];
    for (const l of lvRows ? lvRows.map((r) => r[2]) : tree.units.map((u) => u.l)) if (!order.includes(l)) order.push(l);
    const sw = (l, st) => '<span class="sw' + (st.out ? ' out' : '') + '" style="' + (st.out ? '' : 'background:' + st.fill + ';color:' + st.ink)
      + '">' + esc(l) + '</span>';
    const parts = [];
    parts.push('<div class="grp"><span class="gl">Functions</span>' + fnKeys().map((k) => '<span class="kpill '
      + (CORE.has(k[1]) ? 'pc' : 'pf') + '" title="' + esc(k[3]) + '">' + k[0] + '</span><span class="kname">' + k[2]
      + '</span>').join('') + '</div>');
    if (themeOn) {
      const themed = order.filter((l) => lvRows ? lvRows.some((r) => r[2] === l && r[3]) : tree.units.some((u) => u.l === l && theme.has(u.a)));
      parts.push('<div class="grp"><span class="gl">Theme letters</span>'
        + (themed.length ? themed.map((l) => sw(l, letterStyle(l))).join('') : '<span class="note">none</span>')
        + '<span class="sw off">&nbsp;</span><span class="note">framing material, or heard once in the core</span></div>');
    } else {
      parts.push('<div class="grp"><span class="gl">Letters</span>' + order.map((l) => sw(l, letterStyle(l))).join('')
        + (order.some((l) => letterStyle(l).out) ? '<span class="note hint" title="The page has ' + LETTER.length
          + ' colours, for the letters a–' + String.fromCharCode(96 + LETTER.length) + '. Later letters are white with a border.'
          + ' The white means nothing more: these letters repeat like any other.">white: only ' + LETTER.length + ' colours</span>' : '') + '</div>');
    }
    if (loop) parts.push('<div class="grp"><span class="sw loop">&nbsp;</span><span class="note">game loop</span></div>');
    $('legend').innerHTML = parts.join('');
  }

  // The bars column follows the Bars switch, as the chart's axis does: on the sheet, a segment that crosses a repeat
  // lists its runs (9\u201312, 9\u201312); the length column always counts the bars as heard.
  function barSpan(n) {
    return onSheet() ? sheetRuns(n.a, n.b).replace(/^bars? /, '') : n.a === n.b ? String(n.a) : n.a + '\u2013' + n.b;
  }
  // The tree for a visitor to copy into the feedback form and edit: indentation instead of the outline's lines, which
  // are hard to type (author, 2026-12-14). One line per segment: function and bars; a unit also gives its letter.
  function copyText(tree, row) {
    const lines = ['# VGM-Tree ' + row.id + ' ' + row.title + ', labels: ' + setName(S.set, S.entry.ls[S.set].p)
      + ', ' + (onSheet() ? 'bars on the sheet' : 'bars written out'),
      '# One line per segment: function, bars; a unit also gives its letter. Indent two spaces per level.'];
    function walk(n, indent) {
      lines.push(indent + n.f + ' ' + barSpan(n).replace(/\u2013/g, '-') + (n.kids.length ? '' : ' ' + n.l));
      for (const k of n.kids) walk(k, indent + '  ');
    }
    tree.kids.forEach((k) => walk(k, ''));
    return lines.join('\n');
  }
  function outlineText(tree) {
    const rows = [];
    const sheet = onSheet();
    const span = barSpan;
    function walk(n, prefix, below) {
      rows.push([prefix + n.f, span(n), String(n.b - n.a + 1), runs(lettersIn(tree, n))]);
      n.kids.forEach((k, i) => {
        const last = i === n.kids.length - 1;
        walk(k, below + (last ? '\u2514\u2500\u2500 ' : '\u251c\u2500\u2500 '), below + (last ? '    ' : '\u2502   '));
      });
    }
    tree.kids.forEach((k) => walk(k, '', ''));
    rows.unshift(['function', sheet ? 'bars on the sheet' : S.entry && S.entry.sb ? 'bars written out' : 'bars', 'length', 'letters of its units']);
    const w = [0, 1, 2].map((i) => Math.max(...rows.map((r) => r[i].length)));
    return rows.map((r) => r[0].padEnd(w[0]) + '   ' + r[1].padStart(w[1]) + '   ' + r[2].padStart(w[2]) + '   ' + r[3]).join('\n');
  }

  // ---------- info cards
  function renderInfo() {
    const e = S.entry;
    const m = e.m;
    const row = S.byId.get(S.id);
    const d = e.ls[S.set];
    const p = d.p;
    const meta = [];
    const add = (list, k, v) => { if (v != null && v !== '') list.push('<dt>' + esc(k) + '</dt><dd>' + v + '</dd>'); };
    const first = Number(m.first_bar);
    const total = Number(m.total_bars);
    add(meta, 'Title', esc(m.title));
    add(meta, 'Game', esc(m.game));
    add(meta, 'Series', esc(m.series));
    add(meta, 'Console', esc(m.console));
    add(meta, 'Arranger', m.arranger ? link(m.arranger_page, m.arranger) : '');
    add(meta, 'Score', m.source_page ? link(m.source_page, 'NinSheetMusic sheet ' + (m.source_sheet || row.id)) + ' (not on this site)' : '');
    add(meta, 'Bars', esc(first + '\u2013' + (first + total - 1) + ' (' + total + ' bars)') + (first === 0 ? '; bar 0 is a pickup' : ''));
    add(meta, 'Game loop', m.loop_start && m.loop_end ? esc('bars ' + m.loop_start + '\u2013' + m.loop_end)
      + (m.loop_by_ear === 'yes' ? '; the score marks no loop, so the repeat signs were added by ear' : '') : 'none: the piece does not loop');
    add(meta, 'Time signature', esc(m.time_signatures));
    add(meta, 'Key signature', esc(m.key_signatures));
    add(meta, 'Tempo', m.tempo_qpm ? esc(m.tempo_qpm) + ' quarter notes per minute' : '');
    add(meta, 'Silent bars', esc((m.silent_bars || '').split(/\s+/).filter(Boolean).join(', ')));
    add(meta, 'Set', esc(SPLIT_NAMES[m.split] || m.split) + (m.split === 'scaleup' ? ' (labelled by the model)'
      : ' (the pool, labelled by two experts' + (row.sets.length > 2 ? '; two models\u2019 benchmark runs are shown too)' : ')')));
    const cut = cutNote(m);
    if (cut) {
      add(meta, 'Cut from', esc('sheet ' + m.cut_from + (cut.bars ? ', bars ' + cut.bars : '') + '. This piece is '
        + cut.role + '.' + (cut.n > 1 ? ' ' + cut.n + ' pieces of the dataset are cut from this sheet.' : '')));
    }
    add(meta, 'Replaces', m.replaces ? esc('bars ' + m.replaces + ' of its base') : '');
    add(meta, 'Through-composed', m.through_composed === 'yes' ? 'yes: a long piece checked to be one piece' : '');
    $('pMeta').innerHTML = meta.join('');

    const prov = [];
    if (p.source === 'model') {
      add(prov, 'Labelled by', esc(setName(S.set, p)) + ' (model)');
      add(prov, 'Model id', esc(p.model));
      add(prov, 'Reasoning effort', esc(p.effort));
      add(prov, 'Prompt', p.prompt ? esc('version ' + p.prompt) : '');
      add(prov, 'Run', esc(p.run) + (p.run === 'opus-stability-1' ? ' (the first of three runs on the stability set)' : ''));
      add(prov, 'Calls', esc(p.attempts));
      add(prov, 'Validity', esc(FALLBACK[p.fallback] || p.fallback) + (p.fallback_edits ? '<br><span class="hist">' + esc(p.fallback_edits) + '</span>' : ''));
    } else {
      add(prov, 'Labelled by', esc(setName(S.set, p)) + ' (one of the two experts)');
    }
    add(prov, 'Rules', p.rules ? esc('version ' + p.rules) : '');
    add(prov, 'Date', esc(p.date));
    add(prov, 'Body', (d.body[0] === d.bars[0] && d.body[1] === d.bars[1] ? 'the whole piece: ' : '') + esc(barTxt(d.body[0], d.body[1], '; ')));
    add(prov, 'Tree', esc(d.depth + (d.depth === 1 ? ' level' : ' levels') + ' of segments, ' + d.seg.filter((s) => s[4] === 1).length + ' units'));
    add(prov, 'Theme units', esc(d.th.length + ' of ' + d.seg.filter((s) => s[4] === 1).length));
    if (p.made_by) add(prov, 'History', '<span class="hist">' + esc(p.made_by) + '</span>');
    if (Object.keys(e.ls).length > 1) {
      add(prov, 'Other labels', Object.keys(e.ls).filter((ls) => ls !== S.set).map((ls) => '<a href="#" data-set="' + esc(ls) + '">'
        + esc(setName(ls, e.ls[ls].p)) + '</a>').join(', '));
    }
    $('pProv').innerHTML = prov.join('');
    $('provTitle').textContent = 'Labels: ' + setName(S.set, p);
  }

  // ---------- tooltip and highlight
  function showTip(html, x, y) {
    $tip.innerHTML = html;
    $tip.hidden = false;
    const r = $tip.getBoundingClientRect();
    let left = x + 14;
    let top = y + 16;
    if (left + r.width > window.innerWidth - 8) left = x - r.width - 14;
    if (top + r.height > window.innerHeight - 8) top = y - r.height - 12;
    $tip.style.left = Math.max(8, left) + 'px';
    $tip.style.top = Math.max(8, top) + 'px';
  }
  function hideTip() {
    $tip.hidden = true;
    const hl = document.getElementById('hl');
    if (hl) hl.setAttribute('visibility', 'hidden');
  }
  function hover(ev) {
    const g = ev.target.closest && ev.target.closest('[data-t]');
    if (!g || !S.geom) { hideTip(); return; }
    const t = S.tips[Number(g.getAttribute('data-t'))];
    if (!t) { hideTip(); return; }
    showTip(t.html, ev.clientX, ev.clientY);
    const hl = document.getElementById('hl');
    if (hl) {
      const x0 = S.geom.X(t.a);
      hl.setAttribute('x', r1(x0));
      hl.setAttribute('width', r1(S.geom.X(t.b + 1) - x0));
      hl.setAttribute('visibility', 'visible');
    }
  }
  $chartHost.addEventListener('pointermove', hover);
  $chartHost.addEventListener('pointerleave', hideTip);
  $chartHost.addEventListener('click', hover);   // a tap shows the tip on a touch screen
  document.addEventListener('scroll', hideTip, true);

  // ---------- controls
  let timer = 0;
  $q.addEventListener('input', () => {
    clearTimeout(timer);
    timer = setTimeout(() => { S.q = $q.value; updateList(); replaceHash(); }, 110);
  });
  $q.addEventListener('keydown', (ev) => {
    if (ev.key === 'Enter') {
      clearTimeout(timer);
      S.q = $q.value;
      updateList();
      if (S.list.length) go(S.list[0].id);
    } else if (ev.key === 'ArrowDown') {
      const b = $results.querySelector('.res');
      if (b) { ev.preventDefault(); b.focus(); }
    }
  });
  $results.addEventListener('click', (ev) => {
    const more = ev.target.closest('[data-more]');
    if (more) { S.shown += 600; renderResults(); return; }
    const b = ev.target.closest('.res');
    if (b) go(b.dataset.id);
  });
  $results.addEventListener('keydown', (ev) => {
    if (ev.key !== 'ArrowDown' && ev.key !== 'ArrowUp') return;
    const all = [...$results.querySelectorAll('.res')];
    const i = all.indexOf(document.activeElement);
    if (i < 0) return;
    ev.preventDefault();
    if (ev.key === 'ArrowDown' && i < all.length - 1) all[i + 1].focus();
    else if (ev.key === 'ArrowUp') (i > 0 ? all[i - 1] : $q).focus();
  });
  document.querySelector('.filters').addEventListener('click', (ev) => {
    const b = ev.target.closest('[data-filter]');
    if (!b) return;
    S.filter = b.dataset.filter;
    for (const c of document.querySelectorAll('[data-filter]')) c.setAttribute('aria-pressed', String(c === b));
    updateList();
  });
  $('random').addEventListener('click', () => {
    // a piece of the current results other than the open one, else of the whole corpus
    let pool = S.list.filter((r) => r.id !== S.id);
    if (!pool.length) pool = S.rows.filter((r) => r.id !== S.id);
    if (pool.length) go(pool[Math.floor(Math.random() * pool.length)].id);
  });
  $home.addEventListener('click', (ev) => {
    const pick = ev.target.closest('.pick');
    if (pick) { go(pick.dataset.id); return; }
    const chip = ev.target.closest('[data-series]');
    if (chip) {
      S.q = chip.dataset.series;
      $q.value = S.q;
      updateList();
      replaceHash();
      $q.focus();
    }
  });
  // A tree too long for the link is copied on the click that opens the form, so the visitor only pastes it.
  $('pFeedback').addEventListener('click', () => {
    const f = updateFeedback();
    if (!f || f.filled || !S.copyText) return;
    const note = $('feedbackNote');
    const done = (ok) => {
      note.textContent = ok ? 'This tree is too long for the link, so it was copied: paste it into “Your reading” (Ctrl+V or ⌘V).'
        : 'This tree is too long for the link: copy it with “Copy as indented text” under “Tree as text”.';
      note.hidden = false;
    };
    if (navigator.clipboard) navigator.clipboard.writeText(S.copyText).then(() => done(true), () => done(false));
    else done(false);
  });
  $('copyTree').addEventListener('click', async () => {
    const note = $('copyNote');
    const text = S.copyText || '';
    let ok = false;
    try {
      await navigator.clipboard.writeText(text);
      ok = true;
    } catch (e) {
      // No clipboard access: show the indented text in a box, selected, and try the older copy command.
      let box = $('copyBox');
      if (!box) {
        box = document.createElement('textarea');
        box.id = 'copyBox';
        box.className = 'outline copy-box';
        box.readOnly = true;
        $('pOutline').before(box);
      }
      box.value = text;
      box.rows = Math.min(16, text.split('\n').length);
      box.hidden = false;
      box.select();
      try { ok = document.execCommand('copy'); } catch (e2) { ok = false; }
    }
    note.textContent = ok ? 'Copied. Paste it into the feedback form under “Your reading”.'
      : 'Copy the selected text in the box below (Ctrl+C or ⌘C).';
  });
  $('setSwitch').addEventListener('click', (ev) => {
    const b = ev.target.closest('[data-set]');
    if (!b || !S.entry || b.dataset.set === S.set) return;
    S.set = b.dataset.set;
    renderPiece();
    replaceHash();
  });
  $('pProv').addEventListener('click', (ev) => {
    const a = ev.target.closest('[data-set]');
    if (!a) return;
    ev.preventDefault();
    S.set = a.dataset.set;
    renderPiece();
    replaceHash();
  });
  $('modeSwitch').addEventListener('click', (ev) => {
    const b = ev.target.closest('[data-mode]');
    if (!b || !S.entry) return;
    S.mode = b.dataset.mode;
    for (const x of $('modeSwitch').querySelectorAll('button')) x.setAttribute('aria-pressed', String(x === b));
    drawChart();
    renderInfo();
    replaceHash();
  });
  // Bars: a piece numbered as on its sheet has one numbering, so the switch is off there.
  function syncBars() {
    const has = !!S.entry.sb;
    for (const b of $('barSwitch').querySelectorAll('button')) {
      b.disabled = !has;
      b.setAttribute('aria-pressed', String(has && b.dataset.bars === S.bars));
    }
  }
  // ---------- toolbar help: hover a group (or reach one of its buttons by keyboard) for what each choice does; the
  // choice under the pointer is marked. Clicking a choice closes the help until the pointer leaves the group.
  const HELP = {
    labels: ['Whose labels the chart shows. Every source follows the same rules.', {
      expert1: 'one of the two music experts who labelled every piece of the expert pool by hand',
      expert2: 'the other of the two experts',
      model: 'the labels of the scale-up pool, made by this model',
      opus: 'a benchmark run of this model, which the paper scores against the experts (on the stability set, the first of its three runs)',
      sol: 'a benchmark run of this model, which the paper scores against the experts',
    }],
    level: ['Cuts the tree at one level: its segments stand on the bottom row, the rows above show how they group, and nothing below is drawn.', {
      height: 'count levels up from the units; segments of one height share a row',
      depth: 'count levels down from the whole piece, as in the paper\u2019s Figure 1',
      num: 'the level to cut at.',
      fine: 'The finest level (height 1, or the deepest depth) is the whole tree.',
    }],
    mode: ['Which units keep their colour.', {
      tree: 'every unit has the colour of its letter',
      theme: 'only the themes: units whose letter returns in the core of the body. Framing material and material heard once turn grey.',
    }],
    fw: ['How the functions are named. The labels stay the same.', {
      pimept: 'the six codes of the dataset\u2019s framework: pr preparation, it initiation, mi middle, en ending, po postlude, tr transition',
      convention: 'usual section names for the framing functions: in intro and ou outro of the whole piece, li lead-in and cd codetta inside it',
    }, ''],
    bars: ['How the bars are numbered.', {
      sheet: 'the numbers printed on the NinSheetMusic sheet, which the page links to; bold where the sheet jumps back to a repeat',
      written: 'as the piece is heard: repeats written out, and a piece cut from a longer sheet starts from 1',
    }, 'This piece repeats nothing on its sheet, so both numberings agree.'],
    zoom: ['How wide the bars are drawn.', {
      out: 'narrower bars',
      fit: 'the whole piece in the width of the window',
      in: 'wider bars; scroll sideways along the piece',
    }],
  };
  const $help = $('toolHelp');
  const $toolbar = document.querySelector('.piece .toolbar');
  let helpTool = null, helpTimer = 0, helpMuted = null;
  const optKey = (b) => b.dataset.set || b.dataset.by || b.dataset.mode || b.dataset.fw || b.dataset.bars || b.dataset.z
    || (b.dataset.level ? 'num' : '');
  function helpHtml(tool, on) {
    const [what, opt, off] = HELP[tool.dataset.help];
    const rows = [];
    for (const b of tool.querySelectorAll('button')) {
      const k = optKey(b);
      if (k === 'num') {   // the level numbers share one row; the one under the pointer says what it is
        if (b !== tool.querySelector('[data-level]')) continue;
        const nums = [...tool.querySelectorAll('[data-level]')].map((x) => x.textContent).join(', ');
        const here = on && on.dataset.level ? on.dataset.say.replace(/^./, (m) => m.toUpperCase()) + '.' : '';
        rows.push('<div class="opt' + (here ? ' on' : '') + '"><b>' + esc(nums) + '</b> ' + esc((here || opt.num) + (here.includes('whole tree') ? '' : ' ' + opt.fine)) + '</div>');
        continue;
      }
      rows.push('<div class="opt' + (b === on ? ' on' : '') + '"><b>' + esc(b.textContent) + '</b> ' + esc(opt[k] || '') + '</div>');
    }
    const note = tool.dataset.help === 'bars' && S.entry && !S.entry.sb ? '<p class="off">' + esc(off) + '</p>' : '';
    return '<div class="th">' + esc(tool.querySelector('.cap').textContent) + '</div><p>' + esc(what) + '</p>' + rows.join('') + note;
  }
  function showHelp(tool, on) {
    helpTool = tool;
    $help.innerHTML = helpHtml(tool, on);
    $help.hidden = false;
    const r = tool.getBoundingClientRect();
    $help.style.left = Math.max(8, Math.min(r.left, innerWidth - $help.offsetWidth - 8)) + 'px';
    $help.style.top = (r.bottom + 8) + 'px';
  }
  function hideHelp() { clearTimeout(helpTimer); $help.hidden = true; helpTool = null; }
  $toolbar.addEventListener('pointerover', (ev) => {
    if (ev.pointerType === 'touch') return;
    const tool = ev.target.closest('.tool[data-help]');
    if (!tool || tool === helpMuted) return;
    const on = ev.target.closest('button');
    clearTimeout(helpTimer);
    if (tool === helpTool) showHelp(tool, on);   // within the open group: mark the choice
    else helpTimer = setTimeout(() => showHelp(tool, on), helpTool ? 0 : 450);   // a short wait, none from group to group
  });
  $toolbar.addEventListener('pointerout', (ev) => {
    const from = ev.target.closest('.tool[data-help]');
    const to = ev.relatedTarget && ev.relatedTarget.closest ? ev.relatedTarget.closest('.tool[data-help]') : null;
    if (from === to) return;
    if (from === helpMuted) helpMuted = null;
    if (!to) hideHelp();
  });
  $toolbar.addEventListener('click', (ev) => {
    const tool = ev.target.closest('.tool[data-help]');
    if (tool && ev.target.closest('button')) { helpMuted = tool; hideHelp(); }
  });
  $toolbar.addEventListener('focusin', (ev) => {
    const tool = ev.target.closest('.tool[data-help]');
    if (tool && ev.target.matches(':focus-visible')) showHelp(tool, ev.target);
  });
  $toolbar.addEventListener('focusout', hideHelp);
  window.addEventListener('scroll', hideHelp, { passive: true });

  $('barSwitch').addEventListener('click', (ev) => {
    const b = ev.target.closest('[data-bars]');
    if (!b || b.disabled || !S.entry) return;
    S.bars = b.dataset.bars;
    syncBars();
    drawChart();
    renderInfo();
    replaceHash();
  });
  $('fwSwitch').addEventListener('click', (ev) => {
    const b = ev.target.closest('[data-fw]');
    if (!b || !S.entry) return;
    S.fw = b.dataset.fw;
    for (const x of $('fwSwitch').querySelectorAll('button')) x.setAttribute('aria-pressed', String(x === b));
    drawChart();
    replaceHash();
  });
  $('bySwitch').addEventListener('click', (ev) => {
    const b = ev.target.closest('[data-by]');
    if (!b || !S.entry) return;
    S.by = b.dataset.by;
    S.level = 'all';   // a number is not the same level by height and by depth: start again from the whole tree
    renderLevels();
    drawChart();
    renderInfo();
    replaceHash();
  });
  $('levelSwitch').addEventListener('click', (ev) => {
    const b = ev.target.closest('[data-level]');
    if (!b || !S.entry) return;
    S.level = b.dataset.level;
    for (const x of $('levelSwitch').querySelectorAll('[data-level]')) x.setAttribute('aria-pressed', String(x === b));
    syncMode();
    drawChart();
    renderInfo();
    replaceHash();
  });
  function zoomTo(z) {
    if (!S.entry) return;
    const host = $chartHost;
    const mid = (host.scrollLeft + host.clientWidth / 2) / Math.max(1, host.scrollWidth);
    S.zoom = z;
    drawChart();
    host.scrollLeft = mid * host.scrollWidth - host.clientWidth / 2;
  }
  $('zoomIn').addEventListener('click', () => zoomTo(Math.min(S.ppb * ZOOM_STEP, ZOOM_MAX)));
  $('zoomOut').addEventListener('click', () => zoomTo(Math.max(S.ppb / ZOOM_STEP, ZOOM_MIN)));
  $('zoomFit').addEventListener('click', () => zoomTo('fit'));
  $('homeLink').addEventListener('click', (ev) => { ev.preventDefault(); location.hash = S.q.trim() ? '#q=' + encodeURIComponent(S.q.trim()) : ''; showHome(); });
  $('aboutLink').addEventListener('click', (ev) => {
    ev.preventDefault();
    if (S.id) {
      history.pushState(null, '', S.q.trim() ? '#q=' + encodeURIComponent(S.q.trim()) : location.pathname + location.search);
      showHome();
    }
    setTimeout(() => $('about').scrollIntoView({ block: 'start' }), 0);
  });
  $('toggleList').addEventListener('click', (ev) => {
    const on = document.body.classList.toggle('nolist');
    ev.currentTarget.textContent = on ? 'Show list' : 'Hide list';
    ev.currentTarget.setAttribute('aria-pressed', String(on));
    redrawIfResized();
  });
  // Redraw when the chart's width changes (window resize, list hidden or shown).
  let resizeTimer = 0;
  const redrawIfResized = () => {
    clearTimeout(resizeTimer);
    resizeTimer = setTimeout(() => {
      if (S.entry && !$piece.hidden && Math.abs($chartHost.clientWidth - S.drawnWidth) > 2) drawChart();
    }, 80);
  };
  if (window.ResizeObserver) new ResizeObserver(redrawIfResized).observe($chartHost);
  window.addEventListener('resize', redrawIfResized);

  // ---------- start
  loadScript('data/index.js?t=' + Date.now()).catch(() => {
    $count.textContent = 'The data files are missing.';
    $('stats').innerHTML = '<p class="msg">Build them with <code>py scripts/site/build_explorer.py</code>, then reload.</p>';
  });
})();
