"""Regenerate the dependency graph of Paper A from ../paperA.md.

    python3 make_dependency_graph.py   ->  paperA_dependency_graph.{dot,pdf,png}

Nodes are the numbered items (numbering as in the PDF: one counter per
section). An arrow A -> B means that B uses A. Solid arrows come from
\\ref's inside B's statement and proof; dashed arrows are uses that the
text does not cite, recorded in paperA.md as a comment right after the
item's opening line:  <!-- uses: def:strat, lem:monotone -->

Layout: each section is laid out by itself with dot; the blocks are put in
rows, each section one row below the sections it uses, so that all arrows
point downwards; blocks are staggered so that parallel arrows do not
overlap; the whole is drawn with neato -n2. Arrows across blocks are
straight and light grey. References to later items are pointers, not uses, and
are not drawn."""
import re, subprocess, textwrap, os, json

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, '..', 'paperA.md')


STYLE = {'definition': 'shape=box', 'proposition': 'shape=ellipse',
         'lemma': 'shape=ellipse, style="filled,dashed"',
         'corollary': 'shape=ellipse, style="filled,dotted"',
         'theorem': 'shape=doubleoctagon, penwidth=2',
         'example': 'shape=note', 'remark': 'shape=note'}
ABBR = {'definition': 'Def', 'proposition': 'Prop', 'lemma': 'Lem', 'corollary': 'Cor',
        'theorem': 'Thm', 'example': 'Ex', 'remark': 'Rem'}

lines = open(SRC).read().split('\n')
sec, cnt, items, sections = [0, 0], 0, [], {}
for i, l in enumerate(lines):
    m = re.match(r'^(#+) (.*?)( \{#.*\})?$', l)
    if m:
        if len(m.group(1)) == 1: sec, cnt = [sec[0] + 1, 0], 0
        elif len(m.group(1)) == 2:
            sec[1] += 1; sections[f'{sec[0]}.{sec[1]}'] = m.group(2)
        items and items[-1].setdefault('end', i)
        continue
    m = re.match(r'^::: \{(?:#(\S+) )?\.(\w+) name="([^"]*)"\}', l)
    if m:
        if items: items[-1].setdefault('end', i)
        cnt += 1
        items.append(dict(num=f'{sec[0]}.{cnt}', kind=m.group(2), id=m.group(1),
                          name=m.group(3), sec=f'{sec[0]}.{sec[1]}', start=i))
items[-1].setdefault('end', len(lines))
by_id = {it['id']: it['num'] for it in items if it['id']}

key = lambda n: tuple(map(int, n.split('.')))
edges = {}
for it in items:
    body = lines[it['start']:it['end']]
    # the statement (up to the closing :::) and, if one follows, the proof
    # (up to the end-of-proof square); commentary after them does not count
    close = next(k for k, l in enumerate(body) if k > 0 and l.strip() == ':::')
    rest = [l for l in body[close + 1:]]
    nxt = next((l for l in rest if l.strip()), '')
    if nxt.startswith('**Proof'):
        stop = next((k for k, l in enumerate(rest) if '\\square' in l), len(rest) - 1)
        body = body[:close + 1] + rest[:stop + 1]
    else:
        body = body[:close + 1]
    for ref in re.findall(r'\\ref\{([^}]+)\}', '\n'.join(body)):
        # a reference to a later item is a pointer ahead, not a use
        if ref in by_id and key(by_id[ref]) < key(it['num']):
            edges[(by_id[ref], it['num'])] = 'solid'
for it in items:
    for l in lines[it['start']:it['end']]:
        m = re.match(r'^<!-- uses: (.*) -->$', l)
        if m:
            for ref in m.group(1).split(','):
                edges.setdefault((by_id[ref.strip()], it['num']), 'dashed')

node = lambda n: 'n' + n.replace('.', '_')
sec_of = {it['num']: it['sec'] for it in items}
order = lambda e: (list(map(int, e[0][1].split('.'))), list(map(int, e[0][0].split('.'))))
NODE = 'node [fontname="Helvetica", fontsize=10, style=filled, fillcolor=white];'

def run(engine, src, fmt='json', extra=()):
    return subprocess.run([engine, f'-T{fmt}', *extra], input=src, capture_output=True,
                          text=True, check=True).stdout

def node_line(it, pos=None):
    label = f'{ABBR[it["kind"]]} {it["num"]} ' + it['name']
    label = '\\n'.join(textwrap.wrap(label, 26)).replace('"', '\\"')
    p = f', pos="{pos[0]:.1f},{pos[1]:.1f}!"' if pos else ''
    return f'  {node(it["num"])} [label="{label}", {STYLE[it["kind"]]}{p}];'

def edge_attrs(st, cross):
    a = ['style=dashed'] if st == 'dashed' else []
    if cross: a.append('color="#bbbbbb"')
    return a

# Stage 1: lay out each section on its own with dot (top to bottom).
blocks = {}
for s, title in sections.items():
    its = [it for it in items if it['sec'] == s]
    if not its: continue
    src = ['digraph S {', '  rankdir=TB; ranksep=0.35; nodesep=0.2;', '  ' + NODE,
           '  edge [arrowsize=0.6];']
    src += [node_line(it) for it in its]
    src += [f'  {node(a)} -> {node(b)};' for (a, b) in edges if sec_of[a] == sec_of[b] == s]
    g = json.loads(run('dot', '\n'.join(src) + '\n}\n'))
    x0, y0, x1, y1 = map(float, g['bb'].split(','))
    pos = {o['name']: tuple(map(float, o['pos'].split(','))) for o in g.get('objects', []) if 'pos' in o}
    epos = {(g['objects'][e['tail']]['name'], g['objects'][e['head']]['name']): e['pos'] for e in g.get('edges', [])}
    blocks[s] = dict(title=f'{s} {title}', w=x1 - x0 + 24, h=y1 - y0 + 40, bb=(x0, y0, x1, y1), pos=pos, epos=epos)

# Stage 2: arrange the blocks top-down. A section goes one row below the
# lowest section it uses (longest path), so that arrows across sections
# point downwards; within a row, blocks are ordered by the mean position of
# the sections they use. Blocks are staggered slightly, so that parallel
# straight arrows do not lie on top of each other.
GAP, STAGGER = 40, 24
cross = {(sec_of[a], sec_of[b]) for (a, b) in edges if sec_of[a] != sec_of[b]}
layer = {}
for s in sorted(blocks, key=key):          # sections only use earlier ones
    layer[s] = 1 + max((layer[a] for a, b in cross if b == s), default=-1)
center, y, xpos = {}, 0.0, {}
for r in range(max(layer.values()) + 1):
    row = [s for s in blocks if layer[s] == r]
    bary = lambda s: (sum(xpos[a] for a, b in cross if b == s and a in xpos) /
                      max(1, sum(1 for a, b in cross if b == s and a in xpos)))
    row.sort(key=lambda s: (bary(s), key(s)))
    total = sum(blocks[s]['w'] for s in row) + GAP * (len(row) - 1)
    x = -total / 2 + (STAGGER if r % 2 else -STAGGER)
    row_h = max(blocks[s]['h'] for s in row)
    for i, s in enumerate(row):
        w, h = blocks[s]['w'], blocks[s]['h']
        dy = STAGGER * (i % 2)
        center[s] = (x + w / 2, y - h / 2 - dy)
        xpos[s] = x + w / 2
        x += w + GAP
    y -= row_h + STAGGER + GAP

# Stage 3: compose. Block frames are drawn as background boxes; arrows inside
# a block keep their dot routes, arrows across blocks are straight lines.
out = ['digraph G {', '  splines=line; outputorder=nodesfirst;', '  ' + NODE,
       '  edge [color="#555555", arrowsize=0.6];']
shift = {}
for s, b in blocks.items():
    cx, cy = center[s]; x0, y0, x1, y1 = b['bb']
    dx, dy = cx - (x0 + x1) / 2, cy - (y0 + y1) / 2 - 8
    shift[s] = (dx, dy)
    out.append(f'  frame{s.replace(".", "_")} [shape=box, style="rounded", color="#999999", label="{b["title"]}", '
               f'labelloc=t, fontsize=12, fontname="Times", width={b["w"] / 72:.2f}, height={b["h"] / 72:.2f}, '
               f'fixedsize=true, pos="{cx:.1f},{cy:.1f}!"];')
for it in items:
    dx, dy = shift[it['sec']]; x, y = blocks[it['sec']]['pos'][node(it['num'])]
    out.append(node_line(it, (x + dx, y + dy)))
def shifted(sp, dx, dy):
    parts = []
    for tok in sp.split():
        pre = ''
        if tok[:2] in ('e,', 's,'): pre, tok = tok[:2], tok[2:]
        x, y = map(float, tok.split(','))
        parts.append(f'{pre}{x + dx:.1f},{y + dy:.1f}')
    return ' '.join(parts)
for (a, b), st in sorted(edges.items(), key=order):
    cross = sec_of[a] != sec_of[b]
    attrs = edge_attrs(st, cross)
    if not cross:
        dx, dy = shift[sec_of[a]]
        attrs.append(f'pos="{shifted(blocks[sec_of[a]]["epos"][(node(a), node(b))], dx, dy)}"')
    out.append(f'  {node(a)} -> {node(b)}' + (f' [{", ".join(attrs)}];' if attrs else ';'))
X1 = max(center[s][0] + blocks[s]['w'] / 2 for s in blocks); Y0 = min(center[s][1] - blocks[s]['h'] / 2 for s in blocks)
out.append(f'  legend [shape=plaintext, pos="{X1 - 250:.1f},{Y0 - 40:.1f}!", label="Box = definition; ellipse = proposition '
           '(dashed = lemma, dotted = corollary);\\ndouble octagon = theorem; note = example/remark.\\n'
           'Arrow A -> B: B uses A (solid: cited in B\'s statement or proof; dashed: used without citation).\\n'
           'Light grey arrows cross sections."];')
out.append('}')
dot = os.path.join(HERE, 'paperA_dependency_graph.dot')
open(dot, 'w').write('\n'.join(out) + '\n')
for fmt in ('pdf', 'png'):
    subprocess.run(['neato', '-n2', f'-T{fmt}', dot, '-o', dot[:-3] + fmt] + (['-Gdpi=150'] if fmt == 'png' else []), check=True)
print(len(items), 'items,', len(edges), 'edges')
