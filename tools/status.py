#!/usr/bin/env python3
"""Count bridged / native theorems and check the tags.

Runs `lake env lean` on every Bridge/*.lean file and every chain/ file it uses, reads the
`#print axioms` lines, and compares them with the docstring tag of each Bridge theorem:
  [native]   must print "does not depend on any axioms"
  [bridged]  must depend on axioms (Mathlib's proofs)
  [bridged-reference]  depends on axioms; a Mathlib proof kept only to cross-check a native theorem
  (a [native] docstring containing "Formerly bridged" counts as converted bridged -> native)
Writes the counts into BRIDGE_STATUS.md between the COUNTS markers. Exit code 1 on a mismatch.
"""
import os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AX = re.compile(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[(.*)\])")


def axioms_of(path):
    env = dict(os.environ, LEAN_NUM_THREADS=os.environ.get('LEAN_NUM_THREADS', '2'))
    out = subprocess.run(['lake', 'env', 'lean', path], cwd=ROOT, env=env,
                         capture_output=True, text=True)
    if out.returncode != 0:
        sys.exit(f'{path}: lean failed\n{out.stdout}{out.stderr}')
    res = {}
    for m in AX.finditer(out.stdout):
        res[m.group(1)] = [] if m.group(3) is None else [a.strip() for a in m.group(3).split(',')]
    return res


def tags_of(path):
    src = open(os.path.join(ROOT, path), encoding='utf-8').read()
    tags = {}
    for m in re.finditer(r'/--\s*\[(native|bridged-reference|bridged)\]((?:(?!-/).)*?)-/\s*theorem\s+(\S+)', src, re.S):
        tags['Bridge.' + m.group(3)] = (m.group(1), 'Formerly bridged' in m.group(2))
    return tags


def main():
    bridge = sorted('Bridge/' + f for f in os.listdir(os.path.join(ROOT, 'Bridge')) if f.endswith('.lean'))
    chain = []
    for d, _, fs in os.walk(os.path.join(ROOT, 'chain')):
        chain += [os.path.relpath(os.path.join(d, f), ROOT) for f in fs if f.endswith('.lean')]
    bad = []
    rows = []
    nb = nn = nr = nc = 0
    for f in bridge:
        ax, tg = axioms_of(f), tags_of(f)
        for name, (tag, conv) in tg.items():
            if name not in ax:
                bad.append(f'{name}: no #print axioms line'); continue
            real = 'native' if not ax[name] else 'bridged'
            if real != tag.replace('-reference', ''):
                bad.append(f'{name}: tagged {tag}, axioms say {real}')
            if real == 'native':
                nn += 1
                nc += conv
                real = 'native (formerly bridged)' if conv else 'native'
            elif tag == 'bridged-reference':
                nr += 1; real = tag
            else:
                nb += 1
            rows.append((f, name, real, ', '.join(ax[name])))
        for name in ax:
            if name not in tg:
                bad.append(f'{name}: #print axioms but no [native]/[bridged]/[bridged-reference] tag')
    chain_native = chain_ax = 0
    for f in sorted(chain):
        for name, a in axioms_of(f).items():
            if a:
                chain_ax += 1
            else:
                chain_native += 1
    lines = ['<!-- COUNTS (tools/status.py) -->',
             '| kind | where | theorems |', '|---|---|---|',
             f'| bridged | Bridge/ (proof goes through Mathlib) | {nb} |',
             f'| bridged-reference | Bridge/ (Mathlib proof kept only as a cross-check of a native theorem) | {nr} |',
             f'| native | Bridge/ (no axioms) | {nn} |',
             f'| of which converted bridged -> native | Bridge/ | {nc} |',
             f'| native | chain/ (copies of the chain modules used here) | {chain_native} |']
    if chain_ax:
        lines.append(f'| (error) | chain/ theorems with axioms | {chain_ax} |')
    lines += ['', '| file | theorem | tag | axioms |', '|---|---|---|---|']
    lines += [f'| {f} | `{n}` | {t} | {a or "none"} |' for f, n, t, a in rows]
    lines.append('<!-- /COUNTS -->')
    p = os.path.join(ROOT, 'BRIDGE_STATUS.md')
    s = open(p, encoding='utf-8').read()
    s = re.sub(r'<!-- COUNTS.*?<!-- /COUNTS -->', '\n'.join(lines), s, flags=re.S)
    open(p, 'w', encoding='utf-8').write(s)
    print(f'bridged {nb}, bridged-reference {nr}, native {nn} (converted {nc}) (Bridge/), native {chain_native} (chain/)')
    for b in bad:
        print('MISMATCH', b)
    sys.exit(1 if bad or chain_ax else 0)


if __name__ == '__main__':
    main()
