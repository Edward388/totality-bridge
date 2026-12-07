#!/usr/bin/env python3
"""Count bridged / native theorems and check the tags.

Runs `lake env lean` on every Bridge/*.lean file and every chain/ file it uses, reads the
`#print axioms` lines, and compares them with the docstring tag of each Bridge theorem:
  [native]   must print "does not depend on any axioms"
  [bridged]  must depend on axioms (Mathlib's proofs)
  [bridged-reference]  depends on axioms; a Mathlib proof kept only to cross-check a native theorem
  (a [native] docstring containing "Formerly bridged" counts as converted bridged -> native)
Each [bridged] theorem is then split by the source of its axioms: tools/statement_axioms_head.lean
(`#statement_axioms T`) collects the axioms of the constants in T's statement alone. If they are not
empty, T inherits them from the definitions it mentions and no proof can remove them: "axioms from Mathlib's definitions"
if one of those constants is Mathlib's (ℝ, ℂ, CauSeq, ...), else "axioms from Lean core definitions"
(Lean core's ℚ instances, Init.*). If they are empty, the axioms come
from T's proof only: "can be made native" (a native target), except the principles C themselves.
Writes the two head paragraphs (HEAD markers, top of BRIDGE_STATUS.md and README.md) and the counts,
the split and the list of native targets (COUNTS markers). Exit code 1 on a mismatch.
"""
import os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HEAD = """Both, not one. The chain fixes no logical principle at its base. Excluded middle, choice and the rest enter as hypotheses ("C → X"), each with its derivation listed in AXIOM_SOURCES. Constructive work uses the chain as it is; classical work supplies the principles it needs. Contributions of both kinds are accepted and recorded as such.

Why some bridged theorems stay bridged. The chain's rationals (LibRat.Q), reals (realQ, rational Cauchy sequences) and complex numbers (complexQ) are built and used with no axioms. Mathlib (and, for some rational-number operations, Lean's core library) builds ℚ, ℝ and ℂ on Lean's standard axioms (propext, Classical.choice, Quot.sound). A correspondence theorem mentions both sides, so it inherits those axioms from these definitions, however it is proved. Such theorems are marked "axioms from Mathlib's definitions" or "axioms from Lean core definitions"; every theorem whose statement stays on the chain's side can be made native."""
FROM_DEFS = "axioms from Mathlib's definitions"
FROM_CORE = "axioms from Lean core definitions"
CAN_NATIVE = 'can be made native'
# theorems that are the principles C themselves (their statement is the hypothesis C; Lean's axioms by construction)
PRINCIPLES = {'Bridge.classical3'}
SA = re.compile(r"statement-axioms (\S+): \[(.*?)\] from \[(.*?)\]")


def put_head(path, title_line):
    s = open(path, encoding='utf-8').read()
    block = '<!-- HEAD (tools/status.py) -->\n' + HEAD + '\n<!-- /HEAD -->'
    if '<!-- HEAD' in s:
        s = re.sub(r'<!-- HEAD.*?<!-- /HEAD -->', lambda m: block, s, flags=re.S)
    else:
        assert s.startswith(title_line), path
        s = title_line + '\n\n' + block + '\n' + s[len(title_line):]
    open(path, 'w', encoding='utf-8').write(s)


def statement_axioms(names):
    """Axioms of the constants in each theorem's statement, and those constants (with modules)."""
    if not names:
        return {}
    os.makedirs(os.path.join(ROOT, '.lake', 'tmp'), exist_ok=True)
    f = os.path.join('.lake', 'tmp', 'StatementAxioms.lean')
    head = open(os.path.join(ROOT, 'tools', 'statement_axioms_head.lean'), encoding='utf-8').read()
    open(os.path.join(ROOT, f), 'w', encoding='utf-8').write(
        head + ''.join(f'#statement_axioms {n}\n' for n in names))
    env = dict(os.environ, LEAN_NUM_THREADS=os.environ.get('LEAN_NUM_THREADS', '2'))
    out = subprocess.run(['lake', 'env', 'lean', f], cwd=ROOT, env=env, capture_output=True, text=True)
    if out.returncode != 0:
        sys.exit(f'{f}: lean failed\n{out.stdout}{out.stderr}')
    res = {}
    for m in SA.finditer(out.stdout):
        ax = [a.strip() for a in m.group(2).split(',') if a.strip()]
        src = [c.strip() for c in m.group(3).split(',') if c.strip()]
        res[m.group(1)] = (ax, src)
    missing = [n for n in names if n not in res]
    if missing:
        sys.exit('no statement-axioms line for ' + ', '.join(missing))
    return res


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
    sa = statement_axioms([n for f, n, t, a in rows if t == 'bridged'])
    split = {}
    for n, (ax, src) in sa.items():
        if ax:
            # Mathlib if any statement constant with axioms is Mathlib's, else Lean core (Init.*)
            mods = [c.split('@', 1)[1] for c in src if '@' in c]
            split[n] = FROM_DEFS if any(m.startswith('Mathlib') for m in mods) else FROM_CORE
        else:
            split[n] = 'principle C itself' if n in PRINCIPLES else CAN_NATIVE
    n_defs = sum(1 for v in split.values() if v == FROM_DEFS)
    n_core = sum(1 for v in split.values() if v == FROM_CORE)
    n_can = sum(1 for v in split.values() if v == CAN_NATIVE)
    n_pr = sum(1 for v in split.values() if v == 'principle C itself')
    lines = ['<!-- COUNTS (tools/status.py) -->',
             '| kind | where | theorems |', '|---|---|---|',
             f'| bridged | Bridge/ (proof goes through Mathlib) | {nb} |',
             f'| of which: {FROM_DEFS} | Bridge/ (the statement mentions Mathlib definitions built with axioms) | {n_defs} |',
             f'| of which: {FROM_CORE} | Bridge/ (the statement mentions Lean core (Init.*) definitions of ℚ built with axioms) | {n_core} |',
             f'| of which: {CAN_NATIVE} | Bridge/ (statement axiom-free; the axioms come from the proof) | {n_can} |',
             f'| of which: the principles C themselves | Bridge/ (`classical3`: Lean\'s axioms give C by construction) | {n_pr} |',
             f'| bridged-reference | Bridge/ (Mathlib proof kept only as a cross-check of a native theorem) | {nr} |',
             f'| native | Bridge/ (no axioms) | {nn} |',
             f'| of which converted bridged -> native | Bridge/ | {nc} |',
             f'| native | chain/ (copies of the chain modules used here) | {chain_native} |']
    if chain_ax:
        lines.append(f'| (error) | chain/ theorems with axioms | {chain_ax} |')
    lines += ['', '### Native targets (' + CAN_NATIVE + ')', '']
    cans = [n for f, n, t, a in rows if split.get(n) == CAN_NATIVE]
    lines += [f'- `{n}`' for n in cans] if cans else ['- none: every bridged theorem whose statement stays on the chain\'s side has been made native.']
    lines += ['', '### Where the axioms of the bridged theorems come from', '',
              'Constants of the statement that carry axioms (module in brackets; `Init.*` is Lean core, `Mathlib.*` Mathlib):', '',
              '| theorem | split | statement axioms | from (constant [module]) |', '|---|---|---|---|']
    for f, n, t, a in rows:
        if n in sa:
            ax, src = sa[n]
            srcs = ', '.join('`%s` [%s]' % tuple(c.split('@', 1)) if '@' in c else c for c in src)
            lines.append(f'| `{n}` | {split[n]} | {", ".join(ax) or "none"} | {srcs or "—"} |')
    lines += ['', '| file | theorem | tag | axioms |', '|---|---|---|---|']
    lines += [f'| {f} | `{n}` | {t + (" (" + split[n] + ")" if n in split else "")} | {a or "none"} |' for f, n, t, a in rows]
    lines.append('<!-- /COUNTS -->')
    p = os.path.join(ROOT, 'BRIDGE_STATUS.md')
    s = open(p, encoding='utf-8').read()
    s = re.sub(r'<!-- COUNTS.*?<!-- /COUNTS -->', '\n'.join(lines), s, flags=re.S)
    open(p, 'w', encoding='utf-8').write(s)
    put_head(p, '# BRIDGE_STATUS')
    put_head(os.path.join(ROOT, 'README.md'), '# Totality-bridge')
    print(f'split of bridged: {FROM_DEFS} {n_defs}, {FROM_CORE} {n_core}, {CAN_NATIVE} {n_can}, principles {n_pr}')
    print(f'bridged {nb}, bridged-reference {nr}, native {nn} (converted {nc}) (Bridge/), native {chain_native} (chain/)')
    for b in bad:
        print('MISMATCH', b)
    sys.exit(1 if bad or chain_ax else 0)


if __name__ == '__main__':
    main()
