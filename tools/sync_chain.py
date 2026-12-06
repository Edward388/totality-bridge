#!/usr/bin/env python3
"""Copy the chain files that Bridge/ imports (their import closure) into chain/.

Sources: ~/lean/lib_shared (modules lib.X) and ~/lean/totality4/work (root modules
DetChain, FTAChain). The copies are byte-identical; the chain itself never imports Mathlib.
Run after the chain changes; then rebuild.
"""
import os, re, shutil, sys

HOME = os.path.expanduser('~')
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(HOME, 'lean', 'lib_shared')
WORK = os.path.join(HOME, 'lean', 'totality4', 'work')


def src_of(mod):
    if mod.startswith('lib.'):
        return os.path.join(LIB, mod[4:].replace('.', '/') + '.lean')
    return os.path.join(WORK, mod.replace('.', '/') + '.lean')


def imports(path):
    out = []
    for line in open(path, encoding='utf-8'):
        m = re.match(r'import\s+(\S+)', line)
        if m:
            out.append(m.group(1))
    return out


def main():
    todo = []
    for f in sorted(os.listdir(os.path.join(ROOT, 'Bridge'))):
        if f.endswith('.lean'):
            todo += imports(os.path.join(ROOT, 'Bridge', f))
    seen = set()
    while todo:
        m = todo.pop()
        if m in seen or m.startswith(('Mathlib', 'Bridge', 'Lean', 'Init', 'Std')) or m == 'Lean':
            continue
        seen.add(m)
        p = src_of(m)
        if not os.path.exists(p):
            sys.exit('missing chain module ' + m)
        todo += imports(p)
    shutil.rmtree(os.path.join(ROOT, 'chain'), ignore_errors=True)
    for m in sorted(seen):
        dst = os.path.join(ROOT, 'chain', m.replace('.', '/') + '.lean')
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copyfile(src_of(m), dst)
    # keep the Chain library of lakefile.toml in step with the root modules copied
    roots = sorted(m for m in seen if not m.startswith('lib.'))
    lf = os.path.join(ROOT, 'lakefile.toml')
    txt = open(lf, encoding='utf-8').read()
    q = ', '.join('"%s"' % r for r in roots)
    txt = re.sub(r'(name = "Chain"\nsrcDir = "chain"\n)roots = \[[^\]]*\]\nglobs = \[[^\]]*\]',
                 lambda m: m.group(1) + 'roots = [%s]\nglobs = [%s, "lib.+"]' % (q, q), txt)
    open(lf, 'w', encoding='utf-8').write(txt)
    print(len(seen), 'chain modules copied; root modules:', ', '.join(roots))


if __name__ == '__main__':
    main()
