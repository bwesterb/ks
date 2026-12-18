#!/usr/bin/env python3
"""assemble.py : provenance of every entry of lib/shared.txt.
  embed      : embed.check (z3, embed.py encoding) returned unsat on exactly this graph when it was created
               (oracle logs runs*/*.oracle, cover logs emb/*.how) or in a verify_lib.py pass (also relabellings)
  libx       : the 14 obstructions of the colleague (emb/libx.txt; embed.py -m output)
  lazy       : only lazy.find (z3 on a subsystem of necessary conditions)
Writes lib/libE.txt (embed + libx), lib/libE_lazyonly.txt, lib/libE.how."""
import glob
how = {}
for l in open('emb/libx.txt'):
    if l.strip(): how[l.strip()] = 'libx'
for fn in glob.glob('runs*/*.oracle'):
    for l in open(fn):
        if l.startswith('UNEMB embed') and '|' in l: how.setdefault(l.split('|')[1].strip(), 'embed')
for fn in glob.glob('emb/*.how'):
    for l in open(fn):
        k, o = l.strip().split(' ', 1)
        if k.startswith('embed'): how.setdefault(o, 'embed')
for fn in glob.glob('lib/verified*.txt') + glob.glob('emb/*.post'):
    for l in open(fn):
        if l.startswith('UNEMB-relabel'): how.setdefault(l.split('|')[0].split(' ', 1)[1].strip(), 'embed-relabel')
        elif l.startswith('UNEMB embed') and '|' in l: how.setdefault(l.split('|')[1].strip(), 'embed')
        elif l.startswith('UNEMB ') and '|' not in l: how.setdefault(l.split(' ', 1)[1].strip(), 'embed')
lib = list(dict.fromkeys(l.strip() for l in open('lib/shared.txt') if l.strip()))
cnt = {}
with open('lib/libE.txt', 'w') as a, open('lib/libE_lazyonly.txt', 'w') as b, open('lib/libE.how', 'w') as c:
    for o in lib:
        h = how.get(o, 'lazy'); cnt[h] = cnt.get(h, 0) + 1
        (b if h == 'lazy' else a).write(o + '\n'); c.write('%s %s\n' % (h, o))
print(len(lib), cnt)
