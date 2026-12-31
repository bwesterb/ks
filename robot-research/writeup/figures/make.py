#!/usr/bin/env python3
"""Draw the figures of the write-up, the notebook and the README files: python3 make.py [name ...]  ->  ../img/*.svg"""
import importlib, sys, time
PAGES = ['setting', 'lowerbound', 'bases', 'cells', 'arithmetic', 'constructive', 'cost', 'embeddability', 'limits', 'symmetric', 'notebook', 'rules', 'round25', 'round26', 'round27', 'round28', 'round29', 'round30', 'round31', 'round32', 'round33', 'round34', 'round35', 'round36', 'round37', 'round38', 'round39', 'round40', 'round41', 'round42', 'round43', 'indexes']
want = sys.argv[1:]
for p in PAGES:
    try: m = importlib.import_module(p)
    except ModuleNotFoundError as e:
        if e.name != p: raise
        print('no module', p); continue
    for g in m.ALL:
        if not want or p in want or g.__name__ in want:
            t = time.time(); g(); print('%-14s %-16s %.1f s' % (p, g.__name__, time.time() - t), flush=True)
