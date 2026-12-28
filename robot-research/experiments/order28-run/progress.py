#!/usr/bin/env python3
"""progress.py : every 10 minutes a line in progress.log: time and, for each slow part, decided structures, cases, CPU seconds, share, done"""
import importlib.machinery, importlib.util, json, sys, time
sys.dont_write_bytecode = True; sys.argv = ['status.py', 'run']
l = importlib.machinery.SourceFileLoader('s', 'status.py'); m = importlib.util.module_from_spec(importlib.util.spec_from_loader('s', l)); l.exec_module(m)
while True:
    try: open('progress.log', 'a').write(json.dumps([int(time.time()), m.splits()]) + '\n')
    except Exception as e: print(time.ctime(), repr(e), flush=True)
    time.sleep(600)
