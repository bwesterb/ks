#!/usr/bin/env python3
"""final.py RUNDIR [--remote=DIR --source=HASH[,HASH..]]
Says COMPLETE (exit 0) only if
  1 the bundle (solver, checkers, library, scripts, conf.sh, layers.txt) still fits SHA256SUMS, and every record names that bundle;
  2 the layers are one of the two known schemes that cover every number of bases exactly once:
      whole : one layer, arguments "-s S"                       (every structure with N rays; the only scheme chk20 can certify)
      bases : layers B0, B0+1, .., B1-1 with "-m B -s S" (S <= B) and one layer "B1+" with "-s B1 -n", B0 <= ceil(N/3)
              (fewer than ceil(N/3) bases cannot cover N rays)
  3 every part 0..P-1 of every layer has exactly one record, and res/ holds nothing that is not a part of a layer;
  4 every record fits its files (checksums), and everything in it is found again HERE from those files with this program's
    own code: command, final line of this part, structures, candidates = CAND lines (graph6 of N vertices), the checkers'
    verdicts and counts, CHK digests, fingerprint;
  5 all parts of a layer print the same split list (count and digest);
  6 SCERT = ECERT = 1 (solver and enumeration certificates both checked).  Without 6: "COVERED, NOT CERTIFIED", exit 3.
With --remote, parts that other machines did (../mac/server.py) count too: DIR/res/LAYER.I.{rec,err,out}.  They do not name the
bundle, as they ran another build; instead the record must name one of the HASHes (sources of the solver, as worker.py computes
them; print yours with --source=print:SOLVERDIR:COMPATDIR), and command, checksums, final line, counts, candidates, LIB and SPLIT
lines are checked as for the parts done here.  A part done in both places must agree.
With --split=DIR, parts without a record that ../split/hard2.py took apart (DIR/LAYER.I.done) count if splitcheck.py finds them decided: same list of
structures from the solver, every structure in a finished chunk or in cases without a gap.
Anything else: INCOMPLETE, exit 1 (bad records: exit 2).  Writes RUNDIR/candidates.g6 (sorted, with layer and part) and
RUNDIR/open.txt.  Reads the run's files as data only; runs nothing but sha256sum -c (and, with --split, the run's solver to list the structures of those parts)."""
import sys, os, re, hashlib, shlex, subprocess

def sha(b): return hashlib.sha256(b).hexdigest()
KEEP = re.compile(rb'^(FOUR|WORK|FRAME|PICK|ANCHORS|RING|REQ|CHK|n=)')
CAP = 1 << 28

def conf(path):
    c = {}
    for l in open(path):
        m = re.match(r'^([A-Z0-9_]+)=(.*)$', l.rstrip('\n'))
        if m:
            v = shlex.split(m.group(2), comments=True)
            c[m.group(1)] = v[0] if v else ''
    return c

def fingerprint(job, err, out):
    ls = [re.sub(rb' (time|Gcycles)=[0-9.]+', b'', l) for l in err.split(b'\n') if KEEP.match(l)]
    cs = sorted(l for l in out.split(b'\n') if l)
    return sha(b''.join(x + b'\n' for x in [job.encode()] + ls + cs))

def g6ok(s, n):
    return len(s) == 1 + (n * (n - 1) // 2 + 5) // 6 and s[0] == n + 63 and all(63 <= c <= 126 for c in s)

def num(line, key):
    m = re.search(r'(?:^| )' + re.escape(key) + r'=([0-9a-f]+)(?: |$)', line)
    return m.group(1) if m else None

def scheme(layers, N):
    if len(layers) == 1 and re.fullmatch(r'-s \d+', layers[0][2]): return 'whole', None
    ex = {}; plus = None
    for name, P, a, _ in layers:
        m = re.fullmatch(r'-m (\d+) -s (\d+)', a)
        if m and name == m.group(1) and int(m.group(2)) <= int(m.group(1)) and int(name) not in ex: ex[int(name)] = 1; continue
        m = re.fullmatch(r'-s (\d+) -n', a)
        if m and name == m.group(1) + '+' and plus is None: plus = int(m.group(1)); continue
        return None, 'layer %s: arguments "%s" fit no scheme' % (name, a)
    if plus is None: return None, 'no layer "B+"'
    lo = min(ex) if ex else plus
    if sorted(ex) != list(range(lo, plus)): return None, 'layers %s and %d+ leave a gap' % (sorted(ex), plus)
    if lo > (N + 2) // 3: return None, 'lowest layer %d is above ceil(N/3) = %d' % (lo, (N + 2) // 3)
    return 'bases', None

def check(c, R, sums, name, P, a, i, ex=''):
    r = os.path.join(R, 'res', '%s.%d' % (name, i))
    try:
        fs = {}
        for e in ('rec', 'err', 'out', 'schk', 'echk'):
            if os.path.islink(r + '.' + e) or os.path.getsize(r + '.' + e) > CAP: return None, 'link or too large'
            fs[e] = open(r + '.' + e, 'rb').read()
    except OSError: return None, 'files incomplete'
    rec = {}
    for l in fs['rec'].decode('ascii', 'replace').split('\n'):
        if '=' in l:
            k, v = l.split('=', 1)
            if k in rec: return None, 'record: key twice'
            rec[k] = v
    if rec.get('end') != '1' or not fs['rec'].endswith(b'end=1\n'): return None, 'record cut'
    if (rec.get('layer'), rec.get('part'), rec.get('parts')) != (name, str(i), str(P)): return None, 'record of another job'
    if rec.get('sums') != sums: return None, 'bundle checksum'
    for e in ('err', 'out', 'schk', 'echk'):
        if rec.get(e) != sha(fs[e]): return None, 'file checksum (%s)' % e
    N = int(c['N'])
    cmd = '%s %s %s -l %s %s -p %d/%d' % (c['SOLVER'], c['N'], c['OPT'] + (' ' + ex if ex else ''), c['LIB'], a, i, P)
    if rec.get('cmd') != cmd: return None, 'command'
    S, E = c.get('SCERT') == '1', c.get('ECERT') == '1'
    if not S and rec.get('rc') != '0/-/%s' % ('0' if E else '-'): return None, 'exit codes ' + str(rec.get('rc'))
    err = fs['err']; lines = err.decode('ascii', 'replace').rstrip('\n').split('\n'); last = lines[-1]
    if not err.endswith(b'\n') or not last.startswith('n=%d part=%d/%d ' % (N, i, P)): return None, 'final line'
    if b'TERMINATED' in err: return None, 'terminated'
    st, cd = num(last, 'structures'), num(last, 'candidates')
    if st is None or cd is None or not st.isdigit() or not cd.isdigit(): return None, 'final line'
    out = fs['out']; cs = [l for l in out.split(b'\n') if l]
    if len(cs) != int(cd) or out.count(b'\n') != len(cs): return None, 'candidate count'
    if not all(l.startswith(b'CAND ') and g6ok(l[5:], N) for l in cs): return None, 'candidate line'
    if rec.get('structures') != st or rec.get('candidates') != cd: return None, 'record counts'
    chk = [l for l in lines if l.startswith('CHK ')]
    keys = ('s', 'splitnodes', 'splitdigest', 'leaves', 'leafdigest')
    if c.get('CHKLINE') == '1' or E:
        if len(chk) != 1 or any(num(chk[0], k) is None for k in keys): return None, 'CHK line'
    if S:
        tx = fs['schk'].decode('ascii', 'replace').split('\n')
        l = [x for x in tx if x.startswith('CHECK ')]
        if len(l) != 1: return None, 'solver checker: no verdict'
        if (num(l[0], 'structures'), num(l[0], 'good'), num(l[0], 'bad'), num(l[0], 'unfinished')) != (st, st, '0', '0'):
            return None, 'solver checker: counts'
        if len(chk) != 1 or num(l[0], 'leafdigest') is None or (num(l[0], 'leaves'), num(l[0], 'leafdigest')) != (num(chk[0], 'leaves'), num(chk[0], 'leafdigest')) or num(l[0], 'leaves') != st:
            return None, 'solver checker read other leaves than the solver searched'
        m = re.search(r' with-candidates=\d+ \((\d+) clauses\)', l[0])
        if not m or m.group(1) != cd or sum(x.startswith('CANDIDATE ') for x in tx) != int(cd): return None, 'solver checker: other candidates than the solver printed'
        if rec.get('rc') != '0/%s/%s' % ('10' if int(cd) else '0', '0' if E else '-'): return None, 'exit codes ' + str(rec.get('rc'))
    elif fs['schk']: return None, 'schk not empty'
    if E:
        l = [x for x in fs['echk'].decode('ascii', 'replace').split('\n') if x.startswith('ACCEPTED ')]
        if len(l) != 1: return None, 'enumeration checker: no verdict'
        if 'part=%d/%d ' % (i, P) not in l[0] or ('n=%d ' % N) not in l[0]: return None, 'enumeration checker: other part'
        if any(num(l[0], k) != num(chk[0], k) for k in keys): return None, 'enumeration checker lists other leaves'
        if num(l[0], 'leaves') != st: return None, 'enumeration checker: leaves != structures'
        if 'graphs_used=' not in l[0]: return None, 'enumeration checker: no library'
        if num(l[0], 's') != a.split()[1]: return None, 'enumeration checker: other split depth'
    elif fs['echk']: return None, 'echk not empty'
    if fingerprint('%s %d %d | %s' % (name, i, P, cmd[len(c['SOLVER']) + 1:]), err, out) != rec.get('fp'): return None, 'fingerprint'
    hl = {k: [x for x in lines if x.startswith(k + ' ')] for k in ('LIB', 'SPLIT')}       # lines of the hardened solver (V8)
    if c.get('HARDENED') == '1' and any(len(v) != 1 for v in hl.values()): return None, 'no LIB or SPLIT line (hardened solver expected)'
    if any(len(v) > 1 for v in hl.values()): return None, 'LIB or SPLIT line twice'
    split = (num(chk[0], 's'), num(chk[0], 'splitnodes'), num(chk[0], 'splitdigest')) if chk else None
    return dict(st=int(st), cands=cs, split=split, lib=hl['LIB'][0] if hl['LIB'] else None, hsplit=hl['SPLIT'][0] if hl['SPLIT'] else None, cpu=rec.get('cpu', ''), wall=rec.get('wall', '0'), rung=rec.get('rung', '?')), 'ok'

def srchash(dirs):
    return sha(b''.join(open(os.path.join(d, f), 'rb').read() for d in dirs for f in sorted(os.listdir(d)) if f.endswith(('.h', '.cpp'))))

def check_remote(c, D, hashes, name, P, a, i, ex):
    """a part done by another machine"""
    r = os.path.join(D, 'res', '%s.%d' % (name, i)); fs = {}
    try:
        for e in ('rec', 'err', 'out'):
            if os.path.islink(r + '.' + e) or os.path.getsize(r + '.' + e) > CAP: return None, 'link or too large'
            fs[e] = open(r + '.' + e, 'rb').read()
    except OSError: return None, 'files incomplete'
    rec = {}
    for l in fs['rec'].decode('ascii', 'replace').split('\n'):
        if '=' in l:
            k, v = l.split('=', 1)
            if k in rec: return None, 'record: key twice'
            rec[k] = v
    if rec.get('end') != '1' or not fs['rec'].endswith(b'end=1\n'): return None, 'record cut'
    if (rec.get('layer'), rec.get('part'), rec.get('parts'), rec.get('rc')) != (name, str(i), str(P), '0'): return None, 'record of another job'
    if rec.get('source') not in hashes: return None, 'solver built from other sources'
    for e in ('err', 'out'):
        if rec.get(e) != sha(fs[e]): return None, 'file checksum (%s)' % e
    N = int(c['N'])
    if rec.get('cmd') != '%s %s -l LIBRARY %s -p %d/%d' % (c['N'], c['OPT'] + (' ' + ex if ex else ''), a, i, P): return None, 'command'
    err = fs['err']; lines = err.decode('ascii', 'replace').rstrip('\n').split('\n'); last = lines[-1]
    if not err.endswith(b'\n') or not last.startswith('n=%d part=%d/%d ' % (N, i, P)) or b'TERMINATED' in err: return None, 'final line'
    st, cd = num(last, 'structures'), num(last, 'candidates'); out = fs['out']; cs = [l for l in out.split(b'\n') if l]
    if not (st and cd and st.isdigit() and cd.isdigit()) or num(last, 'hard') != '0': return None, 'final line'
    if len(cs) != int(cd) or out.count(b'\n') != len(cs) or not all(l.startswith(b'CAND ') and g6ok(l[5:], N) for l in cs): return None, 'candidates'
    if rec.get('structures') != st or rec.get('candidates') != cd: return None, 'record counts'
    hl = {k: [x for x in lines if x.startswith(k + ' ')] for k in ('LIB', 'SPLIT')}
    if any(len(v) != 1 for v in hl.values()): return None, 'LIB or SPLIT line'
    return dict(st=int(st), cands=cs, split=None, lib=hl['LIB'][0], hsplit=hl['SPLIT'][0]), 'ok'

def main():
    o = dict(x[2:].split('=', 1) for x in sys.argv[1:] if x.startswith('--') and '=' in x); D = o.get('remote'); hashes = o.get('source', '').split(',')
    if o.get('source', '').startswith('print:'): print(srchash(o['source'][6:].split(':'))); return 0
    if D and not all(re.fullmatch('[0-9a-f]{64}', h) for h in hashes): print('--remote needs --source=HASH'); return 1
    if D and any(x in ('1',) for x in (conf(os.path.join(sys.argv[1], 'conf.sh')).get(k) for k in ('SCERT', 'ECERT'))): print('REJECT certified run with parts from other machines'); return 2
    SP = {}
    if o.get('split'):
        import splitcheck
        from concurrent.futures import ThreadPoolExecutor
        R0 = [x for x in sys.argv[1:] if not x.startswith('--')][0]; todo = [f[:-5] for f in sorted(os.listdir(o['split'])) if re.fullmatch(r'[0-9+]+\.\d+\.done', f)]
        with ThreadPoolExecutor(5) as ex: SP = dict(zip(todo, ex.map(lambda p: splitcheck.check(R0, o['split'], p), todo)))
    a = [x for x in sys.argv[1:] if not x.startswith('--')]
    if len(a) != 1: print(__doc__); return 1
    R = os.path.abspath(a[0]); bad = 0; opened = []
    c = conf(os.path.join(R, 'conf.sh')); N = int(c['N'])
    if subprocess.run(['sha256sum', '-c', '--status', 'SHA256SUMS'], cwd=R).returncode:
        print('REJECT the bundle does not fit SHA256SUMS'); bad += 1
    sums = sha(open(os.path.join(R, 'SHA256SUMS'), 'rb').read())
    listed = open(os.path.join(R, 'SHA256SUMS')).read()
    for k in ('SOLVER', 'LIB') + (('SCHK',) if c.get('SCERT') == '1' else ()) + (('ECHK',) if c.get('ECERT') == '1' else ()):
        if not c.get(k) or ('  ' + c[k] + '\n') not in listed: print('REJECT %s is not in SHA256SUMS' % k); bad += 1
    for k in ('conf.sh', 'layers.txt'):
        if ('  ' + os.path.join(R, k) + '\n') not in listed: print('REJECT %s is not in SHA256SUMS' % k); bad += 1
    layers = []
    for l in open(os.path.join(R, 'layers.txt')):
        w = l.split()
        if not w: continue
        if len(w) < 3 or not re.fullmatch(r'[0-9a-z+]+', w[0]) or not w[1].isdigit() or int(w[1]) < 1 or w[0] in [x[0] for x in layers]:
            print('REJECT layers.txt:', l.strip()); return 2
        rest = ' '.join(w[2:]); sa, _, ex = rest.partition(' | ')
        layers.append((w[0], int(w[1]), sa, ex))
    sch, why = scheme(layers, N)
    if sch is None: print('REJECT scheme:', why); bad += 1
    cert = c.get('SCERT') == '1' or c.get('ECERT') == '1'
    if cert and sch != 'whole' and sch is not None: print('REJECT certificates need the scheme "whole": the checkers do not know -m and -n'); bad += 1
    allopt = c['OPT'].split() + [x for l in layers for x in l[3].split()]
    always = [x for x in allopt if x in ('-m', '-n', '-f', '-e', '-p', '-s', '-l', '-cert', '-certpre', '-a', '-A', '-d')]
    if always: print('REJECT options hold %s (these belong to the layers or change what is searched)' % ' '.join(always)); bad += 1
    if any(x == '-chk' for l in layers for x in l[3].split()): print('REJECT -chk in the options of one layer: parts with and without -chk hold other structures; put it into OPT'); bad += 1
    forbidden = [] if not cert else [x for x in allopt if x in ('-m', '-n', '-f', '-e', '-w', '-p', '-s', '-l', '-cert', '-certpre', '-a', '-A', '-B', '-E', '-K', '-d', '-req', '-reqf', '-W')]
    if forbidden: print('REJECT OPT holds %s (without a certificate)' % ' '.join(forbidden)); bad += 1
    if cert and '-chk' not in allopt: print('REJECT certified run without -chk'); bad += 1
    want = set('%s.%d' % (n, i) for n, P, _, _ in layers for i in range(P))
    for fn in sorted(os.listdir(os.path.join(R, 'res'))):
        m = re.fullmatch(r'(.+)\.(rec|err|out|schk|echk|tries)', fn)
        if fn == 'BAD': print('NOTE res/BAD: job.sh was called with jobs that do not exist'); continue
        if fn == 'CANDIDATES-OF-FAILED-TRIES': print('NOTE res/%s: candidates printed by tries that were stopped; the parts themselves are run again' % fn); continue
        if not m or m.group(1) not in want: print('REJECT res/%s belongs to no part of a layer' % fn); bad += 1
    libs = {}
    nlim = len(c['LIMITS'].split()) + len(c.get('HARDLIMITS', '').split()); nord = len(c['LIMITS'].split()); maxfail = int(c.get('MAXFAIL', '3')); cands = []; total = 0
    print('run %s  n=%d  scheme=%s  bundle=%s  solver-cert=%s enum-cert=%s hardened=%s' % (R, N, sch, sums[:16], c.get('SCERT', '0'), c.get('ECERT', '0'), c.get('HARDENED', '0')))
    for name, P, ar, ex in layers:
        apart = 0; away = 0; both = 0; acc = 0; st = 0; nc = 0; splits = {}; hs = {}; rej = 0; hard = 0; broken = 0; op = 0
        for i in range(P):
            r = os.path.join(R, 'res', '%s.%d' % (name, i)); there = None
            if D and os.path.exists(os.path.join(D, 'res', '%s.%d.rec' % (name, i))):
                there, why = check_remote(c, D, hashes, name, P, ar, i, ex)
                if there is None: print('REJECT %s %d (other machine): %s' % (name, i, why)); rej += 1; continue
            if there is None and not os.path.exists(r + '.rec') and '%s.%d' % (name, i) in SP:
                res, why = SP['%s.%d' % (name, i)]
                if res is None: print('REJECT %s %d (taken apart): %s' % (name, i, why)); rej += 1; continue
                apart += 1; acc += 1; st += res['st']; nc += len(res['cands']); cands += [(l[5:], name, i) for l in res['cands']]; continue
            if there is None and not os.path.exists(r + '.rec'):
                tr = open(r + '.tries', errors='replace').read() if os.path.exists(r + '.tries') else ''
                to, fl = tr.count('result=timeout'), tr.count('result=fail')
                kind = 'BROKEN' if fl >= maxfail else 'HARD-GIVEN-UP' if to >= nlim else 'HARD' if to >= nord else 'OPEN'
                hard += kind.startswith('HARD'); broken += kind == 'BROKEN'; op += kind == 'OPEN'
                opened.append('%s %s %d timeouts=%d failures=%d %s' % (kind, name, i, to, fl, tr.strip().split('\n')[-1][:150] if tr else ''))
                continue
            if there is not None and not os.path.exists(r + '.rec'): res = there; away += 1
            else:
                res, why = check(c, R, sums, name, P, ar, i, ex)
                if res is None: print('REJECT %s %d: %s' % (name, i, why)); rej += 1; continue
                if there is not None:
                    both += 1
                    if (res['st'], sorted(res['cands']), res['lib'], res['hsplit']) != (there['st'], sorted(there['cands']), there['lib'], there['hsplit']): print('REJECT %s %d: done twice with different results' % (name, i)); rej += 1; continue
            acc += 1; st += res['st']; nc += len(res['cands'])
            cands += [(l[5:].decode(), name, i) for l in res['cands']]
            if res['split']: splits.setdefault(res['split'], []).append(i)
            libs.setdefault(res['lib'], []).append('%s.%d' % (name, i)); hs.setdefault(res['hsplit'], []).append(i)
        if len(splits) > 1:
            print('REJECT layer %s: the parts do not print the same split list: %s' % (name, ' | '.join('%s in %d parts (e.g. %d)' % (k, len(v), v[0]) for k, v in splits.items()))); rej += 1
        if len(hs) > 1:
            print('REJECT layer %s: the parts print different SPLIT lines: %s' % (name, ' | '.join('%s in %d parts (e.g. %d)' % (k, len(v), v[0]) for k, v in hs.items()))); rej += 1
        bad += rej; total += st
        if away or both: print('layer %s: %d of the accepted parts were done by other machines, %d more in both places' % (name, away, both))
        if apart: print('layer %s: %d of the accepted parts were taken apart, case by case' % (name, apart))
        print('layer %-4s args "%s"%s: parts %d, accepted %d, open %d, hard %d, broken %d, rejected %d; structures %d, candidates %d%s' %
              (name, ar, (' + "%s"' % ex) if ex else '', P, acc, op, hard, broken, rej, st, nc, '; split ' + '/'.join(next(iter(splits))) if len(splits) == 1 else ''))
    if len(libs) > 1:
        print('REJECT the parts read different libraries: %s' % ' | '.join('%s in %d parts (e.g. %s)' % (k, len(v), v[0]) for k, v in libs.items())); bad += 1
    elif libs and None not in libs: print('library as read by every part: %s' % next(iter(libs)))
    with open(os.path.join(R, 'candidates.g6.tmp'), 'w') as f:
        for g, n, i in sorted(cands): f.write('%s %s %d\n' % (g, n, i))
    os.replace(os.path.join(R, 'candidates.g6.tmp'), os.path.join(R, 'candidates.g6'))
    with open(os.path.join(R, 'open.txt.tmp'), 'w') as f:
        for l in opened: f.write(l + '\n')
    os.replace(os.path.join(R, 'open.txt.tmp'), os.path.join(R, 'open.txt'))
    print('structures %d, candidates %d (%d different) -> candidates.g6; not finished %d -> open.txt' % (total, len(cands), len(set(g for g, _, _ in cands)), len(opened)))
    if bad: print('INCOMPLETE: %d rejections' % bad); return 2
    if opened: print('INCOMPLETE: %d parts without a record' % len(opened)); return 1
    once = 'every part of every layer exactly once (scheme %s: %s)' % (sch, 'all numbers of bases in one layer' if sch == 'whole' else 'bases ' + ', '.join(l[0] for l in layers))
    if c.get('SCERT') == '1' and c.get('ECERT') == '1':
        print('COMPLETE, CERTIFIED: %s, all certificates accepted' % once); return 0
    if not cert and c.get('HARDENED') == '1':
        print('COMPLETE, PLAIN RUN WITHOUT CERTIFICATES: %s; exit codes, counts, LIB and SPLIT lines, checksums agree%s' % (once, '; %d parts were taken apart (splitcheck.py)' % len(SP) if SP else '')); return 0
    print('COVERED, WEAK GUARDS: %s; solver-cert=%s enum-cert=%s hardened=%s' % (once, c.get('SCERT', '0'), c.get('ECERT', '0'), c.get('HARDENED', '0'))); return 3
sys.exit(main())
