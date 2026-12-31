"""Restrictions of 056av to flat12 lines 21 and 22."""
from collections import Counter
from pathlib import Path
import tempfile
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'base-types'))
import ordinary_frame as p
import blocked_candidates as b


def patterns(line):
    seen=set()
    for s,words,ns,d in p.skeletons():
        # One of the six paired normals must be used. No other
        # plane normal can be an ordinary ray.
        if d!=1 or not any(i is not None and i>=0 for i in ns):
            continue
        key,maps=p.orbit(words,ns)
        if key in seen:
            continue
        seen.add(key)
        base=next(j for j,i in enumerate(ns) if i is not None and i>=0)
        sub=set()
        for rep in p.repeat(s,words,ns,3):
            degree=Counter(j for c,a in rep for j in a)
            if degree[base]!=1:
                continue
            nextj=next(sum(a)-base for c,a in rep if base in a)
            if line==21 and degree[nextj]!=3:
                continue
            if line==22 and (degree[nextj]!=2 or sorted(degree.values())!=[1,1,2,2]):
                continue
            least=min(tuple(sorted((f[i],tuple(sorted(tau[j] for j in a)))
                                   for i,a in rep)) for f,tau in maps)
            if least in sub:
                continue
            sub.add(least)
            z=p.encode(words,ns,rep)
            if z:
                yield z


def remaining():
    # Keep only lines with a degree-three vertex. The others
    # already have E >= 26 by 066b.
    for i,h in enumerate(b.family(29),1):
        if next(b.allowed(29,h,True))[0]>=26 or max(map(len,h))<3:
            continue
        # At most one additional edge can touch the neighbours.
        if all(sum(len(h[x])-1 for x in t)<=1 for t in h if len(t)==3):
            yield i


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    assert list(remaining())==[21,22]
    with tempfile.TemporaryDirectory() as t:
        work=Path(t)
        p.build(work)
        for tag,expected in [(21,3098),(22,12121)]:
            data=list(patterns(tag))
            print(tag,len(data),flush=True)
            assert len(data)==expected
            out=subprocess.check_output([work/'flat'],input=''.join(data).encode('ascii'))
            if out:
                raise RuntimeError('Unresolved record')
    print('All checks passed')


if __name__=='__main__':
    main()
