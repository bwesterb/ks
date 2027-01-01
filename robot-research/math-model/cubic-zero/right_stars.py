"""091o. Four further bases at perpendicular centres."""
from math import isqrt
import os
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent


def table(q=32,precision=64):
    """Integer upper bounds for F(-i), G(-i), with error at most one."""
    assert q>=1 and q&(q-1)==0
    z=1<<precision

    def bracket(i):
        # Enclose z times the q-th root of 2^i.
        power=1<<(precision*q+i)
        s=power
        for _ in range(q.bit_length()-1):
            s=isqrt(s)
        a,b=s,s+int(s**q!=power)
        assert a**q<=power<=b**q
        return a,b

    def scale(u):
        # Floor of q times the base-two log of u/z.
        assert u>0
        return (u**q).bit_length()-1-q*precision

    for i in range(10*q+1):
        a,b=bracket(-i)
        x=scale(z+a)
        assert x==scale(z+b)
        if i:
            a,b=bracket(i)
            y=scale(a-z)
            assert y==scale(b-z)
            g=y+int((b-z)**q!=1<<(y+q*precision))
        else:
            g=0  # unused
        yield -x,g


def run():
    data=''.join(f'{a} {b}\n' for a,b in table())
    with tempfile.TemporaryDirectory() as work:
        exe=Path(work)/'check'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-march=native',
                        '-std=c++20','-I',HERE.parent/'interior',
                        HERE/'right_stars.cpp','-o',exe],check=True)
        subprocess.run([exe],input=data,text=True,check=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run()
