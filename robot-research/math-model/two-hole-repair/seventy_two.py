"""Replay 107e with a C++20 compiler and standard Python, no optimisation flags on Python."""
from fractions import Fraction
from math import factorial
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
FRAME = HERE.parent / "frame-cover"
sys.path.insert(0, str(FRAME))
import two_holes


def trigonometry():
    # The same rational bounds as 062d, now in sixteenths through 80 degrees.
    old = list(two_holes.tangents())
    pi = Fraction(3141592653589793, 10**15)
    assert 3819718 * (pi + Fraction(1, 10**15)) < 12*10**6
    trig = two_holes.trig
    out = []
    for j in range(1281):
        x = pi*j/2880
        y = (pi+Fraction(1, 10**15))*j/2880
        assert y*y < 2 and trig(y, 0) > 0
        a = trig(x, 1)/(trig(x, 0)+x**24/factorial(24))
        b = (trig(y, 1)+y**25/factorial(25))/trig(y, 0)
        out.append((int(a*2**26), -int(-(b*2**26)//1)))
    assert out[:961:2] == old
    # In a clash the smaller score has p below .415.
    assert 415**2+910**2 > 1000**2
    assert 2*1000**2+415**2 < 1500**2
    for q, angle in [(970, 19), (910, 20)]:
        assert (2*415**2*1000**2+(1000**2-q*910)**2)*2**52 < (
            out[16*angle][0]*q*1910)**2
    for p, q in [(46, 97), (45, 91)]:
        assert ((100-q)**2 + 2*p*p)*2**52 < (out[16*19][0]*(100+q))**2
    assert 150**2*2**52 < (out[16*19][0]*5*191//2)**2
    return "".join(f"{a} {b}\n" for a, b in out)


def count():
    checks = []
    for h in range(31):
        for p in range(31-h):
            k = p+h
            bound = (11*k*k+469*k-250)//312 if k >= 8 else k*(k-1)//2
            for d in range(2*(30-k)+1):
                x = 24+d-p-2*h
                if x < 0 or x > 23*h:
                    continue
                m = max(0, 4*p+6*h+x-2*bound)
                z = max([0] + [6*h+x-(h*(h-1)//2+k*j*(j+1)//2)//j
                               for j in (1, 2, 3)])
                value = 1473*(30-k)+1817*p+639*h+2000*d+107*m+534*z
                checks.append((value, p, h, x, d, m, z))
    print("Minimum (saving, p, h, X, D, M, Z)", min(checks))
    assert min(checks) == (45986, 12, 6, 0, 0, 10, 3)
    mean = 3045906461448 - min(checks)[0]*10**6
    assert mean < 3*10**12
    print("Mean upper bound in trillionths", mean)


def main():
    scratch = Path.home() / "tmp"
    scratch.mkdir(exist_ok=True)
    os.environ.update(TMPDIR=str(scratch), TMP=str(scratch), TEMP=str(scratch))
    data = trigonometry()
    with tempfile.TemporaryDirectory(dir=scratch) as dest:
        work = Path(dest)
        for file in [FRAME / "loss_arcs.cpp", FRAME / "relabel.cpp",
                     HERE / "transfer_probabilities.cpp", HERE / "gap_prices.cpp"]:
            sp.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3",
                    file, "-o", work / file.stem], check=True)

        def table(name, *args, input_text=""):
            path = work / (name+".data")
            with path.open("w") as f:
                sp.run(args, stdout=f, text=True, input=input_text, check=True)
            return path

        files = [table("arcs", work / "loss_arcs", "11"),
                 table("curve", work / "relabel", "12", "--table")]
        for task in ["pairs", "close", "leaf", "tiny"]:
            files.append(table(task, work / "transfer_probabilities", task,
                               input_text=data))
        sp.run([work / "gap_prices", *files], check=True)
    count()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
