"""107zza. Resolve small neighbour weight at ten bases through 22 available rays."""
from nineteen_geometry import seeds, placements
from three_labels import check


def verify(tag,entry):
    w,A,V,F,Q,zero = entry
    masks = [sum(1<<j for j in v) for v in A]

    def allow(m):
        if m.bit_count() < 2:
            return True
        i,j,*_ = [i for i in range(len(V)) if m>>i&1]
        p = F(V[i],V[j])
        if any(zero(F(p,v)) for v in V):
            return False
        return m == sum(1<<j for j,v in enumerate(V) if not Q(p,v))

    number,heavy,light,free,extra = check(tag,masks,w,None,allow=allow)
    assert heavy == light and extra == 0
    return number,heavy,free


if __name__ == '__main__':
    totals = [verify(tag,entry) for tag in seeds for entry in placements(tag)]
    assert sorted(totals) == sorted([
        (146,81,74), (137,79,72), (154,82,75), (164,75,68),
        (164,79,72), (158,81,74), (122,71,68)])
