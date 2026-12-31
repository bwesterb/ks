"""Two arbitrary new interior rays at the 12-interior configurations of 047b."""
from itertools import combinations

import completion as co
from recover13 import AXES, complete, cross, decode, perpendicular


def interior(x):
    return all(map(any,x))


def options(old):
    # A new ray touching two old ones, or completing an old edge.
    contacts=set()
    completions=set()
    for x,y in combinations(old,2):
        u=cross(x,y)
        if not interior(u) or u in old:
            continue
        contacts.add(u)
        if perpendicular(x,y):
            completions.add(u)
    pairs={frozenset(p) for p in combinations(completions,2)}
    shared=set()
    side=set()
    for x in contacts:
        for h in old:
            if perpendicular(x,h):
                y=cross(x,h)
                if y in contacts:
                    shared.add(frozenset((x,y)))
        for axis in AXES:
            h=cross(x,axis)
            y=cross(x,h)
            if h in old or y in old:
                continue
            assert interior(y)
            if any(perpendicular(y,v) for v in old):
                side.add(frozenset((x,y)))
    print('Two contacts, one completed edge, pairs of completions,',
          'shared old, new side',len(contacts),len(completions),
          len(pairs),len(shared),len(side))
    return pairs|shared|side


def check(old,extra,avoid):
    """For each p in avoid, colour after deleting p and leaving the extras."""
    vertices=sorted(old|extra)
    bit={x:1<<i for i,x in enumerate(vertices)}
    g={bit[x]:sum(bit[y] for y in vertices if perpendicular(x,y)) for x in vertices}
    bases=[i|j|k for i,j,k in combinations(g,3) if g[i]&j and g[i]&g[j]&k]

    def visit(todo,off):
        if not todo:
            return True
        q=min((b&~off for b in todo),key=int.bit_count)
        while q:
            x=q&-q
            if visit([b for b in todo if not b&x],off|g[x]):
                return True
            q-=x
        return False

    for p in avoid:
        left=[b for b in bases if not b&bit[p]]
        if extra:
            assert visit(left,0)
        else:
            for a in AXES-{p}:
                assert visit(left,bit[a])


def main():
    for name,total in [('ck31',226),('peres33',300)]:
        old={decode(x) for x in co.example(name)}
        r={x for x in old if interior(x)}
        assert len(r)==12 and complete(r)==old
        check(old,set(),old-r)
        pairs=options(old)
        assert len(pairs)==total
        for pair in pairs:
            assert len(pair)==2 and not old & pair
            full=complete(r|pair)
            assert old<full
            check(old,full-old,old-r)
        print(name,len(pairs),'pairs, tests passed')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
