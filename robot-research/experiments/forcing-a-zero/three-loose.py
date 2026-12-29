# score lemma: every choice of killed rays, pairs between loose bases (at most one per two bases), g without such a pair
from itertools import product
f=lambda k,g:0 if not k>>g&1 else {1:1,2:2,3:4}[bin(k).count('1')]
least=99; st=0
for K in product(range(8),repeat=3):
    for q in product([None]+list(product(range(3),repeat=2)),repeat=3):
        bad=lambda s:any(p and s[a]==p[0] and s[b]==p[1] for p,(a,b) in zip(q,((0,1),(0,2),(1,2))))
        if any(all(not K[i]>>s[i]&1 for i in range(3)) and not bad(s) for s in product(range(3),repeat=3)): continue
        st+=1; free=[[x for x in range(3) if not any(p and ((a==i and p[0]==x) or (b==i and p[1]==x)) for p,(a,b) in zip(q,((0,1),(0,2),(1,2))))] for i in range(3)]
        least=min(least,sum(min(f(K[i],g) for g in free[i]) for i in range(3)))
print('stopped configurations',st,'least total score',least/4)
