# exact check, standard library only: 20 distinct rays over Q(t), t = sqrt(sqrt2 - 1), t^4 + 2 t^2 - 1 = 0, coordinate (a,b,c,d) = a + b t + c t^2 + d t^3 ; ray 19 never has colour 1
import json,os
D=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'set20.json')));V=D['rays'];n=len(V)
def mul(x,y):
    r=[0]*7
    for i,a in enumerate(x):
        for j,b in enumerate(y): r[i+j]+=a*b
    for k in(6,5,4): r[k-4]+=r[k]; r[k-2]-=2*r[k]; r[k]=0      # t^4 = 1 - 2 t^2
    return tuple(r[:4])
sub=lambda x,y:tuple(a-b for a,b in zip(x,y)); add=lambda x,y:tuple(a+b for a,b in zip(x,y)); Z=(0,0,0,0)
def dot(u,v):
    s=Z
    for a,b in zip(u,v): s=add(s,mul(a,b))
    return s
def cross(u,v): return [sub(mul(u[(i+1)%3],v[(i+2)%3]),mul(u[(i+2)%3],v[(i+1)%3])) for i in range(3)]
assert all(any(c!=Z for c in v) for v in V)                              # t has degree 4: only (0,0,0,0) is zero
assert all(any(c!=Z for c in cross(V[i],V[j])) for i in range(n) for j in range(i))    # distinct rays
E=[(i,j) for i in range(n) for j in range(i+1,n) if dot(V[i],V[j])==Z]
T=[(i,j,k) for i,j in E for k in range(j+1,n) if (i,k) in E and (j,k) in E]
print(n,'rays',len(E),'pairs',len(T),'bases','; pairs as in the graph:',sorted(map(tuple,D['edges']))==E)
em=[(1<<i)|(1<<j) for i,j in E];tm=[(1<<i)|(1<<j)|(1<<k) for i,j,k in T];cnt=[0]*n;c=0
for m in range(1<<n):
    if any(m&e==e for e in em) or any(not m&b for b in tm): continue
    c+=1
    for i in range(n): cnt[i]+=m>>i&1
print(c,'colourings; colour 1 how often per ray:',cnt);assert cnt[19]==0 and c>0
