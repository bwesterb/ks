import sys
def load(f):
    L=open(f).read().split('\n'); n,e,t,p=map(int,L[0].split())
    return n,[tuple(map(int,l.split())) for l in L[1:1+e]]
def g6(vs,E):
    ix={v:i for i,v in enumerate(vs)}; n=len(vs)
    A=set((min(ix[a],ix[b]),max(ix[a],ix[b])) for a,b in E if a in ix and b in ix)
    bits=[1 if (i,j) in A else 0 for j in range(1,n) for i in range(j)]
    bits+=[0]*(-len(bits)%6)
    return chr(63+n)+''.join(chr(63+int(''.join(map(str,bits[k:k+6])),2)) for k in range(0,len(bits),6))
M='/home/claude/ks-results/agents/mod8/'
n4,E4=load(M+'g4.txt'); n8,E8=load(M+'g8.txt'); n16,E16=load(M+'g16.txt')
out=open('r4_17.g6','w')
for l in open(M+'T4.txt'):
    k,m=map(int,l.split())
    if k==17: out.write(g6([v for v in range(28) if m>>v&1],E4)+'\n')
out=open('r8_22.g6','w')
for l in open(M+'w22_all.txt'):
    v=list(map(int,l.split(':')[1].split()))
    if len(v)==22: out.write(g6(v,E8)+'\n')
out=open('r16.g6','w')
for l in open(M+'w16_lifts.txt'):
    v=list(map(int,l.split(':')[1].split())); out.write(g6(v,E16)+'\n')
