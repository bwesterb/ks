import sys
def dec(g):
    b=[(ord(x)-63)>>k&1 for x in g[1:] for k in range(5,-1,-1)]; return sum(1<<i for i,x in enumerate(b) if x)
def mini(f):
    S=sorted({dec(l.split()[1]) for l in open(f) if l.startswith('CAND')},key=lambda x:bin(x).count('1')); M=[]
    for x in S:
        if not any(m&x==m for m in M): M.append(x)
    return len(S),set(M)
a,b=mini(sys.argv[1]),mini(sys.argv[2]); print(sys.argv[1],'whole',a[0],'minimal',len(a[1]),'| split',b[0],'minimal',len(b[1]),'| SAME' if a[1]==b[1] else '| DIFFERENT')
