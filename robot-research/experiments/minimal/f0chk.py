import itertools,re,sys
s=sys.stdin.read();R=eval(s.split('coordinates')[1].split(' target')[0]);t=eval(s.split('target')[1])
R=list(R);n=len(R);O=lambda a,b:sum(x*y for x,y in zip(a,b))==0
N=[[j for j in range(n) if j!=i and O(R[i],R[j])] for i in range(n)]
T=[c for c in itertools.combinations(range(n),3) if all(O(R[a],R[b]) for a,b in itertools.combinations(c,2))]
k=R.index(t);cnt=[0,0]
def rec(i,ones):
    if i==len(T): cnt[k in ones]+=1;return
    for x in T[i]:
        if all(y not in ones for y in N[x]) and all((y==x) or (y not in ones) for y in T[i]): rec(i+1,ones|{x})
rec(0,frozenset([k]));f=cnt[1];cnt=[0,0];rec(0,frozenset());print('rays',n,'bases',len(T),'colourings with the target 1:',f,' colourings at all:',sum(cnt),'target in a base:',any(k in q for q in T))
