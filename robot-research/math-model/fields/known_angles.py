from pathlib import Path
import runpy
base = Path(__file__).resolve().parents[2]
root = base/'math-model'
pair=runpy.run_path(str(root/'one-generator'/'examples.py'))
def g6(g):
 n=len(g);assert n<=62
 a=[int(j in g[i]) for i in range(n) for j in range(i)]
 a.extend([0]*((-len(a))%6))
 return chr(n+63)+''.join(chr(63+sum(a[i+j]<<(5-j) for j in range(6))) for i in range(0,len(a),6))
def ints(f):
 ray=[tuple(map(int,v.split())) for v in f.read_text().splitlines() if v and not v.startswith('#')]
 return [{j for j,y in enumerate(ray) if sum(a*b for a,b in zip(x,y))==0} for x in ray]
def main():
 for file in ('ck31.txt','peres33.txt'):
  _,g=pair['read'](file)
  print(g6(g))
 for file in [base/'experiments/rigidity/moving36-whole.txt',*sorted((base/'experiments/forced-rays').glob('*.txt'))]:
  print(g6(ints(file)))
if __name__=='__main__':main()
