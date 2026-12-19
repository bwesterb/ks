from zones import *
inst=[(10,39,F(1,4),16),(11,31,F(7,23),16),(12,26,F(11,32),8),(13,24,F(3,8),24),(14,22,F(2,5),16),(15,20,F(8,19),8),(16,19,F(11,25),8),(17,18,F(5,11),8)]
def fr(x): return "(%d / %d)"%(x.numerator,x.denominator) if x.denominator!=1 else "%d"%x.numerator
out=['''import TenBases.Zones

/-! Lower bounds on `E' + S2` for 10 to 17 bases.  Generated numerical instances of
`lower_bound_zones`: threshold `t = 1/(2(1+ρ²))` with rational `ρ`, uniform zones in `[0, ρ]`. -/

namespace TenBases
''']
for T,Kc,rho,N in inst:
    t,kappa,zs,hs,x=setup(rho,N)
    k,chi=K(T,t,x); assert k>Kc-1, (T,float(k))
    assert 8*(Kc-1)*x<F(4,3)*F(31415,10000)
    l=", ".join("(%s, %s)"%(fr(zs[i+1]),fr(hs[i])) for i in range(N))
    out.append(f'''
/-- `T = {T}`: threshold `t = {t}` (≈ {float(t):.5f}), `ρ = {rho}`, {N} zones. -/
theorem lower_bound_{T} (S : Finset E) (hKS : IsKS S) (hT : (bases S).card = {T}) :
    {Kc} ≤ E' S + S2 S := by
  have h := lower_bound_zones {fr(t)} {fr(kappa)}
    [{l}]
    {T} {Kc-1} {fr(chi)} _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [zonesOK]) rfl (by norm_num) (by norm_num)
    (by norm_num [zoneSum, zoneBound, zoneK]) (by norm_num [zoneSum, zoneBound, zoneK])
    S hKS (by exact_mod_cast hT)
  exact h
''')
out.append("\nend TenBases\n")
open('/home/claude/ks-results/lean-ten-bases/TenBases/Table.lean','w').write("".join(out))
