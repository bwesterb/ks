import EveryDirection.Simplex
import EveryDirection.Quadratic

/-!
# The density of degree 24 and the threshold of fourteen bases (section 3 of the text)

`K14 = N K`, `N = 41943040000000 = 10⁷ 2²² `, in powers of `t²`; `K` is the polynomial of the text (`D = 1.0004`, twelve
coefficients `hᵢ` of `P₂, …, P₂₄`).  `B14 / 2³⁴ = N (D - s)` in powers of `t²`; `R14` is `D + 0.001583 - (D - s)`, scaled.
-/

open MeasureTheory Set
open PatternRule
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands Exchange

namespace EveryDirection

open StarBases (g c45 un norm_un)
open OverlapIslands (pe pe_cons pe_nil pos pos_pe add sm add_pe sm_pe tr pe_one)

variable {V : Type} {x : V → E} {T Q : Finset (Finset V)}

/-- `N K`. -/
def K14 : List ℤ := [16775230547, 194428387260, -71070286221690, 8141805948184524, -312816787180229475, 4932346432886733432, -32976941905088476204, 116312634888893883000, -240229431790671930435, 301745603749591409100, -227448624176498374650, 94782503327059870140, -16813215298790074125]
/-- `2³⁴ N (D - s)`. -/
def B14 : List ℤ := [923030233896607165881533, -596060979603139906930044, -83492399664095225599110, 3899111588959479936425844, -62191151616828089785534605, 466898115614085354349649928, -2048749838713616022199353684, 5740594672698950624314965000, -10597790921170059983532083085, 12848656159647482949048189300, -9850919870437158021957277830, 4333178610768933309655523460, -833559114995524260790711875]
/-- `2³⁴ N (D + 0.004749/3 - (D - s))`. -/
def R14 : List ℤ := [-201025391427555694910653, 596060979603139906930044, 83492399664095225599110, -3899111588959479936425844, 62191151616828089785534605, -466898115614085354349649928, 2048749838713616022199353684, -5740594672698950624314965000, 10597790921170059983532083085, -12848656159647482949048189300, 9850919870437158021957277830, -4333178610768933309655523460, 833559114995524260790711875]

/-- The Legendre polynomials `P₂ᵢ` in powers of `t²`, times `2²ⁱ`. -/
def leg2 (i : ℕ) : List ℤ := (List.range (i + 1)).map fun j => (-1) ^ (i - j) * (2 * i).choose (i - j) * (2 * i + 2 * j).choose (2 * i)

/-- The coefficients `hᵢ` of the text, times `10⁷`. -/
def h14 : List ℤ := [22598640, 2364709, -1330310, -5956553, 2849557, 16019264, -8063778, -17673712, 5395961, 8603506, -1877488, -2085515]

/-- `K14` is the polynomial of the text: `D P₀ + ∑ hᵢ P₂ᵢ` with the factor `N = 10⁷ 2²²`. -/
theorem K14_text : ((List.range 12).foldl (fun l i => add l (sm (h14.getD i 0 * 2 ^ (24 - 2 * (i + 1))) (leg2 (i + 1))))
    [10004000 * 2 ^ 24]) = sm 4 K14 := by decide +kernel

/-- `0 ≤ K`. -/
theorem K14_pos : pos 8 1 1 K14 = true := by decide +kernel
/-- `K ≤ 5`. -/
theorem K14_le : pos 8 1 1 (add [5 * 41943040000000] (sm (-1) K14)) = true := by decide +kernel

/-- The coefficients as rationals. -/
def q14 : List ℚ := K14.map fun z : ℤ => (z : ℚ)

lemma pq_map (c : List ℤ) (r : ℚ) (y : ℝ) : pq (c.map fun z : ℤ => (z : ℚ) * r) y = pe c y * r := by
  induction c with
  | nil => simp [pq]
  | cons c cs ih => rw [List.map_cons, pq, ih, pe_cons]; push_cast; ring

lemma pq14 (y : ℝ) : pq q14 y = pe K14 y := by
  have := pq_map K14 1 y
  simpa [q14] using this

theorem tot14 : tot q14 0 = 41943040000000 * 1.0004 := by decide +kernel
theorem capA14 : capK IA q14 0 = (41943040000000 * 1.0004) :: List.replicate 12 0 := by decide +kernel
theorem capB14 : capK IB q14 0 = B14.map fun z : ℤ => (z : ℚ) * (1 / 2 ^ 34) := by decide +kernel
theorem R14_eq : add R14 B14 = [42026213048320 * 2 ^ 34] ++ List.replicate 12 0 := by decide +kernel

/-- **The inequality on the triangle.** -/
theorem R14_ok : chk3 12 12 (tr 1 1 [] R14) (tr 1 1 [] R14) (tr 1 1 [] R14) = true := by
  decide +kernel

lemma sel14 (s : ℝ) : sel q14 s = 41943040000000 * 1.0004 - c45 * (pe B14 s / 2 ^ 34) := by
  unfold sel; rw [capA14, capB14, pq_map]
  simp only [List.replicate, pq]; push_cast; ring

/-- Every gap has at most the weight `D g + c · 0.004749`. -/
lemma gap14 (h0 : ∀ v, x v ≠ 0) {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) {p : E} (hp : ‖p‖ = 1) :
    gapMean q14 x p t ≤ 41943040000000 * (1.0004 * g + c45 * 0.004749) := by
  have s1 := cs_sum h0 ht hp
  obtain ⟨a, b, c, ab, ac, bc, rfl, -⟩ := triple ht
  unfold gapMean
  rw [Finset.sum_insert (by simp [ab, ac]), Finset.sum_insert (by simp [bc]), Finset.sum_singleton] at s1 ⊢
  have m := fun v => (cs_mem hp (h0 v)).1
  have k := simplex R14_ok (by decide +kernel) (m a) (m b) (m c) (by linarith)
  rw [form_pe, form_pe, form_pe] at k
  have e : ∀ s, pe R14 s = 42026213048320 * 2 ^ 34 - pe B14 s := fun s => by
    have := add_pe R14 B14 s
    rw [R14_eq] at this
    simp only [List.replicate, List.cons_append, List.nil_append, pe_cons, pe_nil] at this
    push_cast at this; linarith
  rw [e, e, e] at k
  rw [sel14, sel14, sel14, tot14]
  have c0 : 0 ≤ c45 := c45_mem.1
  have := mul_nonneg c0 k
  unfold StarBases.g; push_cast; linarith

lemma sel14_one : sel q14 1 = 41943040000000 * 1.0004 - c45 * (B14.sum / 2 ^ 34) := by rw [sel14, pe_one]

/-- **The area.** -/
theorem everyDirectionAvoiding : EveryDirectionAvoiding := by
  intro V x T Q h hQ hn p hp0
  have hp := norm_un hp0
  have r := rule h hQ (P := {p}) (Z := ∅) (by simpa using hp0) (by simp) (k := q14) (fun s hs => by
    rw [pq14]; exact pos_pe K14_pos (by norm_num) (by norm_num) hs.1 (by simpa using hs.2)) hp
  have one : cs (un p) p = 1 := by rw [← cs_un hp, real_inner_self_eq_norm_sq, hp]; norm_num
  rw [Finset.sum_singleton, Finset.sum_empty, one, sel14_one, tot14, show B14.sum = 259250239854711073144832 by decide +kernel] at r
  have t1 := Finset.sum_le_sum fun t (ht : t ∈ T) => gap14 h.ne_zero (h.triples t ht) hp
  have t2 := Finset.sum_le_sum fun t (ht : t ∈ Q) => gap14 h.ne_zero (hQ t ht) hp
  rw [Finset.sum_const, nsmul_eq_mul] at t1 t2
  obtain ⟨c1, c2⟩ := OverlapIslands.c45_bounds
  have hn' : (T.card : ℝ) + Q.card ≤ 14 := by exact_mod_cast hn
  have g0 : 0 ≤ 41943040000000 * (1.0004 * g + c45 * 0.004749) := by unfold StarBases.g; linarith
  have t3 := mul_le_mul_of_nonneg_right hn' g0
  -- the upper bound
  have mR := measurable_region x T Q {p} ∅
  have up : ∫ q in region x T Q {p} ∅, dens q14 (un p) q ∂dir ≤ ∫ _ in region x T Q {p} ∅, (5 * 41943040000000 : ℝ) ∂dir := by
    refine setIntegral_mono (dens_int _ hp).integrableOn (integrable_const _).integrableOn fun q => ?_
    have m := sq_mem hp q
    have k := pos_pe K14_le (by norm_num) (by norm_num) m.1 (by simpa using m.2)
    rw [add_pe, sm_pe, pe_cons, pe_nil] at k
    unfold dens; rw [pq14]; push_cast at k; linarith
  rw [setIntegral_const, smul_eq_mul] at up
  unfold StarBases.g at t1 t2 t3
  push_cast at r
  norm_num at r t1 t2 t3 ⊢
  linarith

end EveryDirection
