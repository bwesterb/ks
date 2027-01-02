import EdgeAdditions.Share

/-!
# The winners and the additions together (math-model 077 section 2, with the weights of 077f section 3): READ THIS
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical

namespace EdgeAdditions

open TriangleRules (E)
open Independent Polygon StarBases WeightedCircle

variable {V : Type} [Fintype V] {x : V → E}

/-- A comparison: the gap `i` of the ray `v` at its end `ε`, and the gap `j` of the ray `y` at its end `δ`. -/
structure Cmp (V : Type) where
  v : V
  i : ℕ
  ε : Bool
  y : V
  j : ℕ
  δ : Bool

/-- **The rings of the rays in `K`, and a label for every gap** (`true`: long). -/
structure Rings (x : V → E) (K : Set V) (b c : V → E) (ψ : V → ℕ → ℝ) (σ : V → ℕ → V) (n : V → ℕ) : Prop where
  ring : ∀ v ∈ K, Ring x v (b v) (c v) (ψ v) (σ v) (n v)
  two : ∀ v ∈ K, 2 ≤ n v

/-- The length of a gap. -/
def gap (ψ : V → ℕ → ℝ) (v : V) (i : ℕ) : ℝ := ψ v (i + 1) - ψ v i

/-- **A comparison of different labels at the two ends of a right angle**: a long gap of `v` at the neighbour `y`, and a short gap of `y` at the neighbour `v`. -/
structure Good (K : Set V) (σ : V → ℕ → V) (n : V → ℕ) (lab : V → ℕ → Bool) (q : Cmp V) : Prop where
  v : q.v ∈ K
  y : q.y ∈ K
  i : q.i < n q.v
  j : q.j < n q.y
  endv : endV (σ q.v) q.i q.ε = q.y
  endy : endV (σ q.y) q.j q.δ = q.v
  long : lab q.v q.i = true
  short : lab q.y q.j = false

/-- The auxiliary angles `α`, `β` fit the comparison; the next gap of `v` on the other side of `y` is at least seven degrees. -/
structure Fits (ψ : V → ℕ → ℝ) (n : V → ℕ) (q : Cmp V) (α β : ℝ) : Prop where
  adm : Adm α β
  a : α ≤ gap ψ q.v q.i
  b : gap ψ q.y q.j ≤ β
  two : α ≤ 2 * gap ψ q.y q.j
  other : 7 * Real.pi / 180 ≤ other (ψ q.v) (n q.v) q.i q.ε

/-- The poles at which the comparison adds `v`. -/
noncomputable def adds (b c : V → E) (ψ : V → ℕ → ℝ) (q : Cmp V) (α β : ℝ) : Set E :=
  Region (endE (b q.y) (c q.y) (ψ q.y) q.j q.δ)
    (⟪endZ (b q.v) (c q.v) (ψ q.v) q.i q.ε, endZ (b q.y) (c q.y) (ψ q.y) q.j q.δ⟫_ℝ • endE (b q.v) (c q.v) (ψ q.v) q.i q.ε)
    (endZ (b q.y) (c q.y) (ψ q.y) q.j q.δ) (Real.tan (α / 2)) (Real.tan (β / 2)) (Real.cos α / Real.sin α) (1 / Real.sin β)

variable {K : Set V} {b c : V → E} {ψ : V → ℕ → ℝ} {σ : V → ℕ → V} {n : V → ℕ} {lab : V → ℕ → Bool} {α β : Cmp V → ℝ} {w : V → ℕ}

/-- What is used of a pole at which `q` adds its ray. -/
structure Facts (x : V → E) (b c : V → E) (ψ : V → ℕ → ℝ) (q : Cmp V) (p : E) : Prop where
  orth : ⟪x q.v, x q.y⟫_ℝ = 0
  lt : strength x p q.v < strength x p q.y
  only : ∀ u, ⟪x q.v, x u⟫_ℝ = 0 → u ≠ q.y → strength x p u < strength x p q.v
  beaten : ∃ u, ⟪x q.y, x u⟫_ℝ = 0 ∧ strength x p q.y < strength x p u
  inv : In (b q.v) (c q.v) (ψ q.v) q.i p
  iny : In (b q.y) (c q.y) (ψ q.y) q.j p

omit [Fintype V] in
theorem orth_of_corner {v y w : V} {e z : E} {A A' : ℝ} (hx : x v ≠ 0) (C : Corner x v y w e z A A') : ⟪x v, x y⟫_ℝ = 0 ∧ ⟪x v, x w⟫_ℝ = 0 := by
  have F := C.frame
  have nv : ‖x v‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have ab := F.ab; have ac := F.ac
  rw [real_inner_smul_left] at ab ac
  have ab := (mul_eq_zero.1 ab).resolve_left (inv_ne_zero nv)
  have ac := (mul_eq_zero.1 ac).resolve_left (inv_ne_zero nv)
  obtain ⟨s, -, h⟩ := C.near
  obtain ⟨r, -, k⟩ := C.far
  constructor
  · rw [h, real_inner_smul_right, ab, mul_zero]
  · rw [k, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, ab, ac]; simp

omit [Fintype V] in
theorem facts (hx : ∀ v, x v ≠ 0) (R : Rings x K b c ψ σ n) {q : Cmp V} (G : Good K σ n lab q) {α β : ℝ} (F : Fits ψ n q α β) {p : E} (hp : p ∈ adds b c ψ q α β) : Facts x b c ψ q p := by
  have Cv := (R.ring _ G.v).corner q.i q.ε
  have Cy := (R.ring _ G.y).corner q.j q.δ
  rw [G.endv] at Cv
  rw [G.endy] at Cy
  obtain ⟨k1, kz, -⟩ := normals Cv Cy
  obtain ⟨f1, f2, f3, ⟨ρ, φ, r0, a1, a2, a3, a4⟩, ⟨ρ', φ', r0', b1, b2, b3, b4⟩⟩ := region_facts Cv Cy k1 kz F.adm F.a F.b F.two F.other hp
  exact ⟨(orth_of_corner (hx _) Cv).1, f1, f2, ⟨_, (orth_of_corner (hx _) Cy).2, f3⟩, in_of_corner _ _ _ _ _ r0 a1 a2 a3 a4, in_of_corner _ _ _ _ _ r0' b1 b2 b3 b4⟩

omit [Fintype V] in
/-- **Simultaneous additions**: two rays added at the same pole are not at a right angle. -/
theorem compatible (R : Rings x K b c ψ σ n) {q r : Cmp V} (Gq : Good K σ n lab q) (Gr : Good K σ n lab r) {p : E} (Fq : Facts x b c ψ q p) (Fr : Facts x b c ψ r p) :
    ⟪x q.v, x r.v⟫_ℝ ≠ 0 := by
  have key : ∀ q r : Cmp V, Good K σ n lab q → Good K σ n lab r → Facts x b c ψ q p → Facts x b c ψ r p → q.y = r.v → False := by
    intro q r Gq Gr Fq Fr e
    have h1 := Fq.iny
    have h2 := Gq.j
    have h3 := Gq.short
    rw [e] at h1 h2 h3
    have := (R.ring _ Gr.v).unique h2 Gr.i h1 Fr.inv
    rw [this, Gr.long] at h3; exact Bool.noConfusion h3
  intro o
  by_cases e : q.y = r.v
  · exact key q r Gq Gr Fq Fr e
  by_cases e' : r.y = q.v
  · exact key r q Gr Gq Fr Fq e'
  have a := Fq.only r.v o (Ne.symm e)
  have b := Fr.only q.v (by rw [real_inner_comm]; exact o) (Ne.symm e')
  exact lt_asymm a b

omit [Fintype V] in
/-- The ray that is added determines the comparison. -/
theorem determined (hx : BowTies.IsRays x) (R : Rings x K b c ψ σ n) {q r : Cmp V} (Gq : Good K σ n lab q) (Gr : Good K σ n lab r) {p : E} (Fq : Facts x b c ψ q p) (Fr : Facts x b c ψ r p)
    (e : q.v = r.v) : q = r := by
  have ey : q.y = r.y := by
    by_contra ne
    have a := Fq.only r.y (by rw [e]; exact Fr.orth) (Ne.symm ne)
    have b := Fr.lt
    rw [e] at a; exact lt_asymm a b
  have ends : ∀ {v : V} (_ : v ∈ K) {i : ℕ} {s t : Bool} {u : V}, endV (σ v) i s = u → endV (σ v) i t = u → s = t := by
    intro v hv i s t u h1 h2
    have key : σ v i = u → σ v (i + 1) = u → False := by
      intro h3 h4
      have := R.two v hv
      have := ((R.ring v hv).shift i).inj 0 (by omega) 1 (by omega) (by simp only [add_zero]; rw [h3, h4])
      omega
    cases s <;> cases t <;> simp only [endV, Bool.false_eq_true, ite_false, ite_true] at h1 h2
    · rfl
    · exact (key h1 h2).elim
    · exact (key h2 h1).elim
    · rfl
  have ei : q.i = r.i := (R.ring _ Gr.v).unique (by rw [← e]; exact Gq.i) Gr.i (by rw [← e]; exact Fq.inv) Fr.inv
  have ej : q.j = r.j := (R.ring _ Gr.y).unique (by rw [← ey]; exact Gq.j) Gr.j (by rw [← ey]; exact Fq.iny) Fr.iny
  have eδ : q.δ = r.δ := ends Gr.y (i := r.j) (by rw [← ej, ← ey, ← e]; exact Gq.endy) Gr.endy
  have eε : q.ε = r.ε := ends Gr.v (i := r.i) (by rw [← ei, ← e, ← ey]; exact Gq.endv) Gr.endv
  cases q; cases r; simp only at e ey ei ej eδ eε; subst e; subst ey; subst ei; subst ej; subst eδ; subst eε; rfl

/-- **The pole-wise inequality**: an independent set of weight at least the sum of the scores plus the number of the comparisons that add their ray. -/
theorem at_pole (hx : BowTies.IsRays x) (R : Rings x K b c ψ σ n) (w1 : ∀ v ∈ K, w v = 1) (wp : ∀ v, 1 ≤ w v) (C : Finset (Cmp V)) (hC : ∀ q ∈ C, Good K σ n lab q) {p : E}
    (F : ∀ q ∈ C, Facts x b c ψ q p) :
    ∃ S, WeightedCircle.Indep x S ∧ ∑ v, (w v - ∑ y ∈ (nbrs x v).filter (fun y => y ≠ v ∧ strength x p v ≤ strength x p y), w y) + C.card ≤ ∑ v ∈ S, w v := by
  let D : Finset V := C.image Cmp.v
  let Y : Finset V := C.image Cmp.y
  have cD : D.card = C.card := Finset.card_image_of_injOn fun q hq r hr e => determined hx R (hC q hq) (hC r hr) (F q hq) (F r hr) e
  have DY : ∀ v ∈ D, v ∉ Y := by
    intro v hv hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨r, hr, e⟩ := Finset.mem_image.1 hy
    refine compatible R (hC r hr) (hC q hq) (F r hr) (F q hq) ?_
    rw [← e]; exact (F r hr).orth
  let w' : V → ℕ := fun v => if v ∈ Y then 0 else w v
  have le : ∀ v, w' v ≤ w v := fun v => by simp only [w']; split_ifs <;> omega
  obtain ⟨S, iS, hS⟩ := order_inequality x w' (strength x p)
  refine ⟨S, iS, le_trans ?_ (hS.trans (Finset.sum_le_sum fun v _ => le v))⟩
  have cD' : ∑ v, (if v ∈ D then 1 else 0) = D.card := by rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
  rw [← cD, ← cD', ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have single : ∀ u, ⟪x v, x u⟫_ℝ = 0 → u ≠ v → strength x p v ≤ strength x p u →
      1 ≤ ∑ y ∈ (nbrs x v).filter (fun y => y ≠ v ∧ strength x p v ≤ strength x p y), w y := fun u o ne le =>
    (wp u).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, o⟩, ne, le⟩))
  have hvv : ∀ {u v : V}, ⟪x u, x v⟫_ℝ = 0 → v ≠ u := by rintro u v h rfl; exact hx.1 _ (inner_self_eq_zero.1 h)
  by_cases vD : v ∈ D
  · have vY := DY v vD
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 vD
    have f := F q hq
    have s1 := single q.y f.orth (hvv f.orth) f.lt.le
    have z : ∑ y ∈ (nbrs x q.v).filter (fun y => y ≠ q.v ∧ strength x p q.v ≤ strength x p y), w' y = 0 := Finset.sum_eq_zero fun y hy => by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hy
      have : y = q.y := by
        by_contra ne
        exact absurd h3 (not_le.2 (f.only y (Finset.mem_filter.1 h1).2 ne))
      simp only [w']; rw [ite_eq_left]; rw [this]; exact Finset.mem_image_of_mem _ hq
    have e : w' q.v = 1 := by simp only [w']; rw [ite_eq_right vY]; exact w1 _ (hC q hq).v
    rw [z, e, w1 _ (hC q hq).v, ite_eq_left vD]; omega
  · rw [ite_eq_right vD, add_zero]
    by_cases vY : v ∈ Y
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 vY
      obtain ⟨u, o, lt⟩ := (F q hq).beaten
      have := single u o (hvv o) lt.le
      rw [w1 _ (hC q hq).y]; omega
    · have e : w' v = w v := ite_eq_right vY
      rw [e]
      have := Finset.sum_le_sum fun y (_ : y ∈ (nbrs x v).filter (fun y => y ≠ v ∧ strength x p v ≤ strength x p y)) => le y
      omega

/-- **Winners and additions**: for the lists of the circles (077f) and any finite set of comparisons with fitting auxiliary angles, some independent set has weight
at least `∑ (w v - L v)` plus the sum of the shares of the regions. -/
theorem winners_and_additions (hx : BowTies.IsRays x) (R : Rings x K b c ψ σ n) (w1 : ∀ v ∈ K, w v = 1) (wp : ∀ v, 1 ≤ w v)
    (b' c' : V → E) (ψ' : V → ℕ → ℝ) (σ' : V → ℕ → V) (L : ∀ v, CircleList x w v (b' v) (c' v) (ψ' v) (σ' v))
    (C : Finset (Cmp V)) (hC : ∀ q ∈ C, Good K σ n lab q) (hF : ∀ q ∈ C, Fits ψ n q (α q) (β q)) :
    ∃ S : Finset V, WeightedCircle.Indep x S ∧ ∑ v, ((w v : ℝ) - loss (ψ' v) (len x w v) (w v)) + ∑ q ∈ C, sh (adds b c ψ q (α q) (β q)) ≤ ∑ v ∈ S, (w v : ℝ) := by
  let A : (Σ _ : V, ℕ) ⊕ Cmp V → Set E := Sum.elim (fun i => {p | beats (‖x i.1‖⁻¹ • x i.1) (b' i.1) (c' i.1) (ψ' i.1) (len x w i.1) p ≤ i.2}) fun q => adds b c ψ q (α q) (β q)
  have mA : ∀ i, MeasurableSet (A i) := by
    rintro (i | q)
    · exact measurableSet_le (measurable_beats _ _ _ _ _) measurable_const
    · exact measurable_region _ _ _ _ _ _ _
  obtain ⟨p, hp⟩ := exists_pole ((Finset.univ.sigma fun v => Finset.range (w v)).disjSum C) A mA
  rw [Finset.sum_disjSum, Finset.sum_disjSum, Finset.sum_sigma, Finset.sum_sigma] at hp
  obtain ⟨S, iS, hS⟩ := at_pole hx R w1 wp (C.filter fun q => p ∈ adds b c ψ q (α q) (β q)) (fun q hq => hC q (Finset.mem_filter.1 hq).1) (p := p)
    fun q hq => facts hx.1 R (hC q (Finset.mem_filter.1 hq).1) (hF q (Finset.mem_filter.1 hq).1) (Finset.mem_filter.1 hq).2
  refine ⟨S, iS, (add_le_add (Finset.sum_le_sum fun v _ => clip_any (L v).frame (L v).turn (w v)) le_rfl).trans (hp.trans ?_)⟩
  have hS : ((∑ v, (w v - ∑ y ∈ (nbrs x v).filter (fun y => y ≠ v ∧ strength x p v ≤ strength x p y), w y) + (C.filter fun q => p ∈ adds b c ψ q (α q) (β q)).card : ℕ) : ℝ)
    ≤ ((∑ v ∈ S, w v : ℕ) : ℝ) := Nat.cast_le.2 hS
  push_cast at hS
  refine le_trans (add_le_add (Finset.sum_le_sum fun v _ => ?_) (le_of_eq ?_)) hS
  · have e : ∑ k ∈ Finset.range (w v), (A (Sum.inl ⟨v, k⟩)).indicator (fun _ => (1:ℝ)) p =
        (w v : ℝ) - ((min (w v) (beats (‖x v‖⁻¹ • x v) (b' v) (c' v) (ψ' v) (len x w v) p) : ℕ) : ℝ) := by
      rw [← split_clip]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : beats (‖x v‖⁻¹ • x v) (b' v) (c' v) (ψ' v) (len x w v) p ≤ k
      · rw [ite_eq_left h]; exact indicator_of_mem (s := A (Sum.inl ⟨v, k⟩)) h _
      · rw [ite_eq_right h]; exact indicator_of_notMem (s := A (Sum.inl ⟨v, k⟩)) h _
    refine (le_of_eq e).trans ?_
    rw [beats_eq hx.1 (L v), ← Nat.cast_sub (min_le_left _ _)]
    refine Nat.cast_le.2 ?_
    set D := (nbrs x v).filter (fun y => y ≠ v ∧ strength x p v ≤ strength x p y)
    by_cases big : ∃ y ∈ D, w v < w y
    · obtain ⟨y, hy, h⟩ := big
      have := Finset.single_le_sum (f := fun y => min (w v) (w y)) (fun _ _ => Nat.zero_le _) hy
      omega
    · push Not at big
      have : ∑ y ∈ D, min (w v) (w y) = ∑ y ∈ D, w y := Finset.sum_congr rfl fun y hy => min_eq_right (big y hy)
      omega
  · rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p ∈ adds b c ψ q (α q) (β q)
    · rw [ite_eq_left h]; exact indicator_of_mem (s := A (Sum.inr q)) h _
    · rw [ite_eq_right h]; exact indicator_of_notMem (s := A (Sum.inr q)) h _

end EdgeAdditions
