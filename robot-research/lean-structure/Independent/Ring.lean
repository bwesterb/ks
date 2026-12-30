import Independent.Incidence
import Independent.Statement
import Linear.Sound

/-!
# No ring of five (note 001, "The loss theorem")
-/

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace Independent

open TriangleRules
open PatternRule StarBases Polygon TakeOver Interval Mates

/-! ### 1. The ring -/

/-- `∑ x ≥ 5(3-√5)/2` for `x (i+3) = (1 - x i)(1 - x (i+1))`, all `0 ≤ x ≤ 1`. -/
lemma ring_sum {x0 x1 x2 x3 x4 : ℝ} (o0 : x0 ≤ 1) (o2 : x2 ≤ 1) (o3 : x3 ≤ 1)
    (e3 : x3 = (1 - x0) * (1 - x1)) (e4 : x4 = (1 - x1) * (1 - x2)) (e0 : x0 = (1 - x2) * (1 - x3))
    (e2 : x2 = (1 - x4) * (1 - x0)) :
    5 * (3 - √5) / 2 ≤ x0 + x1 + x2 + x3 + x4 := by
  have r5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have g5 : (2.2:ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have l5 : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have n0 : 0 ≤ x0 := by rw [e0]; exact mul_nonneg (by linarith) (by linarith)
  have key : (1 - x0) * (2 - (x0 + x1 + x2 + x3 + x4)) = x0 * (x2 * x3) := by
    linear_combination x0 * e0 - e3 - e2
  rcases o0.eq_or_lt with h1 | h1
  · have a2 : x2 = 0 := by rw [e2, h1]; ring
    have a3 : x3 = 0 := by rw [e3, h1]; ring
    rw [a2] at e4
    rw [a2, a3, h1]; linarith
  · set r := √x0 with hr
    have r0 : 0 ≤ r := Real.sqrt_nonneg _
    have r2 : r ^ 2 = x0 := Real.sq_sqrt n0
    have r1 : r < 1 := by nlinarith
    have am : 2 * r ≤ (1 - x2) + (1 - x3) := by
      rw [← sq_le_sq₀ (by positivity) (by linarith)]
      nlinarith [sq_nonneg ((1 - x2) - (1 - x3))]
    have m : x2 * x3 ≤ (1 - r) ^ 2 := by
      have : x2 * x3 = x0 - 1 + x2 + x3 := by linear_combination -e0
      rw [this, ← r2]; linarith
    have k1 : (1 - r) * ((1 + r) * (2 - (x0 + x1 + x2 + x3 + x4))) ≤ (1 - r) * (r ^ 2 * (1 - r)) := by
      have := mul_le_mul_of_nonneg_left m n0
      rw [← key] at this
      have e1 : (1 - r) * ((1 + r) * (2 - (x0 + x1 + x2 + x3 + x4))) = (1 - x0) * (2 - (x0 + x1 + x2 + x3 + x4)) := by
        linear_combination -(2 - (x0 + x1 + x2 + x3 + x4)) * r2
      have e2 : (1 - r) * (r ^ 2 * (1 - r)) = x0 * (1 - r) ^ 2 := by linear_combination (1 - r) ^ 2 * r2
      rw [e1, e2]; exact this
    have k2 := le_of_mul_le_mul_left k1 (by linarith)
    have k3 : r ^ 2 * (1 - r) ≤ (5 * √5 - 11) / 2 * (1 + r) := by
      have : 0 ≤ (r - (√5 - 1) / 2) ^ 2 * (r + (√5 - 2)) := mul_nonneg (sq_nonneg _) (by linarith)
      have e : (r - (√5 - 1) / 2) ^ 2 * (r + (√5 - 2)) =
          (5 * √5 - 11) / 2 * (1 + r) - r ^ 2 * (1 - r) := by
        linear_combination (√5 / 4 - 3 * r / 4 - 1) * r5
      linarith
    have k4 : 2 - (x0 + x1 + x2 + x3 + x4) ≤ (5 * √5 - 11) / 2 :=
      le_of_mul_le_mul_left ((k2.trans k3).trans_eq (mul_comm _ _)) (by linarith)
    linarith

lemma csq_un (u v : E) : csq u v = ⟪un u, un v⟫_ℝ ^ 2 := by
  unfold csq un
  rw [real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, inv_pow, inv_pow]; field_simp

/-- **The ring**: the `cos²` of the five pairs at distance 2 add up to at least `5(3-√5)/2`. -/
theorem ring_ge {v : Fin 5 → E} (hv : ∀ i, v i ≠ 0) (ho : ∀ i, ⟪v i, v (i + 1)⟫_ℝ = 0) :
    5 * (3 - √5) / 2 ≤ ∑ i, csq (v (i - 1)) (v (i + 1)) := by
  have p : ∀ i, csq (v i) (v (i + 3)) = (1 - csq (v i) (v (i + 2))) * (1 - csq (v (i + 1)) (v (i + 3))) := by
    intro i
    refine Interval.path _ _ _ _ (hv _) (hv _) (hv _) (hv _) (ho i) ?_ ?_
    · have := ho (i + 1); rwa [(by decide : ∀ i : Fin 5, i + 1 + 1 = i + 2) i] at this
    · have := ho (i + 2); rwa [(by decide : ∀ i : Fin 5, i + 2 + 1 = i + 3) i] at this
  have o : ∀ i, csq (v i) (v (i + 2)) ≤ 1 := fun i => by
    rw [csq_un]
    have := abs_real_inner_le_norm (un (v i)) (un (v (i + 2)))
    rw [norm_un (hv _), norm_un (hv _), one_mul] at this
    exact (sq_le_one_iff_abs_le_one _).2 this
  have p0 := p 0; have p1 := p 1; have p2 := p 2; have p4 := p 4
  have o0 := o 0; have o2 := o 2; have o3 := o 3
  simp only [Fin.sum_univ_five]
  simp only [Fin.isValue, Fin.reduceAdd, Fin.reduceSub] at *
  rw [csq_comm (v 0) (v 3)] at p0
  rw [csq_comm (v 1) (v 4)] at p1
  rw [csq_comm (v 2) (v 0)] at p2
  rw [csq_comm (v 4) (v 2)] at p4
  have := ring_sum (x0 := csq (v 0) (v 2)) (x1 := csq (v 1) (v 3)) (x2 := csq (v 2) (v 4)) (x3 := csq (v 3) (v 0))
    (x4 := csq (v 4) (v 1)) o0 o2 o3 p0 p1 p2 p4
  linarith

/-! ### 2. The base -/

section Base
variable {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}

/-- The directions nearer to `w` than to the other rays of `t` and to every neighbour of `w` that counts. -/
def Near' (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (t : Finset V) (w : V) : Set E :=
  {p | (∀ z ∈ t, z ≠ w → ⟪p, un (x z)⟫_ℝ ^ 2 < ⟪p, un (x w)⟫_ℝ ^ 2) ∧
    ∀ u, Counts G T t w u → ⟪p, un (x u)⟫_ℝ ^ 2 < ⟪p, un (x w)⟫_ℝ ^ 2}

lemma measurable_Near' (t : Finset V) (w : V) : MeasurableSet (Near' G T x t w) := by
  unfold Near'
  rw [ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [ofPred_forall]
    refine MeasurableSet.iInter fun z => ?_
    rw [ofPred_forall]; refine MeasurableSet.iInter fun _ => ?_
    rw [ofPred_forall]; refine MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  · rw [ofPred_forall]
    refine MeasurableSet.iInter fun z => ?_
    rw [ofPred_forall]; refine MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt (by fun_prop) (by fun_prop)

/-- The event of a base and the three sets are disjoint. -/
lemma event_add_le {t : Finset V} {a b c : V} (ht : t = {a, b, c}) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    dir.real (Event G T x t) + sh (Near' G T x t a) + sh (Near' G T x t b) + sh (Near' G T x t c) ≤ 1 := by
  rw [dir_real]
  have m : ∀ z, z ∈ t ↔ z = a ∨ z = b ∨ z = c := by intro z; rw [ht]; simp
  have dQ : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (Near' G T x t i) (Near' G T x t j) :=
    fun i hi j hj hij => disjoint_left.2 fun p h1 h2 => lt_asymm (h1.1 j hj hij.symm) (h2.1 i hi hij)
  have dW : ∀ i ∈ t, Disjoint (Event G T x t) (Near' G T x t i) := fun i hi =>
    disjoint_left.2 fun p h1 h2 => by
      obtain ⟨-, u, hu, hj⟩ := h1 i hi
      rw [share_un, share_un] at hj
      exact lt_asymm hj (h2.2 u hu)
  have ha := (m a).2 (Or.inl rfl)
  have hb := (m b).2 (Or.inr (Or.inl rfl))
  have hc := (m c).2 (Or.inr (Or.inr rfl))
  have s1 := sh_union (dW a ha) (measurable_Near' t a)
  have s2 := sh_union (disjoint_union_left.2 ⟨dW b hb, dQ a ha b hb ab⟩) (measurable_Near' t b)
  have s3 := sh_union (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨dW c hc, dQ a ha c hc ac⟩, dQ b hb c hc bc⟩)
    (measurable_Near' t c)
  have s4 := sh_mono (subset_univ (((Event G T x t ∪ Near' G T x t a) ∪ Near' G T x t b) ∪ Near' G T x t c))
  rw [sh_univ] at s4
  linarith

omit [Fintype V] in
lemma frame_of_base (hx : TakeOver.Position G x) {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) :
    Frame (un (x a)) (un (x b)) (un (x c)) :=
  ⟨norm_un (hx.ne_zero _), norm_un (hx.ne_zero _), norm_un (hx.ne_zero _), inner_un (hx.orth _ _ ab),
    inner_un (hx.orth _ _ ac), inner_un (hx.orth _ _ bc)⟩

/-- `d` neighbours that count: at least the share `Q*(2) - m (d - 2)`, `best/18 ≤ m ≤ best/6`. -/
lemma near_ge_slope (hx : TakeOver.Position G x) {t : Finset V} {a b c : V} (ht : ∀ z ∈ t, z = a ∨ z = b ∨ z = c)
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) {m : ℝ}
    (m1 : best / 18 ≤ m) (m2 : m ≤ best / 6) :
    (1 - best) / 3 - m * (deg G T t a - 2) ≤ sh (Near' G T x t a) := by
  have h := mates_le (frame_of_base hx ab ac bc) (u := fun u : {u // Counts G T t a u} => un (x u))
    (fun j => norm_un (hx.ne_zero _)) (fun j => inner_un (hx.orth _ _ j.2.1))
  have q := Qstar_ge m1 m2 (deg G T t a)
  unfold deg at *
  refine q.trans (h.trans (sh_mono ?_))
  rintro p ⟨⟨h1, h2⟩, h3⟩
  refine ⟨fun z hz hza => ?_, fun u hu => h3 ⟨u, hu⟩⟩
  rcases ht z hz with rfl | rfl | rfl
  exacts [absurd rfl hza, h1, h2]

/-- The slope `best/18`. -/
lemma near_ge (hx : TakeOver.Position G x) {t : Finset V} {a b c : V} (ht : ∀ z ∈ t, z = a ∨ z = b ∨ z = c)
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) :
    (1 - best) / 3 - best / 18 * (deg G T t a - 2) ≤ sh (Near' G T x t a) :=
  near_ge_slope hx ht ab ac bc le_rfl (by have := number.1; linarith)

/-- Exactly the two neighbours `u, v` count. -/
lemma near_ge' (hx : TakeOver.Position G x) {t : Finset V} {a b c u v : V} (ht : ∀ z ∈ t, z = a ∨ z = b ∨ z = c)
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) (hd : deg G T t a ≤ 2) (hu : Counts G T t a u)
    (hv : Counts G T t a v) (uv : u ≠ v) :
    (1 - best) / 3 - best / 18 * (deg G T t a - 2) + gain (csq (x u) (x v)) ≤ sh (Near' G T x t a) := by
  have h := incidence (frame_of_base hx ab ac bc) (norm_un (hx.ne_zero u)) (norm_un (hx.ne_zero v))
    (inner_un (hx.orth _ _ hu.1)) (inner_un (hx.orth _ _ hv.1))
  rw [← csq_un] at h
  have only : ∀ w, Counts G T t a w → w = u ∨ w = v := by
    intro w hw
    by_contra hn
    push Not at hn
    have hd' : (Finset.univ.filter (Counts G T t a)).card ≤ 2 := by
      rw [← Fintype.card_subtype]; exact hd
    have : ({w, u, v} : Finset V) ⊆ Finset.univ.filter (Counts G T t a) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simpa
    have := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨w, u, v, hn.1, hn.2, uv, rfl⟩] at this
    omega
  have two : deg G T t a = 2 := by
    refine le_antisymm hd ?_
    unfold deg
    rw [Fintype.card_subtype, ← Finset.card_pair uv]
    refine Finset.card_le_card fun z hz => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simpa
  have e : (1 - best) / 3 - best / 18 * (((2 : ℕ) : ℝ) - 2) = 1 - 8 / Real.pi * th (Real.pi / 4) := by
    rw [best_eq]; push_cast; ring
  rw [two, e]
  refine h.trans (sh_mono ?_)
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  refine ⟨fun z hz hza => ?_, fun w hw => ?_⟩
  · rcases ht z hz with rfl | rfl | rfl
    exacts [absurd rfl hza, h1, h2]
  · rcases only w hw with rfl | rfl
    exacts [h3, h4]

end Base

/-! ### 3. The theorem -/

/-- **The core.**  Five different rays, each at a right angle to the next; for each a base in which both ring
neighbours count and at most two rays do; at most 11 bases, on average at most two neighbours that count.  There
is no such system.  (Right angles of the ring may lie in bases: the remark at the end of math-model 001.) -/
theorem noRing_core {V : Type} [Fintype V] (x : V → E) (hK : IsKS x)
    (hT : ((orthGraph x).cliqueFinset 3).card ≤ 11)
    (hsum : ∑ t ∈ (orthGraph x).cliqueFinset 3, ∑ a ∈ t, deg (orthGraph x) ((orthGraph x).cliqueFinset 3) t a ≤
      6 * ((orthGraph x).cliqueFinset 3).card)
    {v : Fin 5 → V} (inj : Function.Injective v) (adj : ∀ i, (orthGraph x).Adj (v i) (v (i + 1)))
    {τ : Fin 5 → Finset V} (hτ : ∀ i, τ i ∈ (orthGraph x).cliqueFinset 3) (hτv : ∀ i, v i ∈ τ i)
    (hτd : ∀ i, deg (orthGraph x) ((orthGraph x).cliqueFinset 3) (τ i) (v i) ≤ 2)
    (cnt : ∀ i, Counts (orthGraph x) ((orthGraph x).cliqueFinset 3) (τ i) (v i) (v (i + 1)) ∧
      Counts (orthGraph x) ((orthGraph x).cliqueFinset 3) (τ i) (v i) (v (i - 1))) : False := by
  set G := orthGraph x with hG
  set T := G.cliqueFinset 3 with hTT
  have hx : TakeOver.Position G x := ks_position hK
  set g : Fin 5 → ℝ := fun i => gain (csq (x (v (i - 1))) (x (v (i + 1)))) with hg
  -- one base
  have base : ∀ t ∈ T, dir.real (Event G T x t) ≤
      (best + best / 18 * ((∑ a ∈ t, deg G T t a : ℕ) - 6)) - ∑ i with τ i = t, g i := by
    intro t ht
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
    have one : ∀ {a b c : V}, ({a, b, c} : Finset V) ∈ T → G.Adj a b → G.Adj a c → G.Adj b c →
        (1 - best) / 3 - best / 18 * (deg G T {a, b, c} a - 2) + ∑ i with τ i = {a, b, c} ∧ v i = a, g i ≤ sh (Near' G T x {a, b, c} a) := by
      intro a b c ht ab ac bc
      have hm : ∀ z ∈ ({a, b, c} : Finset V), z = a ∨ z = b ∨ z = c := by simp
      by_cases h : ∃ i, τ i = {a, b, c} ∧ v i = a
      · obtain ⟨i, h1, h2⟩ := h
        have : (Finset.univ.filter fun i => τ i = {a, b, c} ∧ v i = a) = {i} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hj => inj (hj.2.trans h2.symm), fun hj => hj ▸ ⟨h1, h2⟩⟩
        rw [this, Finset.sum_singleton]
        have c := cnt i
        have hd := hτd i
        rw [h1, h2] at c hd
        refine near_ge' hx hm ab ac bc hd c.2 c.1 fun h => ?_
        have := inj h
        exact absurd this (by clear * -; revert i; decide)
      · push Not at h
        rw [Finset.filter_false_of_mem fun i _ hi => h i hi.1 hi.2, Finset.sum_empty, add_zero]
        exact near_ge hx hm ab ac bc
    have h1 := one ht ab ac bc
    have eb : ({b, a, c} : Finset V) = {a, b, c} := Finset.insert_comm _ _ _
    have ec : ({c, a, b} : Finset V) = {a, b, c} := by
      rw [Finset.insert_comm c a, Finset.pair_comm c b]
    have h2 := one (a := b) (b := a) (c := c) (by rw [eb]; exact ht) ab.symm bc ac
    have h3 := one (a := c) (b := a) (c := b) (by rw [ec]; exact ht) ac.symm bc.symm ab
    rw [eb] at h2
    rw [ec] at h3
    have h0 := event_add_le (G := G) (T := T) (x := x) (t := {a, b, c}) rfl ab.ne ac.ne bc.ne
    have split : ∑ i with τ i = {a, b, c}, g i = ∑ i with τ i = {a, b, c} ∧ v i = a, g i +
        ∑ i with τ i = {a, b, c} ∧ v i = b, g i + ∑ i with τ i = {a, b, c} ∧ v i = c, g i := by
      simp only [Finset.sum_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : τ i = {a, b, c}
      · have := hτv i
        rw [h] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h' | h' <;> simp [h, h', ab.ne, ac.ne, bc.ne, ab.ne', ac.ne', bc.ne']
      · simp [h]
    rw [split, Finset.sum_insert (by simp [ab.ne, ac.ne]), Finset.sum_insert (by simp [bc.ne]), Finset.sum_singleton]
    push_cast; linarith
  have tot := (ks_theorem_A hK).trans (Finset.sum_le_sum base)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.sum_fiberwise_of_maps_to (fun i _ => hτ i)] at tot
  have hs : ((∑ t ∈ T, ((∑ a ∈ t, deg G T t a : ℕ) : ℝ)) : ℝ) ≤ 6 * T.card := by exact_mod_cast hsum
  have rg := ring_ge (v := fun i => x (v i)) (fun i => hx.ne_zero _) (fun i => hx.orth _ _ (adj i))
  have sg : ∑ i, g i = 0.015 * ∑ i, csq (x (v (i - 1))) (x (v (i + 1))) - 5 * 0.000437 := by
    simp only [hg, gain, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
  have hT' : ((T.card : ℕ) : ℝ) ≤ 11 := by exact_mod_cast hT
  have b0 := number.1
  have : (T.card : ℝ) * best ≤ 11 * best := mul_le_mul_of_nonneg_right hT' (by linarith)
  have b1 := best_lt
  have k0 : best / 18 * (∑ t ∈ T, ((∑ a ∈ t, deg G T t a : ℕ) : ℝ) - T.card * 6) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have s5 : √5 < 2.236068 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- **No ring of five, on average.**  At most 11 bases, on average at most two neighbours that count per ray
of a base; every ray of the ring has at most two in the bases through it.  (More general than math-model 001,
where every ray of every base has at most two.) -/
theorem noRing_average {V : Type} [Fintype V] (x : V → E) (hK : IsKS x)
    (hT : ((orthGraph x).cliqueFinset 3).card ≤ 11) {v : Fin 5 → V} (hr : ExtraRing x v)
    (hsum : ∑ t ∈ (orthGraph x).cliqueFinset 3, ∑ a ∈ t, deg (orthGraph x) ((orthGraph x).cliqueFinset 3) t a ≤
      6 * ((orthGraph x).cliqueFinset 3).card)
    (hdeg : ∀ i, ∃ t ∈ (orthGraph x).cliqueFinset 3, v i ∈ t ∧
      deg (orthGraph x) ((orthGraph x).cliqueFinset 3) t (v i) ≤ 2) : False := by
  set G := orthGraph x with hG
  set T := G.cliqueFinset 3 with hTT
  have hx : TakeOver.Position G x := ks_position hK
  have tri : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → ({a, b, c} : Finset V) ∈ T := fun a b c h1 h2 h3 =>
    SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_iff.2 ⟨a, b, c, h1, h2, h3, rfl⟩)
  -- the five rays are different
  have ne1 : ∀ i, v i ≠ v (i + 1) := fun i => (hr.adj i).ne
  have ne2 : ∀ i, v i ≠ v (i + 2) := by
    intro i h
    have a1 := hr.adj (i + 2)
    have a2 := hr.adj (i + 3)
    have a3 := hr.adj (i + 4)
    rw [(by decide : ∀ i : Fin 5, i + 2 + 1 = i + 3) i] at a1
    rw [(by decide : ∀ i : Fin 5, i + 3 + 1 = i + 4) i] at a2
    rw [(by decide : ∀ i : Fin 5, i + 4 + 1 = i) i, h] at a3
    have := hr.extra (i + 2) _ (tri _ _ _ a1 a3.symm a2)
    rw [(by decide : ∀ i : Fin 5, i + 2 + 1 = i + 3) i] at this
    exact this ⟨by simp, by simp⟩
  have inj : Function.Injective v := by
    intro i j hij
    by_contra hne
    have : j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2 := by clear hij; revert i j; decide
    rcases this with rfl | rfl | rfl | rfl
    exacts [ne1 _ hij, ne2 _ hij, ne1 _ hij.symm, ne2 _ hij.symm]
  -- one base for each
  choose τ hτ hτv hτd using hdeg
  have cnt : ∀ i, Counts G T (τ i) (v i) (v (i + 1)) ∧ Counts G T (τ i) (v i) (v (i - 1)) := by
    intro i
    have e : i - 1 + 1 = i := by revert i; decide
    have a := hr.adj (i - 1)
    have x1 := hr.extra (i - 1)
    rw [e] at a x1
    refine ⟨⟨hr.adj i, fun h => hr.extra i _ (hτ i) ⟨hτv i, h⟩, fun hp => ?_⟩,
      ⟨a.symm, fun h => x1 _ (hτ i) ⟨h, hτv i⟩, fun hp => ?_⟩⟩
    · exact hr.extra i _ (hτ (i + 1)) ⟨hp _ (hτ _) (hτv _), hτv _⟩
    · exact x1 _ (hτ (i - 1)) ⟨hτv _, hp _ (hτ _) (hτv _)⟩
  exact noRing_core x hK hT hsum inj hr.adj hτ hτv hτd cnt

/-- **No ring of five** (math-model 001, "The loss theorem"). -/
theorem noRing : NoRing := by
  intro V _ x hK hT hdeg ⟨v, hr⟩
  refine noRing_average x hK hT hr ?_ fun i => ?_
  · rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t ht => ?_
    have c := (SimpleGraph.mem_cliqueFinset_iff.1 ht).card_eq
    calc _ ≤ ∑ a ∈ t, 2 := Finset.sum_le_sum fun a ha => hdeg t ht a ha
      _ = 6 := by rw [Finset.sum_const, c]; rfl
  · obtain ⟨t, ht, hv⟩ := hr.inBase i
    exact ⟨t, ht, hv, hdeg t ht _ hv⟩

/-! ### 4. Fewer than two neighbours -/

/-- With at most 11 bases the numbers of counting neighbours add up to at least `6 T - 1`. -/
theorem deg_sum_ge {V : Type} [Fintype V] (x : V → E) (hK : IsKS x)
    (hT : ((orthGraph x).cliqueFinset 3).card ≤ 11) :
    6 * ((orthGraph x).cliqueFinset 3).card ≤
      ∑ t ∈ (orthGraph x).cliqueFinset 3, ∑ a ∈ t, deg (orthGraph x) ((orthGraph x).cliqueFinset 3) t a + 1 := by
  set G := orthGraph x with hG
  set T := G.cliqueFinset 3 with hTT
  have hx : TakeOver.Position G x := ks_position hK
  have b0 := number.1
  have b1 := best_lt
  have base : ∀ t ∈ T, dir.real (Event G T x t) ≤ best + best / 6 * ((∑ a ∈ t, deg G T t a : ℕ) - 6) := by
    intro t ht
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
    have h0 := event_add_le (G := G) (T := T) (x := x) (t := {a, b, c}) rfl ab.ne ac.ne bc.ne
    have h1 := near_ge_slope (T := T) hx (t := {a, b, c}) (a := a) (b := b) (c := c) (by simp) ab ac bc
      (m := best / 6) (by linarith) le_rfl
    have h2 := near_ge_slope (T := T) hx (t := {a, b, c}) (a := b) (b := a) (c := c) (by simp) ab.symm bc ac
      (m := best / 6) (by linarith) le_rfl
    have h3 := near_ge_slope (T := T) hx (t := {a, b, c}) (a := c) (b := a) (c := b) (by simp) ac.symm bc.symm ab
      (m := best / 6) (by linarith) le_rfl
    rw [Finset.sum_insert (by simp [ab.ne, ac.ne]), Finset.sum_insert (by simp [bc.ne]), Finset.sum_singleton]
    push_cast; linarith
  have tot := (ks_theorem_A hK).trans (Finset.sum_le_sum base)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at tot
  have hT' : ((T.card : ℕ) : ℝ) ≤ 11 := by exact_mod_cast hT
  have : (T.card : ℝ) * best ≤ 11 * best := mul_le_mul_of_nonneg_right hT' (by linarith)
  by_contra hn
  have hn' : ∑ t ∈ T, ∑ a ∈ t, deg G T t a + 2 ≤ 6 * T.card := by omega
  have hs : (∑ t ∈ T, ((∑ a ∈ t, deg G T t a : ℕ) : ℝ)) + 2 ≤ 6 * T.card := by exact_mod_cast hn'
  have := mul_le_mul_of_nonneg_left (by linarith : (∑ t ∈ T, ((∑ a ∈ t, deg G T t a : ℕ) : ℝ)) - T.card * 6 ≤ -2)
    (by linarith : 0 ≤ best / 6)
  linarith

/-- **At most one incidence with fewer than two** (math-model 001, second statement). -/
theorem atMostOne : AtMostOne := by
  intro V _ x hK hT hdeg t ht a ha s hs b hb h1 h2
  by_contra hne
  have h := deg_sum_ge x hK hT
  set G := orthGraph x with hG
  set T := G.cliqueFinset 3 with hTT
  have e : ∑ t ∈ T, ∑ a ∈ t, deg G T t a = ∑ p ∈ T.sigma id, deg G T p.1 p.2 := by rw [Finset.sum_sigma]; rfl
  have c : ∑ p ∈ T.sigma id, 2 = 6 * T.card := by
    rw [Finset.sum_sigma, Finset.sum_congr rfl (g := fun _ => 6) fun r hr => by
      have := (SimpleGraph.mem_cliqueFinset_iff.1 hr).card_eq
      rw [Finset.sum_const, id, this]; rfl, Finset.sum_const, smul_eq_mul, mul_comm]
  have ne : (⟨t, a⟩ : Σ _ : Finset V, V) ≠ ⟨s, b⟩ := fun h => hne (by cases h; exact ⟨rfl, rfl⟩)
  have m1 : (⟨t, a⟩ : Σ _ : Finset V, V) ∈ T.sigma id := Finset.mem_sigma.2 ⟨ht, ha⟩
  have m2 : (⟨s, b⟩ : Σ _ : Finset V, V) ∈ (T.sigma id).erase ⟨t, a⟩ :=
    Finset.mem_erase.2 ⟨ne.symm, Finset.mem_sigma.2 ⟨hs, hb⟩⟩
  rw [e, ← Finset.add_sum_erase _ _ m1, ← Finset.add_sum_erase _ _ m2] at h
  rw [← Finset.add_sum_erase _ _ m1, ← Finset.add_sum_erase _ _ m2] at c
  have r : ∑ p ∈ ((T.sigma id).erase ⟨t, a⟩).erase ⟨s, b⟩, deg G T p.1 p.2 ≤
      ∑ p ∈ ((T.sigma id).erase ⟨t, a⟩).erase ⟨s, b⟩, 2 := Finset.sum_le_sum fun p hp => by
    obtain ⟨q1, q2⟩ := Finset.mem_sigma.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    exact hdeg _ q1 _ q2
  dsimp only at h c
  omega

end Independent
