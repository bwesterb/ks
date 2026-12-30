import Mates.Quadrant
import ThreeLoose.Structure

/-!
# The number of right angles

`best = 0.0933…` is the largest share of a base with two neighbours per ray (`Polygon`).  For a ray in `k`
bases (`k ≤ 3`) with `d` neighbours that count, `Q*(d) ≥ Q*(2) - (best/6k)(d - 2)`: a line through the value at
2.  Summed over all rays of all bases the numbers of neighbours enter only through the number `E`
of extra right angles, and Theorems A and C give `T best + (best/3)(E - n) ≥ 1`, that is
`3 T + E - n ≥ 3/best = 32.1…`, so at least 33.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace Mates

open Classical TriangleRules
open StarBases TakeOver PatternRule Polygon

/-! ### 1. The function `Q*` -/

lemma sqrt_two_bounds : (1.41421:ℝ) < √2 ∧ √2 < (1.41422:ℝ) :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

lemma s_zero : s 0 = 1 / 6 := by
  have hπ := Real.pi_pos
  have h2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have p2 : (0:ℝ) < √2 := by positivity
  unfold s f
  rw [show Real.pi / (2 * (((0:ℕ):ℝ) + 1)) / 2 = Real.pi / 4 by push_cast; ring, Real.sin_pi_div_four,
    show √2 / 2 / √2 = Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three]; field_simp,
    Real.arccos_cos (by positivity) (by linarith)]
  push_cast; field_simp; norm_num

lemma s_one : s 1 = (1 - best) / 6 := by
  have hπ := Real.pi_pos
  rw [← two_q]
  unfold s f q
  push_cast
  rw [show Real.pi / (2 * (1 + 1)) / 2 = Real.pi / (2 * 4) by ring]
  field_simp; ring

/-- All polygons contain the cap: `s a ≥ (1 - 1/√2)/2`. -/
lemma s_ge (a : ℕ) : (1 - √2 / 2) / 2 ≤ s a := by
  have hπ := Real.pi_pos
  have h2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have p2 : (0:ℝ) < √2 := by positivity
  obtain ⟨l1, l2⟩ := sqrt_two_bounds
  set k : ℝ := (a:ℝ) + 1 with hk
  have k0 : 1 ≤ k := by rw [hk]; linarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)]
  set w := Real.pi / (2 * k) / 2 with hw
  have w0 : 0 < w := by positivity
  have kw : k * w = Real.pi / 4 := by rw [hw]; field_simp; norm_num
  have w1 : w ≤ Real.pi / 4 := by nlinarith
  have con := strictConcaveOn_sin_Icc.concaveOn.2 (⟨le_rfl, hπ.le⟩ : (0:ℝ) ∈ Icc 0 Real.pi)
    (⟨w0.le, by linarith⟩ : w ∈ Icc 0 Real.pi) (by linarith : 0 ≤ 1 - √2 / 2)
    (by positivity : 0 ≤ √2 / 2) (by ring)
  simp only [smul_eq_mul, mul_zero, Real.sin_zero, zero_add] at con
  have as : Real.arcsin (Real.sin w / √2) ≤ √2 / 2 * w := by
    rw [Real.arcsin_le_iff_le_sin' ⟨by nlinarith, by nlinarith⟩]
    refine le_trans (le_of_eq ?_) con
    rw [div_eq_iff p2.ne']; linear_combination (- Real.sin w / 2) * h2
  unfold s f
  rw [← hk, ← hw, Real.arccos_eq_pi_div_two_sub_arcsin,
    show Real.pi / (2 * k) = 2 * w by rw [hw]; ring]
  have e : k * (2 * w / Real.pi - 1 + 2 / Real.pi * (Real.pi / 2 - Real.arcsin (Real.sin w / √2)))
      = 2 / Real.pi * (k * w - k * Real.arcsin (Real.sin w / √2)) := by field_simp; ring
  rw [e]
  have e2 : (1 - √2 / 2) / 2 = 2 / Real.pi * (k * w - k * (√2 / 2 * w)) := by
    rw [show k * w - k * (√2 / 2 * w) = k * w * (1 - √2 / 2) by ring, kw]; field_simp; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- **The line below `Q*`.**  Every slope between `best/18` and `best/6` will do. -/
theorem Qstar_ge {m : ℝ} (h1 : best / 18 ≤ m) (h2 : m ≤ best / 6) (d : ℕ) :
    (1 - best) / 3 - m * (d - 2) ≤ Qstar d := by
  obtain ⟨l1, l2⟩ := sqrt_two_bounds
  have n1 := number.1
  have n2 := number.2
  refine Finset.le_inf' _ _ fun a ha => ?_
  have key : ∀ a b : ℕ, a ≤ b → (1 - best) / 3 - m * (((a + b : ℕ) : ℝ) - 2) ≤ s a + s b := by
    intro a b hab
    have big : ∀ c : ℕ, (1 - √2 / 2) / 2 ≤ s c := s_ge
    rcases Nat.lt_or_ge b 2 with hb | hb
    · interval_cases b <;> interval_cases a <;> push_cast <;>
        simp only [s_zero, s_one] <;> linarith
    · have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
      have hB := big b
      rcases Nat.lt_or_ge a 2 with ha | ha
      · interval_cases a
        · rw [s_zero]; push_cast; nlinarith
        · rw [s_one]; push_cast; nlinarith
      · have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
        have hA := big a
        push_cast; nlinarith
  have had : a ≤ d := by simp at ha; omega
  rcases le_total a (d - a) with h | h
  · have := key a (d - a) h
    rwa [show a + (d - a) = d by omega] at this
  · have := key (d - a) a h
    rw [show d - a + a = d by omega] at this
    linarith

/-! ### 2. The count -/

section Count
variable {V : Type} [Fintype V] {x : V → E}

lemma mem_through {v : V} {t : Finset V} :
    t ∈ through x v ↔ t ∈ (orthGraph x).cliqueFinset 3 ∧ v ∈ t := by
  unfold through; exact Finset.mem_filter

/-- The neighbours that count are neighbours at an extra right angle: the arms of the other base at
a shared ray are private. -/
lemma deg_le (hS : Stars x) {t : Finset V} (ht : t ∈ (orthGraph x).cliqueFinset 3) {v : V}
    (hv : v ∈ t) :
    deg (orthGraph x) ((orthGraph x).cliqueFinset 3) t v
      ≤ (ThreeLoose.extraGraph (orthGraph x)).degree v := by
  unfold deg
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Fintype.card_subtype]
  refine Finset.card_le_card fun u hu => ?_
  obtain ⟨-, hvu, hut, hpr⟩ := Finset.mem_filter.1 hu
  rw [SimpleGraph.mem_neighborFinset]
  refine ⟨hvu, ?_⟩
  rintro ⟨z, vz, uz⟩
  have hs : ({v, u, z} : Finset V) ∈ (orthGraph x).cliqueFinset 3 :=
    SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_iff.2 ⟨v, u, z, hvu, vz, uz, rfl⟩)
  have hvs : v ∈ ({v, u, z} : Finset V) := by simp
  have hus : u ∈ ({v, u, z} : Finset V) := by simp
  rcases hS.mates _ hs v hvs u hus hvu.ne with h | h
  · have := Finset.card_le_one.1 h.le _ (mem_through.2 ⟨ht, hv⟩) _ (mem_through.2 ⟨hs, hvs⟩)
    exact hut (this ▸ hus)
  · refine hpr fun r hr hur => ?_
    have := Finset.card_le_one.1 h.le _ (mem_through.2 ⟨hr, hur⟩) _ (mem_through.2 ⟨hs, hus⟩)
    exact this ▸ hvs

/-- **The count**: `n + 33 ≤ 3 T + E`. -/
theorem count (h : IsKS x) (hS : Stars x) :
    Fintype.card V + 33 ≤ 3 * ((orthGraph x).cliqueFinset 3).card +
      ThreeLoose.numExtra (orthGraph x) := by
  set T := (orthGraph x).cliqueFinset 3 with hT
  have n1 := number.1
  have n2 := number.2
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · obtain ⟨t, ht, -⟩ := h.uncol ∅ (by simp)
    obtain ⟨v, -⟩ := Finset.card_pos.1
      (by rw [(SimpleGraph.mem_cliqueFinset_iff.1 ht).card_eq]; norm_num : 0 < t.card)
    exact (hV.false v).elim
  obtain ⟨e, he⟩ := numbers_exist (orthGraph x) T
    (fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht) v₀
  have sum := ks_table_sum theoremC h he
  let D : V → ℝ := fun v => ((ThreeLoose.extraGraph (orthGraph x)).degree v : ℝ)
  let k : V → ℝ := fun v => ((through x v).card : ℝ)
  have k1 : ∀ v, 1 ≤ k v := fun v => by simp only [k]; exact_mod_cast hS.one v
  have k3 : ∀ v, k v ≤ 3 := fun v => by simp only [k]; exact_mod_cast hS.three v
  -- the bound for one ray of one base, depending on the ray only
  let F : V → ℝ := fun v => (1 - best) / 3 - best / 6 / k v * (D v - 2)
  have slot : ∀ t ∈ T, ∀ v ∈ t, F v ≤ Qstar (deg (orthGraph x) T t v) := by
    intro t ht v hv
    have hk := k1 v
    have hk3 := k3 v
    refine le_trans ?_ (Qstar_ge (m := best / 6 / k v) ?_ ?_ _)
    · have : ((deg (orthGraph x) T t v : ℕ) : ℝ) ≤ D v := by
        simp only [D]; exact_mod_cast deg_le hS ht hv
      have hm : 0 ≤ best / 6 / k v := by apply div_nonneg <;> linarith
      simp only [F]; nlinarith
    · rw [le_div_iff₀ (by linarith)]; nlinarith
    · rw [div_le_iff₀ (by linarith)]; nlinarith
  have three : ∀ t ∈ T, ∑ i, F (e t i) = ∑ v ∈ t, F v := by
    intro t ht
    obtain ⟨m, a⟩ := he t ht
    have inj : Function.Injective (e t) := fun i j hij => by
      by_contra hne; exact (a i j hne).ne hij
    rw [← Finset.sum_image (f := F) (s := Finset.univ) (g := e t) fun i _ j _ hij => inj hij]
    refine Finset.sum_congr (Finset.eq_of_subset_of_card_le ?_ ?_) fun _ _ => rfl
    · intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact m i
    · rw [Finset.card_image_of_injective _ inj, (SimpleGraph.mem_cliqueFinset_iff.1 ht).card_eq]
      simp
  have swap : ∀ G : V → ℝ, ∑ t ∈ T, ∑ v ∈ t, G v = ∑ v, k v * G v := by
    intro G
    have : ∀ t ∈ T, ∑ v ∈ t, G v = ∑ v, if v ∈ t then G v else 0 := by
      intro t _; rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  have up : (1:ℝ) ≤ T.card - ∑ v, k v * F v := by
    rw [← swap]
    refine sum.trans ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine sub_le_sub_left (Finset.sum_le_sum fun t ht => ?_) _
    rw [← three t ht]
    exact Finset.sum_le_sum fun i _ => slot t ht _ ((he t ht).1 i)
  have sk : ∑ v, k v = 3 * T.card := by
    have := swap fun _ => 1
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at this
    rw [← this, Finset.sum_congr rfl fun t ht => by
      rw [(SimpleGraph.mem_cliqueFinset_iff.1 ht).card_eq], Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  have sD : ∑ v, D v = 2 * (ThreeLoose.numExtra (orthGraph x) : ℝ) := by
    have := (ThreeLoose.extraGraph (orthGraph x)).sum_degrees_eq_twice_card_edges
    simp only [D]
    unfold ThreeLoose.numExtra
    exact_mod_cast this
  have kF : ∀ v, k v * F v = (1 - best) / 3 * k v - best / 6 * D v + best / 3 := by
    intro v
    have : k v ≠ 0 := by linarith [k1 v]
    simp only [F]; field_simp; ring
  rw [Finset.sum_congr rfl fun v _ => kF v, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sk, sD, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at up
  -- `1 ≤ T best + (best/3) (E - n)`
  by_contra hlt
  have : (3 * T.card + ThreeLoose.numExtra (orthGraph x) : ℝ) ≤ Fintype.card V + 32 := by
    exact_mod_cast (by omega :
      3 * T.card + ThreeLoose.numExtra (orthGraph x) ≤ Fintype.card V + 32)
  nlinarith

end Count

theorem countTheorem : CountTheorem := fun _ h hS => count h hS

/-! ### 3. Three loose bases and four bow-ties -/

section Pieces
open BowTies ThreeLoose

variable {V : Type} [Fintype V] {x : V → E} {t b : ℕ} {L : Fin t → Fin 3 → V} {W : Fin b → Fin 5 → V}

/-- Every base is one of the pieces, or half of one. -/
lemma base_cases (hP : Pieces x L W) : ∀ r ∈ (orthGraph x).cliqueFinset 3,
    (∃ j, r = Finset.univ.image (L j)) ∨
      ∃ i h, r = (Finset.univ.filter (InHalf h)).image (W i) := by
  have cl : ∀ {r}, r ∈ (orthGraph x).cliqueFinset 3 ↔ (orthGraph x).IsNClique 3 r :=
    SimpleGraph.mem_cliqueFinset_iff
  intro r hr
  have hq := cl.1 hr
  obtain ⟨p, q, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 hq.card_eq
  rcases hP.only _ (isBase_of_clique hq ab ac bc) with ⟨j, hj⟩ | ⟨i, h, hh⟩
  · refine Or.inl ⟨j, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro v hv
      have : ∃ a, v = ![p, q, c] a := by simpa [Fin.exists_fin_succ] using hv
      obtain ⟨a, rfl⟩ := this
      obtain ⟨a', e⟩ := hj a
      exact Finset.mem_image.2 ⟨a', Finset.mem_univ _, e.symm⟩
    · rw [hq.card_eq]; exact Finset.card_image_le.trans (by simp)
  · refine Or.inr ⟨i, h, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro v hv
      have : ∃ a, v = ![p, q, c] a := by simpa [Fin.exists_fin_succ] using hv
      obtain ⟨a, rfl⟩ := this
      obtain ⟨a', h', e⟩ := hh a
      exact Finset.mem_image.2 ⟨a', Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩, e.symm⟩
    · rw [hq.card_eq]
      refine Finset.card_image_le.trans ?_
      have : ∀ h : Fin 2, (Finset.univ.filter (InHalf h)).card ≤ 3 := by
        have : ∀ h : Fin 2, (@Finset.filter _ (InHalf h) (fun _ => inferInstance) Finset.univ).card ≤ 3 := by
          decide
        intro h; convert this h
      exact this h

/-- A system of loose bases and bow-ties is of the kind `Stars`. -/
theorem stars_of_pieces (hx : IsRays x) (hP : Pieces x L W) : Stars x := by
  let LS : Fin t → Finset V := fun j => Finset.univ.image (L j)
  let WS : Fin b → Fin 2 → Finset V := fun i h => (Finset.univ.filter (InHalf h)).image (W i)
  have cl : ∀ {r}, r ∈ (orthGraph x).cliqueFinset 3 ↔ (orthGraph x).IsNClique 3 r :=
    SimpleGraph.mem_cliqueFinset_iff
  have cls : ∀ r ∈ (orthGraph x).cliqueFinset 3, (∃ j, r = LS j) ∨ ∃ i h, r = WS i h :=
    base_cases hP
  have inL : ∀ {j v}, v ∈ LS j ↔ ∃ a, L j a = v := by intro j v; simp [LS]
  have inW : ∀ {i h v}, v ∈ WS i h ↔ ∃ a, InHalf h a ∧ W i a = v := by intro i h v; simp [WS]
  have thL : ∀ j a, (through x (L j a)).card ≤ 1 := by
    intro j a
    refine (Finset.card_le_card (t := {LS j}) fun r hr => ?_).trans (by simp)
    obtain ⟨hr, hv⟩ := mem_through.1 hr
    rcases cls r hr with ⟨k, rfl⟩ | ⟨i, h, rfl⟩
    · obtain ⟨a', e⟩ := inL.1 hv
      by_cases hjk : k = j
      · subst hjk; simp
      · exact absurd e (hP.apart_LL k j hjk a' a)
    · obtain ⟨a', -, e⟩ := inW.1 hv
      exact absurd e.symm (hP.apart_LW j i a a')
  have halfW : ∀ i a r, r ∈ through x (W i a) → ∃ h, InHalf h a ∧ r = WS i h := by
    intro i a r hr
    obtain ⟨hr, hv⟩ := mem_through.1 hr
    rcases cls r hr with ⟨k, rfl⟩ | ⟨i', h, rfl⟩
    · obtain ⟨a', e⟩ := inL.1 hv
      exact absurd e (hP.apart_LW k i a' a)
    · obtain ⟨a', h', e⟩ := inW.1 hv
      by_cases hi : i' = i
      · subst hi
        have := (hP.bowtie i').different e
        exact ⟨h, this ▸ h', rfl⟩
      · exact absurd e (hP.apart_WW i' i hi a' a)
  have thW : ∀ i a, a ≠ 0 → (through x (W i a)).card ≤ 1 := by
    intro i a ha
    refine Finset.card_le_one.2 fun r hr r' hr' => ?_
    obtain ⟨h, h1, rfl⟩ := halfW i a r hr
    obtain ⟨h', h2, rfl⟩ := halfW i a r' hr'
    have key : ∀ (a : Fin 5) (h h' : Fin 2), a ≠ 0 → InHalf h a → InHalf h' a → h = h' := by decide
    rw [key a h h' ha h1 h2]
  have thW2 : ∀ i a, (through x (W i a)).card ≤ 2 := by
    intro i a
    refine (Finset.card_le_card (t := Finset.univ.image (WS i)) fun r hr => ?_).trans
      (Finset.card_image_le.trans (by simp))
    obtain ⟨h, -, rfl⟩ := halfW i a r hr
    exact Finset.mem_image_of_mem _ (Finset.mem_univ h)
  have pos : ∀ v, 1 ≤ (through x v).card := by
    intro v
    refine Finset.card_pos.2 ?_
    rcases hP.cover v with ⟨j, a, rfl⟩ | ⟨i, a, rfl⟩
    · refine ⟨_, mem_through.2 ⟨cl.2 (clique_of_isBase hx (hP.base j)), ?_⟩⟩
      fin_cases a <;> simp
    · have h1 := cl.2 (clique_of_isBase hx (hP.bowtie i).base₁)
      have h2 := cl.2 (clique_of_isBase hx (hP.bowtie i).base₂)
      have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by revert a; decide
      rcases this with rfl | rfl | rfl | rfl | rfl
      exacts [⟨_, mem_through.2 ⟨h1, by simp⟩⟩, ⟨_, mem_through.2 ⟨h1, by simp⟩⟩,
        ⟨_, mem_through.2 ⟨h1, by simp⟩⟩, ⟨_, mem_through.2 ⟨h2, by simp⟩⟩,
        ⟨_, mem_through.2 ⟨h2, by simp⟩⟩]
  refine ⟨pos, fun v => ?_, fun r hr v hv w hw hvw => ?_⟩
  · rcases hP.cover v with ⟨j, a, rfl⟩ | ⟨i, a, rfl⟩
    · exact (thL j a).trans (by norm_num)
    · exact (thW2 i a).trans (by norm_num)
  · rcases cls r hr with ⟨j, rfl⟩ | ⟨i, h, rfl⟩
    · obtain ⟨a, rfl⟩ := inL.1 hv
      exact Or.inl (le_antisymm (thL j a) (pos _))
    · obtain ⟨a, -, rfl⟩ := inW.1 hv
      obtain ⟨a', -, rfl⟩ := inW.1 hw
      by_cases ha : a = 0
      · refine Or.inr (le_antisymm (thW i a' fun ha' => hvw ?_) (pos _))
        rw [ha, ha']
      · exact Or.inl (le_antisymm (thW i a ha) (pos _))

/-- `t` loose bases and `b` bow-ties: at least `3 t + 5 b` rays and at most `t + 2 b` bases. -/
theorem card_pieces (hx : IsRays x) (hP : Pieces x L W) :
    3 * t + 5 * b ≤ Fintype.card V ∧ ((orthGraph x).cliqueFinset 3).card ≤ t + 2 * b := by
  constructor
  · let g : (Fin t × Fin 3) ⊕ (Fin b × Fin 5) → V :=
      Sum.elim (fun q => L q.1 q.2) fun q => W q.1 q.2
    have inj : Function.Injective g := by
      rintro (⟨j, a⟩ | ⟨i, a⟩) (⟨j', a'⟩ | ⟨i', a'⟩) e
      · have e : L j a = L j' a' := e
        by_cases hj : j = j'
        · subst hj
          by_cases ha : a = a'
          · rw [ha]
          · exact absurd e (hx.ne_of_orth (hP.base j a a' ha))
        · exact absurd e (hP.apart_LL j j' hj a a')
      · exact absurd e (hP.apart_LW j i' a a')
      · exact absurd e.symm (hP.apart_LW j' i a' a)
      · have e : W i a = W i' a' := e
        by_cases hi : i = i'
        · subst hi; rw [(hP.bowtie i).different e]
        · exact absurd e (hP.apart_WW i i' hi a a')
    have := Fintype.card_le_of_injective g inj
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
    omega
  · let g : Fin t ⊕ (Fin b × Fin 2) → Finset V :=
      Sum.elim (fun j => Finset.univ.image (L j))
        fun q => (Finset.univ.filter (InHalf q.2)).image (W q.1)
    have : (orthGraph x).cliqueFinset 3 ⊆ Finset.univ.image g := by
      intro r hr
      rcases base_cases hP r hr with ⟨j, rfl⟩ | ⟨i, h, rfl⟩
      · exact Finset.mem_image.2 ⟨Sum.inl j, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.2 ⟨Sum.inr (i, h), Finset.mem_univ _, rfl⟩
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
    simp [Fintype.card_sum, Fintype.card_prod]
    omega

/-- **Loose bases and `b` bow-ties**: at least `33 - b` extra right angles, whatever the number of
loose bases. -/
theorem extra_ge (h : IsKS x) (hP : Pieces x L W) : 33 ≤ b + numExtra (orthGraph x) := by
  have h1 := count h (stars_of_pieces h.isRays hP)
  obtain ⟨h2, h3⟩ := card_pieces h.isRays hP
  omega

end Pieces

/-- **Three loose bases and four bow-ties: 29.** -/
theorem twentyNine : TwentyNine := fun _ h _ _ hP => by
  have := extra_ge h hP
  omega

/-- **29 rays, 11 bases, three loose bases: 29**, for a smallest system. -/
theorem twentyNineSmallest : TwentyNineSmallest := by
  intro V _ x h hn hT hl
  obtain ⟨b, L, W, hP, hb⟩ := ThreeLoose.pieces_of_count h hl (by omega)
  have := extra_ge h.ks hP
  omega

end Mates
