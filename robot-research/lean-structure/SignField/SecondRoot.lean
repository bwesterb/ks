import SignField.Blockers

/-!
# One missed base: the missing axis costs one square root over `E` (math-model 064h, section 4)

`x` any Kochen-Specker system, `S` an independent set that meets every base except `F`; `S` with one axis of `F` reaches every ray.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField OneFailure SevenPairs

namespace SignField

variable {V : Type} {x : V → E} {S : Set V} {L K : Subfield ℝ} {F : Fin 3 → V}

/-! ### Fields between `L` and `L(√A)` -/

theorem adjoinTwo_le {s t : ℝ} (h : L ≤ K) (hs : s ∈ K) (ht : t ∈ K) : adjoinTwo L s t ≤ K := by
  refine Subfield.closure_le.2 ?_
  rintro r (hr | rfl | hr)
  · exact h hr
  · exact hs
  · rw [Set.mem_singleton_iff.1 hr]; exact ht

theorem left_mem {s t : ℝ} : s ∈ adjoinTwo L s t := Subfield.subset_closure (Or.inr (Or.inl rfl))
theorem right_mem {s t : ℝ} : t ∈ adjoinTwo L s t := Subfield.subset_closure (Or.inr (Or.inr rfl))

/-- A field of degree two arises by one square root. -/
theorem oneRoot_of_degree (h : L ≤ K) (h2 : L.relfinrank K = 2) : OneRoot L K := by
  have n : ¬K ≤ L := fun k => by rw [(Subfield.relfinrank_eq_one_iff).2 k] at h2; norm_num at h2
  obtain ⟨z, zK, zL⟩ := SetLike.not_le_iff_exists.1 n
  rw [Subfield.relfinrank_eq_finrank_of_le h] at h2
  let zz : Subfield.extendScalars h := ⟨z, zK⟩
  have fd : FiniteDimensional L (Subfield.extendScalars h) := Module.finite_of_finrank_pos (by rw [h2]; norm_num)
  have dep : ¬LinearIndependent L ![(1 : Subfield.extendScalars h), zz, zz ^ 2] := fun c => by
    have := c.fintype_card_le_finrank
    rw [h2] at this; simp at this
  rw [Fintype.not_linearIndependent_iff] at dep
  obtain ⟨c, hc, i, hi⟩ := dep
  have e : (c 0 : ℝ) + c 1 * z + c 2 * z ^ 2 = 0 := by
    have := congrArg (Subtype.val : Subfield.extendScalars h → ℝ) hc
    rw [Fin.sum_univ_three] at this
    change (c 0 : ℝ) * 1 + c 1 * z + c 2 * z ^ 2 = 0 at this
    linear_combination this
  have c2 : (c 2 : ℝ) ≠ 0 := fun k => by
    rw [k, zero_mul, add_zero] at e
    have c1 : (c 1 : ℝ) = 0 := by
      by_contra c1
      exact zL (by rw [show z = -(c 0 : ℝ) / c 1 by rw [eq_div_iff c1]; linear_combination e]; exact L.div_mem (L.neg_mem (c 0).2) (c 1).2)
    rw [c1, zero_mul, add_zero] at e
    apply hi
    fin_cases i <;> exact Subtype.ext (by assumption)
  have two : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2
  have four : (4 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 4
  set w := 2 * (c 2 : ℝ) * z + c 1 with hw
  have w2 : w ^ 2 ∈ L := by
    rw [show w ^ 2 = (c 1 : ℝ) ^ 2 - 4 * c 0 * c 2 by rw [hw]; linear_combination 4 * (c 2 : ℝ) * e]
    exact L.sub_mem (L.pow_mem (c 1).2 2) (L.mul_mem (L.mul_mem four (c 0).2) (c 2).2)
  have wL : w ∉ L := fun k => zL (by
    rw [show z = (w - c 1) / (2 * c 2) by rw [eq_div_iff (mul_ne_zero two_ne_zero c2), hw]; ring]
    exact L.div_mem (L.sub_mem k (c 1).2) (L.mul_mem two (c 2).2))
  have wK : w ∈ K := K.add_mem (K.mul_mem (K.mul_mem (h two) (h (c 2).2)) zK) (h (c 1).2)
  refine ⟨w, w2, ?_⟩
  have le : adjoinTwo L w 1 ≤ K := adjoinTwo_le h wK K.one_mem
  have m := Subfield.relfinrank_mul_relfinrank (le_adjoinTwo L w 1) le
  rw [CosineField.degree_two w2 wL L.one_mem, Subfield.relfinrank_eq_finrank_of_le h, h2] at m
  exact le_antisymm (Subfield.relfinrank_eq_one_iff.1 (by omega)) le

/-- A field between `L` and `L(√A)` is one of the two. -/
theorem oneRoot_between {s : ℝ} (hs : s ^ 2 ∈ L) (h : L ≤ K) (h' : K ≤ adjoinTwo L s 1) : OneRoot L K := by
  have m := Subfield.relfinrank_mul_relfinrank h h'
  have triv : L.relfinrank K = 1 → OneRoot L K := fun e => by
    have := le_antisymm (Subfield.relfinrank_eq_one_iff.1 e) h
    exact ⟨1, by simp, by rw [this]; exact le_antisymm (le_adjoinTwo _ _ _) (adjoinTwo_le le_rfl L.one_mem L.one_mem)⟩
  have d : L.relfinrank (adjoinTwo L s 1) = 1 ∨ L.relfinrank (adjoinTwo L s 1) = 2 := OneRoot.degree ⟨s, hs, rfl⟩
  rcases d with d | d <;> rw [d] at m
  · exact triv (Nat.eq_one_of_mul_eq_one_right m)
  · rcases (Nat.dvd_prime Nat.prime_two).1 (Dvd.intro _ m) with e | e
    · exact triv e
    · exact oneRoot_of_degree h e

/-- **`F = E` when `S` generates.**  Only the spanning of `S` is used. -/
theorem field_eq_sign (hx : IsKS x) (hn : ¬∃ n : E, n ≠ 0 ∧ ∀ v ∈ S, ⟪n, x v⟫_ℝ = 0) (hS : Selection x S) (hr : reached x S = Set.univ) :
    cosField x = signField (partField x S) x S := by
  obtain ⟨β, hG, hk⟩ := hS.known_sign le_rfl hn
  exact le_antisymm (IslandField.cosField_le_of_known hx hG hk hr) (signField_le_cosField hx S IslandField.partField_le_cosField)

/-- **The squares of the coordinates of the three blockers** lie in `L(√D)`.  `u 0 = (0,u₁,u₂)`, `u 1 = (v₀,0,v₂)`, `u 2 = (w₀,w₁,0)`; `D ≥ 0`; `D = 0` if they lie in a plane. -/
theorem squares_root (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hL : partField x S ≤ L) {b : OrthonormalBasis (Fin 3) ℝ E} (hb : ∀ i, b i = ‖x (F i)‖⁻¹ • x (F i))
    {u : Fin 3 → V} (hu : ∀ i, u i ∈ blockers (orthGraph x) S (F i)) : ∃ D ∈ L, 0 ≤ D ∧ D = IslandField.discOf x (u 0) (u 1) (u 2) ∧ √D ∈ cosField x ∧ (∀ i j, co x b (u i) j ^ 2 ∈ rootsField L {D}) ∧
      (co x b (u 0) 1 * co x b (u 1) 2 * co x b (u 2) 0 + co x b (u 0) 2 * co x b (u 1) 0 * co x b (u 2) 1 = 0 → D = 0) := by
  have sel := selection_of_indep hx h.indep
  have cb := fun i => co_blocker hx h hb (hu i)
  have ex := fun v w => g_co (x := x) (b := b) v w (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have z0 := (cb 0).1; have z1 := (cb 1).1; have z2 := (cb 2).1
  have n0 := sel.g_self (hu 0).1; have n1 := sel.g_self (hu 1).1; have n2 := sel.g_self (hu 2).1
  rw [ex, z0] at n0; rw [ex, z1] at n1; rw [ex, z2] at n2
  have m0 : co x b (u 0) 1 ^ 2 = 1 - co x b (u 0) 2 ^ 2 := by linear_combination n0
  have m1 : co x b (u 1) 0 ^ 2 = 1 - co x b (u 1) 2 ^ 2 := by linear_combination n1
  have m2 : co x b (u 2) 0 ^ 2 = 1 - co x b (u 2) 1 ^ 2 := by linear_combination n2
  have h1 := g_mem hL (hu 0).1 (hu 1).1; have h2 := g_mem hL (hu 0).1 (hu 2).1; have h3 := g_mem hL (hu 1).1 (hu 2).1
  have ne12 : u 1 ≠ u 2 := fun e => (cb 2).2 1 (by decide) (e ▸ z1)
  have r1 := (sel.g_lt (hu 1).1 (hu 2).1 ne12).ne
  have g1 : g x (u 0) (u 1) ^ 2 = co x b (u 0) 2 ^ 2 * co x b (u 1) 2 ^ 2 := by rw [ex, z0, z1]; ring
  have g2 : g x (u 0) (u 2) ^ 2 = (1 - co x b (u 0) 2 ^ 2) * co x b (u 2) 1 ^ 2 := by rw [ex, z0, z2, ← m0]; ring
  rw [ex, z0, z1, show (0 * co x b (u 1) 0 + co x b (u 0) 1 * 0 + co x b (u 0) 2 * co x b (u 1) 2) ^ 2 = co x b (u 0) 2 ^ 2 * co x b (u 1) 2 ^ 2 by ring] at h1
  rw [ex, z0, z2, show (0 * co x b (u 2) 0 + co x b (u 0) 1 * co x b (u 2) 1 + co x b (u 0) 2 * 0) ^ 2 = co x b (u 0) 1 ^ 2 * co x b (u 2) 1 ^ 2 by ring, m0] at h2
  have e3 : g x (u 1) (u 2) ^ 2 = (1 - co x b (u 1) 2 ^ 2) * (1 - co x b (u 2) 1 ^ 2) := by rw [ex, z1, z2, ← m1, ← m2]; ring
  rw [e3] at h3 r1
  obtain ⟨inU, -⟩ := IslandField.root_field h1 h2 h3 r1
  set D := IslandField.disc (co x b (u 0) 2 ^ 2 * co x b (u 1) 2 ^ 2) ((1 - co x b (u 0) 2 ^ 2) * co x b (u 2) 1 ^ 2) ((1 - co x b (u 1) 2 ^ 2) * (1 - co x b (u 2) 1 ^ 2)) with hD
  have LK : L ≤ rootsField L {D} := fun z hz => Subfield.subset_closure (Or.inl hz)
  have four : (4 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 4
  have a02 := pow_ne_zero 2 ((cb 0).2 2 (by decide)); have a01 := pow_ne_zero 2 ((cb 0).2 1 (by decide))
  rw [m0] at a01
  have one := (rootsField L {D}).one_mem
  have V2 : co x b (u 1) 2 ^ 2 ∈ rootsField L {D} := by have := Subfield.div_mem _ (LK h1) inU; rwa [mul_div_cancel_left₀ _ a02] at this
  have W2 : co x b (u 2) 1 ^ 2 ∈ rootsField L {D} := by
    have := Subfield.div_mem _ (LK h2) (Subfield.sub_mem _ one inU); rwa [mul_div_cancel_left₀ _ a01] at this
  have zero : (0 : ℝ) ^ 2 ∈ rootsField L {D} := by rw [zero_pow two_ne_zero]; exact Subfield.zero_mem _
  have inF : ∀ i j, co x b (u i) j ^ 2 ∈ cosField x := fun i j => by
    have : co x b (u i) j ^ 2 = cosSq (x (F j)) (x (u i)) := by rw [co, hb, ← g_sq]; rfl
    rw [this]; exact Subfield.subset_closure ⟨F j, u i, rfl⟩
  refine ⟨D, ?_, ?_, ?_, ?_, fun i j => ?_, fun c => ?_⟩
  · exact L.sub_mem (L.pow_mem (L.sub_mem (L.sub_mem (L.sub_mem L.one_mem h1) h2) h3) 2) (L.mul_mem (L.mul_mem (L.mul_mem four h1) h2) h3)
  · rw [hD, IslandField.disc_square]; positivity
  · rw [hD, IslandField.discOf, ← g_sq, ← g_sq, ← g_sq, g1, g2, e3]
  · rw [hD, IslandField.disc_square, Real.sqrt_sq_eq_abs, ← m0, ← m1, ← m2]
    have k := (cosField x).sub_mem ((cosField x).mul_mem ((cosField x).mul_mem (inF 0 2) (inF 1 0)) (inF 2 1)) ((cosField x).mul_mem ((cosField x).mul_mem (inF 0 1) (inF 1 2)) (inF 2 0))
    rcases abs_choice (co x b (u 0) 2 ^ 2 * co x b (u 1) 0 ^ 2 * co x b (u 2) 1 ^ 2 - co x b (u 0) 1 ^ 2 * co x b (u 1) 2 ^ 2 * co x b (u 2) 0 ^ 2) with e | e <;> rw [e]
    exacts [k, (cosField x).neg_mem k]
  · fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [z0]; exact zero
    · rw [m0]; exact Subfield.sub_mem _ one inU
    · exact inU
    · rw [m1]; exact Subfield.sub_mem _ one V2
    · rw [z1]; exact zero
    · exact V2
    · rw [m2]; exact Subfield.sub_mem _ one W2
    · exact W2
    · rw [z2]; exact zero
  · rw [hD, IslandField.disc_square, ← m0, ← m1, ← m2]
    have : co x b (u 0) 2 ^ 2 * co x b (u 1) 0 ^ 2 * co x b (u 2) 1 ^ 2 - co x b (u 0) 1 ^ 2 * co x b (u 1) 2 ^ 2 * co x b (u 2) 0 ^ 2 = 0 := by
      linear_combination (co x b (u 0) 2 * co x b (u 1) 0 * co x b (u 2) 1 - co x b (u 0) 1 * co x b (u 1) 2 * co x b (u 2) 0) * c
    rw [this]; ring

/-- **An axis from three rays of `S`**: `p`, `q`, `r` independent rays of `S`, `e` a unit vector along the axis with `e·q = 0`, `e·p ≠ 0`.  The axis is defined over any field that
contains `L`, the labels, `(e·p)²` and `(e·p)(e·r)/(p·r)`. -/
theorem axis_kray (sel : Selection x S) (hL : partField x S ≤ K) {i : Fin 3 → V} (hi : ∀ m, i m ∈ S) (li : LinearIndependent ℝ (fun m => ‖x (i m)‖⁻¹ • x (i m)))
    (all : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t x a b c ∈ K) {e : E} (e0 : ⟪e, ‖x (i 0)‖⁻¹ • x (i 0)⟫_ℝ ≠ 0) (e1 : ⟪e, ‖x (i 1)‖⁻¹ • x (i 1)⟫_ℝ = 0)
    (h0 : ⟪e, ‖x (i 0)‖⁻¹ • x (i 0)⟫_ℝ ^ 2 ∈ K) (h2 : ⟪e, ‖x (i 0)‖⁻¹ • x (i 0)⟫_ℝ * (⟪e, ‖x (i 2)‖⁻¹ • x (i 2)⟫_ℝ / g x (i 2) (i 0)) ∈ K) :
    ∃ β : Module.Basis (Fin 3) ℝ E, GramIn K β ∧ (∀ v ∈ S, IsKRay K β (x v)) ∧ IsKRay K β e := by
  obtain ⟨β, hβ⟩ := sel.basis hi li
  have hG := sel.gramIn hL hi hβ (all _ (hi 0) _ (hi 1) _ (hi 2))
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ⟪e, ‖x (i 0)‖⁻¹ • x (i 0)⟫_ℝ := ⟨_, rfl⟩
  rw [← hP] at e0 h0 h2
  have dots : ∀ m, ⟪P • e, β m⟫_ℝ = P * ((g x (i m) (i 0))⁻¹ * ⟪e, ‖x (i m)‖⁻¹ • x (i m)⟫_ℝ) := fun m => by
    rw [hβ m, real_inner_smul_left, real_inner_smul_right _ (‖x (i m)‖⁻¹ • x (i m))]
  refine ⟨β, hG, fun v hv => sel.kray hL hi hβ hG hv fun m _ => all _ hv _ (hi 0) _ (hi m), isKRay_iff.2 ⟨?_, P • e, kvec_of_dots hG fun m => ?_, _,
    (inv_smul_smul₀ e0 e).symm⟩⟩
  · rintro rfl; rw [inner_zero_left] at hP; exact e0 hP
  · rw [dots]
    have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rw [← hP, sel.g_self (hi 0), inv_one, one_mul, ← pow_two]; exact h0
    · rw [e1, mul_zero, mul_zero]; exact K.zero_mem
    · rw [← div_eq_inv_mul]; exact h2

/-- **Section 4**: if `S` with one axis of the missed base reaches every ray, then `F` lies in `E(r)` with `r² ∈ L`; for independent blockers `r = √D`,
`D = (1−p−q−r)² − 4pqr` for their three squared cosines. -/
theorem root_of_axis (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) {i : Fin 3} (hr : reached x (insert (F i) S) = Set.univ) {u : Fin 3 → V}
    (hu : ∀ i, u i ∈ blockers (orthGraph x) S (F i)) : ∃ r : ℝ, r ^ 2 ∈ partField x S ∧ (∀ T, signField (partField x S) x S = adjoinTwo (partField x S) T 1 →
      cosField x ≤ adjoinTwo (partField x S) T r) ∧ (LinearIndependent ℝ (fun i => x (u i)) → r = √(IslandField.discOf x (u 0) (u 1) (u 2)) ∧ r ∈ cosField x) := by
  set L := partField x S with hLL
  have sel := selection_of_indep hx h.indep
  obtain ⟨hz, hn⟩ := zero_label hx h (L := L) le_rfl
  have axes : IsAxes (x ∘ F) := ⟨fun i => hx.ne_zero _, fun i j ij => (h.base i j ij).2⟩
  obtain ⟨b, hb⟩ := axes.basis
  replace hb : ∀ i, b i = ‖x (F i)‖⁻¹ • x (F i) := hb
  have cb := fun i => co_blocker hx h hb (hu i)
  have ex := fun v w => g_co (x := x) (b := b) v w (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨D, DL, D0, De, DF, sq, dep⟩ := squares_root hx h (L := L) le_rfl hb hu
  -- it is enough to know one axis over the larger field
  have finish : ∀ (T : ℝ) (j : Fin 3) (r : ℝ), (∃ β : Module.Basis (Fin 3) ℝ E, GramIn (adjoinTwo L T r) β ∧ (∀ v ∈ S, IsKRay (adjoinTwo L T r) β (x v)) ∧
      IsKRay (adjoinTwo L T r) β (b j)) → cosField x ≤ adjoinTwo L T r := fun T j r ⟨β, hG, hS, hj⟩ => by
    refine IslandField.cosField_le_of_known hx hG (Y := insert (F j) S) ?_ ?_
    · rintro v (rfl | hv)
      · obtain ⟨q, hq, -, c, c0, e⟩ := hj.vec
        rw [hb] at e
        refine isKRay_iff.2 ⟨hx.ne_zero _, q, hq, ‖x (F j)‖ * c, ?_⟩
        rw [← smul_smul, ← e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hx.ne_zero _)), one_smul]
      · exact hS v hv
    · have sub : S ⊆ reached x (insert (F j) S) := fun v hv => .start v (Or.inr hv)
      have al := axes_reached hx h sub (i := j) (.start _ (Or.inl rfl))
      refine Set.eq_univ_of_univ_subset (hr ▸ reached_mono fun v hv => ?_)
      rcases hv with rfl | hv
      exacts [al i, sub hv]
  have signs : ∀ T, signField L x S = adjoinTwo L T 1 → ∀ r, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t x a b c ∈ adjoinTwo L T r := fun T eT r a ha b hb c hc =>
    adjoinTwo_le (le_adjoinTwo _ _ _) left_mem (Subfield.one_mem _) (eT ▸ t_mem_signField (L := L) ha hb hc)
  have dist : ∀ i j, i ≠ j → u i ≠ u j := fun i j ij e => (cb j).2 i ij (e ▸ (cb i).1)
  by_cases det : co x b (u 0) 1 * co x b (u 1) 2 * co x b (u 2) 0 + co x b (u 0) 2 * co x b (u 1) 0 * co x b (u 2) 1 = 0
  · -- the three blockers in one plane: all squares in `L`
    rw [dep det] at sq
    have sqL : ∀ i j, co x b (u i) j ^ 2 ∈ L := fun i j => by
      have le : rootsField L {(0 : ℝ)} ≤ L := by
        refine Subfield.closure_le.2 ?_
        rintro r (hr | ⟨_, rfl, rfl⟩)
        · exact hr
        · rw [Real.sqrt_zero]; exact L.zero_mem
      exact le (sq i j)
    obtain ⟨n, n0, nU, nV⟩ := exists_perp (x (u 0)) (x (u 1))
    -- the third blocker lies in this plane
    have nW : ⟪n, x (u 2)⟫_ℝ = 0 := by
      have co' : ∀ v, ⟪n, x v⟫_ℝ = 0 ↔ ⟪n, b 0⟫_ℝ * co x b v 0 + ⟪n, b 1⟫_ℝ * co x b v 1 + ⟪n, b 2⟫_ℝ * co x b v 2 = 0 := fun v => by
        have : ⟪n, ‖x v‖⁻¹ • x v⟫_ℝ = ⟪n, b 0⟫_ℝ * co x b v 0 + ⟪n, b 1⟫_ℝ * co x b v 1 + ⟪n, b 2⟫_ℝ * co x b v 2 := by
          rw [← b.sum_inner_mul_inner, Fin.sum_univ_three]; rfl
        rw [← this, real_inner_smul_right, mul_eq_zero, or_iff_right (inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero v)))]
      rw [co'] at nU nV ⊢
      rw [(cb 0).1] at nU; rw [(cb 1).1] at nV; rw [(cb 2).1]
      have a := (cb 0).2 1 (by decide); have c := (cb 1).2 0 (by decide)
      refine mul_left_cancel₀ (mul_ne_zero a c) ?_
      linear_combination co x b (u 1) 0 * co x b (u 2) 1 * nU + co x b (u 0) 1 * co x b (u 2) 0 * nV - ⟪n, b 2⟫_ℝ * det
    have perp : ∀ i, ⟪n, x (u i)⟫_ℝ = 0 := fun i => by fin_cases i <;> assumption
    push Not at hn
    obtain ⟨q, hq, nq⟩ := hn n n0
    have uq : ∀ i, u i ≠ q := fun i e => nq (e ▸ perp i)
    -- two of the blockers have label zero with `q`
    have flat : lab L x (u 0) (u 1) (u 2) = 1 := by
      refine (sel.lab_one le_rfl (hu 0).1 (hu 1).1 (hu 2).1).2 ?_
      by_contra nt
      refine not_indep_of_perp n0 (fun m => ?_) (sel.indep le_rfl (i := u) (fun m => (hu m).1) nt)
      rw [real_inner_smul_right, perp, mul_zero]
    have pair : ∃ i j, i ≠ j ∧ t x (u i) (u j) q ∈ L := by
      have k := sel.lab_pairs le_rfl (hu 0).1 (hu 1).1 (hu 2).1 hq (dist 0 1 (by decide)) (dist 0 2 (by decide)) (uq 0) (dist 1 2 (by decide)) (uq 1) (uq 2)
      rw [flat] at k
      rcases k with k | k | k
      · exact ⟨0, 1, by decide, (sel.lab_one le_rfl (hu 0).1 (hu 1).1 hq).1 k.1.symm⟩
      · exact ⟨0, 2, by decide, (sel.lab_one le_rfl (hu 0).1 (hu 2).1 hq).1 k.1.symm⟩
      · exact ⟨1, 2, by decide, (sel.lab_one le_rfl (hu 1).1 (hu 2).1 hq).1 k.1.symm⟩
    obtain ⟨j, k, jk, tz⟩ := pair
    -- reference triple `u k, u j, q`; the axis `j` is at a right angle to `u j`
    have mem : ∀ m, ![u k, u j, q] m ∈ S := fun m => by
      fin_cases m
      exacts [(hu k).1, (hu j).1, hq]
    have li : LinearIndependent ℝ (fun m => ‖x (![u k, u j, q] m)‖⁻¹ • x (![u k, u j, q] m)) := by
      refine sel.indep_iff mem ?_
      have := indep_of_perp (hx.ne_zero (u k)) (hx.not_parallel (u k) (u j) (dist k j jk.symm)) (perp k) (perp j) nq
      convert this using 1
      ext m; fin_cases m <;> rfl
    obtain ⟨β, hβ⟩ := sel.basis mem li
    have hG := sel.gramIn (L := L) le_rfl mem hβ (show t x (u k) (u j) q ∈ L by rw [t_flip]; exact tz)
    obtain ⟨d, hd, dd, exd⟩ := exists_dual hG
    -- `X = (e·p) e` has inner products `(e·p)²`, 0 and `y` with the basis, and its square is in `L`
    set p := co x b (u k) j with hp
    have p0 : p ≠ 0 := (cb k).2 j jk
    have pL : p ^ 2 ∈ L := sqL k j
    set y := p * (co x b q j / g x q (u k)) with hy
    have d0 : ⟪p • b j, β 0⟫_ℝ = p ^ 2 := by
      rw [hβ, real_inner_smul_left, real_inner_smul_right]
      change p * ((g x (u k) (u k))⁻¹ * p) = _
      rw [sel.g_self (hu k).1]; ring
    have d1 : ⟪p • b j, β 1⟫_ℝ = 0 := by
      rw [hβ, real_inner_smul_left, real_inner_smul_right]
      change p * ((g x (u j) (u k))⁻¹ * co x b (u j) j) = _
      rw [(cb j).1]; ring
    have d2 : ⟪p • b j, β 2⟫_ℝ = y := by
      rw [hβ, real_inner_smul_left, real_inner_smul_right]
      change p * ((g x q (u k))⁻¹ * co x b q j) = _
      rw [hy, div_eq_inv_mul]
    have dn : ⟪d 2, d 2⟫_ℝ ≠ 0 := fun c => by
      have := dd 2 2; rw [inner_self_eq_zero.1 c, inner_zero_left, ite_eq_left rfl] at this; exact zero_ne_one this
    have quad : p ^ 2 = p ^ 4 * ⟪d 0, d 0⟫_ℝ + 2 * p ^ 2 * y * ⟪d 0, d 2⟫_ℝ + y ^ 2 * ⟪d 2, d 2⟫_ℝ := by
      have e := exd (p • b j)
      rw [Fin.sum_univ_three, d0, d1, d2, zero_smul, add_zero] at e
      have : ⟪p • b j, p • b j⟫_ℝ = p ^ 2 := by
        rw [real_inner_smul_left, real_inner_smul_right, b.inner_eq_ite, ite_eq_left rfl]; ring
      refine this.symm.trans ?_
      rw [e]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (d 0) (d 2)]; ring
    have c00 := (hd 0).inner hG (hd 0); have c02 := (hd 0).inner hG (hd 2); have c22 := (hd 2).inner hG (hd 2)
    set r := y + p ^ 2 * ⟪d 0, d 2⟫_ℝ / ⟪d 2, d 2⟫_ℝ with hr'
    have sh : p ^ 2 * ⟪d 0, d 2⟫_ℝ / ⟪d 2, d 2⟫_ℝ ∈ L := L.div_mem (L.mul_mem pL c02) c22
    have r2 : r ^ 2 ∈ L := by
      have : r ^ 2 = (p ^ 2 - (p ^ 2) ^ 2 * ⟪d 0, d 0⟫_ℝ) / ⟪d 2, d 2⟫_ℝ + (p ^ 2 * ⟪d 0, d 2⟫_ℝ / ⟪d 2, d 2⟫_ℝ) ^ 2 := by
        rw [hr']; field_simp; linear_combination (-⟪d 2, d 2⟫_ℝ) * quad
      rw [this]
      exact L.add_mem (L.div_mem (L.sub_mem pL (L.mul_mem (L.pow_mem pL 2) c00)) c22) (L.pow_mem sh 2)
    refine ⟨r, r2, fun T eT => finish T j r (axis_kray sel (le_adjoinTwo _ _ _) mem li (signs T eT r) (e := b j) ?_ ?_ ?_ ?_),
      fun l => absurd l (not_indep_of_perp n0 perp)⟩
    · exact p0
    · exact (cb j).1
    · exact le_adjoinTwo _ _ _ pL
    · change p * (co x b q j / g x q (u k)) ∈ _
      rw [← hy, show y = r - p ^ 2 * ⟪d 0, d 2⟫_ℝ / ⟪d 2, d 2⟫_ℝ by rw [hr']; ring]
      exact Subfield.sub_mem _ right_mem (le_adjoinTwo _ _ _ sh)
  · -- independent blockers: the axis 0 from `u 1`, `u 0`, `u 2`
    have rt : ∀ T, rootsField L {D} ≤ adjoinTwo L T √D := fun T => by
      refine Subfield.closure_le.2 ?_
      rintro r (hr | ⟨_, rfl, rfl⟩)
      · exact le_adjoinTwo _ _ _ hr
      · exact right_mem
    have mem : ∀ m, ![u 1, u 0, u 2] m ∈ S := fun m => by
      fin_cases m
      exacts [(hu 1).1, (hu 0).1, (hu 2).1]
    have li : LinearIndependent ℝ (fun m => ‖x (![u 1, u 0, u 2] m)‖⁻¹ • x (![u 1, u 0, u 2] m)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have k : ∀ j, c 0 * co x b (u 1) j + c 1 * co x b (u 0) j + c 2 * co x b (u 2) j = 0 := fun j => by
        have := congrArg (fun v => ⟪b j, v⟫_ℝ) hc
        rw [Fin.sum_univ_three] at this
        simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at this
        simp only [co, real_inner_smul_right]
        exact this
      have k0 := k 0; have k1 := k 1; have k2 := k 2
      rw [(cb 0).1] at k0; rw [(cb 1).1] at k1; rw [(cb 2).1] at k2
      have c0 : c 0 = 0 := mul_right_cancel₀ det (by linear_combination co x b (u 0) 2 * co x b (u 2) 1 * k0 - co x b (u 2) 0 * co x b (u 0) 2 * k1 + co x b (u 2) 0 * co x b (u 0) 1 * k2)
      have c1 : c 1 = 0 := by
        rw [c0] at k2; exact (mul_eq_zero.1 (by linear_combination k2 : c 1 * co x b (u 0) 2 = 0)).resolve_right ((cb 0).2 2 (by decide))
      have c2 : c 2 = 0 := by
        rw [c0] at k0; exact (mul_eq_zero.1 (by linear_combination k0 : c 2 * co x b (u 2) 0 = 0)).resolve_right ((cb 2).2 0 (by decide))
      intro m; fin_cases m <;> assumption
    refine ⟨√D, by rw [Real.sq_sqrt D0]; exact DL, fun T eT => finish T 0 √D (axis_kray sel (le_adjoinTwo _ _ _) mem li (signs T eT _) (e := b 0) ?_ ?_ ?_ ?_),
      fun _ => ⟨by rw [De], DF⟩⟩
    · exact (cb 1).2 0 (by decide)
    · exact (cb 0).1
    · exact rt T (sq 1 0)
    · -- `v₀ w₀ = v·w`
      change co x b (u 1) 0 * (co x b (u 2) 0 / g x (u 2) (u 1)) ∈ _
      have : g x (u 2) (u 1) = co x b (u 1) 0 * co x b (u 2) 0 := by rw [ex, (cb 1).1, (cb 2).1]; ring
      rw [mul_div_assoc', ← this, div_self (sel.g_ne (hu 2).1 (hu 1).1)]; exact Subfield.one_mem _

end SignField
