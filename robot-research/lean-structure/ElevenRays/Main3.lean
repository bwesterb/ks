import ElevenRays.Main2
import TwelveEquality.Critical

/-!
# Section 6 of 070c: large subsets of small Kochen-Specker systems

`FourteenInteriors` (Statement.lean), the theorem of 047f, is the ONLY hypothesis, and only of `omit_fourteen` and `omit_fourteen_coordinates`.
-/

open scoped InnerProductSpace
open TriangleRules TwelveEquality
open CosineField hiding Congruent

namespace ElevenRays

variable {V : Type} {x : V → E}

/-! ### By hand: rays that three coordinate planes do not cover -/

/-- **Rays not covered by the three planes of any orthonormal frame**: `K = L`. -/
theorem not_covered (hx : BowTies.IsRays x) (h11 : AtLeast 11 V) (n : ∀ e : Fin 3 → E, Orthonormal ℝ e → ∃ v, ∀ i, ⟪e i, x v⟫_ℝ ≠ 0) : Fields.coordField x = cosField x :=
  field_determined hx h11 fun ⟨e, he⟩ => by
    obtain ⟨v, hv⟩ := n e he.frame
    obtain ⟨i, hi⟩ := he.cover v
    exact hv i hi

/-- The rays on the axes of `e`. -/
def axisRays (e : Fin 3 → E) (x : V → E) : Set V := {v | ∃ i, ∀ j, j ≠ i → ⟪e j, x v⟫_ℝ = 0}

theorem covered_hubs (hx : BowTies.IsRays x) {e : Fin 3 → E} (he : Orthonormal ℝ e) (cov : ∀ v, ∃ i, ⟪e i, x v⟫_ℝ = 0) : OddTransversal.Hubs (orthGraph x) Set.univ (axisRays e x) := by
  have par : ∀ {n m : E} {a b : V}, n ≠ 0 → (∀ r : ℝ, m ≠ r • n) → ⟪n, x a⟫_ℝ = 0 → ⟪m, x a⟫_ℝ = 0 → ⟪n, x b⟫_ℝ = 0 → ⟪m, x b⟫_ℝ = 0 → a = b := fun {n m a b} n0 mn h1 h2 h3 h4 => by
    by_contra ab
    obtain ⟨r, hr⟩ := Fields.parallel_of_orth n0 mn (hx.ne_zero a) h1 h2 h3 h4
    exact hx.not_parallel a b ab r hr
  have em : ∀ {i j : Fin 3}, i ≠ j → ∀ r : ℝ, e j ≠ r • e i := fun {i j} ij r h => by
    have := unit_e he j
    rw [h, real_inner_smul_left, ← h, he.2 ij, mul_zero] at this; exact zero_ne_one this
  -- one ray per axis
  have axis : ∀ {i a b}, (∀ j, j ≠ i → ⟪e j, x a⟫_ℝ = 0) → (∀ j, j ≠ i → ⟪e j, x b⟫_ℝ = 0) → a = b := fun {i a b} ha hb => by
    have k1 : i + 1 ≠ i := OddTransversal.n1 i
    have k2 : i + 2 ≠ i := OddTransversal.n2 i
    have k3 : i + 1 ≠ i + 2 := by clear * -; revert i; decide
    exact par (he.ne_zero (i + 1)) (em k3) (ha _ k1) (ha _ k2) (hb _ k1) (hb _ k2)
  have diff : ∀ {i i' a b}, (∀ j, j ≠ i → ⟪e j, x a⟫_ℝ = 0) → (∀ j, j ≠ i' → ⟪e j, x b⟫_ℝ = 0) → i ≠ i' → ⟪x a, x b⟫_ℝ = 0 := fun {i i' a b} ha hb ii => by
    have z : ∀ m, ⟪e m, x a⟫_ℝ * ⟪e m, x b⟫_ℝ = 0 := fun m => by
      by_cases mi : m = i
      · rw [hb m (mi ▸ ii), mul_zero]
      · rw [ha m mi, zero_mul]
    rw [expand he, z, z, z]; ring
  have self : ∀ {i a}, (∀ j, j ≠ i → ⟪e j, x a⟫_ℝ = 0) → ⟪e i, x a⟫_ℝ ≠ 0 := fun {i a} ha z => hx.ne_zero a (ext_coords he fun j => by
    rw [inner_zero_right]; by_cases ji : j = i
    · rw [ji, z]
    · exact ha j ji)
  have along : ∀ {i a} (v : V), (∀ j, j ≠ i → ⟪e j, x a⟫_ℝ = 0) → ⟪x v, x a⟫_ℝ = 0 → ⟪e i, x v⟫_ℝ = 0 := fun {i a} v ha h => by
    obtain ⟨j, ji, jk, -⟩ := third i (i + 1) (OddTransversal.n1 i)
    rw [expand3 he (OddTransversal.n1 i) ji jk, ha _ (OddTransversal.n1 i), ha _ ji] at h
    exact (mul_eq_zero.1 (by linarith : ⟪e i, x v⟫_ℝ * ⟪e i, x a⟫_ℝ = 0)).resolve_right (self ha)
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_, ?_⟩
  · rintro a ⟨i, ha⟩ b ⟨i', hb⟩ ab
    exact ⟨ab, diff ha hb fun e => ab (axis ha (e ▸ hb))⟩
  · rintro v - hv a - b - ab ⟨-, va⟩ ⟨-, vb⟩
    refine ⟨ab, ?_⟩
    obtain ⟨i, hi⟩ := cov v
    have nz : ∀ j, j ≠ i → ⟪e j, x v⟫_ℝ ≠ 0 := fun j ji z => hv (by
      obtain ⟨k, ki, kj, all⟩ := third i j ji
      exact ⟨k, fun m mk => by rcases all m with rfl | rfl | rfl; exacts [hi, z, absurd rfl mk]⟩)
    -- a neighbour lies in the same plane or on its axis
    have side : ∀ w, ⟪x v, x w⟫_ℝ = 0 → ⟪e i, x w⟫_ℝ = 0 ∨ ∀ j, j ≠ i → ⟪e j, x w⟫_ℝ = 0 := fun w hw => by
      obtain ⟨m, hm⟩ := cov w
      by_cases mi : m = i
      · exact Or.inl (mi ▸ hm)
      obtain ⟨k, ki, km, all⟩ := third i m mi
      rw [expand3 he mi ki km, hi, hm] at hw
      have hk : ⟪e k, x w⟫_ℝ = 0 := (mul_eq_zero.1 (by linarith : ⟪e k, x v⟫_ℝ * ⟪e k, x w⟫_ℝ = 0)).resolve_left (nz k ki)
      exact Or.inr fun j ji => by rcases all j with rfl | rfl | rfl; exacts [absurd rfl ji, hm, hk]
    have mix : ∀ a b, ⟪e i, x a⟫_ℝ = 0 → (∀ j, j ≠ i → ⟪e j, x b⟫_ℝ = 0) → ⟪x a, x b⟫_ℝ = 0 := fun a b ha hb => by
      obtain ⟨j, ji, jk, -⟩ := third i (i + 1) (OddTransversal.n1 i)
      rw [expand3 he (OddTransversal.n1 i) ji jk, ha, hb _ (OddTransversal.n1 i), hb _ ji]; ring
    rcases side a va with ha | ha <;> rcases side b vb with hb | hb
    · refine absurd (par (hx.ne_zero v) (fun r h => ?_) va ha vb hb) ab
      have := unit_e he i
      rw [h, real_inner_smul_left, ← h, real_inner_comm, hi, mul_zero] at this; exact zero_ne_one this
    · exact mix a b ha hb
    · rw [real_inner_comm]; exact mix b a hb ha
    · exact absurd (axis ha hb) ab
  · rintro v - a ⟨i, ha⟩ b ⟨i', hb⟩ ab ⟨-, va⟩ ⟨-, vb⟩
    have ii : i' ≠ i := fun e => ab (axis ha (e ▸ hb))
    obtain ⟨k, ki, kj, all⟩ := third i i' ii
    exact ⟨k, fun m mk => by rcases all m with rfl | rfl | rfl; exacts [along v ha va, along v hb vb, absurd rfl mk]⟩

/-- **A simple cycle longer than three** in the graph of the right angles (chords allowed): the rays do not lie in the three planes of a frame.  Any number of rays. -/
theorem long_cycle (hx : BowTies.IsRays x) (hc : OddTransversal.LongCycle (orthGraph x) Set.univ) (e : Fin 3 → E) (he : Orthonormal ℝ e) : ∃ v, ∀ i, ⟪e i, x v⟫_ℝ ≠ 0 := by
  by_contra k
  push Not at k
  refine (covered_hubs hx he k).no_longCycle (fun a b c d ab ac ad bc bd cd => ?_) hc
  exact hx.ne_zero d (Fields.orth_three (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero c) ab.2 ac.2 bc.2 ad.2 bd.2 cd.2)

/-- **At least eleven rays with such a cycle**: `K = L`. -/
theorem long_cycle_field (hx : BowTies.IsRays x) (h11 : AtLeast 11 V) (hc : OddTransversal.LongCycle (orthGraph x) Set.univ) : Fields.coordField x = cosField x :=
  not_covered hx h11 (long_cycle hx hc)

/-! ### With the classification 047f -/

theorem lengths : ck31.length = 31 ∧ peres33.length = 33 ∧ int34.length = 34 ∧ int33.length = 33 ∧ int35.length = 35 := by decide +kernel
theorem all_distinct : distinct ck31 = true ∧ distinct peres33 = true ∧ distinct int34 = true ∧ distinct int33 = true ∧ distinct int35 = true := by decide +kernel

/-- Whole-number coordinates in an orthonormal frame: all cyclic products are rational. -/
theorem integral_field {e : Fin 3 → E} (he : Orthonormal ℝ e) {z : V → Fin 3 → ℤ} (h0 : ∀ v, x v ≠ 0) (h : ∀ v, ∃ c : ℝ, c ≠ 0 ∧ x v = c • ((z v 0 : ℝ) • e 0 + (z v 1 : ℝ) • e 1 + (z v 2 : ℝ) • e 2))
    (K : Subfield ℝ) : Fields.coordField x ≤ K := by
  obtain ⟨b, hb⟩ := OddTransversal.onb he
  have H : Fields.HasCoordinates (algebraMap ℚ ℝ) (1 : Matrix (Fin 3) (Fin 3) ℚ) (fun v i => (z v i : ℚ)) x := by
    refine ⟨b.toBasis, fun i j => ?_, fun v => ?_⟩
    · rw [b.coe_toBasis, hb, hb, orthonormal_iff_ite.1 he, Matrix.one_apply]; split_ifs <;> simp
    · obtain ⟨c, hc, e1⟩ := h v
      exact ⟨c, hc, by rw [e1, Fin.sum_univ_three]; simp [hb]⟩
  refine Subfield.closure_le.2 ?_
  rintro r ⟨a, l, rfl⟩
  rw [Fields.invariant_eq H h0]
  exact SubfieldClass.ratCast_mem K _

/-- A copy of Conway and Kochen's list among at most 31 rays is everything. -/
theorem all_ck [Fintype V] (hV : Fintype.card V ≤ 31) {e : Fin 3 → E} (he : Orthonormal ℝ e) (h : ∀ z ∈ ck31, ∃ v, ∃ c : ℝ, c ≠ 0 ∧ x v = c • place e z) :
    ∀ v, ∃ z ∈ ck31, ∃ c : ℝ, c ≠ 0 ∧ x v = c • place e z := by
  classical
  by_contra k
  push Not at k
  obtain ⟨w, hw⟩ := k
  have := card_of_copy (V := {v // v ≠ w}) (x := fun v => x v.1) (T := {Finset.univ}) he all_distinct.1 fun z hz => by
    obtain ⟨v, c, hc, e1⟩ := h z hz
    exact ⟨_, Finset.mem_singleton_self _, ⟨v, fun vw => hw z hz c hc (vw ▸ e1)⟩, Finset.mem_univ _, c, hc, e1⟩
  rw [lengths.1, Fintype.card_subtype_compl, Fintype.card_subtype_eq] at this
  omega

theorem isRays_restrict (hx : IsKS x) (S : Set V) : BowTies.IsRays (fun v : S => x v) :=
  ⟨fun v => hx.ne_zero v, fun v w vw => hx.not_parallel v w fun e => vw (Subtype.ext e)⟩

/-- The squared-cosine field of the rays in `S`, in two notations. -/
theorem cosField_restrict (x : V → E) (S : Set V) : cosField (fun v : S => x v) = LinearRelations.partField x S := by
  apply le_antisymm <;> refine Subfield.closure_le.2 ?_
  · rintro r ⟨v, w, rfl⟩; exact Subfield.subset_closure ⟨v, v.2, w, w.2, rfl⟩
  · rintro r ⟨v, hv, w, hw, rfl⟩; exact Subfield.subset_closure ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl⟩

open Classical in
/-- **At least eleven rays of a Kochen-Specker system of at most 31 rays, at most fourteen left out**: all cyclic products on `S` lie in the field of the squared cosines of `S`.  The text asks
that no ray of the system can be left out; that is not needed.  Hypothesis: 047f. -/
theorem omit_fourteen (h47 : FourteenInteriors) [Fintype V] (hx : IsKS x) (hV : Fintype.card V ≤ 31) (S : Finset V) (h11 : 11 ≤ S.card) (h14 : Sᶜ.card ≤ 14) :
    Fields.coordField (fun v : (S : Set V) => x v) = LinearRelations.partField x S := by
  have hr := isRays_restrict hx (S : Set V)
  rw [← cosField_restrict]
  by_cases ex : Exceptional (fun v : (S : Set V) => x v)
  swap
  · exact field_determined hr ⟨S.attach.map ⟨fun v => ⟨v.1, v.2⟩, fun v w h => Subtype.ext (congrArg Subtype.val h)⟩, by simpa using h11⟩ ex
  obtain ⟨e, he⟩ := ex
  have c14 : (Finset.univ.filter fun v => ∀ i, ⟪e i, x v⟫_ℝ ≠ 0).card ≤ 14 := (Finset.card_le_card fun v hv => by
    rw [Finset.mem_compl]
    intro vS
    obtain ⟨i, hi⟩ := he.cover ⟨v, vS⟩
    exact (Finset.mem_filter.1 hv).2 i hi).trans h14
  obtain ⟨e', he', L, hL, cp⟩ := h47 V x hx e he.frame c14
  have fr := he'.orthonormal he.frame
  have len : distinct L = true → L.length ≤ 31 := fun d => (card_of_copy (T := {Finset.univ}) fr d fun z hz => by
    obtain ⟨v, h⟩ := cp z hz; exact ⟨_, Finset.mem_singleton_self _, v, Finset.mem_univ _, h⟩).trans hV
  have e31 : L = ck31 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl
    · rfl
    · have := len all_distinct.2.1; rw [lengths.2.1] at this; omega
    · have := len all_distinct.2.2.1; rw [lengths.2.2.1] at this; omega
    · have := len all_distinct.2.2.2.1; rw [lengths.2.2.2.1] at this; omega
    · have := len all_distinct.2.2.2.2; rw [lengths.2.2.2.2] at this; omega
  subst e31
  have int : ∀ z ∈ ck31, z.1.2 = 0 ∧ z.2.1.2 = 0 ∧ z.2.2.2 = 0 := by decide +kernel
  choose z hz c hc hzc using all_ck hV fr cp
  refine le_antisymm (integral_field (e := e') fr (z := fun v : (S : Set V) => ![(z v).1.1, (z v).2.1.1, (z v).2.2.1]) (fun v => hr.ne_zero v) (fun v => ⟨c v, hc v, ?_⟩) _) (cosField_le_coordField hr.ne_zero)
  obtain ⟨i1, i2, i3⟩ := int _ (hz v)
  refine (hzc v).trans ?_
  simp [place, ray, num, i1, i2, i3]

open Classical in
/-- **`S` can use that field as in section 4**: coordinates and a positive definite metric over the squared-cosine field of `S`.  Hypothesis: 047f. -/
theorem omit_fourteen_coordinates (h47 : FourteenInteriors) [Fintype V] (hx : IsKS x) (hV : Fintype.card V ≤ 31) (S : Finset V) (h11 : 11 ≤ S.card) (h14 : Sᶜ.card ≤ 14) :
    ∃ (M : Matrix (Fin 3) (Fin 3) (LinearRelations.partField x S)) (y : ↥(S : Set V) → Fin 3 → LinearRelations.partField x S),
      Fields.HasCoordinates (LinearRelations.partField x S).subtype M y (fun v : (S : Set V) => x v) ∧ M.IsSymm ∧ ∀ u, u ≠ 0 → 0 < (LinearRelations.partField x S).subtype (Fields.bil M u u) := by
  obtain ⟨p, hp, q, hq, pq⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  obtain ⟨M, y, H⟩ := (coordinates_iff (isRays_restrict hx (S : Set V)) ⟨⟨p, hp⟩, ⟨q, hq⟩, fun e => pq (congrArg Subtype.val e)⟩ (LinearRelations.partField x S)).2 (omit_fourteen h47 hx hV S h11 h14).le
  exact ⟨M, y, H, H.symm, H.pos⟩

end ElevenRays
