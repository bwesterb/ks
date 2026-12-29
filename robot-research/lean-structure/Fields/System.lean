import Fields.Colour
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Kochen-Specker systems with coordinates in a field -/

open scoped InnerProductSpace Matrix

namespace Fields

open TriangleRules

variable {V : Type}

section Coordinates
variable {K : Type*} [Field K] {ι : K →+* ℝ} {M : Matrix (Fin 3) (Fin 3) K} {y : V → Fin 3 → K}
  {x : V → E}

theorem inner_basis {b : Fin 3 → E} (hb : ∀ i j, ⟪b i, b j⟫_ℝ = ι (M i j)) (u v : Fin 3 → K) :
    ⟪∑ i, ι (u i) • b i, ∑ i, ι (v i) • b i⟫_ℝ = ι (bil M u v) := by
  simp only [Fin.sum_univ_three, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hb, bil, dotProduct, Matrix.mulVec, map_add, map_mul]
  ring

theorem combo_eq_zero (b : Module.Basis (Fin 3) ℝ E) (u : Fin 3 → K)
    (h : ∑ i, ι (u i) • b i = 0) : u = 0 := by
  have := Fintype.linearIndependent_iff.1 b.linearIndependent _ h
  ext i; exact (map_eq_zero ι).1 (this i)

/-- Inner products of the rays, up to the scaling factors. -/
theorem HasCoordinates.inner (H : HasCoordinates ι M y x) :
    ∃ r : V → ℝ, (∀ v, r v ≠ 0) ∧ ∀ u v, ⟪x u, x v⟫_ℝ = r u * r v * ι (bil M (y u) (y v)) := by
  obtain ⟨b, hb, h⟩ := H
  choose r hr h using h
  refine ⟨r, hr, fun u v => ?_⟩
  rw [h u, h v, real_inner_smul_left, real_inner_smul_right, inner_basis hb]; ring

theorem HasCoordinates.orth (H : HasCoordinates ι M y x) (u v : V) :
    ⟪x u, x v⟫_ℝ = 0 ↔ bil M (y u) (y v) = 0 := by
  obtain ⟨r, hr, h⟩ := H.inner
  rw [h]; simp [hr u, hr v]

theorem HasCoordinates.coord_ne_zero (H : HasCoordinates ι M y x) (hx : ∀ v, x v ≠ 0) (v : V) :
    y v ≠ 0 := by
  obtain ⟨b, hb, h⟩ := H
  obtain ⟨r, hr, h⟩ := h v
  intro h0; apply hx v; rw [h, h0]; simp

/-- The rays of a system have no colouring over its field. -/
theorem not_colourable (hx : IsKS x) (H : HasCoordinates ι M y x) : ¬Colourable M := by
  rintro ⟨c, hc⟩
  have h0 := H.coord_ne_zero hx.ne_zero
  obtain ⟨u, v, w, -, -, -, h1, h2, h3, hu, hv, hw⟩ := hx.uncolourable {v | y v ∈ c}
    (fun u hu v hv _ h => hc.pair _ _ (h0 u) (h0 v) ((H.orth u v).1 h) ⟨hu, hv⟩)
  rcases hc.base _ _ _ (h0 u) (h0 v) (h0 w) ((H.orth u v).1 h1) ((H.orth u w).1 h2)
    ((H.orth v w).1 h3) with h | h | h
  exacts [hu h, hv h, hw h]

theorem HasCoordinates.pos (H : HasCoordinates ι M y x) (v : Fin 3 → K) (hv : v ≠ 0) :
    0 < ι (bil M v v) := by
  obtain ⟨b, hb, -⟩ := H
  rw [← inner_basis hb, real_inner_self_eq_norm_sq]
  have : ∑ i, ι (v i) • b i ≠ 0 := fun h => hv (combo_eq_zero b v h)
  positivity

theorem HasCoordinates.symm (H : HasCoordinates ι M y x) : M.IsSymm := by
  obtain ⟨b, hb, -⟩ := H
  ext i j
  apply ι.injective
  rw [Matrix.transpose_apply, ← hb, ← hb, real_inner_comm]

theorem HasCoordinates.anisotropic (H : HasCoordinates ι M y x) : Anisotropic M := by
  intro v h
  by_contra hv
  have := H.pos v hv
  rw [h, map_zero] at this
  exact lt_irrefl _ this

end Coordinates

/-! ### Connectedness -/

/-- Three pairwise orthogonal nonzero vectors of `ℝ³`: a vector orthogonal to all is 0. -/
theorem orth_three {a b c n : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : ⟪a, b⟫_ℝ = 0)
    (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) (h1 : ⟪a, n⟫_ℝ = 0) (h2 : ⟪b, n⟫_ℝ = 0)
    (h3 : ⟪c, n⟫_ℝ = 0) : n = 0 := by
  by_contra hn
  have li : LinearIndependent ℝ ![a, b, c, n] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i; fin_cases i <;> simpa
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simpa | (rw [real_inner_comm]; simpa)
  have := li.fintype_card_le_finrank
  simp at this

/-- `x`, `y` nonzero in the plane of `n`, `m`... : two vectors orthogonal to two independent
vectors are parallel. -/
theorem parallel_of_orth {n m k l : E} (hn : n ≠ 0) (hm : ∀ r : ℝ, m ≠ r • n) (hk : k ≠ 0)
    (h1 : ⟪n, k⟫_ℝ = 0) (h2 : ⟪m, k⟫_ℝ = 0) (h3 : ⟪n, l⟫_ℝ = 0) (h4 : ⟪m, l⟫_ℝ = 0) :
    ∃ r : ℝ, l = r • k := by
  -- m' = m - proj, l' = l - proj
  have hnn : ⟪n, n⟫_ℝ ≠ 0 := by simpa using hn
  have hkk : ⟪k, k⟫_ℝ ≠ 0 := by simpa using hk
  let m' := m - (⟪n, m⟫_ℝ / ⟪n, n⟫_ℝ) • n
  have hm' : m' ≠ 0 := fun h => hm _ (sub_eq_zero.1 h)
  refine ⟨⟪k, l⟫_ℝ / ⟪k, k⟫_ℝ, sub_eq_zero.1 (orth_three (a := n) (b := m') (c := k) hn hm' hk
    ?_ h1 ?_ ?_ ?_ ?_)⟩
  · simp only [m', inner_sub_right, real_inner_smul_right]; field_simp; ring
  · simp only [m', inner_sub_left, real_inner_smul_left, h1, h2]; ring
  · simp only [inner_sub_right, real_inner_smul_right, h1, h3]; ring
  · simp only [m', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h1, h2, h3, h4]; ring
  · simp only [inner_sub_right, real_inner_smul_right]; field_simp; ring

/-- `v` is reached from `a` by steps between rays that are not orthogonal; `l` lists the vertices
after `a`. -/
inductive NWalk (x : V → E) : V → List V → V → Prop
  | nil (a : V) : NWalk x a [] a
  | cons {a b c : V} {l : List V} : ⟪x a, x b⟫_ℝ ≠ 0 → NWalk x b l c → NWalk x a (b :: l) c

theorem NWalk.snoc {x : V → E} {a b c : V} {l : List V} (h : NWalk x a l b)
    (hbc : ⟪x b, x c⟫_ℝ ≠ 0) : NWalk x a (l ++ [c]) c := by
  induction h with
  | nil a => exact .cons hbc (.nil c)
  | cons h1 _ ih => exact .cons h1 (ih hbc)

/-- **In a Kochen-Specker system every two rays are joined by a chain of rays, neighbours in the
chain not orthogonal.** -/
theorem connected {x : V → E} (hx : IsKS x) (a b : V) : ∃ l, NWalk x a l b := by
  let C : Set V := {b | ∃ l, NWalk x a l b}
  have haC : a ∈ C := ⟨[], .nil a⟩
  have hCD : ∀ u ∈ C, ∀ v, v ∉ C → ⟪x u, x v⟫_ℝ = 0 := by
    rintro u ⟨l, hl⟩ v hv
    by_contra h
    exact hv ⟨_, hl.snoc h⟩
  -- a ray orthogonal to all others: colour it 1
  have single : ∀ n : V, ¬∀ v, v ≠ n → ⟪x n, x v⟫_ℝ = 0 := by
    intro n hn
    obtain ⟨u, v, w, -, -, -, h1, h2, h3, hu, hv, hw⟩ := hx.uncolourable {n}
      (by rintro _ rfl _ rfl h; exact absurd rfl h)
    apply hx.ne_zero n
    exact orth_three (hx.ne_zero u) (hx.ne_zero v) (hx.ne_zero w) h1 h2 h3
      (by rw [real_inner_comm]; exact hn u hu) (by rw [real_inner_comm]; exact hn v hv)
      (by rw [real_inner_comm]; exact hn w hw)
  by_contra hb
  have hbC : b ∉ C := hb
  by_cases h1 : ∀ m ∈ C, m = a
  · exact single a fun v hv => hCD a haC v fun h => hv (h1 v h)
  · push Not at h1
    obtain ⟨m, hm, hma⟩ := h1
    refine single b fun v hv => ?_
    by_cases hvC : v ∈ C
    · rw [real_inner_comm]; exact hCD v hvC b hbC
    · exfalso
      obtain ⟨r, hr⟩ := parallel_of_orth (hx.ne_zero a) (hx.not_parallel a m (Ne.symm hma))
        (hx.ne_zero b) (hCD a haC b hbC) (hCD m hm b hbC) (hCD a haC v hvC) (hCD m hm v hvC)
      exact hx.not_parallel b v (Ne.symm hv) r hr

/-! ### Scaling into the field of the invariants -/

theorem walkProd_append (x : V → E) (a : V) (l : List V) (b : V) (l' : List V) :
    walkProd x a (l ++ b :: l') = walkProd x a (l ++ [b]) * walkProd x b l' := by
  induction l generalizing a with
  | nil => simp [walkProd]
  | cons c l ih => simp only [List.cons_append, walkProd]; rw [ih]; ring

theorem NWalk.eq_nil_or {x : V → E} {a b : V} {l : List V} (h : NWalk x a l b) :
    (l = [] ∧ a = b) ∨ ∃ l', l = l' ++ [b] := by
  induction h with
  | nil a => exact Or.inl ⟨rfl, rfl⟩
  | cons _ _ ih =>
    rename_i a b c l _ _
    rcases ih with ⟨rfl, rfl⟩ | ⟨l', rfl⟩
    · exact Or.inr ⟨[], rfl⟩
    · exact Or.inr ⟨b :: l', rfl⟩

theorem NWalk.append {x : V → E} {a b : V} {l : List V} (h : NWalk x a l b) (l' : List V) :
    walkProd x a (l ++ l') = walkProd x a l * walkProd x b l' := by
  induction h with
  | nil a => simp [walkProd]
  | cons _ _ ih => simp only [List.cons_append, walkProd, ih]; ring

theorem NWalk.ne_zero {x : V → E} (hx : ∀ v, x v ≠ 0) {a b : V} {l : List V}
    (h : NWalk x a l b) : walkProd x a l ≠ 0 := by
  induction h with
  | nil a => simp [walkProd]
  | cons h1 _ ih =>
    rename_i b _ _ _
    simp only [walkProd]
    exact mul_ne_zero (div_ne_zero h1 (by simpa using hx b)) ih

/-- The walk back. -/
theorem NWalk.reverse {x : V → E} (hx : ∀ v, x v ≠ 0) {a b : V} {l : List V}
    (h : NWalk x a l b) : ∃ l', NWalk x b l' a ∧
      walkProd x b l' * ⟪x a, x a⟫_ℝ = walkProd x a l * ⟪x b, x b⟫_ℝ := by
  induction h with
  | nil a => exact ⟨[], .nil a, rfl⟩
  | cons h1 h2 ih =>
    rename_i a b c l
    obtain ⟨l', h3, h4⟩ := ih
    refine ⟨l' ++ [a], h3.snoc (by rwa [real_inner_comm]), ?_⟩
    have ha : ⟪x a, x a⟫_ℝ ≠ 0 := by simpa using hx a
    have hb : ⟪x b, x b⟫_ℝ ≠ 0 := by simpa using hx b
    rw [h3.append]; simp only [walkProd]
    rw [real_inner_comm (x a) (x b)]
    field_simp
    linear_combination h4

theorem closed_mem {x : V → E} {K₀ : Subfield ℝ} (h : ∀ a l, invariant x a l ∈ K₀) {a : V}
    {l : List V} (hl : NWalk x a l a) : walkProd x a l ∈ K₀ := by
  rcases hl.eq_nil_or with ⟨rfl, -⟩ | ⟨l', rfl⟩
  · simp [walkProd, K₀.one_mem]
  · exact h a l'

/-- **Lemma 1.**  The vectors of a system can be rescaled so that all inner products lie in the
field of the invariants. -/
theorem rescale {x : V → E} (hx : IsKS x) (K₀ : Subfield ℝ) (h : ∀ a l, invariant x a l ∈ K₀) :
    ∃ r : V → ℝ, (∀ v, r v ≠ 0) ∧ ∀ u v, ⟪r u • x u, r v • x v⟫_ℝ ∈ K₀ := by
  by_cases hV : Nonempty V
  swap
  · exact ⟨fun _ => 1, fun v => absurd ⟨v⟩ hV, fun v => absurd ⟨v⟩ hV⟩
  obtain ⟨a⟩ := hV
  choose l hl using connected hx a
  have ha : 0 < ⟪x a, x a⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]; have := hx.ne_zero a; positivity
  have hs : √⟪x a, x a⟫_ℝ ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  refine ⟨fun v => walkProd x a (l v) / √⟪x a, x a⟫_ℝ,
    fun v => div_ne_zero ((hl v).ne_zero hx.ne_zero) hs, fun u v => ?_⟩
  rw [real_inner_smul_left, real_inner_smul_right]
  by_cases h0 : ⟪x u, x v⟫_ℝ = 0
  · rw [h0]; simp [K₀.zero_mem]
  obtain ⟨l', h1, h2⟩ := (hl v).reverse hx.ne_zero
  have hw := (hl u).append (v :: l')
  have hc : walkProd x a (l u ++ v :: l') ∈ K₀ := by
    apply closed_mem h
    have : ∀ {a b c : V} {l l' : List V}, NWalk x a l b → NWalk x b l' c → NWalk x a (l ++ l') c := by
      intro a b c l l' h1 h2
      induction h1 with
      | nil => exact h2
      | cons h _ ih => exact .cons h (ih h2)
    exact this (hl u) (.cons h0 h1)
  convert hc using 1
  rw [hw]; simp only [walkProd]
  have hv : ⟪x v, x v⟫_ℝ ≠ 0 := by simpa using hx.ne_zero v
  have hsq : √⟪x a, x a⟫_ℝ * √⟪x a, x a⟫_ℝ = ⟪x a, x a⟫_ℝ := Real.mul_self_sqrt ha.le
  have h2' : walkProd x v l' = walkProd x a (l v) * ⟪x v, x v⟫_ℝ / ⟪x a, x a⟫_ℝ := by
    rw [← h2]; field_simp
  rw [h2']; generalize √⟪x a, x a⟫_ℝ = q at *; rw [← hsq]; field_simp

/-- **Lemma 2.**  Coordinates in the field of the invariants, with a diagonal form. -/
theorem coordinates {x : V → E} (hx : IsKS x) (K₀ : Subfield ℝ) (h : ∀ a l, invariant x a l ∈ K₀) :
    ∃ (a b c : K₀) (y : V → Fin 3 → K₀), a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      HasCoordinates K₀.subtype (diag3 a b c) y x := by
  obtain ⟨r, hr, hin⟩ := rescale hx K₀ h
  obtain ⟨p, q, s, -, -, -, h1, h2, h3, -⟩ := hx.uncolourable ∅ (by simp)
  let t : Fin 3 → V := ![p, q, s]
  have ht : ∀ i, r (t i) • x (t i) ≠ 0 := fun i => smul_ne_zero (hr _) (hx.ne_zero _)
  have ho : ∀ i j, i ≠ j → ⟪r (t i) • x (t i), r (t j) • x (t j)⟫_ℝ = 0 := by
    intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right]
    have : ⟪x (t i), x (t j)⟫_ℝ = 0 := by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | simpa [t] | (rw [real_inner_comm]; simpa [t])
    rw [this]; ring
  have li : LinearIndependent ℝ fun i => r (t i) • x (t i) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero ht ho
  let b := basisOfLinearIndependentOfCardEqFinrank li (by simp)
  have hb : ∀ i, b i = r (t i) • x (t i) := fun i => by simp [b]
  have hd : ∀ i, ⟪b i, b i⟫_ℝ ≠ 0 := fun i => by rw [hb]; simpa using ht i
  let d : Fin 3 → K₀ := fun i => ⟨⟪b i, b i⟫_ℝ, by rw [hb]; exact hin _ _⟩
  have hd' : ∀ i, d i ≠ 0 := fun i h => hd i (congrArg Subtype.val h)
  refine ⟨d 0, d 1, d 2, fun v i => ⟨⟪b i, r v • x v⟫_ℝ, by rw [hb]; exact hin _ _⟩ / d i,
    hd' 0, hd' 1, hd' 2, b, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [diag3, d]
    · rw [hb, hb, ho i j hij]; simp [diag3, hij]
  · intro v
    refine ⟨(r v)⁻¹, inv_ne_zero (hr v), ?_⟩
    rw [eq_inv_smul_iff₀ (hr v)]
    apply ext_inner_left ℝ
    intro w
    rw [← b.sum_repr w, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left]
    congr 1
    rw [inner_sum, Finset.sum_eq_single j]
    · simp only [Subfield.coe_subtype, Subfield.coe_div, d]
      rw [real_inner_smul_right (b j) (b j), div_mul_cancel₀ _ (hd j)]
    · intro i _ hij
      rw [real_inner_smul_right, hb, hb, ho j i hij.symm, mul_zero]
    · simp

/-! ### Twins -/

open scoped MatrixOrder in
theorem posDef_factor {M : Matrix (Fin 3) (Fin 3) ℝ} (h : M.PosDef) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, M = Aᴴ * A := by
  have h1 : 0 ≤ M := Matrix.nonneg_iff_posSemidef.2 h.posSemidef
  have h2 : (CFC.sqrt M).IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).1
  exact ⟨CFC.sqrt M, by rw [h2.eq, CFC.sqrt_mul_sqrt_self M h1]⟩

section Twin
variable {K : Type*} [Field K] {ι : K →+* ℝ} {M : Matrix (Fin 3) (Fin 3) K} {y : V → Fin 3 → K}
  {x : V → E}

theorem walkProd_coord (H : HasCoordinates ι M y x) (hx : ∀ v, x v ≠ 0) :
    ∃ r : V → ℝ, (∀ v, r v ≠ 0) ∧ ∀ a l b, walkProd x a (l ++ [b]) =
      r a / r b * ι (List.foldr (fun (b : V) (f : V → K) a =>
        bil M (y a) (y b) / bil M (y b) (y b) * f b) (fun a =>
        bil M (y a) (y b) / bil M (y b) (y b)) l a) := by
  obtain ⟨r, hr, h⟩ := H.inner
  have hq : ∀ v, ι (bil M (y v) (y v)) ≠ 0 := fun v h0 => by
    have := h v v; rw [h0, mul_zero] at this
    exact hx v (by simpa using this)
  refine ⟨r, hr, fun a l b => ?_⟩
  have s : ∀ u v, ⟪x u, x v⟫_ℝ / ⟪x v, x v⟫_ℝ
      = r u / r v * ι (bil M (y u) (y v) / bil M (y v) (y v)) := by
    intro u v
    rw [h, h, map_div₀]
    have := hr u; have := hr v; have := hq v
    field_simp
  induction l generalizing a with
  | nil => simp only [List.nil_append, walkProd, List.foldr_nil, mul_one, s]
  | cons c l ih =>
    simp only [List.cons_append, walkProd, List.foldr_cons, map_mul, s a c, ih]
    have := hr c
    field_simp

/-- The invariants computed in the field `K`. -/
def invariantIn (M : Matrix (Fin 3) (Fin 3) K) (y : V → Fin 3 → K) (a : V) (l : List V) : K :=
  List.foldr (fun (b : V) (f : V → K) a => bil M (y a) (y b) / bil M (y b) (y b) * f b)
    (fun b => bil M (y b) (y a) / bil M (y a) (y a)) l a

theorem invariant_eq (H : HasCoordinates ι M y x) (hx : ∀ v, x v ≠ 0) (a : V) (l : List V) :
    invariant x a l = ι (invariantIn M y a l) := by
  obtain ⟨r, hr, h⟩ := walkProd_coord H hx
  rw [invariant, h, div_self (hr a), one_mul]; rfl

theorem invariant_congr {x x' : V → E} (h : Congruent x x') (hx' : ∀ v, x' v ≠ 0) (a : V)
    (l : List V) : invariant x a l = invariant x' a l := by
  obtain ⟨R, hR⟩ := h
  choose r hr hR using hR
  have hq : ∀ v, ⟪x' v, x' v⟫_ℝ ≠ 0 := fun v => by simpa using hx' v
  have s : ∀ u v, ⟪x u, x v⟫_ℝ / ⟪x v, x v⟫_ℝ = r u / r v * (⟪x' u, x' v⟫_ℝ / ⟪x' v, x' v⟫_ℝ) := by
    intro u v
    rw [← R.inner_map_map (x u), ← R.inner_map_map (x v) (x v), hR, hR, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    have := hr u; have := hr v; have := hq v
    field_simp
  have : ∀ a l b, walkProd x a (l ++ [b]) = r a / r b * walkProd x' a (l ++ [b]) := by
    intro a l b
    induction l generalizing a with
    | nil => simp only [List.nil_append, walkProd, mul_one, s]
    | cons c l ih =>
      simp only [List.cons_append, walkProd, ih, s a c]
      have := hr c
      field_simp
  rw [invariant, this, div_self (hr a), one_mul]; rfl

/-- **Twin**, for a second form `M'` with the same orthogonality (used for `M' = -M`). -/
theorem exists_twin' (hx : IsKS x) (H : HasCoordinates ι M y x) (M' : Matrix (Fin 3) (Fin 3) K)
    (s : K →+* ℝ) (hs : (M'.map s).PosDef) (hM' : ∀ u v, bil M' u v = 0 ↔ bil M u v = 0) :
    ∃ x' : V → E, IsKS x' ∧ HasCoordinates s M' y x' ∧
      ∀ u v, ⟪x' u, x' v⟫_ℝ = 0 ↔ ⟪x u, x v⟫_ℝ = 0 := by
  -- a basis with the given inner products
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin 3) ℝ E, ∀ i j, ⟪b i, b j⟫_ℝ = s (M' i j) := by
    obtain ⟨A, hA⟩ := posDef_factor hs
    let f : Fin 3 → E := fun i => WithLp.toLp 2 (fun k => A k i)
    have hf : ∀ i j, ⟪f i, f j⟫_ℝ = s (M' i j) := by
      intro i j
      have := congrFun (congrFun hA i) j
      simp only [Matrix.map_apply] at this
      rw [this]; simp [f, PiLp.inner_apply, Matrix.mul_apply, mul_comm]
    have li : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hne
      have hg0 : g ≠ 0 := fun h => hne fun i => congrFun h i
      have := hs.dotProduct_mulVec_pos hg0
      have e : ⟪∑ i, g i • f i, ∑ i, g i • f i⟫_ℝ = star g ⬝ᵥ (M'.map s) *ᵥ g := by
        simp only [Fin.sum_univ_three, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, hf, dotProduct, Matrix.mulVec, Matrix.map_apply, star_trivial]
        ring
      rw [← e, hg] at this
      simp at this
    exact ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp), fun i j => by simp [hf]⟩
  let x' : V → E := fun v => ∑ i, s (y v i) • b i
  have H' : HasCoordinates s M' y x' := ⟨b, hb, fun v => ⟨1, one_ne_zero, by simp [x']⟩⟩
  have ho : ∀ u v, ⟪x' u, x' v⟫_ℝ = 0 ↔ ⟪x u, x v⟫_ℝ = 0 := fun u v => by rw [H'.orth, H.orth, hM']
  have hy := H.coord_ne_zero hx.ne_zero
  refine ⟨x', ⟨fun v h => hy v (combo_eq_zero b _ h), ?_, ?_⟩, H', ho⟩
  · intro u v huv r hr
    -- y v is a K-multiple of y u
    have hc : ∀ i, s (y v i) = r * s (y u i) := by
      have : ∑ i, (s (y v i) - r * s (y u i)) • b i = 0 := by
        simp only [x', Finset.smul_sum] at hr
        simp only [sub_smul, Finset.sum_sub_distrib, hr, mul_smul, sub_self]
      intro i
      exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 b.linearIndependent _ this i)
    obtain ⟨i, hi⟩ : ∃ i, y u i ≠ 0 := by
      by_contra h; push Not at h; exact hy u (funext h)
    have hr' : r = s (y v i / y u i) := by
      have : s (y u i) ≠ 0 := (map_ne_zero s).2 hi
      rw [map_div₀, hc i]; field_simp
    have hc' : ∀ j, y v j = y v i / y u i * y u j := fun j => by
      apply s.injective; rw [map_mul, ← hr', hc]
    obtain ⟨b', hb', hx2⟩ := H
    obtain ⟨r1, h1, e1⟩ := hx2 u
    obtain ⟨r2, h2, e2⟩ := hx2 v
    refine hx.not_parallel u v huv (r2 * ι (y v i / y u i) * r1⁻¹) ?_
    rw [e2, e1, smul_smul, mul_assoc, mul_assoc, inv_mul_cancel₀ h1, mul_one, mul_smul]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc' j, map_mul, mul_smul]
  · intro c hc
    obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7⟩ := hx.uncolourable c
      (fun u hu v hv huv h => hc u hu v hv huv ((ho u v).2 h))
    exact ⟨u, v, w, h1, h2, h3, (ho _ _).2 h4, (ho _ _).2 h5, (ho _ _).2 h6, h7⟩

/-- **Twin.**  Coordinates in `K` and an embedding `s` of `K` at which the form is positive
definite give a system with the same right angles. -/
theorem exists_twin (hx : IsKS x) (H : HasCoordinates ι M y x) (s : K →+* ℝ)
    (hs : (M.map s).PosDef) : ∃ x' : V → E, IsKS x' ∧ HasCoordinates s M y x' ∧
      ∀ u v, ⟪x' u, x' v⟫_ℝ = 0 ↔ ⟪x u, x v⟫_ℝ = 0 :=
  exists_twin' hx H M s hs fun _ _ => Iff.rfl

/-- If `K` is generated by the invariants, different embeddings give incongruent systems. -/
theorem not_congruent {s : K →+* ℝ} {x' : V → E} (H : HasCoordinates ι M y x)
    (H' : HasCoordinates s M y x') (hx : ∀ v, x v ≠ 0) (hx' : ∀ v, x' v ≠ 0)
    (hgen : Subfield.closure {k | ∃ a l, k = invariantIn M y a l} = ⊤) (hs : s ≠ ι) :
    ¬Congruent x x' := by
  intro hc
  apply hs
  have : Set.EqOn s ι {k | ∃ a l, k = invariantIn M y a l} := by
    rintro _ ⟨a, l, rfl⟩
    rw [← invariant_eq H' hx', ← invariant_eq H hx, invariant_congr hc hx']
  have h2 := RingHom.eqOn_field_closure this
  rw [hgen] at h2
  exact RingHom.ext fun k => h2 (Set.mem_univ k)

end Twin

end Fields
