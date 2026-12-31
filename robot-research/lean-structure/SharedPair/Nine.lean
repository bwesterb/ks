import SharedPair.Base
import ThreeExtraEnds.Main
import SharedOnce.Types

/-!
# A part of nine bases has at least sixteen rays

`sixteen`: `K` nine bases in space, every ray in at most two of them, and without any one base they split into pairs with a common ray:
then `K` has at least five boundary rays.  With three there would be twelve shared rays; the sets of shared rays that meet every base in an
even number (cycles) have dimension at least four, some are odd (`four_odd`), and by `SharedOnce.rare` (math-model 045c, with 045b) every type
occurs at most once; but at a base with one boundary ray the other two rays have the same type.
-/

open Classical
open SharedDegree ThreeExtraEnds
open TwoExtraEnds hiding Inside
open TriangleRules Exchange Cutting

namespace SharedPair
variable {V : Type}

abbrev Z2 := ZMod 2

/-- **Four independent odd cycles**, as one odd and three even ones. -/
theorem four_odd {U : Finset V} {K : Finset (Finset V)} (h12 : 12 ≤ U.card) (h9 : K.card = 9)
    (two : ∀ u ∈ U, (K.filter fun A => u ∈ A).card = 2)
    (hodd : ∀ w : Finset V → Z2, ¬∀ u ∈ U, ∑ A ∈ K, (if u ∈ A then w A else 0) = 1) :
    ∃ (z : V → Z2) (k : Fin 3 → V → Z2), (∀ v, v ∉ U → z v = 0 ∧ ∀ i, k i v = 0) ∧ (∀ A ∈ K, ∑ u ∈ U with u ∈ A, z u = 0 ∧ ∀ i, ∑ u ∈ U with u ∈ A, k i u = 0) ∧
      ∑ u ∈ U, z u = 1 ∧ (∀ i, ∑ u ∈ U, k i u = 0) ∧ ∀ a : Fin 3 → Z2, (∀ v ∈ U, ∑ i, a i * k i v = 0) → ∀ i, a i = 0 := by
  let L : K → ((U → Z2) →ₗ[Z2] Z2) := fun A => ∑ u : U, if u.1 ∈ A.1 then LinearMap.proj u else 0
  let φ : (U → Z2) →ₗ[Z2] Z2 := ∑ u : U, LinearMap.proj u
  let σ : (K → Z2) →ₗ[Z2] Z2 := ∑ A : K, LinearMap.proj A
  have hL : ∀ A f, L A f = ∑ u : U, if u.1 ∈ A.1 then f u else 0 := fun A f => by
    simp only [L, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  have hφ : ∀ f, φ f = ∑ u : U, f u := fun f => by simp [φ, LinearMap.sum_apply]
  have hσ : ∀ f, σ f = ∑ A : K, f A := fun f => by simp [σ, LinearMap.sum_apply]
  -- an odd cycle
  obtain ⟨z, z1, z2⟩ : ∃ z, (∀ A, L A z = 0) ∧ φ z = 1 := by
    by_contra! hcon
    have h : ⨅ A, (L A).ker ≤ φ.ker := fun f hf => by
      rw [Submodule.mem_iInf] at hf
      have := hcon f fun A => hf A
      rw [LinearMap.mem_ker]
      generalize φ f = t at *
      revert t; decide
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun Z2).1 (mem_span_of_iInf_ker_le_ker h)
    refine hodd (fun A => if h : A ∈ K then w ⟨A, h⟩ else 0) fun u hu => ?_
    have h1 := congrArg (fun F => F (Pi.single ⟨u, hu⟩ 1)) hw
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hL, hφ, smul_eq_mul] at h1
    have s1 : ∀ A : K, (∑ v : U, if v.1 ∈ A.1 then (Pi.single ⟨u, hu⟩ 1 : U → Z2) v else 0) = if u ∈ A.1 then 1 else 0 := fun A => by
      rw [Finset.sum_eq_single (⟨u, hu⟩ : U) (fun b _ n => by rw [Pi.single_eq_of_ne n]; simp) (by simp), Pi.single_eq_same]
    have s2 : ∑ v : U, (Pi.single ⟨u, hu⟩ 1 : U → Z2) v = 1 := by
      rw [Finset.sum_eq_single (⟨u, hu⟩ : U) (fun b _ n => Pi.single_eq_of_ne n _) (by simp), Pi.single_eq_same]
    rw [s2] at h1
    simp only [s1] at h1
    rw [← h1, ← Finset.sum_coe_sort K]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp
  -- three even ones
  let N : (U → Z2) →ₗ[Z2] (K → Z2) × Z2 := (LinearMap.pi L).prod φ
  let τ : (K → Z2) × Z2 →ₗ[Z2] Z2 := σ.comp (LinearMap.fst Z2 _ _)
  have hr : N.range ≤ τ.ker := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    change σ (fun A => L A f) = 0
    rw [hσ]
    simp only [hL]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u _ => ?_
    have := two u.1 u.2
    rw [Finset.sum_coe_sort K (fun A => if u.1 ∈ A then f u else 0), ← Finset.sum_filter, Finset.sum_const, this]
    generalize f u = t; revert t; decide
  have hs : Module.finrank Z2 τ.ker < 10 := by
    have h1 : Module.finrank Z2 ((K → Z2) × Z2) = 10 := by rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, h9]; simp
    rw [← h1]
    refine Submodule.finrank_lt fun e => ?_
    obtain ⟨A, hA⟩ := Finset.card_pos.1 (by omega : 0 < K.card)
    have : ((Pi.single ⟨A, hA⟩ 1, 0) : (K → Z2) × Z2) ∈ τ.ker := by rw [e]; trivial
    rw [LinearMap.mem_ker] at this
    change σ (Pi.single ⟨A, hA⟩ 1) = 0 at this
    rw [hσ, Finset.sum_eq_single (⟨A, hA⟩ : K) (fun b _ n => Pi.single_eq_of_ne n _) (by simp), Pi.single_eq_same] at this
    exact one_ne_zero this
  have h3 : 3 ≤ Module.finrank Z2 N.ker := by
    have h1 := N.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    have h2 := Submodule.finrank_mono hr
    omega
  obtain ⟨k, hk⟩ := exists_linearIndependent_of_le_finrank h3
  have mk : ∀ i, (∀ A, L A (k i).1 = 0) ∧ φ (k i).1 = 0 := fun i => by
    have := (k i).2
    rw [LinearMap.mem_ker] at this
    exact ⟨fun A => congrFun (congrArg Prod.fst this) A, congrArg Prod.snd this⟩
  let ex : (U → Z2) → V → Z2 := fun f v => if h : v ∈ U then f ⟨v, h⟩ else 0
  have e0 : ∀ f (u : U), ex f u.1 = f u := fun f u => by simp [ex]
  have eL : ∀ f A (hA : A ∈ K), ∑ u ∈ U with u ∈ A, ex f u = L ⟨A, hA⟩ f := fun f A hA => by
    rw [Finset.sum_filter, ← Finset.sum_coe_sort U, hL]
    exact Finset.sum_congr rfl fun u _ => by rw [e0]
  have eφ : ∀ f, ∑ u ∈ U, ex f u = φ f := fun f => by
    rw [← Finset.sum_coe_sort U, hφ]; exact Finset.sum_congr rfl fun u _ => e0 f u
  refine ⟨ex z, fun i => ex (k i).1, fun v hv => ⟨by simp [ex, hv], fun i => by simp [ex, hv]⟩, fun A hA => ⟨by rw [eL _ A hA, z1], fun i => by rw [eL _ A hA, (mk i).1]⟩,
    by rw [eφ, z2], fun i => by rw [eφ, (mk i).2], fun a ha => ?_⟩
  refine Fintype.linearIndependent_iff.1 hk a (Subtype.ext (funext fun u => ?_))
  have := ha u.1 u.2
  simp only [e0] at this
  simpa using this

/-- `1` of `Z2` as a truth value. -/
def tr (t : Z2) : Bool := decide (t = 1)

theorem tr_add : ∀ a b : Z2, tr (a + b) = (tr a ^^ tr b) := by decide
theorem tr_zero : ∀ a : Z2, tr a = false ↔ a = 0 := by decide

/-- The element of `Z2`. -/
def bit (b : Bool) : Z2 := if b then 1 else 0

open SharedOnce in
/-- The type of a ray, from one odd and three even cycles. -/
def ty (z a b c : Z2) : F := (tr z, tr (z + a), tr (z + b), tr (z + c))

open SharedOnce OddCycles in
theorem ty_zero : ∀ z a b c : Z2, ty z a b c = zero ↔ z = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by decide

open SharedOnce OddCycles in
theorem ty_plus : ∀ z a b c z' a' b' c' : Z2, plus (ty z a b c) (ty z' a' b' c') = ty (z + z') (a + a') (b + b') (c + c') := by
  intro z a b c z' a' b' c'
  simp only [ty, plus, add, tr_add, Prod.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> · cases tr z <;> cases tr z' <;> simp

open SharedOnce in
/-- The linear functions in `Z2`. -/
theorem ty_dot : ∀ (d : F) (z a b c : Z2), dot d (ty z a b c) = tr (bit (wt d) * z + (bit d.2.1 * a + bit d.2.2.1 * b + bit d.2.2.2 * c)) := by decide +kernel

open SharedOnce in
theorem wt_zero : ∀ d : F, wt d = false → d.2.1 = false → d.2.2.1 = false → d.2.2.2 = false → d = zero := by decide

theorem odd_iff_sum {U : Finset V} (f : V → Z2) : Odd (U.filter fun v => tr (f v) = true).card ↔ ∑ v ∈ U, f v = 1 := by
  have h : ((U.filter fun v => tr (f v) = true).card : Z2) = ∑ v ∈ U, f v := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    generalize f v = t; revert t; decide
  rw [← h, ← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even]
  generalize ((U.filter fun v => tr (f v) = true).card : Z2) = t
  revert t; decide

/-- A set of an odd number of bases (more than one) that splits into pairs without any one base has no two-colouring. -/
theorem no_two_col {K : Finset (Finset V)} (hc : ∀ B ∈ K, Matchable (baseGraph V) (K.erase B)) (h1 : 1 < K.card) (w : Finset V → Z2) :
    ∃ A ∈ K, ∃ B ∈ K, (baseGraph V).Adj A B ∧ w A = w B := by
  by_contra! hcon
  set W := K.filter fun A => w A = 1 with hW
  have eq : ∀ B ∈ K, (W.erase B).card = ((K \ W).erase B).card := fun B hB => by
    obtain ⟨m, hm⟩ := hc B hB
    have key : ∀ A ∈ K.erase B, m A ∈ K.erase B ∧ w (m A) ≠ w A ∧ m (m A) = A := fun A hA => by
      obtain ⟨a, b, c⟩ := hm A hA
      exact ⟨a, (hcon A (Finset.mem_of_mem_erase hA) _ (Finset.mem_of_mem_erase a) b).symm, c⟩
    have flip : ∀ a b : Z2, b ≠ a → (a = 1 ↔ ¬b = 1) := by decide
    refine Finset.card_bij' (fun A _ => m A) (fun A _ => m A) (fun A hA => ?_) (fun A hA => ?_) (fun A hA => ?_) (fun A hA => ?_)
    · obtain ⟨n, hA⟩ := Finset.mem_erase.1 hA
      obtain ⟨hA, k⟩ := Finset.mem_filter.1 hA
      obtain ⟨a, b, -⟩ := key A (Finset.mem_erase.2 ⟨n, hA⟩)
      obtain ⟨a, a'⟩ := Finset.mem_erase.1 a
      exact Finset.mem_erase.2 ⟨a, Finset.mem_sdiff.2 ⟨a', fun h => (flip _ _ b).1 k (Finset.mem_filter.1 h).2⟩⟩
    · obtain ⟨n, hA⟩ := Finset.mem_erase.1 hA
      obtain ⟨hA, k⟩ := Finset.mem_sdiff.1 hA
      obtain ⟨a, b, -⟩ := key A (Finset.mem_erase.2 ⟨n, hA⟩)
      obtain ⟨a, a'⟩ := Finset.mem_erase.1 a
      refine Finset.mem_erase.2 ⟨a, Finset.mem_filter.2 ⟨a', ?_⟩⟩
      by_contra h
      exact k (Finset.mem_filter.2 ⟨hA, (flip _ _ b).2 h⟩)
    · obtain ⟨n, hA⟩ := Finset.mem_erase.1 hA
      exact (key A (Finset.mem_erase.2 ⟨n, (Finset.mem_filter.1 hA).1⟩)).2.2
    · obtain ⟨n, hA⟩ := Finset.mem_erase.1 hA
      exact (key A (Finset.mem_erase.2 ⟨n, (Finset.mem_sdiff.1 hA).1⟩)).2.2
  -- both classes are nonempty
  obtain ⟨X, hX, Y, hY, n⟩ := Finset.one_lt_card.1 h1
  obtain ⟨m, hm⟩ := hc X hX
  obtain ⟨a, b, -⟩ := hm Y (Finset.mem_erase.2 ⟨n.symm, hY⟩)
  have hd := hcon Y hY _ (Finset.mem_of_mem_erase a) b
  have cls : ∀ a b : Z2, a ≠ b → (a = 1 ∧ ¬b = 1) ∨ (b = 1 ∧ ¬a = 1) := by decide
  obtain ⟨P, hP, Q, hQ⟩ : ∃ P ∈ W, ∃ Q, Q ∈ K \ W := by
    rcases cls _ _ hd with ⟨p, q⟩ | ⟨p, q⟩
    · exact ⟨Y, Finset.mem_filter.2 ⟨hY, p⟩, m Y, Finset.mem_sdiff.2 ⟨Finset.mem_of_mem_erase a, fun h => q (Finset.mem_filter.1 h).2⟩⟩
    · exact ⟨m Y, Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase a, p⟩, Y, Finset.mem_sdiff.2 ⟨hY, fun h => q (Finset.mem_filter.1 h).2⟩⟩
  have h2 := eq P (Finset.mem_filter.1 hP).1
  have h3 := eq Q (Finset.mem_sdiff.1 hQ).1
  rw [Finset.card_erase_of_mem hP, Finset.erase_eq_of_notMem (fun h => (Finset.mem_sdiff.1 h).2 hP)] at h2
  rw [Finset.card_erase_of_mem hQ, Finset.erase_eq_of_notMem (Finset.mem_sdiff.1 hQ).2] at h3
  have := Finset.card_pos.2 ⟨P, hP⟩
  have := Finset.card_pos.2 ⟨Q, hQ⟩
  omega

open SharedOnce OddCycles in
/-- **A part of nine bases has at least five boundary rays**, so at least sixteen rays (math-model 041f, section 2, with 045b and 045c). -/
theorem five_boundary {x : V → E} (hx : IsRays x) {K : Finset (Finset V)} (hK : ∀ t ∈ K, IsBase x t)
    {G : SimpleGraph V} (S : Setting G K) (h9 : K.card = 9) (hc : ∀ B ∈ K, Matchable (baseGraph V) (K.erase B)) : 5 ≤ (bd K).card := by
  by_contra hlt
  have r := S.card_rays subset_rfl
  have tb := S.table subset_rfl (by rw [h9]; decide) hc (by omega)
  have h3 : (bd K).card = 3 := by omega
  set U := (K.biUnion id) \ bd K with hU
  have bs : bd K ⊆ K.biUnion id := fun v hv => mem_biU.2 (mem_bd.1 hv).1
  have hU12 : U.card = 12 := by rw [hU, Finset.card_sdiff_of_subset bs]; omega
  -- every ray of `U` is in exactly two bases
  have pair : ∀ u ∈ U, ∃ A ∈ K, ∃ B ∈ K, A ≠ B ∧ u ∈ A ∧ u ∈ B ∧ K.filter (fun X => u ∈ X) = {A, B} := fun u hu => by
    obtain ⟨u1, u2⟩ := Finset.mem_sdiff.1 hu
    obtain ⟨A, hA, uA⟩ := mem_biU.1 u1
    have : ∃ B ∈ K, B ≠ A ∧ u ∈ B := by
      by_contra! hcon
      refine u2 (mem_bd.2 ⟨⟨A, hA, uA⟩, fun X hX Y hY x y => ?_⟩)
      have : ∀ X ∈ K, u ∈ X → X = A := fun X hX x => by by_contra n; exact hcon X hX n x
      rw [this X hX x, this Y hY y]
    obtain ⟨B, hB, n, uB⟩ := this
    refine ⟨A, hA, B, hB, n.symm, uA, uB, ?_⟩
    ext X; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hX, x⟩
      rcases S.plain.two A hA B hB X hX u uA uB x with e | e | e
      · exact absurd e n.symm
      · exact Or.inl e.symm
      · exact Or.inr e.symm
    · rintro (rfl | rfl) <;> exact ⟨by assumption, by assumption⟩
  obtain ⟨z, k, k0, kA, zU, kU, ind⟩ := four_odd (U := U) (K := K) hU12.ge h9 (fun u hu => by
    obtain ⟨A, -, B, -, n, -, -, e⟩ := pair u hu; rw [e, Finset.card_pair n]) fun w hw => by
    obtain ⟨A, hA, B, hB, ⟨n, u, uA, uB⟩, e⟩ := no_two_col hc (by omega) w
    have hu : u ∈ U := Finset.mem_sdiff.2 ⟨mem_biU.2 ⟨A, hA, uA⟩, fun h => n ((mem_bd.1 h).2 A hA B hB uA uB)⟩
    obtain ⟨A', -, B', -, n', -, -, e'⟩ := pair u hu
    have h1 := hw u hu
    have e2 : ({A', B'} : Finset (Finset V)) = {A, B} := by
      rw [← e']; symm
      refine Finset.eq_of_subset_of_card_le (fun X hX => ?_) (by rw [e', Finset.card_pair n', Finset.card_pair n])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl <;> exact Finset.mem_filter.2 ⟨by assumption, by assumption⟩
    rw [← Finset.sum_filter, e', e2, Finset.sum_pair n, e] at h1
    revert h1; generalize w B = t; revert t; decide
  -- sums over a base
  have three : ∀ A ∈ K, ∀ v ∈ A, ∀ u ∈ A, ∀ w ∈ A, v ≠ u → v ≠ w → u ≠ w → ∀ f : V → Z2, (∀ v, v ∉ U → f v = 0) → ∑ u ∈ U with u ∈ A, f u = 0 → f v + (f u + f w) = 0 :=
    fun A hA v hv u hu w hw n1 n2 n3 f f0 fA => by
      have eA : A = {v, u, w} := (Finset.eq_of_subset_of_card_le (fun X hX => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX; rcases hX with rfl | rfl | rfl <;> assumption)
        (by rw [S.three A hA, Finset.card_eq_three.2 ⟨v, u, w, n1, n2, n3, rfl⟩])).symm
      have : ∑ u ∈ U with u ∈ A, f u = ∑ u ∈ A, f u := by
        rw [Finset.filter_mem_eq_inter, Finset.inter_comm]
        exact Finset.sum_subset Finset.inter_subset_left fun u h1 h2 => f0 u fun h => h2 (Finset.mem_inter.2 ⟨h1, h⟩)
      rw [this, eA, Finset.sum_insert (by simp [n1, n2]), Finset.sum_pair n3] at fA
      exact fA
  let q : V → F := fun v => ty (z v) (k 0 v) (k 1 v) (k 2 v)
  have q0 : ∀ v, v ∉ U → q v = zero := fun v hv => by
    obtain ⟨a, b⟩ := k0 v hv; exact (ty_zero _ _ _ _).2 ⟨a, b 0, b 1, b 2⟩
  have qpar : ∀ A ∈ K, ∀ v ∈ A, ∀ u ∈ A, ∀ w ∈ A, v ≠ u → v ≠ w → u ≠ w → plus (q v) (plus (q u) (q w)) = zero := fun A hA v hv u hu w hw n1 n2 n3 => by
    have t := three A hA v hv u hu w hw n1 n2 n3
    obtain ⟨a, b⟩ := kA A hA
    simp only [q]
    rw [ty_plus, ty_plus, ty_zero]
    exact ⟨t z (fun v hv => (k0 v hv).1) a, t _ (fun v hv => (k0 v hv).2 0) (b 0), t _ (fun v hv => (k0 v hv).2 1) (b 1), t _ (fun v hv => (k0 v hv).2 2) (b 2)⟩
  set W := U.filter fun v => q v ≠ zero with hW
  have others : ∀ A ∈ K, ∀ v ∈ A, ∃ u w, u ∈ A ∧ w ∈ A ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w := fun A hA v hv => by
    obtain ⟨u, hu, n⟩ := Finset.exists_mem_ne (by rw [S.three A hA]; norm_num : 1 < A.card) v
    obtain ⟨w, hw, n1, n2, -⟩ := third (S.three A hA) hv hu n.symm
    exact ⟨u, w, hu, hw, n.symm, n1.symm, n2.symm⟩
  have hx' : BowTies.IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  have hN : Web K W q := by
    refine ⟨fun v => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨by by_contra n; exact h (q0 v n), h⟩⟩, fun v hv => ?_, fun v _ A hA u hu w hw n1 n2 n3 => ?_⟩
    · obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
      obtain ⟨A, hA, B, hB, n, vA, vB, e⟩ := pair v v1
      have : linked K v = K.filter fun X => v ∈ X := by
        ext X; unfold linked; simp only [Finset.mem_filter]
        refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
        obtain ⟨u, w, hu, hw, n1, n2, n3⟩ := others X h.1 v h.2
        have p := qpar X h.1 v h.2 u hu w hw n1 n2 n3
        have sh : ∀ u ∈ X, q u ≠ zero → ∃ B ∈ K, B ≠ X ∧ u ∈ B := fun u huX hq => by
          obtain ⟨A, hA, B, hB, n, uA, uB, -⟩ := pair u (by by_contra n; exact hq (q0 u n))
          by_cases e : A = X
          · exact ⟨B, hB, fun e' => n (e.trans e'.symm), uB⟩
          · exact ⟨A, hA, e, uA⟩
        by_cases hq : q u = zero
        · refine ⟨w, hw, n2.symm, sh w hw fun hq' => v2 ?_⟩
          rw [hq, hq'] at p; revert p; generalize q v = t; revert t; decide +kernel
        · exact ⟨u, hu, n1.symm, sh u hu hq⟩
      rw [this, e, Finset.card_pair n]
    · exact qpar A (Finset.mem_filter.1 hA).1 v (Finset.mem_filter.1 hA).2.1 u hu w hw n1 n2 n3
  -- the linear functions on the rays
  let f : F → V → Z2 := fun d v => bit (wt d) * z v + (bit d.2.1 * k 0 v + bit d.2.2.1 * k 1 v + bit d.2.2.2 * k 2 v)
  have honW : ∀ d, on W q d = U.filter fun v => tr (f d v) = true := fun d => by
    ext v; simp only [on, Finset.mem_filter, hW]
    have : dot d (q v) = tr (f d v) := ty_dot d _ _ _ _
    rw [this]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun e => ?_⟩, h.2⟩⟩
    rw [← this, e] at h
    have := h.2
    simp [dot, zero, o] at this
  have hsum : ∀ d, ∑ v ∈ U, f d v = bit (wt d) := fun d => by
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, zU, kU]; ring
  have rr := fun s hs => rare hx' hK hN (fun d hd => ?_) (fun d hd => by rw [honW, odd_iff_sum, hsum, hd]; rfl)
    (fun d hd => by rw [honW, ← Nat.not_odd_iff_even, odd_iff_sum, hsum, hd]; decide) (s := s) hs
  swap
  · rw [honW]
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hem
    have fz : ∀ v ∈ U, f d v = 0 := fun v hv => (tr_zero _).1 (by simpa using hem hv)
    have w0 : wt d = false := by
      have := hsum d
      rw [Finset.sum_eq_zero fz] at this
      revert this; cases wt d <;> decide
    have := ind ![bit d.2.1, bit d.2.2.1, bit d.2.2.2] fun v hv => by
      have := fz v hv
      simp only [f, w0] at this
      rw [Fin.sum_univ_three]
      simpa [bit] using this
    have b0 : ∀ b : Bool, bit b = 0 → b = false := by decide
    exact hd (wt_zero d w0 (b0 _ (this 0)) (b0 _ (this 1)) (b0 _ (this 2)))
  have hW12 : W.card ≤ 12 := hU12 ▸ Finset.card_filter_le _ _
  have one : ∀ s, s ≠ zero → (W.filter fun v => q v = s).card ≤ 1 := fun s hs => by have := rr s hs; omega
  -- some ray has a type, so all twelve have
  have hWne : W.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h1 := rr full (by decide)
    rw [hem] at h1; simp at h1
  obtain ⟨v₀, hv0⟩ := hWne
  have hall : W = U := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
    have := rr (q v₀) (Finset.mem_filter.1 hv0).2
    have := Finset.card_pos.2 (⟨v₀, Finset.mem_filter.2 ⟨hv0, rfl⟩⟩ : (W.filter fun v => q v = q v₀).Nonempty)
    omega)
  -- a base with a boundary ray
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < (bd K).card)
  obtain ⟨A, hA, bA⟩ := (mem_bd.1 hb).1
  obtain ⟨u, w, hu, hw, n1, n2, n3⟩ := others A hA b bA
  have le1 := bd_le_one S subset_rfl hc (by omega) hA
  have inU : ∀ v ∈ A, b ≠ v → v ∈ U := fun v hv n => Finset.mem_sdiff.2 ⟨mem_biU.2 ⟨A, hA, hv⟩, fun h =>
    n (Finset.card_le_one.1 le1 b (Finset.mem_filter.2 ⟨bA, mem_bd.1 hb⟩) v (Finset.mem_filter.2 ⟨hv, mem_bd.1 h⟩))⟩
  have p := qpar A hA b bA u hu w hw n1 n2 n3
  rw [q0 b fun h => (Finset.mem_sdiff.1 h).2 hb] at p
  have quw : q u = q w := by
    revert p; generalize q u = s; generalize q w = t; revert s t; decide +kernel
  have uW : u ∈ W := hall ▸ inU u hu n1
  have wW : w ∈ W := hall ▸ inU w hw n2
  exact n3 (Finset.card_le_one.1 (one (q w) (Finset.mem_filter.1 wW).2) u (Finset.mem_filter.2 ⟨uW, quw⟩) w (Finset.mem_filter.2 ⟨wW, rfl⟩))

/-- The hypothesis `SameNines` of `ThreeExtraEnds` holds: two parts of nine bases have 32 rays. -/
theorem sameNines : SameNines := fun {V} x T h g p q P F J hx hT L ⟨_, K, hK, h1, h2, _⟩ => by
  have key : ∀ D ∈ P, D.card = 9 → 16 ≤ rho D := fun D hD h9 => by
    have hs := L.strict
    have S := L.two.setting.mono (Two.subD hs hD)
    have h5 := five_boundary hx (fun t ht => hT t (Two.subD hs hD ht)) S h9 (hs.critical D hD)
    have := S.card_rays subset_rfl
    unfold rho; omega
  have a := key F L.hF h1
  have b := key K (Finset.mem_of_mem_erase hK) h2
  have r := L.rays
  have e1 := Finset.add_sum_erase _ rho L.hF
  have e2 := Finset.add_sum_erase _ rho hK
  omega

end SharedPair
