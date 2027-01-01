import TwoColumns.FourMarks
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Any two columns, and four bits across a balanced cut (057zzbh, 057zzbi)

READ THIS.  From `PairInputs`: `main_columns`, `main_bits`, `main_labels`, `main_three` (057zzbh).  From `PairInputs` and `CutInputs`: `main_four`, `main_free`, `main_rank` (057zzbi).
-/

open scoped InnerProductSpace
open TriangleRules Finset Classical
open ParityBlocks

namespace TwoColumns

/-- **057zzbh, the theorem.** -/
theorem main_columns (I : PairInputs) : AnyTwo := anyTwo I
theorem main_bits (I : PairInputs) : AnyTwoBits := anyTwoBits I
theorem main_labels (I : PairInputs) : DistinctLabels := distinctLabels I
/-- **057zzbh, the corollary.** -/
theorem main_three (I : PairInputs) : ThreeLabels := threeLabels I

/-- A space of dimension at most three, mapped injectively by a map of the whole space. -/
theorem embed {K N : Type} [Field K] [AddCommGroup N] [Module K N] [FiniteDimensional K N] (W : Submodule K N) (hW : Module.finrank K W ≤ 3) : ∃ ψ : N →ₗ[K] (Fin 3 → K), ∀ w ∈ W, ψ w = 0 → w = 0 := by
  let b := Module.finBasis K W
  let φ : W →ₗ[K] (Fin 3 → K) :=
    { toFun := fun w j => if h : j.1 < Module.finrank K W then b.repr w ⟨j.1, h⟩ else 0
      map_add' := fun u v => by ext j; simp only [map_add, Finsupp.coe_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun r v => by ext j; simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have inj : ∀ w, φ w = 0 → w = 0 := fun w e => b.repr.map_eq_zero_iff.1 (by
    ext i
    have := congrFun e ⟨i.1, i.2.trans_le hW⟩
    simpa [φ] using this)
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
  exact ⟨ψ, fun w hw e => by
    have := inj ⟨w, hw⟩ (by rw [← hψ]; exact e)
    exact congrArg Subtype.val this⟩

/-- **At most three independent labels**: the common rays are points of the Fano plane. -/
theorem marks_of (I : PairInputs) {V : Type} [Fintype V] {x : V → E} (h : IsKS x) (n : Fintype.card V ≤ 31) {R : Finset V} (k : SelectionCode.rk (TwoThreefold.bases (orthGraph x)) R ≤ 3) : ∃ g, Marks x R g := by
  let W := SelectionCode.labels (TwoThreefold.bases (orthGraph x)) R
  obtain ⟨ψ, zero⟩ := embed W k
  have mem : ∀ v ∈ R, SelectionCode.lam (TwoThreefold.bases (orthGraph x)) v ∈ W := fun v hv => Submodule.subset_span ⟨v, hv, rfl⟩
  obtain ⟨d0, di⟩ := main_labels I V x n h
  refine ⟨fun v => ψ (SelectionCode.lam (TwoThreefold.bases (orthGraph x)) v), fun v hv e => d0 v (zero _ (mem v hv) e), fun v hv w hw e => di ?_, fun U UR => ?_⟩
  · exact sub_eq_zero.1 (zero _ (W.sub_mem (mem v hv) (mem w hw)) (by rw [map_sub, sub_eq_zero]; exact e))
  · rw [← map_sum, Rel, ← relation]
    exact ⟨fun e => by rw [e, map_zero], zero _ (W.sum_mem fun v hv => mem v (UR hv))⟩

/-- **057zzbi, the theorem.** -/
theorem main_four (I : PairInputs) (C : CutInputs) : FourBits := fun V _ inst x A B h n s a b => by
  obtain rfl : inst = fun a b => Classical.propDecidable _ := Subsingleton.elim _ _
  by_contra k
  obtain ⟨g, M⟩ := marks_of I h.ks n (R := A ∩ B) (by omega)
  have c : Cut x A B := ⟨h, n, s, a, b⟩
  have r := C.common x A B h n s a b
  rcases (show 4 ≤ (A ∩ B).card by convert r).eq_or_lt with r | r
  · exact four_marks C c C.pairs C.prism M r.symm
  rcases kinds C.pairs C.prism c.rays a with kA | ⟨f, kA⟩ | kA
  rotate_left
  · exact rigid_five C c kA C.pairs C.prism M r
  all_goals
    have tA : Tame x A := by first | exact Or.inl kA | exact Or.inr kA
    rcases kinds C.pairs C.prism c.rays b with kB | ⟨f, kB⟩ | kB
    · exact tame_five C c M r tA (Or.inl kB)
    · have i := inter_comm A B
      exact rigid_five C c.symm kB C.pairs C.prism (i ▸ M) (i ▸ r)
    · exact tame_five C c M r tA (Or.inr kB)

/-- **Some four common rays can be given any bits**, with all parities as prescribed. -/
theorem main_free (I : PairInputs) (C : CutInputs) : FourFree := fun V _ inst x A B h n s a b => by
  obtain rfl : inst = fun a b => Classical.propDecidable _ := Subsingleton.elim _ _
  obtain ⟨U, UR, u, k⟩ := SelectionCode.free_bits (main_four I C V x A B h n s a b)
  refine ⟨U, UR, u, fun p q => ?_⟩
  by_cases e : U = ∅
  · rw [e, card_empty] at u; omega
  obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 e
  obtain ⟨w, hw, wv⟩ := exists_mem_ne (by omega : 1 < U.card) v
  obtain ⟨g, hg, -⟩ := main_bits I V x n h.ks p v w 0 0 wv.symm
  obtain ⟨d, hd, hq⟩ := k fun v => q v - g v
  refine ⟨fun v => g v + d v, fun t ht => ?_, fun v hv => by show g v + d v = q v; rw [hq v hv]; ring⟩
  rw [sum_add_distrib, hg t ht, hd t (mem_all.2 ht), add_zero]

/-- **057zzbi, the consequence**: rank at least sixteen over every field. -/
theorem main_rank (I : PairInputs) (C : CutInputs) : RankSixteen := fun V _ inst x P Q h n e p q => by
  obtain rfl : inst = fun a b => Classical.propDecidable _ := Subsingleton.elim _ _
  have hT : ∀ t ∈ TwoThreefold.bases (orthGraph x), t ∈ P ∨ t ∈ Q := fun t ht => mem_union.1 (e ▸ SelectionCode.mem_sites.2 (Or.inl ht))
  have c : ∀ v, 1 ≤ TwoThreefold.mul (orthGraph x) v := fun v => by
    obtain ⟨t, ht, k⟩ := covered_of h v
    exact card_pos.2 ⟨t, mem_filter.2 ⟨mem_all.2 ht, k⟩⟩
  have n19 : 19 ≤ Fintype.card V := by
    by_contra lt
    obtain ⟨d, hd, -⟩ := odd_col C (S := univ) (EqualPairs.ks_rays h.ks) (by rw [card_univ]; omega) (empty_subset _)
    obtain ⟨t, ht, no⟩ := TwoThreefold.unc h.ks d hd.ind
    obtain ⟨a, h1, h2⟩ := hd.hit t ht (subset_univ _); exact no a h1 h2
  have h4 := main_four I C V x _ _ h n (SelectionCode.sides_of_cut c n19 e p q) p q
  have w : 16 ≤ 2 ^ SelectionCode.rk (TwoThreefold.bases (orthGraph x)) (SelectionCode.rays P ∩ SelectionCode.rays Q) := (Nat.pow_le_pow_right (by norm_num) h4 : 2 ^ 4 ≤ _)
  exact ⟨fun K _ => by rw [SelectionCode.rank_cut K hT]; exact w, by rw [SelectionCode.card_strings]; exact w⟩

end TwoColumns
