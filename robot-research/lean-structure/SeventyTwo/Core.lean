import Mathlib.Data.Sign.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
# Line arrangements as sign vectors: the facts used, and the polygons

An arrangement of great circles `L` on the sphere (every projective point, edge and face is
counted twice, once for each of two antipodes).  A face is the vector of its signs on the
circles, a vertex the vector of its signs with zeros at the circles through it.  The structure
`Arr` lists the facts about such an arrangement that the counting uses; `Geometry.lean` and
`Euler.lean` prove all of them for the planes perpendicular to given vectors of ℝ³.
-/

open Finset
namespace SeventyTwo

/-- A vector of signs, one for each line. -/
abbrev Sg (L : Type*) := L → SignType

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The lines through `v`. -/
def zer (v : Sg L) : Finset L := univ.filter fun i => v i = 0
/-- Cross the line `a`. -/
def flip (a : L) (T : Sg L) : Sg L := Function.update T a (-T a)
/-- `v` lies in the closure of `T`. -/
def Le (v T : Sg L) : Prop := ∀ i, v i ≠ 0 → v i = T i

instance (v T : Sg L) : Decidable (Le v T) := by unfold Le; infer_instance

/-- The facts on an arrangement of great circles that the counting uses. -/
structure Arr (L : Type*) [Fintype L] [DecidableEq L] where
  /-- the faces -/
  F : Finset (Sg L)
  /-- the vertices -/
  V : Finset (Sg L)
  F_ne : ∀ T ∈ F, ∀ i, T i ≠ 0
  F_side : ∀ T ∈ F, ∃ a, flip a T ∈ F
  V_neg : ∀ v ∈ V, -v ∈ V
  V_two : ∀ v ∈ V, 2 ≤ (zer v).card
  V_ne : ∀ v ∈ V, ∃ i, v i ≠ 0
  V_unique : ∀ v ∈ V, ∀ w ∈ V, ∀ i j, i ≠ j → v i = 0 → v j = 0 → w i = 0 → w j = 0 →
    w = v ∨ w = -v
  V_exists : ∀ i j, i ≠ j → ∃ v ∈ V, v i = 0 ∧ v j = 0
  sides_at : ∀ T ∈ F, ∀ v ∈ V, Le v T → (univ.filter fun a => flip a T ∈ F ∧ v a = 0).card = 2
  ends_of : ∀ T ∈ F, ∀ a, flip a T ∈ F → (V.filter fun v => Le v T ∧ v a = 0).card = 2
  along : ∀ v ∈ V, ∀ a, v a = 0 → (F.filter fun T => Le v T ∧ flip a T ∈ F).card = 4
  order : ∀ u ∈ V, ∀ v ∈ V, ∀ w ∈ V, ∀ b c a d, u b = 0 → v b = 0 → w b = 0 → u c = 0 →
    v c = w c → v c ≠ 0 → v a = 0 → w d = 0 → u a ≠ 0 → u d ≠ 0 → w a = -u a → v d ≠ -u d
  euler : 2 + ∑ v ∈ V, ((zer v).card - 1) ≤ F.card

theorem mem_zer {v : Sg L} {i : L} : i ∈ zer v ↔ v i = 0 := by simp [zer]
theorem flip_same (a : L) (T : Sg L) : flip a T a = -T a := by simp [flip]
theorem flip_ne {a i : L} (h : i ≠ a) (T : Sg L) : flip a T i = T i := by simp [flip, h]
theorem flip_flip (a : L) (T : Sg L) : flip a (flip a T) = T := by
  ext i; by_cases h : i = a
  · subst h; simp [flip_same]
  · simp [flip_ne h]
theorem flip_comm (a b : L) (T : Sg L) : flip a (flip b T) = flip b (flip a T) := by
  ext i; by_cases h : i = a <;> by_cases k : i = b
  · subst h; subst k; rfl
  · subst h; simp [flip_same, flip_ne k]
  · subst k; simp [flip_same, flip_ne h]
  · simp [flip_ne h, flip_ne k]
theorem neg_ne {s : SignType} (h : s ≠ 0) : -s ≠ s := by revert h; cases s <;> decide
theorem eq_or_neg {s t : SignType} (h : s ≠ 0) (k : t ≠ 0) : s = t ∨ s = -t := by
  revert h k; cases s <;> cases t <;> decide

theorem Le.flip {v T : Sg L} (h : Le v T) {a : L} (ha : v a = 0) : Le v (flip a T) := by
  intro i hi
  have : i ≠ a := by rintro rfl; exact hi ha
  rw [flip_ne this]; exact h i hi

/-- If a set has two elements and contains `a`, it is `{a, b}`. -/
theorem other {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 2) {a : α} (ha : a ∈ s) :
    ∃ b ∈ s, b ≠ a ∧ ∀ x ∈ s, x = a ∨ x = b := by
  have : (s.erase a).card = 1 := by rw [card_erase_of_mem ha, h]
  obtain ⟨b, hb⟩ := card_eq_one.1 this
  have hb' : b ∈ s.erase a := by rw [hb]; simp
  refine ⟨b, mem_of_mem_erase hb', ne_of_mem_erase hb', fun x hx => ?_⟩
  by_cases hxa : x = a
  · exact Or.inl hxa
  · right; have : x ∈ s.erase a := mem_erase.2 ⟨hxa, hx⟩
    rw [hb] at this; simpa using this

namespace Arr
variable (A : Arr L)

/-- The sides of the face `T`. -/
def sd (T : Sg L) : Finset L := univ.filter fun a => flip a T ∈ A.F
/-- The corners of the face `T`. -/
def cn (T : Sg L) : Finset (Sg L) := A.V.filter fun v => Le v T
/-- An ordinary vertex: on exactly two lines. -/
def Od (v : Sg L) : Prop := (zer v).card = 2
instance (v : Sg L) : Decidable (Od v) := by unfold Od; infer_instance

variable {A}
theorem mem_sd {T : Sg L} {a : L} : a ∈ A.sd T ↔ flip a T ∈ A.F := by simp [sd]
theorem mem_cn {T v : Sg L} : v ∈ A.cn T ↔ v ∈ A.V ∧ Le v T := by simp [cn]
theorem mem_sd_flip {T : Sg L} (hT : T ∈ A.F) (a : L) : a ∈ A.sd (flip a T) := by
  rw [mem_sd, flip_flip]; exact hT

theorem corner_neg {T v : Sg L} (h : v ∈ A.cn T) : -v ∉ A.cn T := by
  intro k
  obtain ⟨i, hi⟩ := A.V_ne v (mem_cn.1 h).1
  have h1 := (mem_cn.1 h).2 i hi
  have h2 := (mem_cn.1 k).2 i (by simpa using hi)
  exact neg_ne hi (h2.trans h1.symm)

/-- Two lines share at most one corner of a face. -/
theorem share {T v w : Sg L} (hv : v ∈ A.cn T) (hw : w ∈ A.cn T) {a b : L} (hab : a ≠ b)
    (va : v a = 0) (vb : v b = 0) (wa : w a = 0) (wb : w b = 0) : w = v := by
  rcases A.V_unique v (mem_cn.1 hv).1 w (mem_cn.1 hw).1 a b hab va vb wa wb with h | h
  · exact h
  · exact absurd (h ▸ hw) (corner_neg hv)

theorem side_of_corner {T v : Sg L} (hT : T ∈ A.F) (hv : v ∈ A.cn T) {a : L} (ha : a ∈ A.sd T)
    (va : v a = 0) : ∃ b ∈ A.sd T, b ≠ a ∧ v b = 0 ∧ ∀ x ∈ A.sd T, v x = 0 → x = a ∨ x = b := by
  obtain ⟨b, hb, hba, h⟩ := other (A.sides_at T hT v (mem_cn.1 hv).1 (mem_cn.1 hv).2)
    (a := a) (by simp [va, mem_sd.1 ha])
  simp only [mem_filter, mem_univ, true_and] at hb h
  exact ⟨b, mem_sd.2 hb.1, hba, hb.2, fun x hx h0 => h x ⟨mem_sd.1 hx, h0⟩⟩

theorem end_of_side {T v : Sg L} (hT : T ∈ A.F) (hv : v ∈ A.cn T) {a : L} (ha : a ∈ A.sd T)
    (va : v a = 0) : ∃ w ∈ A.cn T, w ≠ v ∧ w a = 0 ∧ ∀ x ∈ A.cn T, x a = 0 → x = v ∨ x = w := by
  obtain ⟨b, hb, hba, h⟩ := other (A.ends_of T hT a (mem_sd.1 ha))
    (a := v) (by simp [va, (mem_cn.1 hv).1, (mem_cn.1 hv).2])
  simp only [mem_filter] at hb h
  exact ⟨b, mem_cn.2 ⟨hb.1, hb.2.1⟩, hba, hb.2.2,
    fun x hx h0 => h x ⟨(mem_cn.1 hx).1, (mem_cn.1 hx).2, h0⟩⟩

/-- Side `a` with its two ends and the next side at each. -/
theorem side_data {T : Sg L} (hT : T ∈ A.F) {a : L} (ha : a ∈ A.sd T) :
    ∃ v ∈ A.cn T, ∃ w ∈ A.cn T, ∃ b ∈ A.sd T, ∃ c ∈ A.sd T, v ≠ w ∧ b ≠ a ∧ c ≠ a ∧ b ≠ c ∧
      v a = 0 ∧ v b = 0 ∧ w a = 0 ∧ w c = 0 ∧ (∀ x ∈ A.cn T, x a = 0 → x = v ∨ x = w) ∧
      (∀ y ∈ A.sd T, v y = 0 → y = a ∨ y = b) ∧ (∀ y ∈ A.sd T, w y = 0 → y = a ∨ y = c) := by
  have h2 := A.ends_of T hT a (mem_sd.1 ha)
  obtain ⟨v, hv⟩ : (A.V.filter fun v => Le v T ∧ v a = 0).Nonempty := card_pos.1 (by omega)
  simp only [mem_filter] at hv
  have hv' : v ∈ A.cn T := mem_cn.2 ⟨hv.1, hv.2.1⟩
  obtain ⟨w, hw, hwv, wa, hw'⟩ := end_of_side hT hv' ha hv.2.2
  obtain ⟨b, hb, hba, vb, hb'⟩ := side_of_corner hT hv' ha hv.2.2
  obtain ⟨c, hc, hca, wc, hc'⟩ := side_of_corner hT hw ha wa
  refine ⟨v, hv', w, hw, b, hb, c, hc, hwv.symm, hba, hca, ?_, hv.2.2, vb, wa, wc, hw', hb', hc'⟩
  rintro rfl
  exact hwv (share hv' hw hba.symm hv.2.2 vb wa wc)

/-- As many corners as sides. -/
theorem card_cn {T : Sg L} (hT : T ∈ A.F) : (A.cn T).card = (A.sd T).card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A.cn T) (t := A.sd T)
    (fun v a => v a = 0)
  have h1 : ∀ v ∈ A.cn T, (bipartiteAbove (fun v a => v a = 0) (A.sd T) v).card = 2 := by
    intro v hv
    rw [← A.sides_at T hT v (mem_cn.1 hv).1 (mem_cn.1 hv).2]
    congr 1; ext a; simp [bipartiteAbove, sd]
  have h2 : ∀ a ∈ A.sd T, (bipartiteBelow (fun v a => v a = 0) (A.cn T) a).card = 2 := by
    intro a ha
    rw [← A.ends_of T hT a (mem_sd.1 ha)]
    congr 1; ext v; simp [bipartiteBelow, cn, and_assoc]
  rw [sum_congr rfl h1, sum_congr rfl h2] at h
  simpa using h

/-- Neighbouring sides of `T`. -/
def Adj (A : Arr L) (T : Sg L) (a b : L) : Prop := a ≠ b ∧ ∃ v ∈ A.cn T, v a = 0 ∧ v b = 0
instance (T : Sg L) (a b : L) : Decidable (A.Adj T a b) := by unfold Adj; infer_instance
theorem Adj.symm {T : Sg L} {a b : L} (h : A.Adj T a b) : A.Adj T b a :=
  ⟨h.1.symm, h.2.imp fun _ k => ⟨k.1, k.2.2, k.2.1⟩⟩

theorem card_adj {T : Sg L} (hT : T ∈ A.F) {a : L} (ha : a ∈ A.sd T) :
    ((A.sd T).filter (A.Adj T a)).card = 2 := by
  obtain ⟨v, hv, w, hw, b, hb, c, hc, hvw, hba, hca, hbc, va, vb, wa, wc, h1, h2, h3⟩ :=
    side_data hT ha
  rw [card_eq_two]
  refine ⟨b, c, hbc, ?_⟩
  ext y; simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hy, hay, x, hx, xa, xy⟩
    rcases h1 x hx xa with rfl | rfl
    · rcases h2 y hy xy with h | h
      · exact absurd h.symm hay
      · exact Or.inl h
    · rcases h3 y hy xy with h | h
      · exact absurd h.symm hay
      · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨hb, hba.symm, v, hv, va, vb⟩
    · exact ⟨hc, hca.symm, w, hw, wa, wc⟩

theorem three_le {T : Sg L} (hT : T ∈ A.F) : 3 ≤ (A.sd T).card := by
  obtain ⟨a, ha⟩ := A.F_side T hT
  rw [← mem_sd] at ha
  have := card_adj hT ha
  have h2 : ((A.sd T).filter (A.Adj T a)) ⊆ (A.sd T).erase a := by
    intro y hy
    rw [mem_filter] at hy
    exact mem_erase.2 ⟨hy.2.1.symm, hy.1⟩
  have := card_le_card h2
  rw [card_erase_of_mem ha] at this; omega

/-- In a triangle every two sides meet in a corner. -/
theorem tri_adj {T : Sg L} (hT : T ∈ A.F) (h3 : (A.sd T).card = 3) {a b : L} (ha : a ∈ A.sd T)
    (hb : b ∈ A.sd T) (hab : a ≠ b) : A.Adj T a b := by
  have h2 : ((A.sd T).filter (A.Adj T a)) ⊆ (A.sd T).erase a := by
    intro y hy
    rw [mem_filter] at hy
    exact mem_erase.2 ⟨hy.2.1.symm, hy.1⟩
  have h := eq_of_subset_of_card_le h2 (by rw [card_erase_of_mem ha, card_adj hT ha]; omega)
  have : b ∈ (A.sd T).erase a := mem_erase.2 ⟨hab.symm, hb⟩
  rw [← h, mem_filter] at this; exact this.2

/-- In a quadrilateral each side has one opposite side; the other two meet both. -/
theorem quad_opp {T : Sg L} (hT : T ∈ A.F) (h4 : (A.sd T).card = 4) {a : L} (ha : a ∈ A.sd T) :
    ∃ d ∈ A.sd T, d ≠ a ∧ ¬A.Adj T a d ∧ (∀ x ∈ A.sd T, x ≠ a → ¬A.Adj T a x → x = d) ∧
      ∀ b, b ∈ A.sd T → A.Adj T a b → A.Adj T d b := by
  have key : ∀ a ∈ A.sd T, ∃ d ∈ A.sd T, d ≠ a ∧ ¬A.Adj T a d ∧
      (∀ x ∈ A.sd T, x ≠ a → ¬A.Adj T a x → x = d) := by
    intro a ha
    have h2 : ((A.sd T).filter (A.Adj T a)) ⊆ (A.sd T).erase a := by
      intro y hy
      rw [mem_filter] at hy
      exact mem_erase.2 ⟨hy.2.1.symm, hy.1⟩
    have h1 : ((A.sd T).erase a \ (A.sd T).filter (A.Adj T a)).card = 1 := by
      rw [card_sdiff_of_subset h2, card_erase_of_mem ha, card_adj hT ha, h4]
    obtain ⟨d, hd⟩ := card_eq_one.1 h1
    have hm : ∀ x, x ∈ A.sd T ∧ x ≠ a ∧ ¬A.Adj T a x ↔ x = d := by
      intro x
      rw [← mem_singleton, ← hd]; simp only [mem_sdiff, mem_erase, mem_filter]; tauto
    obtain ⟨h1, h2, h3⟩ := (hm d).2 rfl
    exact ⟨d, h1, h2, h3, fun x hx h h' => (hm x).1 ⟨hx, h, h'⟩⟩
  obtain ⟨d, hd, hda, had, hu⟩ := key a ha
  refine ⟨d, hd, hda, had, hu, fun b hb hab => ?_⟩
  by_contra hdb
  obtain ⟨d', -, -, -, hu'⟩ := key d hd
  have h1 := hu' a ha hda.symm (fun h => had h.symm)
  have hbd : b ≠ d := by rintro rfl; exact had hab
  have h2 := hu' b hb hbd hdb
  exact hab.1 (h1.trans h2.symm)

/-- At an ordinary corner all lines are sides, and there are only two. -/
theorem od_lines {T v : Sg L} (hT : T ∈ A.F) (hv : v ∈ A.cn T) (ho : Od v) {x : L}
    (hx : v x = 0) : x ∈ A.sd T := by
  have h := A.sides_at T hT v (mem_cn.1 hv).1 (mem_cn.1 hv).2
  have hs : (univ.filter fun a => flip a T ∈ A.F ∧ v a = 0) ⊆ zer v := by
    intro y; simp only [mem_filter, mem_zer]; tauto
  have := eq_of_subset_of_card_le hs (by rw [h]; exact le_of_eq ho)
  have hx' := mem_zer.2 hx
  rw [← this, mem_filter] at hx'; exact mem_sd.2 hx'.2.1

theorem od_two {v : Sg L} (ho : Od v) {a b x : L} (hab : a ≠ b) (va : v a = 0) (vb : v b = 0)
    (vx : v x = 0) : x = a ∨ x = b := by
  obtain ⟨c, hc, hca, h⟩ := other (s := zer v) ho (mem_zer.2 va)
  rcases h b (mem_zer.2 vb) with h1 | h1
  · exact absurd h1.symm hab
  · subst h1; exact h x (mem_zer.2 vx)

end Arr
end SeventyTwo
