import SharedPair.Statement
import ThreeExtraEnds.Narrow

/-!
# Lists in which a shared ray has no extra neighbour

Lemmas of `ThreeExtraEnds` (`Core`, `Avoid`, `Five`, `Fives`) that hold for every `Setting G T`; there they are stated for `Two G T h g p q`.
Used for `G = off`, the graph of right angles without the one between `h` and `g`.  (Written by search/mkbase.py.)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree ThreeExtraEnds
open TwoExtraEnds hiding Inside
open NoFourfold (NoSquare)

namespace SharedDegree.Setting
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)}
variable {P : Finset (Finset (Finset V))} {C : Finset (Finset V)}
variable (E : Setting G T)
include E

theorem hit_eq {A : Finset V} (hA : A ∈ T) {a u v : V} (hp : a ∉ A) (hu : u ∈ A) (hv : v ∈ A) (h1 : G.Adj a u) (h2 : G.Adj a v) : u = v :=
  hit_le E.square (E.three A hA) (E.plain.clique A hA) hp hu hv h1 h2

/-- Two bases share at most one ray. -/
theorem one_ray' {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (n : A ≠ B) {a b : V} (a1 : a ∈ A) (a2 : a ∈ B) (b1 : b ∈ A) (b2 : b ∈ B) : a = b := by
  by_contra hab
  obtain ⟨w, hw, w1, w2, -⟩ := third (E.three A hA) a1 b1 hab
  by_cases hwB : w ∈ B
  · refine n (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [E.three A hA, E.three B hB]))
    by_contra hxB
    exact hab (hit_le E.square (E.three B hB) (E.plain.clique B hB) hxB a2 b2 (E.plain.clique A hA x hx a a1 fun e => hxB (e ▸ a2))
      (E.plain.clique A hA x hx b b1 fun e => hxB (e ▸ b2)))
  · exact hab (hit_le E.square (E.three B hB) (E.plain.clique B hB) hwB a2 b2 (E.plain.clique A hA w hw a a1 w1) (E.plain.clique A hA w hw b b1 w2))

variable (hs : Strict (baseGraph V) T ∅ P C)
include hs

theorem setD : Setting G (P.biUnion id) := E.mono (Two.subT hs)

theorem disj {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) {A B : Finset V} (hA : A ∈ D) (hB : B ∈ D') {v : V}
    (h1 : v ∈ A) (h2 : v ∈ B) : D = D' := by
  by_contra hne
  exact (E.setD hs).rays_disj (Two.dec hs) hD hD' hne (mem_biU.2 ⟨A, hA, h1⟩) (mem_biU.2 ⟨B, hB, h2⟩)

theorem inside_unique {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) {v : V} (h1 : Inside v D) (h2 : Inside v D') : D = D' := by
  obtain ⟨A, hA, -, -, -, hhA, -⟩ := h1
  obtain ⟨B, hB, -, -, -, hhB, -⟩ := h2
  exact E.disj hs hD hD' hA hB hhA hhB

/-- A shared ray is inside a part or inside `C`. -/
theorem inside_or {v : V} (hv : IsShared T v) : (∃ D ∈ P, Inside v D) ∨ Inside v C := by
  obtain ⟨A, hA, B, hB, n, h1, h2⟩ := hv
  rcases Two.cases_mem hs hA with ⟨D, hD, hA⟩ | hA <;> rcases Two.cases_mem hs hB with ⟨D', hD', hB⟩ | hB
  · have := E.disj hs hD hD' hA hB h1 h2
    subst this
    exact Or.inl ⟨D, hD, A, hA, B, hB, n, h1, h2⟩
  · exact (Two.disjC hs hD hA hB h1 h2).elim
  · exact (Two.disjC hs hD' hB hA h2 h1).elim
  · exact Or.inr ⟨A, hA, B, hB, n, h1, h2⟩

theorem bd_out {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (hne : D ≠ D') {v : V} (hv : IsBoundary D v) :
    v ∉ D'.biUnion id := fun h' => by
  obtain ⟨A, hA, h1⟩ := hv.1
  obtain ⟨B, hB, h2⟩ := mem_biU.1 h'
  exact hne (E.disj hs hD hD' hA hB h1 h2)

theorem single1 {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card = 1) : ∃ B, D = {B} ∧ B ∈ T ∧ B.card = 3 ∧ ∀ v ∈ B, IsBoundary D v := by
  obtain ⟨B, hB, h2, -, h3⟩ := (E.setD hs).single (Two.dec hs) hD h1
  exact ⟨B, h2, Two.subT hs hB, E.three B (Two.subT hs hB), h3⟩

theorem exists_bd {D : Finset (Finset V)} (hD : D ∈ P) : ∃ v, IsBoundary D v := (E.setD hs).exists_boundary (Two.dec hs) hD

/-- A colouring of a part contains a boundary ray. -/
theorem bd_of {D : Finset (Finset V)} (hD : D ∈ P) {c : Set V} (hc : Ind G c) (hm : ∀ A ∈ D, ∃ v ∈ A, v ∈ c) : ∃ v, IsBoundary D v ∧ v ∈ c :=
  boundary_of_colouring E.plain (Two.subD hs hD) (hs.parts.part D hD).2 hc hm

theorem rays30 (h30 : (T.biUnion id).card ≤ 30) : ∑ D ∈ P, (D.biUnion id).card + (C.biUnion id).card ≤ 30 := by
  refine le_trans (Nat.add_le_add_right ((E.setD hs).sum_rays (Two.dec hs)) _) (le_trans ?_ h30)
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_union.1 hv with hv | hv <;> obtain ⟨A, hA, hv⟩ := mem_biU.1 hv
    · exact mem_biU.2 ⟨A, Two.subT hs hA, hv⟩
    · exact mem_biU.2 ⟨A, Two.subC hs hA, hv⟩
  · refine Finset.disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨A, hA, h1⟩ := mem_biU.1 hv
    obtain ⟨B, hB, h2⟩ := mem_biU.1 hv'
    obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
    exact Two.disjC hs hD hA hB h1 h2

/-- **Sums over the parts**: single bases `O`, others `N`. -/
theorem sums (h30 : (T.biUnion id).card ≤ 30) : ∃ O N : Finset (Finset (Finset V)), (∀ D, D ∈ O ↔ D ∈ P ∧ D.card = 1) ∧ (∀ D, D ∈ N ↔ D ∈ P ∧ D.card ≠ 1) ∧
    3 * O.card + ∑ D ∈ N, (D.biUnion id).card + (C.biUnion id).card ≤ 30 ∧
    ∑ D ∈ P, D.card = O.card + ∑ D ∈ N, D.card ∧ T.card ≤ O.card + ∑ D ∈ N, D.card + C.card := by
  have split : ∀ f : Finset (Finset V) → ℕ, ∑ D ∈ P, f D = ∑ D ∈ P.filter (fun D => D.card = 1), f D + ∑ D ∈ P.filter (fun D => ¬D.card = 1), f D :=
    fun f => (Finset.sum_filter_add_sum_filter_not P _ f).symm
  have e : ∑ D ∈ P, D.card = (P.filter fun D => D.card = 1).card + ∑ D ∈ P.filter (fun D => ¬D.card = 1), D.card := by
    rw [split, Finset.sum_congr rfl (g := fun _ => 1) fun D hD => (Finset.mem_filter.1 hD).2]; simp
  refine ⟨P.filter fun D => D.card = 1, P.filter fun D => ¬D.card = 1, by simp, by simp, ?_, e, ?_⟩
  · have h1 := E.rays30 hs h30
    rw [split, Finset.sum_congr rfl (g := fun _ => 3) fun D hD => ?_, Finset.sum_const, smul_eq_mul, mul_comm] at h1
    · exact h1
    · obtain ⟨hD, h2⟩ := Finset.mem_filter.1 hD
      exact ((E.setD hs).single (Two.dec hs) hD h2).choose_spec.2.2.1
  · rw [← e]
    refine (Finset.card_le_card (t := P.biUnion id ∪ C) fun A hA => ?_).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right Finset.card_biUnion_le _))
    rcases Two.cases_mem hs hA with ⟨D, hD, h⟩ | h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨D, hD, h⟩)
    · exact Finset.mem_union_right _ h

/-- The cases of `avoid` and `avoid_two` for bases. -/
theorem use_cases {F : Finset (Finset V)} (hF : F ∈ P) {u : V} {A₁ A₂ : Finset V} (hA1 : A₁ ∈ F) (hA2 : A₂ ∈ F) (n : A₁ ≠ A₂)
    (k1 : u ∈ A₁) (k2 : u ∈ A₂) : ∀ A ∈ F, ∀ B ∈ F, (baseGraph V).Adj A B →
      (Use (· ≠ u)).Adj A B ∨ (A = A₁ ∧ B = A₂) ∨ (A = A₂ ∧ B = A₁) := fun A hA B hB ⟨n', v, h4, h5⟩ => by
  have hT := Two.subD hs hF
  by_cases e : v = u
  · subst e
    have a1 := E.plain.two A (hT hA) B (hT hB) A₁ (hT hA1) v h4 h5 k1
    have a2 := E.plain.two A (hT hA) B (hT hB) A₂ (hT hA2) v h4 h5 k2
    rcases a1 with a1 | a1 | a1
    · exact absurd a1 n'
    · rcases a2 with a2 | a2 | a2
      · exact absurd a2 n'
      · exact absurd (a1.symm.trans a2) n
      · exact Or.inr (Or.inl ⟨a1, a2⟩)
    · rcases a2 with a2 | a2 | a2
      · exact absurd a2 n'
      · exact Or.inr (Or.inr ⟨a2, a1⟩)
      · exact absurd (a1.symm.trans a2) n
  · exact Or.inl ⟨n', v, e, h4, h5⟩

/-- **A safe boundary ray exists** (041e, section 2). -/
theorem exists_safe {F : Finset (Finset V)} (hF : F ∈ P) {u : V} (hu : Inside u F) : ∃ v, Two.Safe u F v := by
  have h1 := Two.inside_ne hu
  have hpos := (hs.parts.part F hF).2.pos
  have key := fun A hA => E.deg_add (Two.subD hs hF) (A := A) hA
  obtain ⟨A₁, hA1, A₂, hA2, n, k1, k2⟩ := id hu
  obtain ⟨A, hA, h2, h3⟩ := TwoExtraEnds.avoid (H' := Use (· ≠ u)) (hs.critical F hF) (by omega) (fun A hA => by
    have := key A hA; change (nb F A).card ≤ 3; omega) (E.use_cases hs hF hA1 hA2 n k1 k2)
  have h4 := key A hA
  change (nb F A).card = 2 at h2
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (A.filter (IsBoundary F)).card)
  exact ⟨v, (Finset.mem_filter.1 hv).2, A, hA, (Finset.mem_filter.1 hv).1, h3⟩

/-- **A second safe boundary ray exists**, if there is a second boundary ray (041f, section 2). -/
theorem exists_safe_ne {F : Finset (Finset V)} (hF : F ∈ P) {u : V} (hu : Inside u F) (h2 : 2 ≤ (bd F).card) (w : V) : ∃ v, v ≠ w ∧ Two.Safe u F v := by
  by_cases hw : IsBoundary F w
  swap
  · obtain ⟨v, hv⟩ := E.exists_safe hs hF hu
    exact ⟨v, fun e => hw (e ▸ hv.1), hv⟩
  have h1 := Two.inside_ne hu
  have hpos := (hs.parts.part F hF).2.pos
  have key := fun A hA => E.deg_add (Two.subD hs hF) (A := A) hA
  have one := fun A hA => bd_le_one E (Two.subD hs hF) (hs.critical F hF) h1 (A := A) hA
  obtain ⟨A₁, hA1, A₂, hA2, n, k1, k2⟩ := id hu
  obtain ⟨O, hO, hwO⟩ := hw.1
  obtain ⟨y, hy, hyw⟩ := Finset.exists_mem_ne (by omega : 1 < (bd F).card) w
  obtain ⟨Y, hY, hyY⟩ := (mem_bd.1 hy).1
  have deg2 : ∀ A ∈ F, ∀ v ∈ A, IsBoundary F v → (nb F A).card = 2 := fun A hA v hv hb => by
    have a := key A hA
    have b := one A hA
    have := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, hb⟩⟩
    omega
  obtain ⟨A, hA, hAO, h2, h3⟩ := avoid_two (H' := Use (· ≠ u)) (hs.critical F hF) (by omega) (fun A hA => by
    have := key A hA; change (nb F A).card ≤ 3; omega) (E.use_cases hs hF hA1 hA2 n k1 k2) (o := O) hY (deg2 Y hY y hyY (mem_bd.1 hy))
    fun e => hyw (Finset.card_le_one.1 (one O hO) y (Finset.mem_filter.2 ⟨e ▸ hyY, mem_bd.1 hy⟩) w (Finset.mem_filter.2 ⟨hwO, hw⟩))
  have h4 := key A hA
  change (nb F A).card = 2 at h2
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (A.filter (IsBoundary F)).card)
  obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
  exact ⟨v, fun e => hAO (hw.2 A hA O hO (e ▸ v1) hwO), v2, A, hA, v1, h3⟩

/-- The bases through `u` are safe. -/
theorem safe_end {F : Finset (Finset V)} (hF : F ∈ P) {u : V} {A : Finset V} (hA : A ∈ F) (hhA : u ∈ A) : Matchable (Use (· ≠ u)) (F.erase A) :=
  matchable_use (hs.critical F hF A hA) fun v hv ⟨B, hB, B', hB', n, h1, h2⟩ => by
    obtain rfl : v = u := by_contra hv
    obtain ⟨b1, b2⟩ := Finset.mem_erase.1 hB
    obtain ⟨b3, b4⟩ := Finset.mem_erase.1 hB'
    have hT := Two.subD hs hF
    rcases E.plain.two B (hT b2) B' (hT b4) A (hT hA) v h1 h2 hhA with e | e | e
    · exact n e
    · exact b1 e
    · exact b3 e

/-- In a part of five bases every base has one boundary ray. -/
theorem one_each {F : Finset (Finset V)} (hF : F ∈ P) (hF5 : F.card = 5 ∧ (bd F).card = 5) : ∀ A ∈ F, ∃ v ∈ A, IsBoundary F v := fun A hA => by
  by_contra! hcon
  have h1 := Setting.sum_bd (D := F)
  rw [← Finset.sum_erase_add F _ hA, Finset.filter_eq_empty_iff.2 fun v hv => hcon v hv, Finset.card_empty] at h1
  have h2 := Finset.sum_le_card_nsmul (F.erase A) (fun A => (A.filter (IsBoundary F)).card) 1 fun B hB =>
    bd_le_one E (Two.subD hs hF) (hs.critical F hF) (by omega) (Finset.mem_of_mem_erase hB)
  rw [Finset.card_erase_of_mem hA, smul_eq_mul] at h2
  omega

/-- The rays of the two bases through `u`. -/
theorem ends {F : Finset (Finset V)} (hF : F ∈ P) (hF5 : F.card = 5 ∧ (bd F).card = 5) {u : V} (hu : Inside u F) :
    ∃ a b x y, [a, b, u, x, y].Nodup ∧ (∀ v ∈ [a, b, u, x, y], v ∈ F.biUnion id) ∧ Two.Safe u F a ∧ Two.Safe u F b ∧
      G.Adj a u ∧ G.Adj b u ∧ G.Adj a x ∧ G.Adj b y ∧ G.Adj u x ∧ G.Adj u y := by
  have hT := Two.subD hs hF
  obtain ⟨A₁, h1, A₂, h2, n, k1, k2⟩ := hu
  obtain ⟨a, a1, a2⟩ := E.one_each hs hF hF5 A₁ h1
  obtain ⟨b, b1, b2⟩ := E.one_each hs hF hF5 A₂ h2
  have au : a ≠ u := fun e => n (a2.2 _ h1 _ h2 a1 (e ▸ k2))
  have bu : b ≠ u := fun e => n (b2.2 _ h1 _ h2 (e ▸ k1) b1)
  have aA : a ∉ A₂ := fun h => n (a2.2 _ h1 _ h2 a1 h)
  have bA : b ∉ A₁ := fun h => n (b2.2 _ h1 _ h2 h b1)
  obtain ⟨x, hx, x1, x2, -⟩ := third (E.three A₁ (hT h1)) a1 k1 au
  obtain ⟨y, hy, y1, y2, -⟩ := third (E.three A₂ (hT h2)) b1 k2 bu
  have xA : x ∉ A₂ := fun h => x2 (E.one_ray' (hT h1) (hT h2) n hx h k1 k2)
  have c1 := E.plain.clique A₁ (hT h1)
  have c2 := E.plain.clique A₂ (hT h2)
  refine ⟨a, b, x, y, ?_, ?_, ⟨a2, A₁, h1, a1, E.safe_end hs hF h1 k1⟩, ⟨b2, A₂, h2, b1, E.safe_end hs hF h2 k2⟩, c1 a a1 u k1 au, c2 b b1 u k2 bu,
    c1 a a1 x hx x1.symm, c2 b b1 y hy y1.symm, c1 u k1 x hx x2.symm, c2 u k2 y hy y2.symm⟩
  · have e1 : a ≠ b := fun e => aA (e ▸ b1)
    have e2 : a ≠ y := fun e => aA (e ▸ hy)
    have e3 : b ≠ x := fun e => bA (e ▸ hx)
    have e4 : x ≠ y := fun e => xA (e ▸ hy)
    simp [e1, au, x1.symm, e2, bu, e3, y1.symm, x2.symm, y2.symm, e4]
  · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    exacts [mem_biU.2 ⟨_, h1, a1⟩, mem_biU.2 ⟨_, h2, b1⟩, mem_biU.2 ⟨_, h1, k1⟩, mem_biU.2 ⟨_, h1, hx⟩, mem_biU.2 ⟨_, h2, hy⟩]

/-- Hits of a ray outside on a part. -/
theorem hits {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card ≠ 1) {v : V} (hv : v ∉ D.biUnion id) :
    2 * ((bd D).filter fun u => G.Adj v u).card + 1 ≤ D.card :=
  hits_half E (Two.subD hs hD) (hs.critical D hD) (Finset.card_pos.1 (hs.parts.part D hD).2.pos) h1 hv

theorem table' {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card ≠ 1) :
    (D.card = 5 ∧ (bd D).card = 5 ∧ (D.biUnion id).card = 10) ∨ (D.card = 7 ∧ 5 ≤ (bd D).card ∧ 13 ≤ (D.biUnion id).card) ∨
      (D.card = 9 ∧ 3 ≤ (bd D).card ∧ 15 ≤ (D.biUnion id).card) ∨
      (11 ≤ D.card ∧ 1 ≤ (bd D).card ∧ 17 ≤ (D.biUnion id).card) :=
  E.table (Two.subD hs hD) (hs.parts.part D hD).2 (hs.critical D hD) h1

end SharedDegree.Setting
