import ElevenOffTwo.Old
import OutsideTwoPlanes.Main

/-!
# At least eleven rays nonorthogonal to any two directions, at any order (math-model 057zq and 057zs)

Hypotheses, all named: `Enumeration`, `OnlyOne16`, `SelectionAt17` (those of 030c, used through 057zn when one of the centres is absent; the first two also for the sixteen-ray argument), and the three
searches `SearchNine` (057zq), `SearchSeventeen` (057zr), `SearchTen` (057zs).
-/

open scoped InnerProductSpace
open Classical TriangleRules FifteenActive TwoThreefold OutsideTwoPlanes

namespace ElevenOffTwo

attribute [-instance] Subtype.instDecidableEq

variable {V : Type} [Fintype V] {x : V → E} {X Y : E}

/-- What is proved for `X` with the family `small x X Y` holds with the centres exchanged. -/
lemma keep_swap : Keep x Y X = Keep x X Y := funext fun _ => propext keep_symm.symm

lemma swap {P : ∀ (W : Type) [Fintype W], (W → E) → Prop} (h : P _ (small x Y X)) : P _ (small x X Y) := by
  have key : ∀ p : V → Prop, p = Keep x X Y → P {w // p w} (fun w => x w) → P {w // Keep x X Y w} fun w => x w := by
    rintro p rfl h; exact h
  exact key _ keep_swap h

/-- The other centre of the small family. -/
lemma Big.side' (B : Big x X Y) : Side (small x X Y) Y X := swap (P := fun _ _ y => Side y Y X) B.symm.side

lemma Big.blocks' (B : Big x X Y) : (singles (small x X Y) X Y).card + (common (small x X Y) X Y).card + (pairs (small x X Y) Y X).card + 3 ≤ (off (small x X Y) X Y).card := by
  have := swap (P := fun _ _ y => (singles y X Y).card + (common y X Y).card + (pairs y Y X).card + 3 ≤ (off y X Y).card) (x := x) (X := X) (Y := Y)
    (by have := B.symm.blocks; rwa [singles_symm, common_symm, off_symm] at this)
  exact this

/-- **Nine at most: the input of the search of 057zq.** -/
theorem nineCase_of (h : Enumeration) (h16 : SeventeenActive.OnlyOne16) (B : Big x X Y) (f9 : (off x X Y).card ≤ 9) : NineCase (small x X Y) X Y := by
  obtain ⟨b, c⟩ := B.toSmall
  have s := B.side
  have s' := B.side'
  have hx := b.filled.rays
  have S := b.dirs
  have c' : (off (small x X Y) Y X).card = (off x X Y).card := by rw [off_symm]; exact c
  have k : ∀ O ⊆ act (small x X Y) X, (∃ q ∈ O, On (small x X Y) Y q) → O.ncard ≤ 16 → Sel (small x X Y) X (Perp (small x X Y)) O := fun O h1 h2 h3 => sixteen h h16 hx S.X0 (by omega) h1 h2 h3
  have k' : ∀ O ⊆ act (small x X Y) Y, (∃ q ∈ O, On (small x X Y) X q) → O.ncard ≤ 16 → Sel (small x X Y) Y (Perp (small x X Y)) O := fun O h1 h2 h3 => sixteen h h16 hx S.Y0 (by omega) h1 h2 h3
  have centre : ∀ {P Q : E}, Dirs (small x X Y) P Q → (∃ v, On (small x X Y) Q v) → ∃ q ∈ act (small x X Y) P, On (small x X Y) Q q := fun {P Q} D ⟨q, r, e⟩ => by
    have r0 : r ≠ 0 := by rintro rfl; exact hx.ne_zero q (by rw [e, zero_smul])
    refine ⟨q, ⟨by rw [e, real_inner_smul_left]; exact mul_ne_zero r0 fun k => D.C (ip0 k), fun t k => D.ne (r⁻¹ * t) ?_⟩, r, e⟩
    rw [mul_smul, ← k, e, smul_smul, inv_mul_cancel₀ r0, one_smul]
  have l1 : 16 ≤ (off (small x X Y) X Y).card + (leaves (small x X Y) Y X).card := by
    by_contra n
    exact s.contradiction (k _ subset_rfl (centre S b.filled.presentY) (by rw [b.act_card]; omega))
  have l2 : 16 ≤ (off (small x X Y) X Y).card + (leaves (small x X Y) X Y).card := by
    by_contra n
    refine s'.contradiction (k' _ subset_rfl (centre S.symm b.filled.presentX) ?_)
    have h := active_count S
    have no : ¬Absent (small x X Y) X := fun k => by obtain ⟨v, r, e⟩ := b.filled.presentX; exact k v r e
    rw [ite_eq_right no] at h
    rw [show act (small x X Y) Y = ((Finset.univ.filter fun v => Active (small x X Y) Y v : Finset _) : Set _) by ext v; simp [act], Set.ncard_coe_finset, h]; omega
  have := s.leaves_le
  exact ⟨b, by omega, s, s', k, k', l1, l2⟩

/-- 057zr for the small family, at the centre `X`: at most seventeen active rays have a selection. -/
def Restricted (x : V → E) (X Y : E) : Prop := ∀ O ⊆ act (small x X Y) X, O.ncard ≤ 17 → Sel (small x X Y) X (Perp (small x X Y)) O

/-- **Exactly ten: the case of 057zs.** -/
theorem tenCase_of (B : Big x X Y) (f10 : (off x X Y).card = 10) (r : Restricted x X Y) (r' : ∀ O ⊆ act (small x X Y) Y, O.ncard ≤ 17 → Sel (small x X Y) Y (Perp (small x X Y)) O) : TenCase (small x X Y) X Y := by
  obtain ⟨b, c⟩ := B.toSmall
  have s := B.side
  have s' := B.side'
  have S := b.dirs
  have b1 := B.blocks
  have b2 := B.blocks'
  refine ⟨b, by omega, s, s', by omega, by omega, r, r', ?_, ?_⟩
  · by_contra n
    exact s.contradiction (r _ subset_rfl (by rw [b.act_card]; omega))
  · by_contra n
    refine s'.contradiction (r' _ subset_rfl ?_)
    have h := active_count S
    have no : ¬Absent (small x X Y) X := fun k => by obtain ⟨v, r, e⟩ := b.filled.presentX; exact k v r e
    rw [ite_eq_right no] at h
    rw [show act (small x X Y) Y = ((Finset.univ.filter fun v => Active (small x X Y) Y v : Finset _) : Set _) by ext v; simp [act], Set.ncard_coe_finset, h]; omega

/-! ### From any family to the small one -/

variable (h : Enumeration) (h16 : SeventeenActive.OnlyOne16) (h17 : EighteenActive.SelectionAt17)
include h h16 h17

/-- Either eleven, or an enlarged family with the same small number. -/
theorem reduce (hx : IsKS x) (X0 : X ≠ 0) (Y0 : Y ≠ 0) (ne : ∀ r : ℝ, Y ≠ r • X) :
    11 ≤ (off x X Y).card ∨ ∃ (W : Type) (_ : Fintype W) (y : W → E), Big y X Y ∧ (off y X Y).card ≤ (off x X Y).card := by
  by_cases o : ⟪X, Y⟫_ℝ = 0
  · exact Or.inl (le_trans (by norm_num) (orthogonal hx X0 Y0 o))
  obtain ⟨T, hT⟩ := TwoRings.exists_critical_sub hx
  have s := off_sub (x := x) (X := X) (Y := Y) T
  by_cases a : Absent (fun v : T => x v) X ∨ Absent (fun v : T => x v) Y
  · exact Or.inl ((eleven h h16 h17 hT.ks X0 Y0 ne a).trans s)
  push Not at a
  unfold Absent at a
  push Not at a
  obtain ⟨W, _, y, B, e⟩ := enlarge hT ⟨⟨hT.ks.ne_zero, hT.ks.not_parallel⟩, o, ne⟩ a.1 a.2
  exact Or.inr ⟨W, inferInstance, y, B, e.trans_le s⟩

/-- **057zq: at least ten rays are nonorthogonal to any two directions, at any order.** -/
theorem ten (s9 : SearchNine) (hx : IsKS x) (X0 : X ≠ 0) (Y0 : Y ≠ 0) (ne : ∀ r : ℝ, Y ≠ r • X) : 10 ≤ (Finset.univ.filter fun v => Active x X v ∧ Active x Y v).card := by
  change 10 ≤ (off x X Y).card
  rcases reduce h h16 h17 hx X0 Y0 ne with k | ⟨W, _, y, B, k⟩
  · omega
  · by_contra n
    exact s9 _ _ _ _ (nineCase_of h h16 B (by omega))

theorem eleven_of (s9 : SearchNine) (s10 : SearchTen) (hx : IsKS x) (X0 : X ≠ 0) (Y0 : Y ≠ 0) (ne : ∀ r : ℝ, Y ≠ r • X)
    (r : ∀ (W : Type) [Fintype W] (y : W → E), Big y X Y → (off y X Y).card = 10 → Restricted y X Y)
    (r' : ∀ (W : Type) [Fintype W] (y : W → E), Big y X Y → (off y X Y).card = 10 → ∀ O ⊆ act (small y X Y) Y, O.ncard ≤ 17 → Sel (small y X Y) Y (Perp (small y X Y)) O) :
    11 ≤ (Finset.univ.filter fun v => Active x X v ∧ Active x Y v).card := by
  change 11 ≤ (off x X Y).card
  rcases reduce h h16 h17 hx X0 Y0 ne with k | ⟨W, _, y, B, k⟩
  · exact k
  · by_contra n
    have t := ten h h16 h17 s9 B.ks X0 Y0 ne
    change 10 ≤ (off y X Y).card at t
    have e : (off y X Y).card = 10 := by omega
    obtain ⟨O, R, o⟩ := old_of (tenCase_of B e (r W y B e) (r' W y B e))
    exact s10 _ _ _ _ _ _ o

/-- **057zs: at least eleven rays are nonorthogonal to any two directions, at any order.** -/
theorem eleven_any (s9 : SearchNine) (s17 : SearchSeventeen) (s10 : SearchTen) (hx : IsKS x) (X0 : X ≠ 0) (Y0 : Y ≠ 0) (ne : ∀ r : ℝ, Y ≠ r • X) :
    11 ≤ (Finset.univ.filter fun v => Active x X v ∧ Active x Y v).card := by
  refine eleven_of h h16 h17 s9 s10 hx X0 Y0 ne (fun W _ y B e O hO c => ?_) fun W _ y B e O hO c => ?_
  · by_contra n
    obtain ⟨b, k⟩ := B.toSmall
    exact s17 _ _ _ _ O ⟨b, k.trans e, B.side, B.side', hO, c, n⟩
  · by_contra n
    obtain ⟨b, k⟩ := B.symm.toSmall
    have b' := swap (P := fun _ _ z => Base z Y X ∧ (off z Y X).card = 10) ⟨b, by rw [k, off_symm]; exact e⟩
    exact s17 _ _ _ _ O ⟨b'.1, b'.2, B.side', B.side, hO, c, n⟩

/-- The same from the theorem of 057zr as it is worded there, in place of its search. -/
theorem eleven_any' (s9 : SearchNine) (s17 : SeventeenAtTen) (s10 : SearchTen) (hx : IsKS x) (X0 : X ≠ 0) (Y0 : Y ≠ 0) (ne : ∀ r : ℝ, Y ≠ r • X) :
    11 ≤ (Finset.univ.filter fun v => Active x X v ∧ Active x Y v).card := by
  have up : ∀ {W : Type} [Fintype W] {y : W → E} {P : E} {O : Set {w // Keep y X Y w}}, O ⊆ act (small y X Y) P → O.ncard ≤ 17 → (∀ O' ⊆ act y P, O'.ncard ≤ 17 → Sel y P (Perp y) O') →
      Sel (small y X Y) P (Perp (small y X Y)) O := fun {W _ y P O} hO c k =>
    (sel_image (x := y) (Function.Embedding.subtype (Keep y X Y)) (fun w => rfl) O).1 (k _ (by rintro _ ⟨w, hw, rfl⟩; exact hO hw) ((Set.ncard_image_le (Set.toFinite _)).trans c))
  refine eleven_of h h16 h17 s9 s10 hx X0 Y0 ne (fun W _ y B e O hO c => up hO c (s17 W y X Y B.ks X0 Y0 ne e)) fun W _ y B e O hO c => ?_
  exact up hO c (s17 W y Y X B.ks Y0 X0 B.symm.dirs.ne (by rw [off_symm]; exact e))

/-! ### Degrees -/

omit h h16 h17 in
/-- Counting the other rays: for two nonorthogonal rays of the family `d(p) + d(q) + |F| + 2 = N + H`, `H` the number (0 or 1) of common perpendiculars. -/
theorem degree_count (hx : Cutting.IsRays x) {p q : V} (pq : p ≠ q) (o : ⟪x p, x q⟫_ℝ ≠ 0) :
    (orthGraph x).degree p + (orthGraph x).degree q + (off x (x p) (x q)).card + 2 = Fintype.card V + if ∃ w, Perp x w p ∧ Perp x w q then 1 else 0 := by
  let P := (orthGraph x).neighborFinset p
  let Q := (orthGraph x).neighborFinset q
  have mP : ∀ {v}, v ∈ P ↔ Perp x p v := fun {v} => by simp only [P, SimpleGraph.mem_neighborFinset, adj hx]
  have mQ : ∀ {v}, v ∈ Q ↔ Perp x q v := fun {v} => by simp only [Q, SimpleGraph.mem_neighborFinset, adj hx]
  have line : ∀ {a v}, a ≠ v → ∀ r : ℝ, x v ≠ r • x a := fun n r => hx.not_parallel _ _ n r
  have i : (P ∩ Q).card = if ∃ w, Perp x w p ∧ Perp x w q then 1 else 0 := by
    split_ifs with h
    · obtain ⟨w, h1, h2⟩ := h
      rw [Finset.card_eq_one]
      refine ⟨w, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_inter.2 ⟨mP.2 h1.symm, mQ.2 h2.symm⟩, fun v hv => ?_⟩⟩
      obtain ⟨v1, v2⟩ := Finset.mem_inter.1 hv
      exact same hx (hx.ne_zero p) (fun r => line pq r) (mP.1 v1).symm (mQ.1 v2).symm h1 h2
    · refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun v hv => h ⟨v, ?_⟩)
      obtain ⟨v1, v2⟩ := Finset.mem_inter.1 hv
      exact ⟨(mP.1 v1).symm, (mQ.1 v2).symm⟩
  have cover : (Finset.univ : Finset V) = (P ∪ Q) ∪ (off x (x p) (x q) ∪ {p, q}) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_contra n
    push Not at n
    obtain ⟨⟨n1, n2⟩, n3, n4, n5⟩ := n
    exact n3 (mem_off.2 ⟨⟨fun k => n1 (mP.2 (Perp.symm k)), fun r => line (Ne.symm n4) r⟩, fun k => n2 (mQ.2 (Perp.symm k)), fun r => line (Ne.symm n5) r⟩)
  have d1 : Disjoint (off x (x p) (x q)) {p, q} := Finset.disjoint_left.2 fun v h1 h2 => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with rfl | rfl
    exacts [(mem_off.1 h1).1.2 1 (one_smul _ _).symm, (mem_off.1 h1).2.2 1 (one_smul _ _).symm]
  have d2 : Disjoint (P ∪ Q) (off x (x p) (x q) ∪ {p, q}) := Finset.disjoint_left.2 fun v h1 h2 => by
    rcases Finset.mem_union.1 h2 with h2 | h2
    · rcases Finset.mem_union.1 h1 with h1 | h1
      exacts [(mem_off.1 h2).1.1 (mP.1 h1).symm, (mem_off.1 h2).2.1 (mQ.1 h1).symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl <;> rcases Finset.mem_union.1 h1 with h1 | h1
      exacts [hx.ne_zero _ (inner_self_eq_zero.1 (mP.1 h1)), o (mQ.1 h1).symm, o (mP.1 h1), hx.ne_zero _ (inner_self_eq_zero.1 (mQ.1 h1))]
  have c := congrArg Finset.card cover
  rw [Finset.card_univ, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, Finset.card_pair pq] at c
  have u := Finset.card_union_add_card_inter P Q
  have p1 : P.card = (orthGraph x).degree p := SimpleGraph.card_neighborFinset_eq_degree _ _
  have p2 : Q.card = (orthGraph x).degree q := SimpleGraph.card_neighborFinset_eq_degree _ _
  rw [i] at u
  omega

/-- **`d(X) + d(Y) ≤ N - 12 + H`** (057zq). -/
theorem degrees_ten (s9 : SearchNine) (hx : IsKS x) {p q : V} (pq : p ≠ q) (o : ⟪x p, x q⟫_ℝ ≠ 0) :
    (orthGraph x).degree p + (orthGraph x).degree q + 12 ≤ Fintype.card V + if ∃ w, Perp x w p ∧ Perp x w q then 1 else 0 := by
  have t := ten h h16 h17 s9 hx (hx.ne_zero p) (hx.ne_zero q) (hx.not_parallel p q pq)
  change 10 ≤ (off x (x p) (x q)).card at t
  have := degree_count ⟨hx.ne_zero, hx.not_parallel⟩ pq o
  omega

/-- **`d(X) + d(Y) ≤ N - 13 + H`** (057zs). -/
theorem degrees_eleven (s9 : SearchNine) (s17 : SearchSeventeen) (s10 : SearchTen) (hx : IsKS x) {p q : V} (pq : p ≠ q) (o : ⟪x p, x q⟫_ℝ ≠ 0) :
    (orthGraph x).degree p + (orthGraph x).degree q + 13 ≤ Fintype.card V + if ∃ w, Perp x w p ∧ Perp x w q then 1 else 0 := by
  have t := eleven_any h h16 h17 s9 s17 s10 hx (hx.ne_zero p) (hx.ne_zero q) (hx.not_parallel p q pq)
  change 11 ≤ (off x (x p) (x q)).card at t
  have := degree_count ⟨hx.ne_zero, hx.not_parallel⟩ pq o
  omega

/-- "For `N ≤ 30` two (nonorthogonal) rays of degree at least nine must have degree nine each, `N = 30`, and a common perpendicular." -/
theorem two_nines (s9 : SearchNine) (s17 : SearchSeventeen) (s10 : SearchTen) (hx : IsKS x) (N : Fintype.card V ≤ 30) {p q : V} (pq : p ≠ q) (o : ⟪x p, x q⟫_ℝ ≠ 0)
    (dp : 9 ≤ (orthGraph x).degree p) (dq : 9 ≤ (orthGraph x).degree q) :
    (orthGraph x).degree p = 9 ∧ (orthGraph x).degree q = 9 ∧ Fintype.card V = 30 ∧ ∃ w, Perp x w p ∧ Perp x w q := by
  have := degrees_eleven h h16 h17 s9 s17 s10 hx pq o
  split_ifs at this with k
  · exact ⟨by omega, by omega, by omega, k⟩
  · omega

/-- "A ray of degree eleven on thirty rays permits no other (nonorthogonal) degree above seven." -/
theorem beside_eleven (s9 : SearchNine) (s17 : SearchSeventeen) (s10 : SearchTen) (hx : IsKS x) (N : Fintype.card V ≤ 30) {p q : V} (pq : p ≠ q) (o : ⟪x p, x q⟫_ℝ ≠ 0)
    (dp : 11 ≤ (orthGraph x).degree p) : (orthGraph x).degree q ≤ 7 := by
  have := degrees_eleven h h16 h17 s9 s17 s10 hx pq o
  split_ifs at this <;> omega

end ElevenOffTwo
