import FiveShared.Statement

/-! # Words, minimal pairs of sides (057zzbj, section 1) -/

open TriangleRules BowTies BalancedCuts

namespace FiveShared

variable {V : Type} [DecidableEq V] {x : V → E} {A B S S' F : Finset V} {c d : Set V} {v : V}

theorem Agree.symm (h : Agree x A B) : Agree x B A := by
  obtain ⟨c, d, hc, hd, e⟩ := h
  exact ⟨d, c, hd, hc, fun v hv hv' => (e v hv' hv).symm⟩

theorem Fits.symm (h : Fits A B) : Fits B A := ⟨h.right, h.left, by rw [Finset.union_comm]; exact h.both⟩

theorem mem_bare : v ∈ bare x S F ↔ v ∈ F ∧ ¬Covered x S v := by classical simp [bare]
theorem mem_core : v ∈ core x S ↔ v ∈ S ∧ Covered x S v := by classical simp [core]
theorem mem_nbs {m n : V} : n ∈ nbs x S F m ↔ (n ∈ S ∧ n ∉ F) ∧ Orth x m n := by
  classical simp [nbs]

open Classical in
/-- The word of a colouring. -/
noncomputable def word (F : Finset V) (c : Set V) : Finset V := F.filter fun v => v ∈ c

theorem mem_word : v ∈ word F c ↔ v ∈ F ∧ v ∈ c := by classical simp [word]
theorem word_sub : word F c ⊆ F := fun _ h => (mem_word.1 h).1

theorem word_typ (h : IsColouring x S c) : word F c ∈ typ x S F := ⟨word_sub, c, h, fun v hv => by rw [mem_word]; exact ⟨fun k => ⟨hv, k⟩, fun k => k.2⟩⟩

theorem mem_typ {W : Finset V} (hW : W ⊆ F) (h : IsColouring x S c) (e : ∀ v ∈ F, v ∈ c ↔ v ∈ W) : W ∈ typ x S F := ⟨hW, c, h, e⟩

theorem empty_typ (h : IsColouring x S c) (e : ∀ v ∈ F, v ∉ c) : ∅ ∈ typ x S F :=
  ⟨Finset.empty_subset _, c, h, fun v hv => ⟨fun k => absurd k (e v hv), fun k => absurd k (Finset.notMem_empty v)⟩⟩

theorem single_typ {m : V} (hm : m ∈ F) (h : IsColouring x S c) (mc : m ∈ c) (e : ∀ v ∈ F, v ≠ m → v ∉ c) : {m} ∈ typ x S F :=
  ⟨Finset.singleton_subset_iff.2 hm, c, h, fun v hv => by
    rw [Finset.mem_singleton]
    exact ⟨fun k => by by_contra n; exact e v hv n k, fun k => k ▸ mc⟩⟩

/-- Two sides agree if and only if the types meet. -/
theorem agree_iff : Agree x A B ↔ ∃ W, W ∈ typ x A (A ∩ B) ∧ W ∈ typ x B (A ∩ B) := by
  constructor
  · rintro ⟨c, d, hc, hd, e⟩
    refine ⟨word (A ∩ B) c, word_typ hc, word_sub, d, hd, fun v hv => ?_⟩
    have := Finset.mem_inter.1 hv
    rw [mem_word, ← e v this.1 this.2]
    exact ⟨fun k => ⟨hv, k⟩, fun k => k.2⟩
  · rintro ⟨W, ⟨-, c, hc, e⟩, -, d, hd, e'⟩
    exact ⟨c, d, hc, hd, fun v ha hb => (e v (Finset.mem_inter.2 ⟨ha, hb⟩)).trans (e' v (Finset.mem_inter.2 ⟨ha, hb⟩)).symm⟩

theorem typ_disj (h : ¬Agree x A B) {W : Finset V} (ha : W ∈ typ x A (A ∩ B)) : W ∉ typ x B (A ∩ B) := fun hb => h (agree_iff.2 ⟨W, ha, hb⟩)

/-! ### Putting a ray back -/

/-- With the value zero. -/
theorem put0 (hx : IsRays x) (h : IsColouring x (S.erase v) c) (k : ∀ p ∈ S, ∀ q ∈ S, Base x v p q → p ∈ c ∨ q ∈ c) : IsColouring x S c := by
  refine mkCol (fun a ha => Finset.mem_of_mem_erase (h.subset ha)) (fun a ha b hb => apart hx h ha hb) fun a ha b hb d hd T => ?_
  by_cases ea : a = v
  · subst ea; exact Or.inr (k b hb d hd T)
  by_cases eb : b = v
  · subst eb; exact (k a ha d hd T.rot).imp id Or.inr
  by_cases ed : d = v
  · subst ed; exact (k a ha b hb T.swap.rot).imp id Or.inl
  exact meet h (Finset.mem_erase.2 ⟨ea, ha⟩) (Finset.mem_erase.2 ⟨eb, hb⟩) (Finset.mem_erase.2 ⟨ed, hd⟩) T

/-- With the value one. -/
theorem put1 (hx : IsRays x) (hv : v ∈ S) (h : IsColouring x (S.erase v) c) (k : ∀ w ∈ c, ¬Orth x v w) : IsColouring x S (insert v c) := by
  have vv : ¬Orth x v v := fun o => hx.ne_of_orth o rfl
  refine mkCol ?_ ?_ fun a ha b hb d hd T => ?_
  · rintro a (rfl | ha); exacts [hv, Finset.mem_of_mem_erase (h.subset ha)]
  · rintro a (rfl | ha) b (rfl | hb)
    exacts [vv, k b hb, fun o => k a ha (orth_symm o), apart hx h ha hb]
  by_cases ea : a = v
  · exact Or.inl (Or.inl ea)
  by_cases eb : b = v
  · exact Or.inr (Or.inl (Or.inl eb))
  by_cases ed : d = v
  · exact Or.inr (Or.inr (Or.inl ed))
  exact (meet h (Finset.mem_erase.2 ⟨ea, ha⟩) (Finset.mem_erase.2 ⟨eb, hb⟩) (Finset.mem_erase.2 ⟨ed, hd⟩) T).imp Or.inr fun h => h.imp Or.inr Or.inr

theorem notMem_erase (h : IsColouring x (S.erase v) c) : v ∉ c := fun k => Finset.notMem_erase v S (h.subset k)

/-- Uncovered rays can be switched off together. -/
theorem clear (hx : IsRays x) {N : Finset V} (hN : ∀ v ∈ N, ¬Covered x S v) (h : IsColouring x S c) : IsColouring x S (c \ N) := by
  have := extend (S := S) (S' := S \ N) Finset.sdiff_subset (fun v hv k => hN v (by by_contra n; exact k (Finset.mem_sdiff.2 ⟨hv, n⟩))) hx (restrict Finset.sdiff_subset h)
  convert this using 1
  ext v
  simp only [Set.mem_diff, Finset.mem_coe, Set.mem_inter_iff, Finset.coe_sdiff]
  exact ⟨fun k => ⟨k.1, h.subset k.1, k.2⟩, fun k => ⟨k.1, k.2.2⟩⟩

theorem typ_clear (hx : IsRays x) {N W : Finset V} (hN : ∀ v ∈ N, ¬Covered x S v) (h : W ∈ typ x S F) : W \ N ∈ typ x S F := by
  obtain ⟨hW, c, hc, e⟩ := h
  refine ⟨Finset.sdiff_subset.trans hW, _, clear hx hN hc, fun v hv => ?_⟩
  rw [Finset.mem_sdiff, ← e v hv]; rfl

/-! ### The covered graph -/

theorem core_sub : core x S ⊆ S := fun _ h => (mem_core.1 h).1

theorem core_covered : AllCovered x (core x S) := fun v hv => by
  obtain ⟨-, a, ha, b, hb, T⟩ := mem_core.1 hv
  exact ⟨a, mem_core.2 ⟨ha, v, mem_core.1 hv |>.1, b, hb, T.rot⟩, b, mem_core.2 ⟨hb, v, (mem_core.1 hv).1, a, ha, T.swap.rot⟩, T⟩

theorem of_core (hx : IsRays x) (h : IsColouring x (core x S) c) : IsColouring x S c := extend core_sub (fun _ hv k hc => k (mem_core.2 ⟨hv, hc⟩)) hx h

theorem to_core (h : IsColouring x S c) : IsColouring x (core x S) (c ∩ core x S) := restrict core_sub h

/-! ### Minimal pairs -/

/-- A pair of sides without agreement, such that the pair agrees without any one ray: taken away on both sides, or on one only. -/
structure Least (x : V → E) (A B : Finset V) : Prop where
  rays : IsRays x
  apart : ¬Agree x A B
  both : ∀ v ∈ A ∪ B, Agree x (A.erase v) (B.erase v)
  left : ∀ v ∈ A, Agree x (A.erase v) B
  right : ∀ v ∈ B, Agree x A (B.erase v)

theorem Least.symm (h : Least x A B) : Least x B A := ⟨h.rays, fun k => h.apart k.symm, fun v hv => (h.both v (by rwa [Finset.union_comm])).symm, fun v hv => (h.right v hv).symm, fun v hv => (h.left v hv).symm⟩

/-- **Every ray is in a base of at least one side.** -/
theorem covered_of (hx : IsRays x) (h : ¬Agree x A B) (k : Agree x (A.erase v) (B.erase v)) : v ∈ A ∧ Covered x A v ∨ v ∈ B ∧ Covered x B v := by
  by_contra n
  push Not at n
  obtain ⟨c, d, hc, hd, e⟩ := k
  have key : ∀ {S : Finset V} {c : Set V}, (v ∈ S → ¬Covered x S v) → IsColouring x (S.erase v) c → IsColouring x S c := fun {S c} u hc => by
    by_cases hv : v ∈ S
    · exact put0 hx hc fun p hp q hq T => absurd ⟨p, hp, q, hq, T⟩ (u hv)
    · rwa [Finset.erase_eq_of_notMem hv] at hc
  refine h ⟨c, d, key n.1 hc, key n.2 hd, fun w ha hb => ?_⟩
  by_cases q : w = v
  · subst q; exact iff_of_false (notMem_erase hc) (notMem_erase hd)
  · exact e w (Finset.mem_erase.2 ⟨q, ha⟩) (Finset.mem_erase.2 ⟨q, hb⟩)

/-- Both sides get the ray `v` back, if all its right angles are with `p` and `q`. -/
theorem put_both (hx : IsRays x) {p q : V} (k : Agree x (A.erase v) (B.erase v)) (T : Base x v p q) (hp : p ∈ A) (hq : q ∈ A) (n : ∀ w, SideOrth x A B v w → w = p ∨ w = q) (hv : v ∈ A) : Agree x A B := by
  obtain ⟨c, d, hc, hd, e⟩ := k
  have vp : p ≠ v := (hx.ne_of_orth T.1).symm
  have vq : q ≠ v := (hx.ne_of_orth T.2.1).symm
  have same : ∀ w ∈ A, w ∈ B → w ≠ v → (w ∈ c ↔ w ∈ d) := fun w ha hb q => e w (Finset.mem_erase.2 ⟨q, ha⟩) (Finset.mem_erase.2 ⟨q, hb⟩)
  have nA : ∀ w ∈ A, Orth x v w → w = p ∨ w = q := fun w hw o => n w ⟨o, Or.inl ⟨hv, hw⟩⟩
  have two : ∀ a b : V, Orth x a b → a = p ∨ a = q → b = p ∨ b = q → a = p ∧ b = q ∨ a = q ∧ b = p := by
    rintro a b o (rfl | rfl) (rfl | rfl)
    exacts [absurd rfl (hx.ne_of_orth o), Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl (hx.ne_of_orth o)]
  by_cases s : p ∈ c ∨ q ∈ c
  · have hB : IsColouring x B d := by
      by_cases vB : v ∈ B
      · refine put0 hx hd fun a ha b hb T' => ?_
        rcases two a b T'.2.2 (n a ⟨T'.1, Or.inr ⟨vB, ha⟩⟩) (n b ⟨T'.2.1, Or.inr ⟨vB, hb⟩⟩) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rwa [← same _ hp ha vp, ← same _ hq hb vq]
        · rw [or_comm]; rwa [← same _ hp hb vp, ← same _ hq ha vq]
      · rwa [Finset.erase_eq_of_notMem vB] at hd
    refine ⟨c, d, put0 hx hc fun a ha b hb T' => ?_, hB, fun w ha hb => ?_⟩
    · rcases two a b T'.2.2 (nA a ha T'.1) (nA b hb T'.2.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [s, s.symm]
    · by_cases q : w = v
      · subst q; exact iff_of_false (notMem_erase hc) (notMem_erase hd)
      · exact same w ha hb q
  · push Not at s
    have cA : IsColouring x A (insert v c) := put1 hx hv hc fun w hw o => by
      rcases nA w (Finset.mem_of_mem_erase (hc.subset hw)) o with rfl | rfl
      exacts [s.1 hw, s.2 hw]
    by_cases vB : v ∈ B
    · refine ⟨_, insert v d, cA, put1 hx vB hd fun w hw o => ?_, fun w ha hb => ?_⟩
      · have wB := Finset.mem_of_mem_erase (hd.subset hw)
        rcases n w ⟨o, Or.inr ⟨vB, wB⟩⟩ with rfl | rfl
        exacts [s.1 ((same _ hp wB vp).2 hw), s.2 ((same _ hq wB vq).2 hw)]
      · by_cases q : w = v
        · subst q; exact iff_of_true (Or.inl rfl) (Or.inl rfl)
        · simp only [Set.mem_insert_iff, q, false_or]; exact same w ha hb q
    · rw [Finset.erase_eq_of_notMem vB] at hd
      refine ⟨_, d, cA, hd, fun w ha hb => ?_⟩
      have q : w ≠ v := fun q => vB (q ▸ hb)
      simp only [Set.mem_insert_iff, q, false_or]; exact same w ha hb q

theorem SideOrth.symm {a b : V} (h : SideOrth x B A a b) : SideOrth x A B a b := ⟨h.1, h.2.symm⟩

/-- **Every ray has degree at least three** in the union of the two side graphs. -/
theorem degree_of (hx : IsRays x) (h : ¬Agree x A B) (k : Agree x (A.erase v) (B.erase v)) : ¬∃ a b, ∀ w, SideOrth x A B v w → w = a ∨ w = b := by
  rintro ⟨a, b, n⟩
  have key : ∀ {A B : Finset V}, ¬Agree x A B → Agree x (A.erase v) (B.erase v) → (∀ w, SideOrth x A B v w → w = a ∨ w = b) → v ∈ A → ¬Covered x A v := by
    rintro A B h k n hv ⟨p, hp, q, hq, T⟩
    have np := n p ⟨T.1, Or.inl ⟨hv, hp⟩⟩
    have nq := n q ⟨T.2.1, Or.inl ⟨hv, hq⟩⟩
    have pq := hx.ne_of_orth T.2.2
    refine h (put_both hx k T hp hq (fun w hw => ?_) hv)
    have := n w hw
    rcases np with rfl | rfl <;> rcases nq with rfl | rfl
    exacts [absurd rfl pq, this, this.symm, absurd rfl pq]
  rcases covered_of hx h k with ⟨hv, hc⟩ | ⟨hv, hc⟩
  · exact key h k n hv hc
  · exact key (fun k => h k.symm) k.symm (fun w hw => n w hw.symm) hv hc

/-- **Each mark has an unmarked neighbour on each side.** -/
theorem unmarked_of (hx : IsRays x) (h : ¬Agree x A B) (hA : v ∈ A) (hB : v ∈ B) (k : Agree x (A.erase v) B) : (nbs x A (A ∩ B) v).Nonempty := by
  by_contra n
  rw [Finset.not_nonempty_iff_eq_empty] at n
  have n : ∀ w ∈ A, Orth x v w → w ∈ B := fun w hw o => by
    by_contra wB
    have : w ∈ nbs x A (A ∩ B) v := mem_nbs.2 ⟨⟨hw, fun k => wB (Finset.mem_inter.1 k).2⟩, o⟩
    rw [n] at this; exact Finset.notMem_empty w this
  obtain ⟨c, d, hc, hd, e⟩ := k
  have same : ∀ w ∈ A, w ∈ B → w ≠ v → (w ∈ c ↔ w ∈ d) := fun w ha hb q => e w (Finset.mem_erase.2 ⟨q, ha⟩) hb
  by_cases vd : v ∈ d
  · refine h ⟨_, d, put1 hx hA hc fun w hw o => ?_, hd, fun w ha hb => ?_⟩
    · have wA := Finset.mem_of_mem_erase (hc.subset hw)
      exact BalancedCuts.apart hx hd vd ((same w wA (n w wA o) (hx.ne_of_orth o).symm).1 hw) o
    · by_cases q : w = v
      · subst q; exact iff_of_true (Or.inl rfl) vd
      · simp only [Set.mem_insert_iff, q, false_or]; exact same w ha hb q
  · refine h ⟨c, d, put0 hx hc fun p hp q hq T => ?_, hd, fun w ha hb => ?_⟩
    · have pB := n p hp T.1
      have qB := n q hq T.2.1
      rw [same p hp pB (hx.ne_of_orth T.1).symm, same q hq qB (hx.ne_of_orth T.2.1).symm]
      exact (meet hd hB pB qB T).resolve_left vd
    · by_cases q : w = v
      · subst q; exact iff_of_false (notMem_erase hc) vd
      · exact same w ha hb q

end FiveShared
