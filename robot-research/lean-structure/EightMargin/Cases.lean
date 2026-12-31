import EightMargin.Conf
import EightMargin.Winners
import SevenApart.Main

/-!
# The case analysis of 027d: which contacts are missing

`misses`: the pairs of bases without contact.  `ends`: the unordered pairs of rays that realise the contacts.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart

namespace EightMargin

variable {V : Type} {x : V → E} {v : E} {d : ℝ} {F : Finset (Finset V)}

open Classical in
/-- Unordered pairs of different members of `F` without contact. -/
noncomputable def misses (x : V → E) (A : Set V) (F : Finset (Finset V)) : Finset (Sym2 (Finset V)) :=
  (F.offDiag.image fun p => s(p.1, p.2)).filter fun e => ∃ S T, e = s(S, T) ∧ Miss x A F S T

open Classical in
/-- Unordered pairs of different members of `F` in contact. -/
noncomputable def meets (x : V → E) (A : Set V) (F : Finset (Finset V)) : Finset (Sym2 (Finset V)) :=
  (F.offDiag.image fun p => s(p.1, p.2)).filter fun e => ¬∃ S T, e = s(S, T) ∧ Miss x A F S T

theorem mem_misses {A : Set V} {S T : Finset V} : s(S, T) ∈ misses x A F ↔ Miss x A F S T := by
  classical
  unfold misses
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, S', T', h, hm⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hm, hm.symm]
  · intro h
    exact ⟨Finset.mem_image.2 ⟨(S, T), Finset.mem_offDiag.2 ⟨h.left, h.right, h.ne⟩, rfl⟩, S, T, rfl, h⟩

theorem card_meets (x : V → E) (A : Set V) (F : Finset (Finset V)) : (misses x A F).card + (meets x A F).card = F.card.choose 2 := by
  classical
  unfold misses meets
  rw [Finset.card_filter_add_card_filter_not]
  exact Sym2.card_image_offDiag F

theorem InC.ne {A : Set V} {S T : Finset V} (h : InC x A S T) : S ≠ T := by
  obtain ⟨a, b, h⟩ := h
  rintro rfl
  exact Finset.disjoint_left.1 h.disj h.memS h.memS

theorem mem_meets {A : Set V} {S T : Finset V} (hS : S ∈ F) (hT : T ∈ F) (h : InC x A S T) : s(S, T) ∈ meets x A F := by
  classical
  unfold meets
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_image.2 ⟨(S, T), Finset.mem_offDiag.2 ⟨hS, hT, h.ne⟩, rfl⟩, ?_⟩
  rintro ⟨S', T', e, hm⟩
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hm.non h, hm.symm.non h]

/-- Two contacts of three bases with the same ends ("merged"). -/
def Merged (x : V → E) (A : Set V) (F : Finset (Finset V)) : Prop :=
  ∃ S ∈ F, ∃ T ∈ F, ∃ R ∈ F, S ≠ T ∧ ∃ a b, Contact x A S R a b ∧ Contact x A T R a b

/-- **The ends of the contacts**: at most one pair of rays for each contact, one less if two contacts are merged. -/
theorem exists_ends (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (A : Set V) :
    ∃ K : Finset (Sym2 V), (∀ k ∈ K, ∃ a b, k = s(a, b) ∧ a ∈ A ∧ b ∈ A ∧ ⟪x a, x b⟫_ℝ = 0) ∧
      (∀ S ∈ F, ∀ T ∈ F, ∀ a b, Contact x A S T a b → s(a, b) ∈ K) ∧ K.card ≤ (meets x A F).card ∧
      (Merged x A F → K.card + 1 ≤ (meets x A F).card) := by
  classical
  have ch : ∀ e : Sym2 (Finset V), ∃ k : Sym2 V → Prop, (∀ q q', k q → k q' → q = q') ∧
      ∀ q, k q ↔ e ∈ meets x A F ∧ ∃ S ∈ F, ∃ T ∈ F, ∃ a b, e = s(S, T) ∧ q = s(a, b) ∧ Contact x A S T a b := by
    intro e
    refine ⟨fun q => e ∈ meets x A F ∧ ∃ S ∈ F, ∃ T ∈ F, ∃ a b, e = s(S, T) ∧ q = s(a, b) ∧ Contact x A S T a b, ?_, fun q => Iff.rfl⟩
    rintro _ _ ⟨-, S, hS, T, hT, a, b, rfl, rfl, h⟩ ⟨-, S', hS', T', hT', a', b', e', rfl, h'⟩
    rcases Sym2.eq_iff.1 e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := h.unique hx (hF _ hS) (hF _ hT) h'; rfl
    · obtain ⟨rfl, rfl⟩ := h.unique hx (hF _ hS) (hF _ hT) h'.symm; exact Sym2.eq_swap
  choose k k1 k2 using ch
  let φ : Sym2 (Finset V) → Finset (Sym2 V) := fun e => if h : ∃ q, k e q then {h.choose} else ∅
  have φ1 : ∀ e, (φ e).card ≤ 1 := fun e => by dsimp only [φ]; split_ifs <;> simp
  have φ2 : ∀ e q, q ∈ φ e ↔ k e q := fun e q => by
    dsimp only [φ]
    split_ifs with h
    · rw [Finset.mem_singleton]
      exact ⟨fun e' => e' ▸ h.choose_spec, fun h' => k1 e _ _ h' h.choose_spec⟩
    · exact ⟨fun h' => absurd h' (Finset.notMem_empty _), fun h' => (h ⟨q, h'⟩).elim⟩
  have cov : ∀ S ∈ F, ∀ T ∈ F, ∀ a b, Contact x A S T a b → s(a, b) ∈ φ s(S, T) := fun S hS T hT a b h =>
    (φ2 _ _).2 ((k2 _ _).2 ⟨mem_meets hS hT ⟨a, b, h⟩, S, hS, T, hT, a, b, rfl, rfl, h⟩)
  refine ⟨(meets x A F).biUnion φ, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨e, -, h⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨-, S, -, T, -, a, b, -, rfl, hc⟩ := (k2 _ _).1 ((φ2 _ _).1 h)
    exact ⟨a, b, rfl, hc.avS, hc.avT, hc.orth⟩
  · intro S hS T hT a b h
    exact Finset.mem_biUnion.2 ⟨_, mem_meets hS hT ⟨a, b, h⟩, cov S hS T hT a b h⟩
  · exact (Finset.card_biUnion_le_card_mul _ _ 1 fun e _ => φ1 e).trans (by rw [mul_one])
  · rintro ⟨S, hS, T, hT, R, hR, hST, a, b, h1, h2⟩
    have m1 := mem_meets hS hR ⟨a, b, h1⟩
    have m2 := mem_meets hT hR ⟨a, b, h2⟩
    have ne : s(S, R) ≠ s(T, R) := fun h => by
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, h'⟩
      exacts [hST h, hST (h.trans h')]
    have sub : (meets x A F).biUnion φ ⊆ ((meets x A F).erase s(T, R)).biUnion φ := by
      intro q hq
      obtain ⟨e, he, h⟩ := Finset.mem_biUnion.1 hq
      by_cases h' : e = s(T, R)
      · subst h'
        have : q = s(a, b) := k1 _ _ _ ((φ2 _ _).1 h) ((φ2 _ _).1 (cov T hT R hR a b h2))
        exact Finset.mem_biUnion.2 ⟨_, Finset.mem_erase.2 ⟨ne, m1⟩, this ▸ cov S hS R hR a b h1⟩
      · exact Finset.mem_biUnion.2 ⟨e, Finset.mem_erase.2 ⟨h', he⟩, h⟩
    have := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ 1 fun e _ => φ1 e)
    rw [mul_one] at this
    have := Finset.card_erase_lt_of_mem m2
    omega

/-- **A shared active ray** (027d: "select the common ray"): if `S` and `T` are missing a contact, all other bases are in contact with both, no
two contacts are merged and the remaining bases (all but `S`, `T`) leave the margin `d`, then `S` and `T` share no active ray. -/
theorem apart_of (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) {m : ℕ} (hm : Margin m d) (hc : F.card ≤ m + 2)
    (hno : ∀ c : Set V, c ⊆ act x v d → NoRightAngle x c → ∃ t ∈ F, ∀ a ∈ t, a ∉ c) (hM : ¬Merged x (act x v d) F) {S T : Finset V}
    (hS : S ∈ F) (hT : T ∈ F) (hST : S ≠ T) (hR : ∀ R ∈ F, R ≠ S → R ≠ T → InC x (act x v d) S R ∧ InC x (act x v d) T R) :
    Apart (act x v d) S T := by
  classical
  intro a aS aT aA
  let F' := (F.erase S).erase T
  have mF' : ∀ {R}, R ∈ F' ↔ R ≠ T ∧ R ≠ S ∧ R ∈ F := fun {R} => by simp only [F', Finset.mem_erase]
  have cF' : F'.card ≤ m := by
    have h1 := Finset.card_erase_of_mem hS
    have h2 := Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hST.symm, hT⟩)
    simp only [F']; omega
  obtain ⟨c, c1, c2, c3⟩ := hm V x v F' hx hv (fun t ht => hF t (mF'.1 ht).2.2) cF'
  have key : ∀ b ∈ c, (∃ R ∈ F', b ∈ R) → ⟪x a, x b⟫_ℝ ≠ 0 := by
    rintro b hb ⟨R, hR', bR⟩ h0
    obtain ⟨n1, n2, n3⟩ := mF'.1 hR'
    obtain ⟨⟨_, _, k1⟩, ⟨_, _, k2⟩⟩ := hR R n3 n2 n1
    exact hM ⟨S, hS, T, hT, R, n3, hST, a, b, ⟨k1.disj, aS, bR, aA, c3 b hb, h0⟩, ⟨k2.disj, aT, bR, aA, c3 b hb, h0⟩⟩
  obtain ⟨t, ht, h⟩ := hno ({a} ∪ {b | b ∈ c ∧ ∃ R ∈ F', b ∈ R}) (by
    rintro b (hb | hb)
    · rw [Set.mem_singleton_iff.1 hb]; exact aA
    · exact c3 b hb.1) (by
    rintro b (hb | hb) b' (hb' | hb') hne h0
    · exact hne ((Set.mem_singleton_iff.1 hb).trans (Set.mem_singleton_iff.1 hb').symm)
    · rw [Set.mem_singleton_iff.1 hb] at h0; exact key b' hb'.1 hb'.2 h0
    · rw [Set.mem_singleton_iff.1 hb', real_inner_comm] at h0; exact key b hb.1 hb.2 h0
    · exact c1 b hb.1 b' hb'.1 hne h0)
  by_cases h1 : t = S
  · subst h1; exact h a aS (Or.inl rfl)
  by_cases h2 : t = T
  · subst h2; exact h a aT (Or.inl rfl)
  · obtain ⟨b, hb, hbc⟩ := c2 t (mF'.2 ⟨h2, h1, ht⟩)
    exact h b hb (Or.inr ⟨hbc, t, mF'.2 ⟨h2, h1, ht⟩, hb⟩)

namespace Conf
variable [Nonempty V] [DecidableEq (Finset V)] (H : Conf x v d F)
include H

omit H [Nonempty V] [DecidableEq (Finset V)] in
theorem hit {A : Set V} {D : Finset (Finset V)} (h : ∀ e ∈ misses x A F, ∃ t ∈ e, t ∈ D) : ∀ S B, Miss x A F S B → S ∈ D ∨ B ∈ D := by
  intro S B hm
  obtain ⟨t, ht, hD⟩ := h _ (mem_misses.2 hm)
  rcases Sym2.mem_iff.1 ht with rfl | rfl
  exacts [Or.inl hD, Or.inr hD]

omit H [Nonempty V] in
theorem cards {A : Set V} {Dt Df : Finset (Finset V)} (ht : Dt ⊆ tou A F) (hf : Df ⊆ ful A F) :
    (tou A F).card ≤ (tou A F \ (Dt ∪ Df)).card + Dt.card ∧ (ful A F).card ≤ (ful A F \ (Dt ∪ Df)).card + Df.card := by
  have e1 : tou A F \ (Dt ∪ Df) = tou A F \ Dt := by
    ext t; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun h' => (mem_ful.1 (hf h')).2 (mem_tou.1 h.1).2⟩⟩
  have e2 : ful A F \ (Dt ∪ Df) = ful A F \ Df := by
    ext t; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun h' => (mem_ful.1 h.1).2 (mem_tou.1 (ht h')).2, h.2⟩⟩
  rw [e1, e2, Finset.card_sdiff_of_subset ht, Finset.card_sdiff_of_subset hf]
  have := Finset.card_le_card ht; have := Finset.card_le_card hf
  omega

/-- Row A after dropping `Dt` and `Df`. -/
theorem dropA (Dt Df : Finset (Finset V)) (ht : Dt ⊆ tou (act x v d) F) (hf : Df ⊆ ful (act x v d) F)
    (h : ∀ e ∈ misses x (act x v d) F, ∃ t ∈ e, t ∈ Dt ∨ t ∈ Df) (h3 : 3 + Dt.card ≤ (tou (act x v d) F).card)
    (h4 : 4 + Df.card ≤ (ful (act x v d) F).card) : False := by
  classical
  have := cards ht hf
  exact H.no_A (D := Dt ∪ Df) (hit fun e he => by obtain ⟨t, h1, h2⟩ := h e he; exact ⟨t, h1, Finset.mem_union.2 h2⟩) (by omega) (by omega)

/-- Row E after dropping `Dt` and `Df`. -/
theorem dropE (Dt Df : Finset (Finset V)) (ht : Dt ⊆ tou (act x v d) F) (hf : Df ⊆ ful (act x v d) F)
    (h : ∀ e ∈ misses x (act x v d) F, ∃ t ∈ e, t ∈ Dt ∨ t ∈ Df) (h3 : 4 + Dt.card ≤ (tou (act x v d) F).card)
    (h4 : 2 + Df.card ≤ (ful (act x v d) F).card) : False := by
  classical
  have := cards ht hf
  exact H.no_E (D := Dt ∪ Df) (hit fun e he => by obtain ⟨t, h1, h2⟩ := h e he; exact ⟨t, h1, Finset.mem_union.2 h2⟩) (by omega) (by omega)

omit H [Nonempty V] [DecidableEq (Finset V)] in
theorem tou_or_ful {A : Set V} {t : Finset V} (h : t ∈ F) : t ∈ tou A F ∨ t ∈ ful A F := by
  by_cases h' : Touched A t
  · exact Or.inl (mem_tou.2 ⟨h, h'⟩)
  · exact Or.inr (mem_ful.2 ⟨h, h'⟩)

omit H [Nonempty V] [DecidableEq (Finset V)] in
/-- A missing pair has a full member or consists of two touched ones. -/
theorem kind {A : Set V} {e : Sym2 (Finset V)} (he : e ∈ misses x A F) :
    (∃ t ∈ e, t ∈ ful A F) ∨ ∃ i j, e = s(i, j) ∧ i ∈ tou A F ∧ j ∈ tou A F ∧ Miss x A F i j := by
  induction e using Sym2.ind with
  | _ i j =>
    have hm := mem_misses.1 he
    rcases tou_or_ful (A := A) hm.left with h1 | h1
    · rcases tou_or_ful (A := A) hm.right with h2 | h2
      · exact Or.inr ⟨i, j, rfl, h1, h2, hm⟩
      · exact Or.inl ⟨j, Sym2.mem_mk_right _ _, h2⟩
    · exact Or.inl ⟨i, Sym2.mem_mk_left _ _, h1⟩

omit H [Nonempty V] [DecidableEq (Finset V)] in
theorem two_cases {α : Type*} [DecidableEq α] {M : Finset α} (h : M.card ≤ 2) : M = ∅ ∨ (∃ a, M = {a}) ∨ ∃ a b, a ≠ b ∧ M = {a, b} := by
  rcases (by omega : M.card = 0 ∨ M.card = 1 ∨ M.card = 2) with h | h | h
  · exact Or.inl (Finset.card_eq_zero.1 h)
  · exact Or.inr (Or.inl (Finset.card_eq_one.1 h))
  · exact Or.inr (Or.inr (Finset.card_eq_two.1 h))

/-- **Three touched and five full bases**: more than one contact is missing. -/
theorem three (h3 : (tou (act x v d) F).card = 3) (h5 : (ful (act x v d) F).card = 5) (hM : (misses x (act x v d) F).card ≤ 1)
    (hap : ∀ i j, misses x (act x v d) F = {s(i, j)} → Apart (act x v d) i j) : False := by
  classical
  rcases two_cases (hM.trans (by norm_num)) with h | ⟨e, h⟩ | ⟨a, b, hab, h⟩
  · exact H.dropA ∅ ∅ (by simp) (by simp) (by simp [h]) (by simp [h3]) (by simp [h5])
  · rcases kind (h ▸ Finset.mem_singleton_self e : e ∈ misses x (act x v d) F) with ⟨t, ht, hf⟩ | ⟨i, j, rfl, hi, hj, hm⟩
    · exact H.dropA ∅ {t} (by simp) (by simpa using hf) (fun e' he' => by
        rw [h, Finset.mem_singleton] at he'; subst he'; exact ⟨t, ht, by simp⟩) (by simp [h3]) (by simp [h5])
    · refine H.no_B hi hj hm (hap i j h) (fun S B hS => ?_) h3.ge h5.ge
      have := mem_misses.2 hS
      rw [h, Finset.mem_singleton] at this
      exact Sym2.eq_iff.1 this
  · rw [h, Finset.card_pair hab] at hM; omega

/-- Two missing contacts, the first between touched bases and apart, the second with an end `t` outside the first: row C after dropping `t`. -/
theorem dropC {i j t : Finset V} {e : Sym2 (Finset V)} (hi : i ∈ tou (act x v d) F) (hj : j ∈ tou (act x v d) F) (hm : Miss x (act x v d) F i j)
    (h : misses x (act x v d) F = {s(i, j), e}) (hap : Apart (act x v d) i j) (te : t ∈ e) (ti : t ≠ i) (tj : t ≠ j)
    (h4 : 4 ≤ (tou (act x v d) F \ {t}).card) (h3 : 3 ≤ (ful (act x v d) F \ {t}).card) : False := by
  classical
  refine H.no_C (D := {t}) (Finset.mem_sdiff.2 ⟨hi, by simpa using ti.symm⟩) (Finset.mem_sdiff.2 ⟨hj, by simpa using tj.symm⟩) hm hap
    (fun S B hS => ?_) (by convert h4) (by convert h3)
  have := mem_misses.2 hS
  rw [h, Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h' | h'
  · exact Or.inr (Sym2.eq_iff.1 h')
  · rw [← h'] at te
    rcases Sym2.mem_iff.1 te with rfl | rfl
    · exact Or.inl (Or.inl (Finset.mem_singleton_self _))
    · exact Or.inl (Or.inr (Finset.mem_singleton_self _))

/-- **Four touched and four full bases**: more than two contacts are missing. -/
theorem four (h4 : (tou (act x v d) F).card = 4) (h4' : (ful (act x v d) F).card = 4) (hM : (misses x (act x v d) F).card ≤ 2)
    (hap : ∀ i j k l, i ≠ k → i ≠ l → j ≠ k → j ≠ l → s(i, j) ≠ s(k, l) → misses x (act x v d) F = {s(i, j), s(k, l)} → Apart (act x v d) i j) :
    False := by
  classical
  have mix : ∀ i j e, i ∈ tou (act x v d) F → j ∈ tou (act x v d) F → Miss x (act x v d) F i j → s(i, j) ≠ e →
      misses x (act x v d) F = {s(i, j), e} → (∃ t ∈ e, t ∈ ful (act x v d) F) → False := by
    intro i j e hi hj hm hne h hf
    obtain ⟨t, te, tf⟩ := hf
    have ti := tne hi tf; have tj := tne hj tf
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 te
    by_cases ui : u = i
    · subst ui
      exact H.dropA {u} ∅ (by simpa using hi) (by simp) (fun e' he' => ⟨u, by
        rw [h, Finset.mem_insert, Finset.mem_singleton] at he'; rcases he' with rfl | rfl <;> simp, by simp⟩) (by simp [h4]) (by simp [h4'])
    by_cases uj : u = j
    · subst uj
      exact H.dropA {u} ∅ (by simpa using hj) (by simp) (fun e' he' => ⟨u, by
        rw [h, Finset.mem_insert, Finset.mem_singleton] at he'; rcases he' with rfl | rfl <;> simp, by simp⟩) (by simp [h4]) (by simp [h4'])
    · have c := cards (A := act x v d) (F := F) (Dt := ∅) (Df := {t}) (by simp) (by simpa using tf)
      rw [Finset.empty_union, Finset.card_empty, Finset.card_singleton] at c
      exact H.dropC hi hj hm h (hap i j t u ti (Ne.symm ui) tj (Ne.symm uj) hne h) te ti.symm tj.symm (by omega) (by omega)
  rcases two_cases hM with h | ⟨e, h⟩ | ⟨e, e', hne, h⟩
  · exact H.dropE ∅ ∅ (by simp) (by simp) (by simp [h]) (by simp [h4]) (by simp [h4'])
  · rcases kind (h ▸ Finset.mem_singleton_self e : e ∈ misses x (act x v d) F) with ⟨t, ht, hf⟩ | ⟨i, j, rfl, hi, hj, hm⟩
    · exact H.dropE ∅ {t} (by simp) (by simpa using hf) (fun e' he' => by
        rw [h, Finset.mem_singleton] at he'; subst he'; exact ⟨t, ht, by simp⟩) (by simp [h4]) (by simp [h4'])
    · exact H.dropA {i} ∅ (by simpa using hi) (by simp) (fun e' he' => by
        rw [h, Finset.mem_singleton] at he'; subst he'; exact ⟨i, by simp, by simp⟩) (by simp [h4]) (by simp [h4'])
  · have m1 : e ∈ misses x (act x v d) F := by rw [h]; simp
    have m2 : e' ∈ misses x (act x v d) F := by rw [h]; simp
    rcases kind m1 with ⟨t, ht, hf⟩ | ⟨i, j, rfl, hi, hj, hm⟩
    · rcases kind m2 with ⟨t', ht', hf'⟩ | ⟨i, j, rfl, hi, hj, hm⟩
      · have := Finset.card_le_two (a := t) (b := t')
        exact H.dropE ∅ {t, t'} (by simp) (Finset.insert_subset hf (Finset.singleton_subset_iff.2 hf')) (fun e'' he'' => by
          rw [h, Finset.mem_insert, Finset.mem_singleton] at he''
          rcases he'' with rfl | rfl
          exacts [⟨t, ht, by simp⟩, ⟨t', ht', by simp⟩]) (by simp [h4]) (by omega)
      · exact mix i j e hi hj hm hne.symm (h.trans (Finset.pair_comm _ _)) ⟨t, ht, hf⟩
    · rcases kind m2 with ⟨t', ht', hf'⟩ | ⟨k, l, rfl, hk, hl, hm'⟩
      · exact mix i j e' hi hj hm hne h ⟨t', ht', hf'⟩
      · have sh : ∀ z, z ∈ tou (act x v d) F → z ∈ s(i, j) → z ∈ s(k, l) → False := fun z hz z1 z2 =>
          H.dropA {z} ∅ (by simpa using hz) (by simp) (fun e'' he'' => ⟨z, by
            rw [h, Finset.mem_insert, Finset.mem_singleton] at he''; rcases he'' with rfl | rfl <;> assumption, by simp⟩) (by simp [h4]) (by simp [h4'])
        have ik : i ≠ k := fun e => sh i hi (by simp) (by simp [e])
        have il : i ≠ l := fun e => sh i hi (by simp) (by simp [e])
        have jk : j ≠ k := fun e => sh j hj (by simp) (by simp [e])
        have jl : j ≠ l := fun e => sh j hj (by simp) (by simp [e])
        refine H.no_D hi hj hk hl hm hm' (hap i j k l ik il jk jl hne h) (hap k l i j ik.symm jk.symm il.symm jl.symm hne.symm
          (h.trans (Finset.pair_comm _ _))) ik il jk jl (fun S B hS => ?_) h4'.ge
        have := mem_misses.2 hS
        rw [h, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff] at this
        tauto

/-- **Five touched and three full bases**: more than two contacts are missing. -/
theorem five (h5 : (tou (act x v d) F).card = 5) (h3 : (ful (act x v d) F).card = 3) (hM : (misses x (act x v d) F).card ≤ 2)
    (hap : ∀ i j k l, i ≠ k → i ≠ l → j ≠ k → j ≠ l → s(i, j) ≠ s(k, l) → misses x (act x v d) F = {s(i, j), s(k, l)} → Apart (act x v d) i j) :
    False := by
  classical
  -- a touched end of one missing pair and a full end of the other
  have mix : ∀ e e', misses x (act x v d) F = {e, e'} → (∃ t ∈ e, t ∈ tou (act x v d) F) → (∃ t ∈ e', t ∈ ful (act x v d) F) → False := by
    rintro e e' h ⟨t, ht, h1⟩ ⟨u, hu, h2⟩
    exact H.dropE {t} {u} (by simpa using h1) (by simpa using h2) (fun e'' he'' => by
      rw [h, Finset.mem_insert, Finset.mem_singleton] at he''
      rcases he'' with rfl | rfl
      exacts [⟨t, ht, by simp⟩, ⟨u, hu, by simp⟩]) (by simp [h5]) (by simp [h3])
  rcases two_cases hM with h | ⟨e, h⟩ | ⟨e, e', hne, h⟩
  · exact H.dropE ∅ ∅ (by simp) (by simp) (by simp [h]) (by simp [h5]) (by simp [h3])
  · rcases kind (h ▸ Finset.mem_singleton_self e : e ∈ misses x (act x v d) F) with ⟨t, ht, hf⟩ | ⟨i, j, rfl, hi, hj, hm⟩
    · exact H.dropE ∅ {t} (by simp) (by simpa using hf) (fun e' he' => by
        rw [h, Finset.mem_singleton] at he'; subst he'; exact ⟨t, ht, by simp⟩) (by simp [h5]) (by simp [h3])
    · exact H.dropE {i} ∅ (by simpa using hi) (by simp) (fun e' he' => by
        rw [h, Finset.mem_singleton] at he'; subst he'; exact ⟨i, by simp, by simp⟩) (by simp [h5]) (by simp [h3])
  · have m1 : e ∈ misses x (act x v d) F := by rw [h]; simp
    have m2 : e' ∈ misses x (act x v d) F := by rw [h]; simp
    have h' := h.trans (Finset.pair_comm _ _)
    rcases kind m1 with hf | ⟨i, j, rfl, hi, hj, hm⟩
    · rcases kind m2 with hf' | ⟨i, j, rfl, hi, hj, hm⟩
      · -- both have a full end: without a touched end all four ends are full, and two of them are equal
        by_cases t1 : ∃ t ∈ e, t ∈ tou (act x v d) F
        · exact mix e e' h t1 hf'
        by_cases t2 : ∃ t ∈ e', t ∈ tou (act x v d) F
        · exact mix e' e h' t2 hf
        push Not at t1 t2
        induction e using Sym2.ind with | _ i j => ?_
        induction e' using Sym2.ind with | _ k l => ?_
        have hm := mem_misses.1 m1; have hm' := mem_misses.1 m2
        have fi := (tou_or_ful (A := act x v d) hm.left).resolve_left (t1 i (by simp))
        have fj := (tou_or_ful (A := act x v d) hm.right).resolve_left (t1 j (by simp))
        have fk := (tou_or_ful (A := act x v d) hm'.left).resolve_left (t2 k (by simp))
        have fl := (tou_or_ful (A := act x v d) hm'.right).resolve_left (t2 l (by simp))
        have sh : ∀ z, z ∈ ful (act x v d) F → z ∈ s(i, j) → z ∈ s(k, l) → False := fun z hz z1 z2 =>
          H.dropE ∅ {z} (by simp) (by simpa using hz) (fun e'' he'' => ⟨z, by
            rw [h, Finset.mem_insert, Finset.mem_singleton] at he''; rcases he'' with rfl | rfl <;> assumption, by simp⟩) (by simp [h5]) (by simp [h3])
        have ik : i ≠ k := fun e => sh i fi (by simp) (by simp [e])
        have il : i ≠ l := fun e => sh i fi (by simp) (by simp [e])
        have jk : j ≠ k := fun e => sh j fj (by simp) (by simp [e])
        have jl : j ≠ l := fun e => sh j fj (by simp) (by simp [e])
        have c4 : ({i, j, k, l} : Finset (Finset V)).card = 4 := Finset.card_eq_four.2 ⟨i, j, k, l, hm.ne, ik, il, jk, jl, hm'.ne, rfl⟩
        have := Finset.card_le_card (show ({i, j, k, l} : Finset (Finset V)) ⊆ ful (act x v d) F by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
        omega
      · exact mix _ _ h' ⟨i, by simp, hi⟩ hf
    · rcases kind m2 with hf' | ⟨k, l, rfl, hk, hl, hm'⟩
      · exact mix _ _ h ⟨i, by simp, hi⟩ hf'
      · have sh : ∀ z, z ∈ tou (act x v d) F → z ∈ s(i, j) → z ∈ s(k, l) → False := fun z hz z1 z2 =>
          H.dropE {z} ∅ (by simpa using hz) (by simp) (fun e'' he'' => ⟨z, by
            rw [h, Finset.mem_insert, Finset.mem_singleton] at he''; rcases he'' with rfl | rfl <;> assumption, by simp⟩) (by simp [h5]) (by simp [h3])
        have ik : i ≠ k := fun e => sh i hi (by simp) (by simp [e])
        have il : i ≠ l := fun e => sh i hi (by simp) (by simp [e])
        have jk : j ≠ k := fun e => sh j hj (by simp) (by simp [e])
        have jl : j ≠ l := fun e => sh j hj (by simp) (by simp [e])
        have c := cards (A := act x v d) (F := F) (Dt := {k}) (Df := ∅) (by simpa using hk) (by simp)
        rw [Finset.union_empty, Finset.card_empty, Finset.card_singleton] at c
        exact H.dropC hi hj hm h (hap i j k l ik il jk jl hne h) (by simp) ik.symm jk.symm (by omega) (by omega)

end Conf

end EightMargin
