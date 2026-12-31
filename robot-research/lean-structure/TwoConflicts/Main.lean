import TwoConflicts.Statement
import TwoWinners.Select

/-!
# Repairing two conflicts by promoting alternatives: proofs and main theorems

Source: `agents/mathmodel/FORTY/P14/PROOF.md`.  The proof of the text goes through its exact criterion
(Theorem 2 there); here only the direction that is used is proved, inside `switch`.
-/

open TriangleRules
open TwoWinners (Winner Separate)

namespace TwoConflicts

variable {V : Type}

/-! ### Lemma A -/

/-- **Lemma A for graphs.** -/
theorem lemma_a_graph : LemmaAGraph := by
  intro V G T hc hs F hF D hD a ha b hb hab h1 h2
  exact TwoWinners.disjoint_of hc hs hF hD ha hb hab h1 h2

/-- **Lemma A** (PROOF.md). -/
theorem lemma_a : LemmaA := by
  intro V x T hx hT F hF D hD a ha b hb hab h1 h2
  exact TwoWinners.disjoint_of (fun t ht => (hT t ht).isClique) (TwoWinners.separate_of_rays hx hT) hF hD ha hb hab
    h1 h2

/-! ### Winners after a promotion -/

section
variable {α β : Type} [LinearOrder α] [LinearOrder β] {P : Set V} {f : V → α} {g : V → β}

/-- A member of `T` that contains a promoted vertex is won by a promoted vertex. -/
theorem winner_mem (h : Promoted P f g) {t : Finset V} {v : V} (hw : Winner g t v) {p : V} (hp : p ∈ P)
    (hpt : p ∈ t) : v ∈ P := by
  by_contra hv
  have hne : p ≠ v := fun e => hv (e ▸ hp)
  exact lt_asymm (hw.2 p hpt hne) (h.1 p hp v hv)

/-- A member of `T` without promoted vertices keeps its winner. -/
theorem winner_old (h : Promoted P f g) {t : Finset V} {v : V} (hw : Winner g t v) (ht : ∀ p ∈ P, p ∉ t) :
    Winner f t v :=
  ⟨hw.1, fun w hwt hwv => (h.2 w v (fun hp => ht w hp hwt) (fun hp => ht v hp hw.1)).1 (hw.2 w hwt hwv)⟩

end

/-- A private vertex passes (S2). -/
theorem s2_of_private {α : Type} [LT α] {T : Finset (Finset V)} {f : V → α} {X : Finset V} {a : V}
    (h : PrivateIn T X a) : S2 T f a := by
  rintro ⟨F, hF, F', hF', ne, aF, aF'⟩
  exact absurd ((h.2 F hF aF).trans (h.2 F' hF' aF').symm) ne

/-! ### The repair -/

theorem switch : SwitchTheorem := by
  intro V α β _ _ G T f A₁ A₂ B₁ B₂ a b hconf haA hbB s1a s2a s1b s2b g hg A B ⟨hA, hB, hd, p, q, wp, wq, hpq⟩
  -- a promoted winner and a joined winner that is not promoted, in disjoint members: excluded by (S1), (S2)
  have key : ∀ (F D : Finset V) (p q : V), F ∈ T → D ∈ T → Disjoint F D → Winner g F p → Winner g D q →
      G.Adj p q → p ∈ ({a, b} : Set V) → q ∉ ({a, b} : Set V) → S1 G T f p → S2 T f p → False := by
    intro F D p q hF hD hd wp wq hpq hp hq s1 s2
    have hDP : ∀ r ∈ ({a, b} : Set V), r ∉ D := fun r hr hrD => hq (winner_mem hg wq hr hrD)
    have wq' : Winner f D q := winner_old hg wq hDP
    have hqF : q ∉ F := fun h => Finset.disjoint_left.1 hd h wq.1
    by_cases hm : ∃ t ∈ T, p ∈ t ∧ q ∈ t
    · obtain ⟨t, ht, hpt, hqt⟩ := hm
      exact s2 ⟨F, hF, t, ht, fun e => hqF (e ▸ hqt), wp.1, hpt⟩ q ⟨hpq.ne', t, ht, hpt, hqt⟩
        ⟨D, hD, hDP p hp, wq'⟩
    · exact s1 q ⟨hpq, fun t ht h => hm ⟨t, ht, h⟩⟩ ⟨D, hD, wq'⟩
  have sab : ∀ r ∈ ({a, b} : Set V), S1 G T f r ∧ S2 T f r := by
    rintro r (rfl | rfl)
    exacts [⟨s1a, s2a⟩, ⟨s1b, s2b⟩]
  by_cases hp : p ∈ ({a, b} : Set V)
  · by_cases hq : q ∈ ({a, b} : Set V)
    · rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact absurd (hp.trans hq.symm) hpq.ne
      · rw [hp, hq] at hpq; exact ⟨hpq.ne, hpq⟩
      · rw [hp, hq] at hpq; exact ⟨hpq.ne', hpq.symm⟩
      · exact absurd (hp.trans hq.symm) hpq.ne
    · exact (key A B p q hA hB hd wp wq hpq hp hq (sab p hp).1 (sab p hp).2).elim
  · by_cases hq : q ∈ ({a, b} : Set V)
    · exact (key B A q p hB hA hd.symm wq wp hpq.symm hq hp (sab q hq).1 (sab q hq).2).elim
    · -- no promoted winner: an old conflict, between members without `a` and `b`
      have hAP : ∀ r ∈ ({a, b} : Set V), r ∉ A := fun r hr hrA => hp (winner_mem hg wp hr hrA)
      have hBP : ∀ r ∈ ({a, b} : Set V), r ∉ B := fun r hr hrB => hq (winner_mem hg wq hr hrB)
      have c : Conflict G T f A B := ⟨hA, hB, hd, p, q, winner_old hg wp hAP, winner_old hg wq hBP, hpq⟩
      have ha' := hAP a (Or.inl rfl)
      have ha'' := hBP a (Or.inl rfl)
      have hb' := hAP b (Or.inr rfl)
      have hb'' := hBP b (Or.inr rfl)
      rcases hconf A B c with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at ha' hb' <;>
        rw [e2] at ha'' hb'' <;> tauto

theorem repair : RepairTheorem := by
  intro V α β _ _ G T f A₁ A₂ B₁ B₂ a₁ a₂ b₁ b₂ h4 dA dB hconf h1 h2 h3 h4' hs
  have nea : a₁ ≠ a₂ := fun e => Finset.disjoint_left.1 dA h1 (e ▸ h2)
  have neb : b₁ ≠ b₂ := fun e => Finset.disjoint_left.1 dB h3 (e ▸ h4')
  have sw : ∀ a b, (a = a₁ ∨ a = a₂) → (b = b₁ ∨ b = b₂) → ¬G.Adj a b →
      ∀ g : V → β, Promoted {a, b} f g → ∀ A B, ¬Conflict G T g A B := by
    intro a b ha hb hn g hg A B c
    have haA : a ∈ A₁ ∨ a ∈ A₂ := by
      rcases ha with rfl | rfl
      exacts [Or.inl h1, Or.inr h2]
    have hbB : b ∈ B₁ ∨ b ∈ B₂ := by
      rcases hb with rfl | rfl
      exacts [Or.inl h3, Or.inr h4']
    have sa := hs a (by rcases ha with rfl | rfl <;> simp)
    have sb := hs b (by rcases hb with rfl | rfl <;> simp)
    exact hn (switch G T f A₁ A₂ B₁ B₂ a b hconf haA hbB sa.1 sa.2 sb.1 sb.2 g hg A B c).2
  by_cases c11 : G.Adj a₁ b₁
  · by_cases c12 : G.Adj a₁ b₂
    · by_cases c21 : G.Adj a₂ b₁
      · -- three failed comparisons: the fourth would close a ring of four
        have c22 : ¬G.Adj a₂ b₂ := fun c22 => h4 a₁ b₁ a₂ b₂ nea neb c11 c21.symm c22 c12.symm
        exact ⟨a₂, Or.inr rfl, b₂, Or.inr rfl, sw a₂ b₂ (Or.inr rfl) (Or.inr rfl) c22⟩
      · exact ⟨a₂, Or.inr rfl, b₁, Or.inl rfl, sw a₂ b₁ (Or.inr rfl) (Or.inl rfl) c21⟩
    · exact ⟨a₁, Or.inl rfl, b₂, Or.inr rfl, sw a₁ b₂ (Or.inl rfl) (Or.inr rfl) c12⟩
  · exact ⟨a₁, Or.inl rfl, b₁, Or.inl rfl, sw a₁ b₁ (Or.inl rfl) (Or.inl rfl) c11⟩

theorem private_repair : PrivateRepairTheorem := by
  intro V α β _ _ G T f A₁ A₂ B₁ B₂ a₁ a₂ b₁ b₂ h4 dA dB hconf p1 p2 p3 p4 hs
  refine repair G T f A₁ A₂ B₁ B₂ a₁ a₂ b₁ b₂ h4 dA dB hconf p1.1 p2.1 p3.1 p4.1 fun p hp => ⟨hs p hp, ?_⟩
  rcases hp with rfl | rfl | rfl | rfl
  exacts [s2_of_private p1, s2_of_private p2, s2_of_private p3, s2_of_private p4]

/-! ### In space -/

/-- Moving `a` and `b` to the top of a strength in whole numbers. -/
theorem exists_promoted [Finite V] (f : V → ℕ) (hf : Function.Injective f) (a b : V) :
    ∃ g : V → ℕ, Function.Injective g ∧ Promoted {a, b} f g := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, ∀ v, f v ≤ M := by
    cases nonempty_fintype V
    exact ⟨Finset.univ.sup f, fun v => Finset.le_sup (Finset.mem_univ v)⟩
  refine ⟨fun v => if v = a then M + 1 else if v = b then M + 2 else f v, ?_, ?_, ?_⟩
  · intro u v h
    dsimp only at h
    have hu := hM u
    have hv := hM v
    split_ifs at h with h1 h2 h3 h4 h5 h6 <;> first | omega | exact hf h | simp_all
  · intro p hp v hv
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    have hv' := hM v
    dsimp only
    rw [if_neg hv.1, if_neg hv.2]
    rcases hp with rfl | rfl
    · rw [if_pos rfl]; omega
    · by_cases h : p = a
      · rw [if_pos h]; omega
      · rw [if_neg h, if_pos rfl]; omega
  · intro u v hu hv
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu hv
    dsimp only
    rw [if_neg hu.1, if_neg hu.2, if_neg hv.1, if_neg hv.2]

theorem noSquare_of_rays {x : V → E} (hx : BowTies.IsRays x) : NoSquare (orthGraph x) :=
  fun _ _ _ _ ac bd h1 h2 h3 h4 => BowTies.no_ring_of_four hx ac bd h1.2 h2.2 h3.2 h4.2

/-- An order without conflict gives a colouring (044). -/
theorem colourable_of [Finite V] {x : V → E} {T : Finset (Finset V)} {f : V → ℕ} (hx : BowTies.IsRays x)
    (hT : Turns.Bases x T) (hf : Function.Injective f) (a b : V)
    (h : ∀ g : V → ℕ, Promoted {a, b} f g → ∀ A B, ¬Conflict (orthGraph x) T g A B) :
    ¬GraphUncolourable (orthGraph x) T := by
  intro hu
  obtain ⟨g, gi, hg⟩ := exists_promoted f hf a b
  obtain ⟨A, hA, B, hB, p, q, hd, wp, wq, hpq⟩ := TwoWinners.selection (orthGraph x) T g
    (fun t ht => ⟨Finset.card_pos.1 (by rw [(hT t ht).card_eq]; norm_num), (hT t ht).isClique⟩)
    (TwoWinners.separate_of_rays hx hT) (fun v u h => gi.ne h.ne) hu
  exact h g hg A B ⟨hA, hB, hd, p, q, wp, wq, hpq⟩

theorem space : SpaceTheorem := by
  intro V _ x T f A₁ A₂ B₁ B₂ a₁ a₂ b₁ b₂ hx hT hf cA cB hconf h1 h2 h3 h4 hs
  obtain ⟨a, -, b, -, h⟩ := repair (β := ℕ) (orthGraph x) T f A₁ A₂ B₁ B₂ a₁ a₂ b₁ b₂ (noSquare_of_rays hx)
    cA.2.2.1 cB.2.2.1 hconf h1 h2 h3 h4 hs
  exact colourable_of hx hT hf a b h

theorem private_space : PrivateSpaceTheorem := by
  intro V _ x T f A₁ A₂ B₁ B₂ a₁ a₂ b₁ b₂ hx hT hf cA cB hconf p1 p2 p3 p4 hs
  obtain ⟨a, -, b, -, h⟩ := private_repair (β := ℕ) (orthGraph x) T f A₁ A₂ B₁ B₂ a₁ a₂ b₁ b₂
    (noSquare_of_rays hx) cA.2.2.1 cB.2.2.1 hconf p1 p2 p3 p4 hs
  exact colourable_of hx hT hf a b h

/-! ### Main theorems -/

/-- **Lemma A** of PROOF.md. -/
theorem lemma_A : LemmaA := lemma_a

/-- **One switch**: after promoting two suitable alternatives the only possible conflict is between them. -/
theorem switch_theorem : SwitchTheorem := switch

/-- **Problem 14** (private alternatives), for graphs without rings of four. -/
theorem private_repair_theorem : PrivateRepairTheorem := private_repair

/-- **Problem 15** (alternatives in any number of bases; the only extra test is (S2)), for graphs. -/
theorem repair_theorem : RepairTheorem := repair

/-- **Problem 14 for rays**: a colouring exists. -/
theorem private_space_theorem : PrivateSpaceTheorem := private_space

/-- **Problem 15 for rays**: a colouring exists. -/
theorem space_theorem : SpaceTheorem := space

end TwoConflicts
