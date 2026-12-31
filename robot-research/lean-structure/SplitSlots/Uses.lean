import SplitSlots.Main
import DirectedContacts.Main

/-!
# Consequences for lists of bases of ℝ³ (libraries `Cutting`, `NineRequired`, `ActivePairs`, `DirectedContacts`)

`F` is a finite list of bases that miss the ray `v`, `Forces x F v`: `v` cannot be 1.  A **slot choice** picks in every base of `F` a ray not at a
right angle to `v`, independently for different bases.
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting

namespace SplitSlots

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)}

/-- `f` picks a ray not at a right angle to `v` in every base of `F`, and no two picks are a contact of the list `R`.  `R` is any set of pairs of
slots `((A, a), (B, b))`. -/
def AvoidsAll (x : V → E) (v : V) (F : Finset (Finset V)) (R : Finset V × V → Finset V × V → Prop) (f : Finset V → V) : Prop :=
  (∀ t ∈ F, f t ∈ t ∧ ⟪x v, x (f t)⟫_ℝ ≠ 0) ∧ ∀ s ∈ F, ∀ t ∈ F, ¬R (s, f s) (t, f t)

/-- All contacts of slots: right angles between rays of disjoint bases. -/
def slotContact (x : V → E) (p q : Finset V × V) : Prop := Disjoint p.1 q.1 ∧ ⟪x p.2, x q.2⟫_ℝ = 0

theorem noSquare_rays (hx : IsRays x) : NoFourfold.NoSquare (orthGraph x) := by
  intro a b c d ab bc cd da
  by_contra h
  push Not at h
  exact BowTies.no_ring_of_four ⟨hx.ne_zero, hx.not_parallel⟩ h.1 h.2 ab.2 bc.2 cd.2 da.2

/-- The full contexts of the list are the bases that are no pairs. -/
theorem fulls_eq [DecidableEq V] (hF : ∀ t ∈ F, v ∉ t) :
    fulls (orthGraph x) (fun t : F => t.1) v = ((F \ ActivePairs.pairs x v F : Finset (Finset V)) : Set (Finset V)) := by
  ext t
  simp only [fulls, Full, ActivePairs.pairs, NineRequired.Touched, Set.mem_ofPred_eq, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe,
    Finset.mem_filter, not_and, not_exists]
  constructor
  · rintro ⟨h1, h2, ⟨t, ht⟩, rfl⟩
    exact ⟨ht, fun _ a ha h0 => h2 a ha ⟨fun e => h1 (e ▸ ha), h0⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hF t h1, fun a ha h => h2 h1 a ha h.2, ⟨t, h1⟩, rfl⟩

/-- **A forced zero and independent slots, for real rays.**  `F` a finite list of bases that miss `v`, of which at most two are full (no ray at a
right angle to `v`), any number of others.  Then `v` is forced to 0 if and only if every slot choice picks both ends of some contact. -/
theorem forces_iff_slots [DecidableEq V] (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (h2 : (F \ ActivePairs.pairs x v F).card ≤ 2) :
    Forces x (F : Set (Finset V)) v ↔ ¬∃ f, AvoidsAll x v F (slotContact x) f := by
  have : Nonempty V := ⟨v⟩
  have main := split_two_full (G := orthGraph x) (T := fun t : F => t.1) (x := v) (noSquare_rays hx) (fun t => (hF t.1 t.2).1)
    (by rw [fulls_eq fun t ht => (hF t ht).2, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast h2)
  rw [DirectedContacts.forces_iff_not, not_iff_not]
  constructor
  · rintro ⟨c, c1, c2, c3⟩
    choose! f f1 f2 using c3
    refine ⟨f, fun t ht => ⟨f1 t ht, c1 v c2 _ (f2 t ht) fun e => (hF t ht).2 (e ▸ f1 t ht)⟩, fun s hs t ht h => ?_⟩
    exact c1 _ (f2 s hs) _ (f2 t ht) (fun e => Finset.disjoint_left.1 h.1 (f1 s hs) (e ▸ f1 t ht)) h.2
  · rintro ⟨f, f1, f2⟩
    obtain ⟨S, S1, S2, S3⟩ := main.2 ⟨fun t => f t.1.1, fun t => ⟨(f1 _ t.1.2).1, fun h => (f1 _ t.1.2).2 h.2⟩,
      fun s t d h => f2 _ s.1.2 _ t.1.2 ⟨d, h.2⟩⟩
    refine ⟨S, fun a ha b hb ne h => S1 a ha b hb ⟨ne, h⟩, S2, fun t ht => ?_⟩
    obtain ⟨a, ha, -⟩ := S3 ⟨t, ht⟩
    exact ⟨a, ha⟩

/-- **Every slot needs a contact** (first claim of 056al, section 3, with 027c = `NineRequired`; no condition on full contexts).  Nine bases, `R`
any part of the contacts such that still no slot choice avoids `R`.  Then every slot `u` of every base `B` has a contact in `R`. -/
theorem slot_needs_contact (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (h9 : F.card ≤ 9) {R : Finset V × V → Finset V × V → Prop}
    (hR : ∀ p q, R p q → slotContact x p q) (hn : ¬∃ f, AvoidsAll x v F R f) {B : Finset V} (hB : B ∈ F) {u : V} (hu : u ∈ B)
    (au : ⟪x v, x u⟫_ℝ ≠ 0) : ∃ t ∈ F, t ≠ B ∧ ∃ y ∈ t, ⟪x v, x y⟫_ℝ ≠ 0 ∧ (R (B, u) (t, y) ∨ R (t, y) (B, u)) := by
  have : Nonempty V := ⟨v⟩
  by_contra hno
  push Not at hno
  obtain ⟨c, c1, c2, c3⟩ := NineRequired.exists_choice (F := F.erase B) hx (v := v) (fun t ht => hF t (Finset.mem_of_mem_erase ht))
    (by rw [Finset.card_erase_of_mem hB]; omega)
  choose! f f1 f2 using c3
  have act : ∀ t ∈ F, t ≠ B → ⟪x v, x (f t)⟫_ℝ ≠ 0 := fun t ht tB =>
    c1 v c2 _ (f2 t (Finset.mem_erase.2 ⟨tB, ht⟩)) fun e => (hF t ht).2 (e ▸ f1 t (Finset.mem_erase.2 ⟨tB, ht⟩))
  have self : ∀ a, ¬R (B, a) (B, a) := fun a h => Finset.disjoint_left.1 (hR _ _ h).1 hu hu
  refine hn ⟨Function.update f B u, fun t ht => ?_, fun s hs t ht => ?_⟩
  · by_cases tB : t = B
    · subst tB; simpa using ⟨hu, au⟩
    · rw [Function.update_of_ne tB]; exact ⟨f1 t (Finset.mem_erase.2 ⟨tB, ht⟩), act t ht tB⟩
  · by_cases sB : s = B <;> by_cases tB : t = B
    · subst sB; subst tB; exact self _
    · subst sB
      rw [Function.update_self, Function.update_of_ne tB]
      exact (hno t ht tB _ (f1 t (Finset.mem_erase.2 ⟨tB, ht⟩)) (act t ht tB)).1
    · subst tB
      rw [Function.update_self, Function.update_of_ne sB]
      exact (hno s hs sB _ (f1 s (Finset.mem_erase.2 ⟨sB, hs⟩)) (act s hs sB)).2
    · rw [Function.update_of_ne sB, Function.update_of_ne tB]
      intro h
      have hs' := Finset.mem_erase.2 ⟨sB, hs⟩
      have ht' := Finset.mem_erase.2 ⟨tB, ht⟩
      have := hR _ _ h
      exact c1 _ (f2 s hs') _ (f2 t ht') (fun e => Finset.disjoint_left.1 this.1 (f1 s hs') (e ▸ f1 t ht')) this.2

/-- **The situation of section 3**: nine bases that miss `v`, seven or more of them binary, `v` forced to 0.  No slot choice avoids the contacts, so
the slot problem may replace the colouring problem, and every slot has a contact. -/
theorem nine_seven (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (h9 : F.card = 9) (h7 : 7 ≤ (ActivePairs.pairs x v F).card) :
    Forces x (F : Set (Finset V)) v ↔ ¬∃ f, AvoidsAll x v F (slotContact x) f :=
  forces_iff_slots hx hF (by
    have : ActivePairs.pairs x v F ⊆ F := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset this]; omega)

/-- **Kochen-Specker systems.**  If at most two of the bases that miss the ray `o` are full for `o`, every choice of slots in the bases that miss `o`
picks both ends of a contact.  (Without a condition on the full contexts this is false: `Examples.ck_prescribed`.) -/
theorem ks_slots [Fintype V] (h : IsKS x) (o : V)
    (h2 : (DirectedContacts.missing x o \ ActivePairs.pairs x o (DirectedContacts.missing x o)).card ≤ 2) :
    ¬∃ f, AvoidsAll x o (DirectedContacts.missing x o) (slotContact x) f :=
  (forces_iff_slots (Cutting.IsKS.isRays' h) DirectedContacts.missing_base h2).1 (DirectedContacts.missing_forces h o)

end SplitSlots
