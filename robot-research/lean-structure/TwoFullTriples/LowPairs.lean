import TwoFullTriples.Existence

/-!
# How many binary pairs have a slot with a single contact: the statement of math-model 056al, section 3

The program of the text uses that at most one of the seven binary pairs has a slot with a single contact.  `LowPairs d` says this for rays, with `d`
in place of 1 (a weaker statement for larger `d`; for `d = 7` it is trivial).  It is proved for `d = 1` in
`Repairs.lean`.  `Setup.few`: it carries over to the contacts of the slots.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open SplitSlots (AvoidsAll slotContact)

namespace TwoFullTriples

open Slot

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)} {k m : ℕ}

/-- `(t, a)` is a slot of the list `F`: `a` is a ray of the base `t`, not at a right angle to `v`. -/
def IsSlot (x : V → E) (v : V) (F : Finset (Finset V)) (p : Finset V × V) : Prop := p.1 ∈ F ∧ p.2 ∈ p.1 ∧ ⟪x v, x p.2⟫_ℝ ≠ 0

/-- One of the slots of the base `t` has exactly one contact in the list `R`. -/
def LowBase (x : V → E) (v : V) (F : Finset (Finset V)) (R : Finset V × V → Finset V × V → Prop) (t : Finset V) : Prop :=
  ∃ a, IsSlot x v F (t, a) ∧ ∃ q, IsSlot x v F q ∧ R (t, a) q ∧ ∀ q', IsSlot x v F q' → R (t, a) q' → q' = q

/-- **056al, section 3** (second claim; there for `d = 1`, computer-assisted).  `F` nine bases that miss `v`, seven of them with a ray at a right angle to
`v`; `R` any part of the contacts such that no slot choice avoids `R`.  Then at most `d` of the seven have a slot with exactly one contact in `R`. -/
def LowPairs (d : ℕ) : Prop :=
  ∀ {V : Type} (x : V → E) (v : V) (F : Finset (Finset V)), IsRays x → (∀ t ∈ F, IsBase x t ∧ v ∉ t) → F.card = 9 →
    (ActivePairs.pairs x v F).card = 7 → ∀ R : Finset V × V → Finset V × V → Prop, (∀ p q, R p q → R q p) → (∀ p q, R p q → slotContact x p q) →
    (¬∃ f, AvoidsAll x v F R f) → ∀ s ⊆ ActivePairs.pairs x v F, (∀ t ∈ s, LowBase x v F R t) → s.card ≤ d

theorem LowPairs.mono {d d' : ℕ} (h : d ≤ d') (hd : LowPairs d) : LowPairs d' := fun x v F h1 h2 h3 h4 R h5 h6 h7 s h8 h9 =>
  (hd x v F h1 h2 h3 h4 R h5 h6 h7 s h8 h9).trans h

theorem lowPairs_seven : LowPairs 7 := fun _ _ _ _ _ _ h7 _ _ _ _ _ hs _ => h7 ▸ Finset.card_le_card hs

theorem SearchEmpty.mono {d d' : ℕ} (h : d ≤ d') (hd : SearchEmpty d') : SearchEmpty d := fun G hG hf => hd G hG fun s hs => (hf s hs).trans h

variable {r : Slot (Fin k) (Fin 3) (Fin m) → V} {B : Fin k ⊕ Fin m → Finset V} {n : Fin m → V}

theorem Setup.few (S : Setup x v F k m r B n) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (h9 : F.card = 9)
    (h7 : (ActivePairs.pairs x v F).card = 7) {d : ℕ} (hd : LowPairs d) {G : SimpleGraph (Slot (Fin k) (Fin 3) (Fin m))} (hG : G ≤ S.contacts)
    (hO : Obstructs G) : Few d G := by
  classical
  intro s hs
  let φ : Slot (Fin k) (Fin 3) (Fin m) → Finset V × V := fun a => (B (ctx a), r a)
  have φi : Function.Injective φ := fun a b h => S.ne a b (S.inj (congrArg Prod.fst h)) (congrArg Prod.snd h)
  have φs : ∀ a, IsSlot x v F (φ a) := fun a => ⟨(S.range _).2 ⟨_, rfl⟩, S.mem a, S.act a⟩
  let R : Finset V × V → Finset V × V → Prop := fun p q => ∃ a b, G.Adj a b ∧ φ a = p ∧ φ b = q
  have inj : Function.Injective fun i : Fin m => B (.inr i) := fun i j h => Sum.inr_injective (S.inj h)
  rw [← Finset.card_image_of_injective s inj]
  refine hd x v F hx hF h9 h7 R (fun p q ⟨a, b, g, h1, h2⟩ => ⟨b, a, g.symm, h2, h1⟩) ?_ ?_ _ ?_ ?_
  · rintro _ _ ⟨a, b, g, rfl, rfl⟩; exact hG g
  · rintro ⟨f, f1, f2⟩
    have : ∀ c, ∃ a, ctx a = c ∧ r a = f (B c) := fun c =>
      S.exists_slot hF c _ (f1 _ ((S.range _).2 ⟨c, rfl⟩)).1 (f1 _ ((S.range _).2 ⟨c, rfl⟩)).2
    choose g g1 g2 using this
    obtain ⟨z, l, h⟩ := choice_of g g1
    obtain ⟨a, b, hab, ha, hb⟩ := hO z l
    have key : ∀ {a}, Picked z l a → φ a = (B (ctx a), f (B (ctx a))) := fun {a} ha => by
      have := g2 (ctx a)
      rw [← h a ha] at this
      exact congrArg _ this
    exact f2 _ ((S.range _).2 ⟨ctx a, rfl⟩) _ ((S.range _).2 ⟨ctx b, rfl⟩) ⟨a, b, hab, key ha, key hb⟩
  · intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    unfold ActivePairs.pairs
    rw [Finset.mem_filter]
    exact ⟨(S.range _).2 ⟨_, rfl⟩, n i, S.nmem i, S.north i⟩
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨a, ha, b, g, u⟩ := hs i hi
    have e : (B (.inr i), r a) = φ a := by simp only [φ, ha]
    refine ⟨r a, e ▸ φs a, φ b, φs b, ⟨a, b, g, e.symm, rfl⟩, ?_⟩
    rintro _ - ⟨a', b', g', e', rfl⟩
    obtain rfl := φi (e'.trans e)
    rw [u b' g']

end TwoFullTriples
