import ForcedTwentyEight.Budget
import SevenFrames.TwoCentres
import SevenFrames.Main

/-!
# The seven-base theorem for a list of bases among rays

* `free`: no seven bases of the list are pairwise disjoint and in contact.
* `three_contacts`: the common ray of two bases has a right angle to a ray of three of five further bases (057e, section 6, end).
* `right_angle`: section 5.
-/

open scoped InnerProductSpace
open Classical

namespace ForcedTwentyEight

open TriangleRules Exchange Cutting
open SevenFrames (OnRay Apart InContact SameBase NoMixedTriple Linked Meets)

variable {V : Type} {T : Finset (Finset V)} {x : V → E}

/-- Disjoint and in contact. -/
def Good (x : V → E) (s t : Finset V) : Prop := Disjoint s t ∧ ¬NoContact x s t

lemma NoContact.symm {s t : Finset V} (h : NoContact x s t) : NoContact x t s := ⟨h.1.symm, fun a ha b hb e => h.2 b hb a ha (by rw [real_inner_comm]; exact e)⟩
lemma Good.symm {s t : Finset V} (h : Good x s t) : Good x t s := ⟨h.1.symm, fun k => h.2 k.symm⟩

/-- The setting: a list of bases, and no orthogonal triple across three disjoint bases of the list. -/
structure Sys (x : V → E) (T : Finset (Finset V)) : Prop where
  rays : IsRays x
  base : ∀ t ∈ T, IsBase x t
  mixed : ∀ s ∈ T, ∀ t ∈ T, ∀ r ∈ T, Disjoint s t → Disjoint s r → Disjoint t r → ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ r,
    ¬(⟪x a, x b⟫_ℝ = 0 ∧ ⟪x a, x c⟫_ℝ = 0 ∧ ⟪x b, x c⟫_ℝ = 0)

/-- `f t` lists the rays of `t`. -/
def Lists (T : Finset (Finset V)) (f : Finset V → Fin 3 → V) : Prop := ∀ t ∈ T, Function.Injective (f t) ∧ ∀ v, v ∈ t ↔ ∃ i, f t i = v

lemma exists_lists (v₀ : V) (h : ∀ t ∈ T, IsBase x t) : ∃ f, Lists T f := by
  have : ∀ t, ∃ g : Fin 3 → V, t ∈ T → Function.Injective g ∧ ∀ v, v ∈ t ↔ ∃ i, g i = v := fun t => by
    by_cases ht : t ∈ T
    · let e := t.equivFinOfCardEq (h t ht).card_eq
      refine ⟨fun i => (e.symm i).1, fun _ => ⟨fun i j hij => e.symm.injective (Subtype.ext hij), fun v => ⟨fun hv => ⟨e ⟨v, hv⟩, by simp⟩, ?_⟩⟩⟩
      rintro ⟨i, rfl⟩; exact (e.symm i).2
    · exact ⟨fun _ => v₀, fun h => absurd h ht⟩
  choose f hf using this
  exact ⟨f, hf⟩

variable {f : Finset V → Fin 3 → V}

/-- The base as three vectors. -/
def fr (x : V → E) (f : Finset V → Fin 3 → V) (t : Finset V) : Fin 3 → E := fun i => x (f t i)

section
variable (S : Sys x T) (hf : Lists T f)
include S hf

omit S in
lemma mem_f {t : Finset V} (ht : t ∈ T) (i : Fin 3) : f t i ∈ t := ((hf t ht).2 _).2 ⟨i, rfl⟩

lemma fr_base {t : Finset V} (ht : t ∈ T) : SevenFrames.IsBase (fr x f t) :=
  ⟨fun _ => S.rays.ne_zero _, fun a b hab => ((S.base t ht).isClique (mem_f hf ht a) (mem_f hf ht b) fun e => hab ((hf t ht).1 e)).2⟩

omit hf in
lemma onRay {u v : V} (h : OnRay (x u) (x v)) : u = v := by
  by_contra hne; obtain ⟨r, hr⟩ := h; exact S.rays.not_parallel v u (Ne.symm hne) r hr

omit S hf in
lemma onRay_refl (v : V) : OnRay (x v) (x v) := ⟨1, by rw [one_smul]⟩

lemma fr_apart {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) : Apart (fr x f s) (fr x f t) ↔ Disjoint s t := by
  constructor
  · intro h
    refine Finset.disjoint_left.2 fun v h1 h2 => ?_
    obtain ⟨i, hi⟩ := ((hf s hs).2 v).1 h1
    obtain ⟨j, hj⟩ := ((hf t ht).2 v).1 h2
    refine h i j ?_
    unfold fr; rw [hi, hj]; exact onRay_refl v
  · intro h i j k
    have e := onRay S k
    exact Finset.disjoint_left.1 h (mem_f hf hs i) (e ▸ mem_f hf ht j)

lemma linked {ι : Type*} {s : ι → Finset V} (hs : ∀ i, s i ∈ T) {i j : ι} (h : Good x (s i) (s j)) : Linked (fun i => fr x f (s i)) i j := by
  refine ⟨(fr_apart S hf (hs i) (hs j)).2 h.1, ?_⟩
  by_contra hn
  refine h.2 ⟨h.1, fun a ha b hb e => hn ?_⟩
  obtain ⟨k, rfl⟩ := ((hf _ (hs i)).2 a).1 ha
  obtain ⟨l, rfl⟩ := ((hf _ (hs j)).2 b).1 hb
  exact ⟨k, l, e⟩

lemma fr_mixed {ι : Type*} {s : ι → Finset V} (hs : ∀ i, s i ∈ T) : NoMixedTriple fun i => fr x f (s i) := by
  intro i j k h1 h2 h3 a b c
  exact S.mixed _ (hs i) _ (hs j) _ (hs k) ((fr_apart S hf (hs i) (hs j)).1 h1) ((fr_apart S hf (hs i) (hs k)).1 h2) ((fr_apart S hf (hs j) (hs k)).1 h3) _
    (mem_f hf (hs i) a) _ (mem_f hf (hs j) b) _ (mem_f hf (hs k) c)

lemma fr_same {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) (hne : s ≠ t) : ¬SameBase (fr x f s) (fr x f t) := by
  intro h
  refine hne (Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [(S.base s hs).card_eq, (S.base t ht).card_eq]))
  obtain ⟨i, rfl⟩ := ((hf s hs).2 v).1 hv
  obtain ⟨j, hj⟩ := h i
  rw [onRay S hj]; exact mem_f hf ht j

omit S in
lemma meets {v : V} {t : Finset V} (ht : t ∈ T) : Meets (x v) (fr x f t) ↔ ∃ u ∈ t, ⟪x v, x u⟫_ℝ = 0 := by
  constructor
  · rintro ⟨i, hi⟩; exact ⟨_, mem_f hf ht i, hi⟩
  · rintro ⟨u, hu, h⟩; obtain ⟨i, rfl⟩ := ((hf t ht).2 u).1 hu; exact ⟨i, h⟩

end

lemma pick {α : Type*} {S : Finset α} {n : ℕ} (h : n ≤ S.card) : ∃ g : Fin n → α, Function.Injective g ∧ ∀ i, g i ∈ S := by
  obtain ⟨R, hR, hn⟩ := Finset.exists_subset_card_eq h
  let e := R.equivFinOfCardEq hn
  exact ⟨fun i => (e.symm i).1, fun i j hij => e.symm.injective (Subtype.ext hij), fun i => hR (e.symm i).2⟩

/-- **Seven disjoint bases, pairwise in contact, do not exist.** -/
theorem free (S : Sys x T) (v₀ : V) {R : Finset (Finset V)} (hR : R ⊆ T) (h7 : 7 ≤ R.card) (h : ∀ s ∈ R, ∀ t ∈ R, s ≠ t → Good x s t) : False := by
  obtain ⟨f, hf⟩ := exists_lists v₀ S.base
  obtain ⟨g, g1, g2⟩ := pick h7
  have gT := fun i => hR (g2 i)
  have l := fun i j (hij : i ≠ j) => linked S hf gT (h _ (g2 i) _ (g2 j) (g1.ne hij))
  exact SevenFrames.sevenApart _ (fun i => fr_base S hf (gT i)) (fun i j hij => (l i j hij).1) (fun i j hij => (l i j hij).2) (fr_mixed S hf gT)

/-- **The common ray of two bases handles three of five further bases.** -/
theorem three_contacts (S : Sys x T) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (hAB : A ≠ B) {v : V} (vA : v ∈ A) (vB : v ∈ B) {R : Finset (Finset V)}
    (hR : R ⊆ T) (h5 : 5 ≤ R.card) (h : ∀ s ∈ R, ∀ t ∈ R, s ≠ t → Good x s t) (h' : ∀ s ∈ R, Good x A s ∧ Good x B s) :
    3 ≤ (R.filter fun t => ∃ u ∈ t, ⟪x v, x u⟫_ℝ = 0).card := by
  obtain ⟨f, hf⟩ := exists_lists v S.base
  obtain ⟨g, g1, g2⟩ := pick h5
  let s : Fin 7 → Finset V := Fin.cons A (Fin.cons B g)
  have s0 : s 0 = A := rfl
  have s1 : s 1 = B := rfl
  have ss : ∀ i : Fin 5, s i.succ.succ = g i := fun i => rfl
  have hs : ∀ i, s i ∈ T := Fin.cases hA (Fin.cases hB fun i => hR (g2 i))
  obtain ⟨a, ha⟩ := ((hf A hA).2 v).1 vA
  obtain ⟨b, hb⟩ := ((hf B hB).2 v).1 vB
  have G : ∀ i j : Fin 7, i ≠ j → ¬(i = 0 ∧ j = 1) → ¬(i = 1 ∧ j = 0) → Good x (s i) (s j) := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;> refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_)
    · intro h; exact absurd rfl h
    · intro _ h; exact absurd ⟨rfl, rfl⟩ h
    · intro _ _ _; exact (h' _ (g2 j)).1
    · intro _ _ h; exact absurd ⟨rfl, rfl⟩ h
    · intro h; exact absurd rfl h
    · intro _ _ _; exact (h' _ (g2 j)).2
    · intro _ _ _; exact (h' _ (g2 i)).1.symm
    · intro _ _ _; exact (h' _ (g2 i)).2.symm
    · intro hij _ _; exact h _ (g2 i) _ (g2 j) (g1.ne fun e => hij (by rw [e]))
  have c := (SevenFrames.shared_counts (B := fun i => fr x f (s i)) (i₀ := 0) (j₀ := 1) (fun i => fr_base S hf (hs i)) (by decide) (fr_same S hf hA hB hAB)
    (fun i j h1 h2 h3 => linked S hf hs (G i j h1 h2 h3)) (fr_mixed S hf hs) (a := a) (b := b) (by
      show OnRay (x (f A a)) (x (f B b)); rw [ha, hb]; exact onRay_refl v)).1
  refine c.ge.trans ?_
  refine Finset.card_le_card_of_injOn s (fun k hk => ?_) fun k hk l hl e => ?_
  · obtain ⟨-, k0, k1, m⟩ := Finset.mem_filter.1 hk
    revert k0 k1 m
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) k
    · intro h; exact absurd rfl h
    · intro _ h; exact absurd rfl h
    · intro _ _ m
      refine Finset.mem_filter.2 ⟨g2 i, ?_⟩
      have m : Meets (x (f A a)) (fr x f (s i.succ.succ)) := m
      rw [ha, meets hf (hs _)] at m; exact m
  · obtain ⟨-, k0, k1, -⟩ := Finset.mem_filter.1 hk
    obtain ⟨-, l0, l1, -⟩ := Finset.mem_filter.1 hl
    revert k0 k1 l0 l1 e
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) k <;> refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) l
    all_goals first | (intro _ h; exact absurd rfl h) | (intro _ _ h; exact absurd rfl h) | (intro _ _ _ h; exact absurd rfl h) | (intro _ _ _ _ h; exact absurd rfl h) | skip
    intro e _ _ _ _
    have e' : i = j := g1 e
    rw [e']

/-- **Section 5.** -/
theorem right_angle (S : Sys x T) {D : Fin 4 → Finset V} (hD : ∀ i, D i ∈ T) (n01 : D 0 ≠ D 1) (n23 : D 2 ≠ D 3) {v w : V} (v0 : v ∈ D 0) (v1 : v ∈ D 1)
    (w2 : w ∈ D 2) (w3 : w ∈ D 3) (g02 : Good x (D 0) (D 2)) (g03 : Good x (D 0) (D 3)) (g12 : Good x (D 1) (D 2)) (g13 : Good x (D 1) (D 3))
    {R : Finset (Finset V)} (hR : R ⊆ T) (h4 : 4 ≤ R.card) (h : ∀ s ∈ R, ∀ t ∈ R, s ≠ t → Good x s t) (h' : ∀ i, ∀ s ∈ R, Good x (D i) s) :
    ⟪x v, x w⟫_ℝ = 0 := by
  obtain ⟨f, hf⟩ := exists_lists v S.base
  obtain ⟨g, g1, g2⟩ := pick h4
  let s : Fin 8 → Finset V := Fin.cons (D 0) (Fin.cons (D 1) (Fin.cons (D 2) (Fin.cons (D 3) g)))
  have hs : ∀ i, s i ∈ T := Fin.cases (hD 0) (Fin.cases (hD 1) (Fin.cases (hD 2) (Fin.cases (hD 3) fun i => hR (g2 i))))
  obtain ⟨a0, ha0⟩ := ((hf _ (hD 0)).2 v).1 v0
  obtain ⟨a1, ha1⟩ := ((hf _ (hD 1)).2 v).1 v1
  obtain ⟨b2, hb2⟩ := ((hf _ (hD 2)).2 w).1 w2
  obtain ⟨b3, hb3⟩ := ((hf _ (hD 3)).2 w).1 w3
  have G : ∀ i j : Fin 8, i ≠ j → ¬(i = 0 ∧ j = 1) → ¬(i = 1 ∧ j = 0) → ¬(i = 2 ∧ j = 3) → ¬(i = 3 ∧ j = 2) → Good x (s i) (s j) := by
    have half : ∀ i j : Fin 8, i < j → ¬(i = 0 ∧ j = 1) → ¬(i = 2 ∧ j = 3) → Good x (s i) (s j) := by
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_))) <;> refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => ?_)))
      all_goals first
        | (intro h; exact absurd h (by decide))
        | (intro _ h; exact absurd ⟨rfl, rfl⟩ h)
        | (intro _ _ h; exact absurd ⟨rfl, rfl⟩ h)
        | (intro _ _ _; first | exact g02 | exact g03 | exact g12 | exact g13 | exact h' 0 _ (g2 j) | exact h' 1 _ (g2 j) | exact h' 2 _ (g2 j) | exact h' 3 _ (g2 j))
        | (intro hij _ _; exact h _ (g2 i) _ (g2 j) (g1.ne fun e => hij.ne (by rw [e])))
        | (intro hij; exfalso; revert hij; clear * -; revert i; decide)
    intro i j h1 h2 h3 h4 h5
    rcases lt_or_gt_of_ne h1 with k | k
    · exact half i j k h2 h4
    · exact (half j i k (fun e => h3 ⟨e.2, e.1⟩) fun e => h5 ⟨e.2, e.1⟩).symm
  have P : SevenFrames.TwoPairs (fun i => fr x f (s i)) a0 a1 b2 b3 :=
    { base := fun i => fr_base S hf (hs i)
      mixed := fr_mixed S hf hs
      x := by show OnRay (x (f (D 0) a0)) (x (f (D 1) a1)); rw [ha0, ha1]; exact onRay_refl v
      w := by show OnRay (x (f (D 2) b2)) (x (f (D 3) b3)); rw [hb2, hb3]; exact onRay_refl w
      ne01 := fr_same S hf (hD 0) (hD 1) n01
      ne23 := fr_same S hf (hD 2) (hD 3) n23
      linked := fun i j h1 h2 h3 h4 h5 => linked S hf hs (G i j h1 h2 h3 h4 h5) }
  have := SevenFrames.two_centres P
  have : ⟪x (f (D 0) a0), x (f (D 2) b2)⟫_ℝ = 0 := this
  rwa [ha0, hb2] at this

end ForcedTwentyEight
