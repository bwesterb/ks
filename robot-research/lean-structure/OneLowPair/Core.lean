import OneLowPair.Seven

/-!
# The proof (math-model 056ab, sections 1 to 4)

`Slim x o F`: `F` is a pair context with an active ray that has at most one side ray in `F`.  This is all that is used of a low pair, so the proof
covers the contact degree of 056aa and the directed one of 056ac.  `core`: two such pairs and `table b 2` contacts are impossible.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate ActivePairs
open BowTies (IsRays)

namespace OneLowPair

variable {V : Type} [Fintype V] {x : V → E} {o u v s h z : V} {F F₁ F₂ t : Finset V}

local notation "G" => orthGraph x

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- A pair context with an active ray that has at most one side ray. -/
def Slim (x : V → E) (o : V) (F : Finset V) : Prop :=
  F ∈ pairs x o (off x o) ∧ ∃ u ∈ F, Act (orthGraph x) o u ∧ (outer x F u).card ≤ 1

lemma rest_pos {T : Finset (Finset (Finset V))} {P : Finset (Finset V)} (hP : P ∈ T) (h : F₁ ∉ P ∧ F₂ ∉ P) :
    0 < (T.filter fun P => F₁ ∉ P ∧ F₂ ∉ P).card := Finset.card_pos.2 ⟨P, Finset.mem_filter.2 ⟨hP, h⟩⟩

/-- **A side ray gives a contact**, also a directed one: at an active `u ∈ F` every side ray is active and in a base that misses `o` and `F`. -/
theorem outer_contact (hx : IsRays x) (cov : ∀ v, 1 ≤ mul G v) (hF : F ∈ pairs x o (off x o)) (hu : u ∈ F) (au : Act G o u) (hs : s ∈ outer x F u) :
    Linked x o (off x o) u s ∧ ∃ C ∈ off x o, Disjoint F C ∧ s ∈ C := by
  obtain ⟨Fo, h, hh, oh⟩ := (mem_pairs hx).1 hF
  have Fb := (mem_off.1 Fo).1
  obtain ⟨a, sF, k⟩ := mem_outer.1 hs
  have uh : u ≠ h := by rintro rfl; exact au.2 oh
  obtain ⟨w, e, -, -, hw⟩ := mem_pair Fb hu hh uh
  have wF : w ∈ F := e ▸ by simp
  have e' : ({w, h, u} : Finset V) = F := by rw [e]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have c : cost G u s ≠ 0 := fun c => by
    rcases cost_zero.1 c with q | q
    · exact k q
    · have := cov s; omega
  have con := contact_of hx (v := w) (y := h) (u := u) (by rw [e']; exact Fb) oh au (act_of_foot hx Fo hh oh wF hw.ne') a (by rintro rfl; exact sF wF)
    (by rintro rfl; exact sF hh) c
  have l := (linked_iff hx).2 con
  refine ⟨l, ?_⟩
  rw [cost_eq (sq hx) a] at c
  obtain ⟨C, hC⟩ := Finset.card_ne_zero.1 c
  obtain ⟨c1, c2, c3⟩ := Finset.mem_filter.1 hC
  obtain ⟨-, d2, d3⟩ := supply hx l Fb hu sF c1 c2 c3
  exact ⟨C, d2, d3.disj, c2⟩

/-- **Two private neighbours of `o` cannot be dropped together with a gain at a twofold mate** (end of section 4): `p`, `p'` private, `o` their only extra
neighbour, and a ray `g` in two bases, at a right angle to `o`: impossible for twelve bases. -/
theorem drop_two (hk : IsKS x) (h12 : (bases G).card ≤ 12) {p p' g : V} (n : p ≠ p') (hp : Extra G o p ∧ mul G p = 1 ∧ ∀ q, Extra G p q → q = o)
    (hp' : Extra G o p' ∧ mul G p' = 1 ∧ ∀ q, Extra G p' q → q = o) (og : (G).Adj o g) (g2 : 2 ≤ mul G g) : False := by
  have hx := rays_of hk
  have base : ∀ {p}, mul G p = 1 → ∃ b ∈ bases G, p ∈ b ∧ ∀ s ∈ bases G, p ∈ s → s = b := by
    intro p m
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (show ((bases G).filter fun t => p ∈ t).card = 1 from m)
    have mb : ∀ s, s ∈ bases G ∧ p ∈ s ↔ s = b := fun s => by rw [← Finset.mem_filter (p := fun s => p ∈ s), hb, Finset.mem_singleton]
    exact ⟨b, ((mb b).2 rfl).1, ((mb b).2 rfl).2, fun s h1 h2 => (mb s).1 ⟨h1, h2⟩⟩
  -- no two neighbours of `o`, one of them dropped, are at a right angle
  have nadj : ∀ {p}, Extra G o p → ∀ q, (G).Adj o q → ¬(G).Adj p q := fun e q oq a => e.2 ⟨_, triangle e.1 oq a, by simp, by simp⟩
  obtain ⟨b, b1, b2, b3⟩ := base hp.2.1
  obtain ⟨b', b1', b2', b3'⟩ := base hp'.2.1
  have bb : b ≠ b' := by rintro rfl; exact nadj hp.1 p' hp'.1.1 (adj_in b1 b2 b2' n)
  have pg : p ≠ g := by rintro rfl; omega
  have pg' : p' ≠ g := by rintro rfl; omega
  have gb : g ∉ b := fun q => nadj hp.1 g og (adj_in b1 b2 q pg)
  have gb' : g ∉ b' := fun q => nadj hp'.1 g og (adj_in b1' b2' q pg')
  let L := (((bases G).erase b).erase b').filter fun t => g ∉ t
  have cL : L.card ≤ 8 := by
    have a1 : ((((bases G).erase b).erase b').filter fun t => g ∈ t).card + L.card = (((bases G).erase b).erase b').card := by
      rw [← Finset.card_filter_add_card_filter_not (s := ((bases G).erase b).erase b') (fun t => g ∈ t)]
    have a2 : (((bases G).erase b).erase b').card + 2 = (bases G).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨bb.symm, b1'⟩), Finset.card_erase_of_mem b1]
      have := Finset.card_pos.2 ⟨b', Finset.mem_erase.2 ⟨bb.symm, b1'⟩⟩
      rw [Finset.card_erase_of_mem b1] at this
      omega
    have a3 : mul G g ≤ ((((bases G).erase b).erase b').filter fun t => g ∈ t).card := by
      show ((bases G).filter fun t => g ∈ t).card ≤ _
      refine Finset.card_le_card fun t ht => ?_
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨by rintro rfl; exact gb' t2, Finset.mem_erase.2 ⟨by rintro rfl; exact gb t2, t1⟩⟩, t2⟩
    omega
  obtain ⟨c, c1, gc, c3⟩ := NineRequired.exists_choice (cut hx) (v := g) (F := L) (fun t ht => by
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    exact ⟨SimpleGraph.mem_cliqueFinset_iff.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase t1)), t2⟩) cL
  have ind : ∀ u ∈ c, ∀ w ∈ c, ¬(G).Adj u w := fun u hu w hw a => c1 u hu w hw a.1 a.2
  have oc : o ∉ c := fun q => ind o q g gc og
  let d : Set V := {u | u ∈ c ∨ (u = p ∧ ∀ w ∈ b, w ∉ c) ∨ (u = p' ∧ ∀ w ∈ b', w ∉ c)}
  have sel : ∀ {p b}, (Extra G o p ∧ mul G p = 1 ∧ ∀ q, Extra G p q → q = o) → (∀ s ∈ bases G, p ∈ s → s = b) → (∀ w ∈ b, w ∉ c) →
      ∀ w ∈ c, ¬(G).Adj p w := by
    intro p b h h' hm w hw a
    by_cases t : Together G p w
    · obtain ⟨s, hs, s1, s2⟩ := t
      rw [h' s hs s1] at s2
      exact hm w s2 hw
    · exact oc (h.2.2 w ⟨a, t⟩ ▸ hw)
  refine no_colouring hk (c := d) (fun u hu w hw a => ?_) fun t ht => ?_
  · rcases hu with hu | ⟨rfl, hu⟩ | ⟨rfl, hu⟩ <;> rcases hw with hw | ⟨rfl, hw⟩ | ⟨rfl, hw⟩
    exacts [ind u hu w hw a, sel hp b3 hw u hu a.symm, sel hp' b3' hw u hu a.symm, sel hp b3 hu w hw a, a.ne rfl, nadj hp.1 _ hp'.1.1 a,
      sel hp' b3' hu w hw a, nadj hp'.1 _ hp.1.1 a, a.ne rfl]
  · by_cases e : t = b
    · subst e
      by_cases m : ∀ w ∈ t, w ∉ c
      · exact ⟨p, b2, Or.inr (Or.inl ⟨rfl, m⟩)⟩
      · push Not at m; obtain ⟨w, w1, w2⟩ := m; exact ⟨w, w1, Or.inl w2⟩
    by_cases e' : t = b'
    · subst e'
      by_cases m : ∀ w ∈ t, w ∉ c
      · exact ⟨p', b2', Or.inr (Or.inr ⟨rfl, m⟩)⟩
      · push Not at m; obtain ⟨w, w1, w2⟩ := m; exact ⟨w, w1, Or.inl w2⟩
    by_cases gt : g ∈ t
    · exact ⟨g, gt, Or.inl gc⟩
    · obtain ⟨w, w1, w2⟩ := c3 t (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨e', Finset.mem_erase.2 ⟨e, ht⟩⟩, gt⟩)
      exact ⟨w, w1, Or.inl w2⟩

namespace Setting
variable (S : Setting x o)
include S

/-- An extra neighbour `z ≠ o` of a neighbour `h` of `o` is active, and all its bases are losses of `F ∋ h`. -/
lemma loss_of (hh : h ∈ F) (oh : (G).Adj o h) (e : Extra G h z) (zo : z ≠ o) (ht : t ∈ bases G) (zt : z ∈ t) : t ∈ loss x o F := by
  have az : Act G o z := ⟨zo, fun a => e.2 ⟨_, triangle oh a e.1, by simp, by simp⟩⟩
  exact mem_loss.2 ⟨act_off az ht zt, h, hh, oh, z, zt, e⟩

lemma base_at (v : V) : ∃ t ∈ bases G, v ∈ t := by
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < ((bases G).filter fun t => v ∈ t).card from S.around.covered v)
  exact ⟨t, (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩

/-- **`l(F) = 0`: `o` is the only side ray at `h`.** -/
lemma foot_slot (hF : F ∈ pairs x o (off x o)) (hl : loss x o F = ∅) : ∃ h ∈ F, (G).Adj o h ∧ (outer x F h).card ≤ 1 := by
  obtain ⟨Fo, h, hh, oh⟩ := (mem_pairs S.hx).1 hF
  obtain ⟨Fb, oF⟩ := mem_off.1 Fo
  refine ⟨h, hh, oh, ?_⟩
  suffices H : ∀ s ∈ outer x F h, s = o from Finset.card_le_one.2 fun a ha b hb => (H a ha).trans (H b hb).symm
  intro s hs
  obtain ⟨a, sF, k⟩ := mem_outer.1 hs
  by_contra so
  by_cases T : Together G h s
  · -- a mate of `h` outside `F`: then `h` is in two bases, the other one at `o`
    obtain ⟨t, ht, h1, h2⟩ := T
    have tF : t ≠ F := by rintro rfl; exact sF h2
    have m2 : mul G h = 2 := by
      refine le_antisymm (S.around.others h oh.ne') ?_
      rw [← Finset.card_pair tF]
      exact Finset.card_le_card (Finset.insert_subset_iff.2 ⟨Finset.mem_filter.2 ⟨ht, h1⟩, Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Fb, hh⟩)⟩)
    have ot : o ∈ t := by
      by_contra ot
      exact (mem_active2.1 (S.crossing (mem_off.2 ⟨ht, ot⟩) Fo tF h1 hh)).1.2 oh
    have s2 : mul G s ≠ 2 := fun m => a.ne' (S.single t ht ot s h2 h h1 m m2)
    exact k ⟨⟨t, ht, h1, h2⟩, S.private_of so s2⟩
  · obtain ⟨t, ht, st⟩ := S.base_at s
    have := S.loss_of hh oh ⟨a, T⟩ so ht st
    rw [hl] at this; simp at this

/-- **`G(F) ≥ 2` if `l(F) = 0`.** -/
lemma away_of_loss (hF : F ∈ pairs x o (off x o)) (hl : loss x o F = ∅) : 2 ≤ (away x F).card := by
  obtain ⟨h, hh, -, c⟩ := S.foot_slot hF hl
  exact (rule_B S.ks (mem_off.1 ((mem_pairs S.hx).1 hF).1).1 hh c).1

/-- **`G(F) ≥ 2`, and `G(F) ≥ 3` if `l(F) = 0`, for a low pair.** -/
lemma away_slim (hF : Slim x o F) : 2 ≤ (away x F).card ∧ (loss x o F = ∅ → 3 ≤ (away x F).card) := by
  obtain ⟨hF, u, hu, au, c⟩ := hF
  have B := rule_B S.ks (mem_off.1 ((mem_pairs S.hx).1 hF).1).1 hu c
  refine ⟨B.1, fun hl => ?_⟩
  obtain ⟨h, hh, oh, c'⟩ := S.foot_slot hF hl
  exact B.2 h hh (by rintro rfl; exact au.2 oh) c'

/-- **`D(F) ≥ 3` for a low pair.** -/
lemma missing_three (hF : Slim x o F) : 3 ≤ (away x F ∪ loss x o F).card := by
  have a := S.away_slim hF
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun t h1 h2 => (gap_loss S.hx hF.1 h2).2.2.2.2 h1)]
  by_cases hl : loss x o F = ∅
  · have := a.2 hl; omega
  · have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hl); omega

lemma missing_gap (hF : F ∈ pairs x o (off x o)) : ∀ t ∈ away x F ∪ loss x o F, t ≠ F ∧ ({F, t} : Finset (Finset V)) ∈ gaps x o := by
  intro t ht
  rcases Finset.mem_union.1 ht with h | h
  · obtain ⟨-, h2, h3⟩ := gap_away S.hx hF h; exact ⟨h2.symm, h3⟩
  · obtain ⟨-, h2, h3, -⟩ := gap_loss S.hx hF h; exact ⟨h2.symm, h3⟩

/-- **An ordinary `h` in `F` whose two other rays there are private: `l(F) ≥ 1`.** -/
lemma mate_loss (hF : F ∈ pairs x o (off x o)) (hh : h ∈ F) (hm : h ∈ twofoldMates x o) (hQ : ∀ u ∈ F, u ∉ active2 x o) : 1 ≤ (loss x o F).card := by
  obtain ⟨Fo, -⟩ := (mem_pairs S.hx).1 hF
  obtain ⟨Fb, oF⟩ := mem_off.1 Fo
  obtain ⟨-, m, m2⟩ := Finset.mem_filter.1 hm
  obtain ⟨oh, t, ht, ot, ht'⟩ := id m
  obtain ⟨y, rfl, a1, a2, a3⟩ := mem_pair ht ot ht' oh.ne
  have y1 : mul G y = 1 := S.private_of a2.ne' fun k => a3.ne' (S.single _ ht (by simp) y (by simp) h (by simp) k m2)
  obtain ⟨z, e⟩ := mate_extra S.ks (S.critical y ⟨a2, _, ht, by simp, by simp⟩ y1) ht y1 m2 Fb hh oF fun u hu n => by
    have au := act_of_foot S.hx Fo hh oh hu n
    exact S.private_of au.1 fun k => hQ u hu (mem_active2.2 ⟨au, k⟩)
  have zo : z ≠ o := by rintro rfl; exact e.2 (together_symm m.2)
  obtain ⟨s, hs, zs⟩ := S.base_at z
  exact Finset.card_pos.2 ⟨s, S.loss_of hh oh e zo hs zs⟩

/-- The base off `o` of an ordinary mate. -/
lemma mate_base (hm : h ∈ twofoldMates x o) : ∃ F ∈ pairs x o (off x o), h ∈ F := by
  obtain ⟨-, ⟨oh, -⟩, m2⟩ := Finset.mem_filter.1 hm
  by_contra hno
  push Not at hno
  have : ((bases G).filter fun t => h ∈ t).card ≤ 1 := by
    refine Finset.card_le_one.2 fun s hs t ht => ?_
    have key : ∀ s ∈ (bases G).filter (fun t => h ∈ t), s ∈ bases G ∧ h ∈ s ∧ o ∈ s := fun s hs => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
      refine ⟨h1, h2, ?_⟩
      by_contra os
      exact hno s ((mem_pairs S.hx).2 ⟨mem_off.2 ⟨h1, os⟩, h, h2, oh⟩) h2
    obtain ⟨a1, a2, a3⟩ := key s hs
    obtain ⟨b1, b2, b3⟩ := key t ht
    exact base_eq (sq S.hx) a1 b1 oh.ne a3 a2 b3 b2
  have : mul G h = ((bases G).filter fun t => h ∈ t).card := rfl
  omega

/-- **`H` of the pair contexts contain an ordinary mate of `o`.** -/
lemma mate_pairs : (twofoldMates x o).card ≤ ((pairs x o (off x o)).filter fun F => ∃ h ∈ F, h ∈ twofoldMates x o).card := by
  have key := fun h (hh : h ∈ twofoldMates x o) => S.mate_base hh
  choose! f f1 f2 using key
  refine Finset.card_le_card_of_injOn f (fun h hh => Finset.mem_filter.2 ⟨f1 h hh, h, f2 h hh, hh⟩) fun h hh h' hh' e => ?_
  exact one_foot S.hx ((mem_pairs S.hx).1 (f1 h hh)).1 (f2 h hh) (e ▸ f2 h' hh') (Finset.mem_filter.1 hh).2.1.1 (Finset.mem_filter.1 hh').2.1.1

/-! ### Section 2 -/

/-- **The seven bases other than `F₁`, `F₂`**: if every geometric miss involves `F₁` or `F₂`, `q ≤ 2`, each active ordinary ray has at most one active extra
neighbour, and at most one of them is in neither of `F₁`, `F₂`: impossible. -/
theorem rest (h1 : F₁ ∈ off x o) (h2 : F₂ ∈ off x o) (n : F₁ ≠ F₂) (q2 : (active2 x o).card ≤ 2)
    (e1 : ∀ s ∈ active2 x o, (activeExtra x o s).card ≤ 1) (hr : ∀ P ∈ geo x (off x o), F₁ ∈ P ∨ F₂ ∈ P)
    (hQ : ∀ w ∈ active2 x o, ∀ w' ∈ active2 x o, w ∉ F₁ → w ∉ F₂ → w' ∉ F₁ → w' ∉ F₂ → w = w') : False := by
  have mR : ∀ {A}, A ∈ ((off x o).erase F₁).erase F₂ → A ∈ off x o ∧ A ≠ F₁ ∧ A ≠ F₂ := fun h =>
    ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h), (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1, (Finset.mem_erase.1 h).1⟩
  have key : ∀ A ∈ ((off x o).erase F₁).erase F₂, ∀ B ∈ ((off x o).erase F₁).erase F₂, A ≠ B → ¬Disjoint A B →
      ∃ w ∈ active2 x o, w ∉ F₁ ∧ w ∉ F₂ ∧ ∀ t ∈ bases G, w ∈ t ↔ t = A ∨ t = B := by
    intro A hA B hB nAB d
    obtain ⟨w, wA, wB⟩ := Finset.not_disjoint_iff.1 d
    obtain ⟨a1, a2, a3⟩ := mR hA
    obtain ⟨b1, b2, b3⟩ := mR hB
    have wQ := S.crossing a1 b1 nAB wA wB
    obtain ⟨X, Y, nXY, -, -, wX, wY, all⟩ := S.two_bases wQ
    have m : ∀ t ∈ bases G, w ∈ t ↔ t = A ∨ t = B := by
      intro t ht
      constructor
      · intro wt
        rcases all t ht wt with rfl | rfl <;> rcases all A (mem_off.1 a1).1 wA with rfl | rfl <;> rcases all B (mem_off.1 b1).1 wB with rfl | rfl
        all_goals first | exact absurd rfl nAB | exact Or.inl rfl | exact Or.inr rfl
      · rintro (rfl | rfl) <;> assumption
    exact ⟨w, wQ, fun h => ((m _ (mem_off.1 h1).1).1 h).elim a2.symm b2.symm, fun h => ((m _ (mem_off.1 h2).1).1 h).elim a3.symm b3.symm, m⟩
  refine S.seven q2 e1 (R := ((off x o).erase F₁).erase F₂) (fun A hA => (mR hA).1) ?_ ?_ ?_
  · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨n.symm, h2⟩), Finset.card_erase_of_mem h1, S.nine]
  · intro A hA B hB C hC D hD nAB nCD d1 d2
    obtain ⟨w, w1, w2, w3, w4⟩ := key A hA B hB nAB d1
    obtain ⟨w', w1', w2', w3', w4'⟩ := key C hC D hD nCD d2
    obtain rfl := hQ w w1 w' w1' w2 w3 w2' w3'
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have tb : t ∈ bases G := by rcases h with rfl | rfl; exacts [(mem_off.1 (mR hA).1).1, (mem_off.1 (mR hB).1).1]
      exact (w4' t tb).1 ((w4 t tb).2 h)
    · intro h
      have tb : t ∈ bases G := by rcases h with rfl | rfl; exacts [(mem_off.1 (mR hC).1).1, (mem_off.1 (mR hD).1).1]
      exact (w4 t tb).1 ((w4' t tb).2 h)
  · intro A hA B hB d
    by_contra hc
    push Not at hc
    obtain ⟨a1, a2, a3⟩ := mR hA
    obtain ⟨b1, b2, b3⟩ := mR hB
    have := hr _ ((pair_geo S.hx (ne_of_disj (mem_off.1 a1).1 d)).2 ⟨a1, b1, d, hc⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with (e | e) | (e | e)
    exacts [a2 e.symm, b2 e.symm, a3 e.symm, b3 e.symm]

/-! ### Section 3: one active ordinary ray -/

/-- **`z` in a pair context `A`**: impossible for `U + M ≤ 8` and three ordinary mates of `o`. -/
theorem in_pair (H : LastPattern.EightBound) (hq : active2 x o = {z}) (hH : (twofoldMates x o).card = 3)
    (hU : (gaps x o).card + (activeExtra x o z).card ≤ 8) {A : Finset V} (hA : A ∈ pairs x o (off x o)) (zA : z ∈ A) : False := by
  have hx := S.hx
  have zQ : z ∈ active2 x o := by rw [hq]; simp
  have q1 : (active2 x o).card = 1 := by rw [hq]; simp
  have az := (mem_active2.1 zQ).1
  obtain ⟨Ao, k, hk, ok⟩ := (mem_pairs hx).1 hA
  -- `z` is in no other pair context
  have other : ∀ F ∈ pairs x o (off x o), F ≠ A → ∀ u ∈ F, u ∉ active2 x o := by
    intro F hF n u hu hQ
    rw [hq, Finset.mem_singleton] at hQ
    subst hQ
    obtain ⟨Fo, j, hj, oj⟩ := (mem_pairs hx).1 hF
    have e : j = k := normal_unique hx az.1 ok (adj_in (mem_off.1 Ao).1 zA hk (by rintro rfl; exact az.2 ok)) oj
      (adj_in (mem_off.1 Fo).1 hu hj (by rintro rfl; exact az.2 oj))
    subst e
    exact n (base_eq (sq hx) (mem_off.1 Fo).1 (mem_off.1 Ao).1 (by rintro rfl; exact az.2 oj) hu hj zA hk)
  have a4 := S.eight H (by omega) (R := (off x o).erase A) (Finset.erase_subset _ _) (by rw [Finset.card_erase_of_mem Ao, S.nine]) (by
    intro s hs t ht n
    obtain ⟨s1, s2⟩ := Finset.mem_erase.1 hs
    obtain ⟨t1, t2⟩ := Finset.mem_erase.1 ht
    rw [Finset.disjoint_left]
    intro w ws wt
    have wQ := S.crossing s2 t2 n ws wt
    rw [hq, Finset.mem_singleton] at wQ
    subst wQ
    obtain ⟨X, Y, -, -, -, -, -, all⟩ := S.two_bases zQ
    rcases all A (mem_off.1 Ao).1 zA with rfl | rfl <;> rcases all s (mem_off.1 s2).1 ws with rfl | rfl <;> rcases all t (mem_off.1 t2).1 wt with rfl | rfl
    all_goals first | exact n rfl | exact s1 rfl | exact t1 rfl)
  have a0 := S.extra_two (by omega) zQ
  have a1 := split hx hA
  have a2 := losses hx o
  -- two of the losses are away from `A`
  have a3 : (loss x o A).card + 2 ≤ ∑ F ∈ pairs x o (off x o), (loss x o F).card := by
    rw [← Finset.add_sum_erase _ _ hA]
    refine Nat.add_le_add_left ?_ _
    set P := (pairs x o (off x o)).filter fun F => ∃ h ∈ F, h ∈ twofoldMates x o
    have c : 3 ≤ P.card := hH ▸ S.mate_pairs
    have c' : 2 ≤ (P.erase A).card := by have := Finset.pred_card_le_card_erase (s := P) (a := A); omega
    refine c'.trans ?_
    rw [Finset.card_eq_sum_ones]
    refine (Finset.sum_le_sum fun F hF => ?_).trans (Finset.sum_le_sum_of_subset (Finset.erase_subset_erase A (Finset.filter_subset _ _)))
    obtain ⟨n, hF⟩ := Finset.mem_erase.1 hF
    obtain ⟨hF, h, hh, hm⟩ := Finset.mem_filter.1 hF
    exact S.mate_loss hF hh hm (other F hF n)
  by_cases M1 : (activeExtra x o z).card ≤ 1
  · -- `z` has at most one side ray in `A`
    have : (outer x A z).card ≤ 1 := by
      refine le_trans (Finset.card_le_card fun s hs => ?_) M1
      obtain ⟨a, sA, k'⟩ := mem_outer.1 hs
      have as : Act G o s := ((linked_iff hx).1 (outer_contact hx S.around.covered hA zA az hs).1).2.2.1
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, as, a.symm, fun T => ?_⟩
      by_cases m : mul G s = 2
      · have : s ∈ active2 x o := mem_active2.2 ⟨as, m⟩
        rw [hq, Finset.mem_singleton] at this
        exact a.ne' this
      · exact k' ⟨together_symm T, S.private_of as.1 m⟩
    have := (rule_B S.ks (mem_off.1 Ao).1 zA this).1
    omega
  · by_cases hl : loss x o A = ∅
    · have := S.away_of_loss hA hl; omega
    · have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hl); omega

/-- **`z` in two full contexts** (051l): some pair context with an ordinary mate has two losses. -/
theorem in_full (hq : active2 x o = {z}) (hH : (twofoldMates x o).card = 3) (hb : (pairs x o (off x o)).card = 4)
    (hz : ∀ A ∈ pairs x o (off x o), z ∉ A) : 4 ≤ ∑ F ∈ pairs x o (off x o), (loss x o F).card := by
  have hx := S.hx
  have zQ : z ∈ active2 x o := by rw [hq]; simp
  have hT := QuadrantSwitches.allBases_bases x
  have hv := (QuadrantSwitches.ks_cannotBeZero S.ks o).2
  have full : ∀ {t}, t ∈ free G o ↔ t ∈ off x o ∧ t ∉ pairs x o (off x o) := by
    intro t
    rw [TwoThreefold.mem_free]
    constructor
    · rintro ⟨h1, h2⟩
      have ot : t ∈ off x o := mem_off.2 ⟨h1, fun q => by
        obtain ⟨y, hy, n, -⟩ := third h1 o o
        exact h2 y hy (adj_in h1 q hy n.symm)⟩
      exact ⟨ot, fun q => by obtain ⟨-, h, hh, oh⟩ := (mem_pairs hx).1 q; exact h2 h hh oh⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(mem_off.1 h1).1, fun v hv a => h2 ((mem_pairs hx).2 ⟨h1, v, hv, a⟩)⟩
  have five : (free G o).card = 5 := by
    have := t_eq (sq hx) o
    unfold total at this
    rw [← pairs_card hx, hb, S.three, S.twelve] at this
    omega
  have two : QuadrantSwitches.mult x (QuadrantSwitches.allBases x) (x o) z = 2 := by
    rw [mult_free hx]
    have m := (mem_active2.1 zQ).2
    refine Eq.trans ?_ m
    show _ = ((bases G).filter fun t => z ∈ t).card
    congr 1; ext t
    simp only [Finset.mem_filter]
    refine ⟨fun h => ⟨(mem_off.1 (full.1 h.1).1).1, h.2⟩, fun h => ⟨full.2 ⟨act_off (mem_active2.1 zQ).1 h.1 h.2, fun q => hz t q h.2⟩, h.2⟩⟩
  obtain ⟨j, j', y, w, w', hj, hj', jj, jz, jy, jw, jw', n1, n2, m1, m2, m3, -, -⟩ :=
    QuadrantSwitches.top_structure hx hT (hx.ne_zero o) hv.blocks (u := z) (by rw [two, ← free_eq hx, five])
  have inn : ∀ {u}, QuadrantSwitches.mult x (QuadrantSwitches.allBases x) (x o) u ≠ 0 → ∃ t ∈ free G o, u ∈ t := by
    intro u h
    rw [mult_free hx] at h
    obtain ⟨t, ht⟩ := Finset.card_ne_zero.1 h
    exact ⟨t, (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩
  -- an ordinary mate with two neighbours in full contexts
  have two_loss : ∀ g ∈ twofoldMates x o, ∀ a b, (G).Adj g a → (G).Adj g b → a ≠ b → (∃ t ∈ free G o, a ∈ t) → (∃ t ∈ free G o, b ∈ t) →
      ∃ F ∈ pairs x o (off x o), g ∈ F ∧ 2 ≤ (loss x o F).card := by
    rintro g hg a b ga gb ab ⟨s, hs, as⟩ ⟨t, ht, bt⟩
    obtain ⟨F, hF, gF⟩ := S.mate_base hg
    have og := (Finset.mem_filter.1 hg).2.1.1
    have Fo := ((mem_pairs hx).1 hF).1
    have los : ∀ {a s}, (G).Adj g a → s ∈ free G o → a ∈ s → s ∈ loss x o F := by
      intro a s ga hs as
      obtain ⟨so, sp⟩ := full.1 hs
      refine mem_loss.2 ⟨so, g, gF, og, a, as, ga, ?_⟩
      rintro ⟨r, hr, gr, ar⟩
      by_cases or : o ∈ r
      · exact (TwoThreefold.mem_free.1 hs).2 a as (adj_in hr or ar (ne_of_off so as).symm)
      · have ro := mem_off.2 ⟨hr, or⟩
        have rp := (mem_pairs hx).2 ⟨ro, g, gr, og⟩
        have aQ := S.crossing ro so (fun e => sp (e ▸ rp)) ar as
        rw [hq, Finset.mem_singleton] at aQ
        subst aQ
        exact hz r rp ar
    refine ⟨F, hF, gF, ?_⟩
    have st : s ≠ t := by
      rintro rfl
      have so := (full.1 hs).1
      exact (TwoThreefold.mem_free.1 hs).2 g (close (sq hx) (mem_off.1 so).1 as bt ab ga gb) og
    rw [← Finset.card_pair st]
    exact Finset.card_le_card (Finset.insert_subset_iff.2 ⟨los ga hs as, Finset.singleton_subset_iff.2 (los gb ht bt)⟩)
  obtain ⟨g, hg, F, hF, gF, c2⟩ : ∃ g ∈ twofoldMates x o, ∃ F ∈ pairs x o (off x o), g ∈ F ∧ 2 ≤ (loss x o F).card := by
    have oj : (G).Adj o j := (adj_iff hx).2 hj
    have oj' : (G).Adj o j' := (adj_iff hx).2 hj'
    obtain ⟨g, g1, g2⟩ := S.mates_three.2 hH _ (triangle oj oj' ((adj_iff hx).2 jj)) (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at g1
    rcases g1 with rfl | rfl | rfl
    · exact absurd rfl (Finset.mem_filter.1 g2).2.1.1.ne
    · exact ⟨g, g2, two_loss g g2 z y ((adj_iff hx).2 jz) ((adj_iff hx).2 jy) n1 (inn (by omega)) (inn (by omega))⟩
    · exact ⟨g, g2, two_loss g g2 w w' ((adj_iff hx).2 jw) ((adj_iff hx).2 jw') n2 (inn (by omega)) (inn (by omega))⟩
  set P := (pairs x o (off x o)).filter fun F => ∃ h ∈ F, h ∈ twofoldMates x o
  have hP : F ∈ P := Finset.mem_filter.2 ⟨hF, g, gF, hg⟩
  have c : 3 ≤ P.card := hH ▸ S.mate_pairs
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _ : P ⊆ _))
  rw [← Finset.add_sum_erase _ _ hP]
  refine add_le_add c2 (?_ : 2 ≤ _)
  refine (show 2 ≤ (P.erase F).card by rw [Finset.card_erase_of_mem hP]; omega).trans ?_
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun F' hF' => ?_
  obtain ⟨hF', h, hh, hm⟩ := Finset.mem_filter.1 (Finset.mem_of_mem_erase hF')
  exact S.mate_loss hF' hh hm fun u hu hQ => by
    rw [hq, Finset.mem_singleton] at hQ
    exact hz F' hF' (hQ ▸ hu)

/-! ### Section 4: two active ordinary rays -/

/-- **`q = 2`, `b = 4`, `U = 5`, `M = 2`**: impossible. -/
theorem two_active (s1 : Slim x o F₁) (s2 : Slim x o F₂) (n : F₁ ≠ F₂) (q2 : (active2 x o).card = 2) (hH : 1 ≤ (twofoldMates x o).card)
    (hb : (pairs x o (off x o)).card = 4) (hU : (gaps x o).card ≤ 5) (hM : (doubled x o).card ≤ 2) : False := by
  have hx := S.hx
  have h1 := s1.1
  have h2 := s2.1
  have o1 := ((mem_pairs hx).1 h1).1
  have o2 := ((mem_pairs hx).1 h2).1
  have d1 := S.missing_three s1
  have d2 := S.missing_three s2
  have st := stars (gaps x o) n (S.missing_gap h1) (S.missing_gap h2)
  have none : ∀ P ∈ gaps x o, F₁ ∈ P ∨ F₂ ∈ P := by
    intro P hP
    by_contra hc
    push Not at hc
    have := rest_pos hP hc
    split_ifs at st <;> omega
  -- each active ordinary ray has exactly one active extra neighbour
  have e1 : ∀ s ∈ active2 x o, (activeExtra x o s).card ≤ 1 := by
    intro s hs
    rw [S.M_eq, ← Finset.add_sum_erase _ _ hs] at hM
    obtain ⟨r, hr⟩ := Finset.card_pos.1 (show 0 < ((active2 x o).erase s).card by rw [Finset.card_erase_of_mem hs]; omega)
    have := Finset.single_le_sum (f := fun s => (activeExtra x o s).card) (fun _ _ => Nat.zero_le _) hr
    have := S.extra_two q2.le (Finset.mem_of_mem_erase hr)
    omega
  have geo_gap : ∀ P ∈ geo x (off x o), F₁ ∈ P ∨ F₂ ∈ P := by
    intro P hP
    obtain ⟨A, B, nAB, rfl⟩ := exists_pair_of hP
    obtain ⟨a1, a2, a3, a4⟩ := (pair_geo hx nAB).1 hP
    exact none _ ((gap_iff hx a1 a2 nAB).2 ⟨a3, fun a ha b hb _ _ => a4 a ha b hb⟩)
  -- both active ordinary rays are outside `F₁` and `F₂`
  have out : ∀ s ∈ active2 x o, s ∉ F₁ ∧ s ∉ F₂ := by
    intro s hs
    by_contra hc
    refine S.rest o1 o2 n q2.le e1 geo_gap fun w hw w' hw' a1 a2 b1 b2 => ?_
    have ws : w ≠ s := by rintro rfl; exact hc ⟨a1, a2⟩
    have ws' : w' ≠ s := by rintro rfl; exact hc ⟨b1, b2⟩
    exact Finset.card_le_one.1 (show ((active2 x o).erase s).card ≤ 1 by rw [Finset.card_erase_of_mem hs]; omega) w (Finset.mem_erase.2 ⟨ws, hw⟩) w'
      (Finset.mem_erase.2 ⟨ws', hw'⟩)
  -- the two other pair contexts miss `F₁` and `F₂`
  have oth : ∀ A ∈ pairs x o (off x o), A ≠ F₁ → A ≠ F₂ → F₁ ∈ away x A ∧ F₂ ∈ away x A := by
    intro A hA n1 n2
    have hl : loss x o A = ∅ := by
      by_contra hl
      obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 hl
      obtain ⟨-, -, g, tp, -⟩ := gap_loss hx hA ht
      rcases none _ g with k | k <;> simp only [Finset.mem_insert, Finset.mem_singleton] at k <;> rcases k with k | k
      exacts [n1 k.symm, tp (k ▸ h1), n2 k.symm, tp (k ▸ h2)]
    have sub : away x A ⊆ {F₁, F₂} := by
      intro t ht
      obtain ⟨-, -, g⟩ := gap_away hx hA ht
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases none _ g with k | k <;> simp only [Finset.mem_insert, Finset.mem_singleton] at k <;> rcases k with k | k
      exacts [absurd k.symm n1, Or.inl k.symm, absurd k.symm n2, Or.inr k.symm]
    have := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_pair n]; exact S.away_of_loss hA hl)
    rw [this]; simp
  obtain ⟨A, hA⟩ := Finset.card_pos.1 (show 0 < (((pairs x o (off x o)).erase F₁).erase F₂).card by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨n.symm, h2⟩), Finset.card_erase_of_mem h1]; omega)
  obtain ⟨B, hB⟩ := Finset.card_pos.1 (show 0 < ((((pairs x o (off x o)).erase F₁).erase F₂).erase A).card by
    rw [Finset.card_erase_of_mem hA, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨n.symm, h2⟩), Finset.card_erase_of_mem h1]; omega)
  have un : ∀ {A}, A ∈ ((pairs x o (off x o)).erase F₁).erase F₂ → A ∈ pairs x o (off x o) ∧ A ≠ F₁ ∧ A ≠ F₂ := fun h =>
    ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h), (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1, (Finset.mem_erase.1 h).1⟩
  obtain ⟨A1, A2, A3⟩ := un hA
  obtain ⟨BA, hB⟩ := Finset.mem_erase.1 hB
  obtain ⟨B1, B2, B3⟩ := un hB
  -- so neither low pair has a loss
  have away_symm : ∀ {A F}, A ∈ pairs x o (off x o) → F ∈ away x A → A ∈ away x F := fun {A F} hA h => by
    obtain ⟨-, k2, k3⟩ := mem_away.1 h
    exact mem_away.2 ⟨(mem_off.1 ((mem_pairs hx).1 hA).1).1, k2.symm, fun a ha b hb e => k3 b hb a ha e.symm⟩
  have noloss : ∀ {F F'}, Slim x o F → Slim x o F' → F ≠ F' → A ≠ F' → B ≠ F' → A ∈ away x F → B ∈ away x F → loss x o F = ∅ := by
    intro F F' sF sF' nn aF bF hAF hBF
    by_contra hl
    obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 hl
    have tp := (gap_loss hx sF.1 ht).2.2.2.1
    have c := S.missing_three sF'
    have c0 := S.missing_three sF
    have st := stars (gaps x o) nn (S.missing_gap sF.1) (S.missing_gap sF'.1)
    by_cases m : F' ∈ away x F ∪ loss x o F
    · rw [ite_eq_left m] at st
      have sub : ({F', A, B, t} : Finset (Finset V)) ⊆ away x F ∪ loss x o F := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨m, Finset.mem_union_left _ hAF, Finset.mem_union_left _ hBF, Finset.mem_union_right _ ht⟩
      have c4 := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] at c4
      · omega
      · rintro rfl; exact tp B1
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨BA.symm, by rintro rfl; exact tp A1⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨aF.symm, bF.symm, by rintro rfl; exact tp sF'.1⟩
    · rw [ite_eq_right m] at st; omega
  have l1 := noloss s1 s2 n A3 B3 (away_symm A1 (oth A A1 A2 A3).1) (away_symm B1 (oth B B1 B2 B3).1)
  have l2 := noloss s2 s1 n.symm A2 B2 (away_symm A1 (oth A A1 A2 A3).2) (away_symm B1 (oth B B1 B2 B3).2)
  -- hence their feet are private with the only extra neighbour `o`
  have foot : ∀ {F}, F ∈ pairs x o (off x o) → (∀ s ∈ active2 x o, s ∉ F) → loss x o F = ∅ →
      ∃ p ∈ F, Extra G o p ∧ mul G p = 1 ∧ ∀ q, Extra G p q → q = o := by
    intro F hF hQ hl
    obtain ⟨Fo, p, hp, op⟩ := (mem_pairs hx).1 hF
    have p1 : mul G p = 1 := S.private_of op.ne' fun m => by
      have := S.mate_loss hF hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨op, S.mates p op m⟩, m⟩) fun u hu k => hQ u k hu
      rw [hl] at this; simp at this
    refine ⟨p, hp, ⟨op, ?_⟩, p1, fun q e => ?_⟩
    · rintro ⟨t, ht, ot, pt⟩
      have := Finset.card_le_one.1 (show ((bases G).filter fun t => p ∈ t).card ≤ 1 from p1.le) t (Finset.mem_filter.2 ⟨ht, pt⟩) F
        (Finset.mem_filter.2 ⟨(mem_off.1 Fo).1, hp⟩)
      exact (mem_off.1 Fo).2 (this ▸ ot)
    · by_contra qo
      obtain ⟨t, ht, qt⟩ := S.base_at q
      have := S.loss_of hp op e qo ht qt
      rw [hl] at this; simp at this
  obtain ⟨p, pF, hp⟩ := foot h1 (fun s hs => (out s hs).1) l1
  obtain ⟨p', pF', hp'⟩ := foot h2 (fun s hs => (out s hs).2) l2
  obtain ⟨g, hg⟩ := Finset.card_pos.1 hH
  obtain ⟨-, m, g2⟩ := Finset.mem_filter.1 hg
  refine drop_two S.ks S.twelve.le (p := p) (p' := p') (g := g) ?_ hp hp' m.1 g2.ge
  rintro rfl
  exact n (Finset.card_le_one.1 (show ((bases G).filter fun t => p ∈ t).card ≤ 1 from hp.2.1.le) F₁ (Finset.mem_filter.2 ⟨(mem_off.1 o1).1, pF⟩) F₂
    (Finset.mem_filter.2 ⟨(mem_off.1 o2).1, pF'⟩))

/-! ### The end -/

/-- **Two pair contexts, each with an active ray that has at most one side ray, are impossible** in the situation of the text, if there are at least as
many contacts as the table of 056aa gives for two low pairs. -/
theorem core (H : LastPattern.EightBound) (s1 : Slim x o F₁) (s2 : Slim x o F₂) (n : F₁ ≠ F₂)
    (hm : table (pairs x o (off x o)).card 2 ≤ (contacts x o (off x o)).card) : False := by
  have hx := S.hx
  have h1 := s1.1
  have h2 := s2.1
  have o1 := ((mem_pairs hx).1 h1).1
  have o2 := ((mem_pairs hx).1 h2).1
  have d1 := S.missing_three s1
  have d2 := S.missing_three s2
  have st := stars (gaps x o) n (S.missing_gap h1) (S.missing_gap h2)
  have st' : 5 + ((gaps x o).filter fun P => F₁ ∉ P ∧ F₂ ∉ P).card ≤ (gaps x o).card := by split_ifs at st <;> omega
  have i3 := inequality_three S.around S.twelve S.three
  rw [← S.q_eq] at i3
  have ord := S.order_q
  have h30 := S.order
  have H3 := S.mates_three.1
  have b4 := pairs_le_four S.around S.twelve S.three S.order
  have b2 : 2 ≤ (pairs x o (off x o)).card := by
    rw [← Finset.card_pair n]
    exact Finset.card_le_card (Finset.insert_subset_iff.2 ⟨h1, Finset.singleton_subset_iff.2 h2⟩)
  have q1 : 1 ≤ (active2 x o).card := by omega
  have M := S.M_ge q1
  have t27 : 27 ≤ table (pairs x o (off x o)).card 2 ∧ ((pairs x o (off x o)).card ≠ 4 → 29 ≤ table (pairs x o (off x o)).card 2) := by
    generalize (pairs x o (off x o)).card = b at b2 b4
    interval_cases b <;> simp [table]
  by_cases q4 : (active2 x o).card ≤ 4
  swap
  · omega
  have M := M q4
  have q2 : (active2 x o).card ≤ 2 := by by_contra k; have := M.2 (by omega); omega
  by_cases q : (active2 x o).card = 2
  · have := M.2 q.ge
    have b : (pairs x o (off x o)).card = 4 := by by_contra k; have := t27.2 k; omega
    exact S.two_active s1 s2 n q (by omega) b (by omega) (by omega)
  · obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (show (active2 x o).card = 1 by omega)
    have qc : (active2 x o).card = 1 := by rw [hz]; simp
    have hM : (doubled x o).card = (activeExtra x o z).card := by rw [S.M_eq, hz, Finset.sum_singleton]
    -- `M = 1` and all geometric misses at `F₁`, `F₂` are impossible
    have fin : (activeExtra x o z).card ≤ 1 → (∀ P ∈ geo x (off x o), F₁ ∈ P ∨ F₂ ∈ P) → False := fun m g =>
      S.rest o1 o2 n q2 (fun s hs => by rw [hz, Finset.mem_singleton] at hs; exact hs ▸ m) g fun w hw w' hw' _ _ _ _ => by
        rw [hz, Finset.mem_singleton] at hw hw'; exact hw.trans hw'.symm
    by_cases b : (pairs x o (off x o)).card = 4
    · by_cases hp : ∃ A ∈ pairs x o (off x o), z ∈ A
      · obtain ⟨A, hA, zA⟩ := hp
        exact S.in_pair H hz (by omega) (by omega) hA zA
      · push Not at hp
        have L := S.in_full hz (by omega) b hp
        have l := losses hx o
        have gs := stars (geo x (off x o)) n (A := away x F₁) (B := away x F₂)
          (fun t ht => by
            obtain ⟨a, b, -⟩ := gap_away hx h1 ht
            exact ⟨b.symm, (pair_geo hx b).2 ⟨o1, a, (mem_away.1 ht).2⟩⟩)
          (fun t ht => by
            obtain ⟨a, b, -⟩ := gap_away hx h2 ht
            exact ⟨b.symm, (pair_geo hx b).2 ⟨o2, a, (mem_away.1 ht).2⟩⟩)
        have a1 := (S.away_slim s1).1
        have a2 := (S.away_slim s2).1
        have gs' : 3 + ((geo x (off x o)).filter fun P => F₁ ∉ P ∧ F₂ ∉ P).card ≤ (geo x (off x o)).card := by split_ifs at gs <;> omega
        refine fin (by omega) fun P hP => ?_
        by_contra hc
        push Not at hc
        have := rest_pos hP hc
        omega
    · have := t27.2 b
      refine fin (by omega) fun P hP => ?_
      by_contra hc
      push Not at hc
      obtain ⟨A, B, nAB, rfl⟩ := exists_pair_of hP
      obtain ⟨a1, a2, a3, a4⟩ := (pair_geo hx nAB).1 hP
      have := rest_pos ((gap_iff hx a1 a2 nAB).2 ⟨a3, fun a ha b hb _ _ => a4 a ha b hb⟩) hc
      omega

end Setting

end OneLowPair
