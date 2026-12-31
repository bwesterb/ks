import TwoMoreLines.Private

/-!
# The count of contacts after two bases are omitted (056i, section 2; 056h, section 1)

`Cut G X Y v w`: two disjoint bases `X`, `Y` of a flat system contain all centres; `v` and `w` are their only private rays.  Then the other
bases are pairwise disjoint and have no external triangle, and `E - m(v) - m(w) + 2` pairs of them are in contact:
`Cut.extra_le`.  Both structures of this library are of this kind.  Any number of bases; no colouring is used.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwoMoreLines

open EndPrices
open SharedWinner (basesAt)
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false

/-- Two disjoint bases `X`, `Y`, each with one private ray (`v`, `w`), that contain all centres. -/
structure Cut {V : Type} [Fintype V] (G : SimpleGraph V) (X Y : Finset V) (v w : V) : Prop where
  X_base : X ∈ bases G
  Y_base : Y ∈ bases G
  disj : Disjoint X Y
  v_mem : v ∈ X
  w_mem : w ∈ Y
  v_private : ¬IsShared G v
  w_private : ¬IsShared G w
  X_shared : ∀ u ∈ X, u ≠ v → IsShared G u
  Y_shared : ∀ u ∈ Y, u ≠ w → IsShared G u
  all : ∀ u, IsShared G u → u ∈ X ∨ u ∈ Y

/-- Ordered and unordered pairs of a symmetric relation. -/
theorem two_mul_pairs {k : ℕ} (Q : Fin k → Fin k → Prop) (hs : ∀ i j, Q i j → Q j i) :
    ({p | p.1 ≠ p.2 ∧ Q p.1 p.2} : Finset (Fin k × Fin k)).card = 2 * ({p | p.1 < p.2 ∧ Q p.1 p.2} : Finset (Fin k × Fin k)).card := by
  have e : ({p | p.1 ≠ p.2 ∧ Q p.1 p.2} : Finset (Fin k × Fin k)) =
      ({p | p.1 < p.2 ∧ Q p.1 p.2} : Finset (Fin k × Fin k)) ∪
        ({p | p.1 < p.2 ∧ Q p.1 p.2} : Finset (Fin k × Fin k)).map (Equiv.prodComm _ _).toEmbedding := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map_equiv, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne h1 with h | h
      exacts [Or.inl ⟨h, h2⟩, Or.inr ⟨h, hs _ _ h2⟩]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      exacts [⟨h1.ne, h2⟩, ⟨h1.ne', hs _ _ h2⟩]
  rw [e, Finset.card_union_of_disjoint, Finset.card_map, two_mul]
  refine Finset.disjoint_left.2 fun p h1 h2 => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at h1 h2
  exact absurd h1.1 (not_lt.2 h2.1.le)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- Two disjoint bases have at most one contact. -/
theorem one_contact {G : SimpleGraph V} (hN : NoSquare G) {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) (hd : Disjoint s t)
    {a a' b b' : V} (as : a ∈ s) (as' : a' ∈ s) (bt : b ∈ t) (bt' : b' ∈ t) (h : G.Adj a b) (h' : G.Adj a' b') : a = a' ∧ b = b' := by
  have hd := Finset.disjoint_left.1 hd
  by_cases e : a = a'
  · subst e
    refine ⟨rfl, ?_⟩
    by_contra hb
    exact hd as (mem_of_two hN ht bt bt' hb h h')
  · exfalso
    by_cases e' : b = b'
    · subst e'
      exact hd (mem_of_two hN hs as as' e h.symm h'.symm) bt
    · exact hN a b' b a' (fun k => hd as (k ▸ bt')) (fun k => hd as' (k ▸ bt)) h (adj_of hs as as' e) (adj_of ht bt' bt (Ne.symm e')) h'.symm

/-- **A family of `k` pairwise disjoint bases of a system, without an external triangle**: `ContactBound k N` bounds the number of
ordered pairs in contact by `2 N`. -/
theorem family_contacts (h : IsKS x) {R : Finset (Finset V)} (hR : R ⊆ bases 𝔾) (hd : ∀ s ∈ R, ∀ t ∈ R, s ≠ t → Disjoint s t)
    (hT : ∀ s ∈ R, ∀ t ∈ R, ∀ r ∈ R, s ≠ t → s ≠ r → t ≠ r → ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ r, ¬((𝔾).Adj a b ∧ (𝔾).Adj a c ∧ (𝔾).Adj b c))
    {N : ℕ} (H : ContactBound R.card N) :
    ({p ∈ R ×ˢ R | p.1 ≠ p.2 ∧ ∃ a ∈ p.1, ∃ b ∈ p.2, (𝔾).Adj a b} : Finset (Finset V × Finset V)).card ≤ 2 * N := by
  let σ : Fin R.card ≃ R := (R.equivFin).symm
  have τ' : ∀ t : R, Nonempty (Fin 3 ≃ t.1) := fun t =>
    ⟨(t.1.equivFinOfCardEq (mem_bases.1 (hR t.2)).card_eq).symm⟩
  let τ : ∀ t : R, Fin 3 ≃ t.1 := fun t => (τ' t).some
  let f : Fin R.card → Fin 3 → V := fun i a => (τ (σ i) a).1
  have fm : ∀ i a, f i a ∈ (σ i).1 := fun i a => (τ (σ i) a).2
  have fs : ∀ i, ∀ u ∈ (σ i).1, ∃ a, f i a = u := fun i u hu => ⟨(τ (σ i)).symm ⟨u, hu⟩, by simp [f]⟩
  have sne : ∀ i j, i ≠ j → (σ i).1 ≠ (σ j).1 := fun i j hij e => hij (σ.injective (Subtype.ext e))
  have fne : ∀ i j, i ≠ j → ∀ a b, f i a ≠ f j b := fun i j hij a b e =>
    Finset.disjoint_left.1 (hd _ (σ i).2 _ (σ j).2 (sne i j hij)) (fm i a) (e ▸ fm j b)
  have hD : DisjointBases fun i a => x (f i a) := by
    refine ⟨fun i a => h.ne_zero _, fun i a b hab => ?_, fun i j hij a b r => h.not_parallel _ _ (fne i j hij a b) r, ?_⟩
    · exact (adj_of (hR (σ i).2) (fm i a) (fm i b) fun e => hab ((τ (σ i)).injective (Subtype.ext e))).2
    · rintro i j l hij hil hjl a b c ⟨h1, h2, h3⟩
      exact hT _ (σ i).2 _ (σ j).2 _ (σ l).2 (sne _ _ hij) (sne _ _ hil) (sne _ _ hjl) _ (fm i a) _ (fm j b) _ (fm l c)
        ⟨⟨fne _ _ hij _ _, h1⟩, ⟨fne _ _ hil _ _, h2⟩, ⟨fne _ _ hjl _ _, h3⟩⟩
  have h1 := H _ hD
  unfold contacts at h1
  have h2 := two_mul_pairs (fun i j : Fin R.card => ∃ a b, ⟪x (f i a), x (f j b)⟫_ℝ = 0)
    fun i j ⟨a, b, k⟩ => ⟨b, a, by rwa [real_inner_comm]⟩
  have h3 := h2.le.trans (Nat.mul_le_mul_left 2 (le_trans (le_of_eq (by congr)) h1))
  refine le_trans ?_ h3
  refine Finset.card_le_card_of_surjOn (fun p => ((σ p.1).1, (σ p.2).1)) ?_
  rintro ⟨s, t⟩ hst
  obtain ⟨hst, hne, a, ha, b, hb, hab⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hst)
  obtain ⟨hs, ht⟩ := Finset.mem_product.1 hst
  obtain ⟨i, hi⟩ := σ.surjective ⟨s, hs⟩
  obtain ⟨j, hj⟩ := σ.surjective ⟨t, ht⟩
  have ei : (σ i).1 = s := by rw [hi]
  have ej : (σ j).1 = t := by rw [hj]
  obtain ⟨a', ha'⟩ := fs i a (ei ▸ ha)
  obtain ⟨b', hb'⟩ := fs j b (ej ▸ hb)
  refine ⟨(i, j), ?_, by simp [ei, ej]⟩
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun e => hne (by rw [← ei, ← ej, e]), a', b', by rw [ha', hb']; exact hab.2⟩

namespace Cut

variable {G : SimpleGraph V} {X Y : Finset V} {v w : V}

theorem ne (C : Cut G X Y v w) : v ≠ w := fun e => Finset.disjoint_left.1 C.disj C.v_mem (e ▸ C.w_mem)
theorem XY (C : Cut G X Y v w) : X ≠ Y := fun e => Finset.disjoint_left.1 C.disj C.v_mem (e ▸ C.v_mem)

theorem symm (C : Cut G X Y v w) : Cut G Y X w v :=
  ⟨C.Y_base, C.X_base, C.disj.symm, C.w_mem, C.v_mem, C.w_private, C.v_private, C.Y_shared, C.X_shared, fun u h => (C.all u h).symm⟩

/-- The bases that remain. -/
noncomputable def rest (_ : Cut G X Y v w) : Finset (Finset V) := ((bases G).erase X).erase Y

theorem mem_rest (C : Cut G X Y v w) {t : Finset V} : t ∈ C.rest ↔ t ≠ Y ∧ t ≠ X ∧ t ∈ bases G := by simp [rest]

theorem card_rest (C : Cut G X Y v w) : C.rest.card + 2 = (bases G).card := by
  have h1 := Finset.card_erase_add_one C.X_base
  have h2 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨C.XY.symm, C.Y_base⟩)
  unfold rest; omega

/-- **The remaining bases are pairwise disjoint.** -/
theorem disjoint_rest (C : Cut G X Y v w) (hf : Flat G) : ∀ s ∈ C.rest, ∀ t ∈ C.rest, s ≠ t → Disjoint s t := by
  intro s hs t ht hst
  refine Finset.disjoint_left.2 fun u us ut => ?_
  rw [C.mem_rest] at hs ht
  have hsh : IsShared G u := by
    show 2 ≤ (basesAt (bases G) u).card
    exact Finset.one_lt_card.2 ⟨s, mem_basesAt.2 ⟨hs.2.2, us⟩, t, mem_basesAt.2 ⟨ht.2.2, ut⟩, hst⟩
  have h2 : (basesAt (bases G) u).card ≤ 2 := by have := hf u; unfold numBases at this; omega
  have key : ∀ Z ∈ bases G, u ∈ Z → s ≠ Z → t ≠ Z → False := fun Z hZ uZ sZ tZ => by
    have : ({s, t, Z} : Finset (Finset V)) ⊆ basesAt (bases G) u := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      exacts [mem_basesAt.2 ⟨hs.2.2, us⟩, mem_basesAt.2 ⟨ht.2.2, ut⟩, mem_basesAt.2 ⟨hZ, uZ⟩]
    have := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨s, t, Z, hst, sZ, tZ, rfl⟩] at this
    omega
  rcases C.all u hsh with h | h
  · exact key X C.X_base h hs.2.1 ht.2.1
  · exact key Y C.Y_base h hs.1 ht.1

/-- The private rays of the omitted bases are gone. -/
theorem not_mem_rest (C : Cut G X Y v w) (hf : Flat G) {t : Finset V} (ht : t ∈ C.rest) : v ∉ t ∧ w ∉ t := by
  rw [C.mem_rest] at ht
  have n : ∀ u, ¬IsShared G u → numBases G u = 1 := fun u hu => by rw [numBases_eq hf, ite_eq_right hu]
  exact ⟨fun h => ht.2.1 (base_eq (n v C.v_private) ht.2.2 C.X_base h C.v_mem),
    fun h => ht.1 (base_eq (n w C.w_private) ht.2.2 C.Y_base h C.w_mem)⟩

/-- **They have no external triangle.** -/
theorem noTriangle_rest (C : Cut G X Y v w) (hf : Flat G) : ∀ s ∈ C.rest, ∀ t ∈ C.rest, ∀ r ∈ C.rest, s ≠ t → s ≠ r → t ≠ r →
    ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ r, ¬(G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  rintro s hs t ht r hr hst hsr htr a ha b hb c hc ⟨ab, ac, bc⟩
  have hB := base_of ab ac bc
  have hd := C.disjoint_rest hf
  have key : ∀ u ∈ ({a, b, c} : Finset V), u ≠ v ∧ u ≠ w := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨fun e => (C.not_mem_rest hf hs).1 (e ▸ ha), fun e => (C.not_mem_rest hf hs).2 (e ▸ ha)⟩
    · exact ⟨fun e => (C.not_mem_rest hf ht).1 (e ▸ hb), fun e => (C.not_mem_rest hf ht).2 (e ▸ hb)⟩
    · exact ⟨fun e => (C.not_mem_rest hf hr).1 (e ▸ hc), fun e => (C.not_mem_rest hf hr).2 (e ▸ hc)⟩
  by_cases hX : ({a, b, c} : Finset V) = X
  · exact (key v (hX ▸ C.v_mem)).1 rfl
  by_cases hY : ({a, b, c} : Finset V) = Y
  · exact (key w (hY ▸ C.w_mem)).2 rfl
  have hm := C.mem_rest.2 ⟨hY, hX, hB⟩
  have e1 : ({a, b, c} : Finset V) = s := by
    by_contra hn; exact Finset.disjoint_left.1 (hd _ hm _ hs hn) (by simp) ha
  have e2 : ({a, b, c} : Finset V) = t := by
    by_contra hn; exact Finset.disjoint_left.1 (hd _ hm _ ht hn) (by simp) hb
  exact hst (e1.symm.trans e2)

/-- Every other ray lies in a remaining base. -/
theorem exists_rest (C : Cut G X Y v w) (hf : Flat G) {u : V} (h1 : u ≠ v) (h2 : u ≠ w) : ∃ t ∈ C.rest, u ∈ t := by
  have key : ∀ Z Z', Disjoint Z Z' → Z ∈ bases G → u ∈ Z → IsShared G u → ∃ t ∈ bases G, t ≠ Z ∧ t ≠ Z' ∧ u ∈ t := fun Z Z' hd hZ uZ hs => by
    obtain ⟨t, ht, hne⟩ := Finset.exists_mem_ne (show 1 < (basesAt (bases G) u).card from hs) Z
    rw [mem_basesAt] at ht
    exact ⟨t, ht.1, hne, fun e => Finset.disjoint_left.1 hd uZ (e ▸ ht.2), ht.2⟩
  by_cases uX : u ∈ X
  · obtain ⟨t, a, b, c, d⟩ := key X Y C.disj C.X_base uX (C.X_shared u uX h1)
    exact ⟨t, C.mem_rest.2 ⟨c, b, a⟩, d⟩
  by_cases uY : u ∈ Y
  · obtain ⟨t, a, b, c, d⟩ := key Y X C.disj.symm C.Y_base uY (C.Y_shared u uY h2)
    exact ⟨t, C.mem_rest.2 ⟨b, c, a⟩, d⟩
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < (basesAt (bases G) u).card by have := hf u; unfold numBases at this; omega)
  rw [mem_basesAt] at ht
  exact ⟨t, C.mem_rest.2 ⟨fun e => uY (e ▸ ht.2), fun e => uX (e ▸ ht.2), ht.1⟩, ht.2⟩

/-- The two centres of an omitted base. -/
theorem centres (C : Cut G X Y v w) : ∃ a b, a ≠ b ∧ X = {v, a, b} ∧ a ≠ v ∧ b ≠ v := by
  obtain ⟨a, b, va, vb, ab, e⟩ := tri_mem (mem_bases.1 C.X_base) C.v_mem
  exact ⟨a, b, ab.ne, e, va.ne', vb.ne'⟩

/-- **The count**: twice `E + 2` is at most the number of ordered pairs of remaining bases in contact plus twice the extra pairs
at the two private rays. -/
theorem count (C : Cut G X Y v w) (hf : Flat G) (hN : NoSquare G) :
    2 * (numExtra G + 2) ≤ ({p ∈ C.rest ×ˢ C.rest | p.1 ≠ p.2 ∧ ∃ a ∈ p.1, ∃ b ∈ p.2, G.Adj a b} : Finset (Finset V × Finset V)).card
      + 2 * (mm G v + mm G w) := by
  have hd := C.disjoint_rest hf
  -- the right angles between two remaining bases, as ordered pairs
  let O : Finset (V × V) := {p | G.Adj p.1 p.2 ∧ (p.1 ≠ v ∧ p.1 ≠ w) ∧ (p.2 ≠ v ∧ p.2 ≠ w) ∧ ∀ t ∈ C.rest, p.1 ∈ t → p.2 ∉ t}
  have hO : O.card ≤ ({p ∈ C.rest ×ˢ C.rest | p.1 ≠ p.2 ∧ ∃ a ∈ p.1, ∃ b ∈ p.2, G.Adj a b} : Finset (Finset V × Finset V)).card := by
    have hβ : ∀ u, ∃ t, u ≠ v ∧ u ≠ w → t ∈ C.rest ∧ u ∈ t := fun u => by
      by_cases k : u ≠ v ∧ u ≠ w
      · obtain ⟨t, a, b⟩ := C.exists_rest hf k.1 k.2; exact ⟨t, fun _ => ⟨a, b⟩⟩
      · exact ⟨∅, fun q => absurd q k⟩
    choose β hβ using hβ
    refine Finset.card_le_card_of_injOn (fun p => (β p.1, β p.2)) ?_ ?_
    · rintro ⟨a, b⟩ hp
      obtain ⟨-, ab, ha, hb, hn⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      have h1 := hβ a ha
      have h2 := hβ b hb
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1.1, h2.1⟩,
        fun e => hn _ h1.1 h1.2 (by simp only at e; rw [e]; exact h2.2), a, h1.2, b, h2.2, ab⟩)
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' e
      obtain ⟨-, ab, ha, hb, hn⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      obtain ⟨-, ab', ha', hb', hn'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp')
      simp only [Prod.mk.injEq] at e
      have h1 := hβ a ha
      have h2 := hβ b hb
      have h1' := hβ a' ha'
      have h2' := hβ b' hb'
      have hne : β a ≠ β b := fun e => hn _ h1.1 h1.2 (by simp only; rw [e]; exact h2.2)
      obtain ⟨r1, r2⟩ := one_contact hN (C.mem_rest.1 h1.1).2.2 (C.mem_rest.1 h2.1).2.2 (hd _ h1.1 _ h2.1 hne) h1.2 (e.1 ▸ h1'.2)
        h2.2 (e.2 ▸ h2'.2) ab ab'
      rw [r1, r2]
  -- the extra pairs, as ordered pairs
  let Q : Finset (V × V) := {p | Partner G p.1 p.2}
  have hQ : Q.card = 2 * numExtra G := by
    rw [← sum_mm, Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.card_bij' (fun p _ => p.2) (fun b _ => (a, b)) ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ h; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨h1, rfl⟩ := h; simpa [partners] using h1
    · intro b h; simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and] at h; simp [Q, h]
    · rintro ⟨p, q⟩ h; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨h1, rfl⟩ := h; rfl
    · intros; rfl
  obtain ⟨a, b, ab, eX, av, bv⟩ := C.centres
  obtain ⟨c, d, cd, eY, cw, dw⟩ := C.symm.centres
  have dXY := Finset.disjoint_left.1 C.disj
  have aX : a ∈ X := by simp [eX]
  have bX : b ∈ X := by simp [eX]
  have cY : c ∈ Y := by simp [eY]
  have dY : d ∈ Y := by simp [eY]
  -- the four ordered pairs of centres
  let D : Finset (V × V) := {(a, b), (b, a), (c, d), (d, c)}
  have hD : D.card = 4 := by
    have ac : a ≠ c := fun e => dXY aX (e ▸ cY)
    have ad : a ≠ d := fun e => dXY aX (e ▸ dY)
    have bc : b ≠ c := fun e => dXY bX (e ▸ cY)
    have bd : b ≠ d := fun e => dXY bX (e ▸ dY)
    simp [D, Finset.card_insert_of_notMem, ab, ac, ad, bc, bd, cd]
  have hDin : ∀ p ∈ D, (∃ Z ∈ bases G, p.1 ∈ Z ∧ p.2 ∈ Z ∧ (Z = X ∨ Z = Y)) ∧ p.1 ≠ p.2 ∧ (p.1 ≠ v ∧ p.1 ≠ w) ∧ (p.2 ≠ v ∧ p.2 ≠ w) := by
    have aw : a ≠ w := fun e => dXY aX (e ▸ C.w_mem)
    have bw : b ≠ w := fun e => dXY bX (e ▸ C.w_mem)
    have cv : c ≠ v := fun e => dXY C.v_mem (e ▸ cY)
    have dv : d ≠ v := fun e => dXY C.v_mem (e ▸ dY)
    intro p hp
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨⟨X, C.X_base, aX, bX, Or.inl rfl⟩, ab, ⟨av, aw⟩, bv, bw⟩
    · exact ⟨⟨X, C.X_base, bX, aX, Or.inl rfl⟩, ab.symm, ⟨bv, bw⟩, av, aw⟩
    · exact ⟨⟨Y, C.Y_base, cY, dY, Or.inr rfl⟩, cd, ⟨cv, cw⟩, dv, dw⟩
    · exact ⟨⟨Y, C.Y_base, dY, cY, Or.inr rfl⟩, cd.symm, ⟨dv, dw⟩, cv, cw⟩
  have hDQ : Disjoint D Q := by
    refine Finset.disjoint_left.2 fun p hp hq => ?_
    obtain ⟨⟨Z, hZ, h1, h2, -⟩, -⟩ := hDin p hp
    exact (partner_iff.1 (Finset.mem_filter.1 hq).2).2 ⟨Z, hZ, h1, h2⟩
  let M : V → Finset (V × V) := fun u => (partners G u).image (fun z => (u, z)) ∪ (partners G u).image fun z => (z, u)
  have hM : ∀ u, (M u).card ≤ 2 * mm G u := fun u => by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := partners G u) (f := fun z => (u, z))
    have h2 := Finset.card_image_le (s := partners G u) (f := fun z => (z, u))
    unfold mm; omega
  have hsub : D ∪ Q ⊆ O ∪ (M v ∪ M w) := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨⟨Z, hZ, h1, h2, hZ'⟩, h3, h4, h5⟩ := hDin p hp
      refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, adj_of hZ h1 h2 h3, h4, h5, fun t ht t1 t2 => ?_⟩)
      have ht := C.mem_rest.1 ht
      have := base_unique hN ht.2.2 hZ h3 t1 t2 h1 h2
      rcases hZ' with e | e
      · exact ht.2.1 (this.trans e)
      · exact ht.1 (this.trans e)
    · have hq := (Finset.mem_filter.1 hp).2
      have mem : ∀ u, p.1 = u ∨ p.2 = u → p ∈ M u := by
        rintro u (rfl | rfl)
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨p.2, by simpa [partners] using hq, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨p.1, by simpa [partners] using partner_symm hq, rfl⟩)
      by_cases k1 : p.1 = v ∨ p.2 = v
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem v k1))
      by_cases k2 : p.1 = w ∨ p.2 = w
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (mem w k2))
      push Not at k1 k2
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq.1, ⟨k1.1, k2.1⟩, ⟨k1.2, k2.2⟩, fun t ht t1 t2 =>
        (partner_iff.1 hq).2 ⟨t, (C.mem_rest.1 ht).2.2, t1, t2⟩⟩)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hDQ, hD, hQ] at h1
  have h2 := (h1.trans (Finset.card_union_le _ _)).trans (Nat.add_le_add hO (Finset.card_union_le _ _))
  have := hM v
  have := hM w
  omega

/-- **`E + 2 ≤ N + m(v) + m(w)`**, if `N` bounds the contacts of `T - 2` disjoint bases without an external triangle. -/
theorem extra_le (h : IsKS x) (hf : Flat 𝔾) (C : Cut 𝔾 X Y v w) {k N : ℕ} (hk : (bases 𝔾).card = k + 2) (H : ContactBound k N) :
    numExtra 𝔾 + 2 ≤ N + mm 𝔾 v + mm 𝔾 w := by
  have h1 := C.count hf (noSquare_of h.embedding)
  have hc : C.rest.card = k := by have := C.card_rest; omega
  have h2 := family_contacts h (fun t ht => (C.mem_rest.1 ht).2.2) (C.disjoint_rest hf) (C.noTriangle_rest hf) (hc ▸ H)
  omega

end Cut

end TwoMoreLines
