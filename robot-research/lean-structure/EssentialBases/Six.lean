import EssentialBases.Systems
import SixResidual.Profiles

/-!
# Exactly six remaining bases (math-model 056d, sections 1 to 4)

* `contact_of_essential`: if the requirement at a base is essential, some remaining base has a ray in every coordinate plane.
* `kinds_six`: six remaining bases and the three contacts leave two possibilities: six side bases, one for each label and
  sign, or three triples and three side bases, with one octant `C` present in all triples and absent in all side bases.
* `rays_of_system`: all rays of the remaining bases are rays of one of the two systems, up to a permutation and reflections.
* `classification_of_search`: the system is contained in `x` and its needed bases are listed.
-/

open scoped InnerProductSpace
open SixResidual Cutting
open TriangleRules hiding sg sg_sq sg_ne
open TwelveInterior hiding pos

namespace EssentialBases

section
variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- **Section 1.**  `p` lists the three rays of `b`, and `e i` is on the line of `p i`. -/
theorem contact_of_essential (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) {e : Fin 3 → E}
    (he : Orthonormal ℝ e) {b : Finset V} (hb : Essential x T b) {p : Fin 3 → V} (hp : ∀ i, p i ∈ b)
    (hpe : ∀ i, OnLine x (e i) (p i)) (i : Fin 3) : Contact x T e i := by
  obtain ⟨c, hc, hit⟩ := hb
  have axp : ∀ i, Ax i (coords e (x (p i))) := fun i => ax_of_onLine he (hx.ne_zero _) (hpe i)
  have dt : ∀ {v w : V}, ⟪x v, x w⟫_ℝ = 0 ↔ dot (coords e (x v)) (coords e (x w)) = 0 := by
    intro v w; rw [inner_eq_dot he]
  -- the frame is 0
  have zero : ∀ j, p j ∉ c := by
    obtain ⟨t, ht, miss⟩ := hK c hc
    have : t = b := by
      by_contra h; obtain ⟨v, hv, hvc⟩ := hit t ht h; exact miss v hv hvc
    exact fun j => miss _ (this ▸ hp j)
  -- switch the axis `i`
  obtain ⟨t, ht, miss⟩ := hK {v | (v ∈ c ∧ ⟪x (p i), x v⟫_ℝ ≠ 0) ∨ v = p i} (by
    rintro v (⟨hv, hv'⟩ | rfl) w (⟨hw, hw'⟩ | rfl) hvw
    · exact hc v hv w hw hvw
    · rwa [real_inner_comm]
    · exact hw'
    · exact absurd rfl hvw)
  have hit' : p i ∉ t := fun h => miss _ h (Or.inr rfl)
  obtain ⟨-, t0, tor⟩ := hT t ht
  obtain ⟨u, hu, huc⟩ := hit t ht (by rintro rfl; exact hit' (hp i))
  have hui : ⟪x (p i), x u⟫_ℝ = 0 := by by_contra h; exact miss u hu (Or.inl ⟨huc, h⟩)
  have ui : coords e (x u) i = 0 := (axp i).zero (dt.1 hui)
  refine ⟨t, mem_residual.2 ⟨ht, fun v hv j hj => ?_⟩, u, hu, ui⟩
  obtain rfl : v = p j := onLine_unique hx hj (hpe j)
  have hji : j ≠ i := by rintro rfl; exact hit' hv
  have huv : p j ≠ u := by rintro rfl; exact zero j huc
  have uj : coords e (x u) j = 0 := (axp j).zero (dt.1 (tor _ hv u hu huv))
  obtain ⟨k, all⟩ := (by decide : ∀ i j : Fin 3, j ≠ i → ∃ k : Fin 3, ∀ l, l ≠ k → l = i ∨ l = j) i j hji
  have h4 : ∀ l, l ≠ k → coords e (x u) l = 0 := fun l hl => by rcases all l hl with rfl | rfl <;> assumption
  have : Ax k (coords e (x u)) := ⟨fun h => coords_ne he (t0 u hu) (_root_.funext fun l => by
    by_cases hl : l = k
    · subst hl; exact h
    · exact h4 l hl), h4⟩
  exact zero k (onLine_unique hx (onLine_of_ax he this) (hpe k) ▸ huc)

end

/-! ### The kinds of the six -/

section Kinds
variable {κ : Type*} [Fintype κ] {c : κ → Fin 3 → Vec} {w : κ → Fin 4 ⊕ (Fin 3 × Bool)}

open Finset in
lemma kinds_cover (h6 : Fintype.card κ = 6) (S : Finset (Fin 4 ⊕ (Fin 3 × Bool))) (hS : S.card = 6)
    (h : ∀ s ∈ S, ∃ k, w k = s) (k : κ) : w k ∈ S := by
  classical
  have h1 : S ⊆ univ.image w := fun s hs => by obtain ⟨k, hk⟩ := h s hs; exact mem_image.2 ⟨k, mem_univ _, hk⟩
  have h2 : S = univ.image w := eq_of_subset_of_card_le h1 (by rw [hS, ← h6]; exact card_image_le)
  rw [h2]; exact mem_image_of_mem _ (mem_univ _)

/-- **Six bases with the three contacts**: the two possibilities of sections 1 and 2. -/
theorem kinds_six (h6 : Fintype.card κ = 6) (hw : ∀ k, HasKind (c k) (w k)) (hn : ¬Selectable c)
    (hc : ∀ i, ∃ k b, w k = .inr (i, b)) :
    ((∀ p, ∃ k, w k = .inr p) ∧ ∀ k, ∃ p, w k = .inr p) ∨
      ∃ C, (∀ m, m ≠ C → ∃ k, w k = .inl m) ∧ (∀ a, ∃ k, w k = .inr (a, !pos C a)) ∧
        ∀ k, (∃ m, m ≠ C ∧ w k = .inl m) ∨ ∃ a, w k = .inr (a, !pos C a) := by
  classical
  have hb := blockers hw hn
  have h1 := side_count hb
  dsimp only at h1
  -- three labels
  have h3 : 3 ≤ (Finset.univ.filter fun k => (w k).isRight).card := by
    choose k b hk using hc
    have inj : Function.Injective k := fun i j h => by
      have := (hk i).symm.trans (h ▸ hk j); exact congrArg Prod.fst (Sum.inr_injective this)
    have := Finset.card_le_card (s := Finset.univ.image k) (t := Finset.univ.filter fun k => (w k).isRight)
      (fun z hz => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz; simp [hk])
    rwa [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at this
  set M := Finset.univ.filter fun m => ∃ k, w k = .inl m with hM
  rw [h6] at h1
  have h4 : M.card = 3 ∨ (Finset.univ.filter fun k => (w k).isLeft).card = 0 := by omega
  rcases h4 with h4 | h4
  · right
    obtain ⟨C, hC⟩ : ∃ C, Mᶜ = {C} := Finset.card_eq_one.1 (by rw [Finset.card_compl, h4]; rfl)
    have hC' : ∀ m, m ∉ M ↔ m = C := fun m => by rw [← Finset.mem_compl, hC, Finset.mem_singleton]
    have a1 : ∀ m, m ≠ C → ∃ k, w k = .inl m := fun m hm => by
      have : m ∈ M := by by_contra h; exact hm ((hC' m).1 h)
      exact (Finset.mem_filter.1 this).2
    have a2 : ∀ a, ∃ k, w k = .inr (a, !pos C a) := fun a => (hb C a).resolve_left fun h =>
      (hC' C).2 rfl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    refine ⟨C, a1, a2, fun k => ?_⟩
    have := kinds_cover h6 ((Finset.univ.filter (· ≠ C)).image Sum.inl ∪ Finset.univ.image fun a => .inr (a, !pos C a))
      (by clear * -; revert C; decide +kernel) (by
        intro s hs
        rcases Finset.mem_union.1 hs with hs | hs
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hs; exact a1 m (Finset.mem_filter.1 hm).2
        · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs; exact a2 a) k
    rcases Finset.mem_union.1 this with hs | hs
    · obtain ⟨m, hm, e⟩ := Finset.mem_image.1 hs; exact Or.inl ⟨m, (Finset.mem_filter.1 hm).2, e.symm⟩
    · obtain ⟨a, -, e⟩ := Finset.mem_image.1 hs; exact Or.inr ⟨a, e.symm⟩
  · left
    have no : ∀ k, (w k).isLeft = false := fun k => by
      by_contra h
      have : k ∈ Finset.univ.filter fun k => (w k).isLeft := by simpa using h
      rw [Finset.card_eq_zero.1 h4] at this; simp at this
    refine ⟨fun ⟨a, b⟩ => ?_, fun k => ?_⟩
    · obtain ⟨C, hC⟩ : ∃ C, (!pos C a) = b := by clear * -; revert a b; decide
      rcases hb C a with ⟨k, hk⟩ | h
      · have := no k; rw [hk] at this; simp at this
      · rwa [hC] at h
    · have := no k
      rcases h : w k with m | p
      · rw [h] at this; simp at this
      · exact ⟨p, rfl⟩

/-- If `A` lists members of `t`, it lists all. -/
lemma all_of {A t : Fin 3 → Vec} (hA : Orth A) (h0 : ∀ j, A j ≠ 0) (h : ∀ j, ∃ j', A j = t j') :
    ∀ j', ∃ j, t j' = A j := by
  choose f hf using h
  have inj : Function.Injective f := fun i j hij => by
    by_contra hne
    have := hA i j hne
    rw [hf j, ← hij, ← hf i] at this
    refine h0 i ?_
    have e : A i 0 * A i 0 + A i 1 * A i 1 + A i 2 * A i 2 = 0 := this
    have z : ∀ l, A i l = 0 := by
      have a := mul_self_nonneg (A i 0); have b := mul_self_nonneg (A i 1); have c := mul_self_nonneg (A i 2)
      intro l; fin_cases l <;> exact mul_self_eq_zero.1 (by simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)
    exact _root_.funext z
  intro j'
  obtain ⟨j, rfl⟩ := Finite.injective_iff_surjective.1 inj j'
  exact ⟨j, (hf j).symm⟩

lemma edge_ne {i : Fin 3} {p q : Fin 4} {A : Fin 3 → Vec} (h : Edge i p q A) (j : Fin 3) : A j ≠ 0 := by
  intro e
  fin_cases j
  · exact h.2.1.ne 0 (by simpa using congrFun e 0)
  · exact h.2.2.1.ne 0 (by simpa using congrFun e 0)
  · obtain ⟨l, hl⟩ := exists_ne i
    exact h.2.2.2.2 l hl (by simpa using congrFun e l)

lemma word_ne {p q r : Fin 4} {A : Fin 3 → Vec} (h : Word p q r A) (j : Fin 3) : A j ≠ 0 := by
  intro e
  fin_cases j
  · exact h.2.1.ne 0 (by simpa using congrFun e 0)
  · exact h.2.2.1.ne 0 (by simpa using congrFun e 0)
  · exact h.2.2.2.ne 0 (by simpa using congrFun e 0)

/-- Put the rays of a side base in order. -/
lemma edge_of {i : Fin 3} {b : Bool} {t : Fin 3 → Vec} (h : IsSide i b t) {p q : Fin 4} (hpq : p ≠ q)
    (hp : pos p i = b) (hq : pos q i = b) : ∃ A, Edge i p q A ∧ (∀ j, ∃ j', A j = t j') ∧ ∀ j', ∃ j, t j' = A j := by
  obtain ⟨ho, ⟨l, hl⟩, h2⟩ := h
  obtain ⟨j, hj⟩ := h2 p hp
  obtain ⟨k, hk⟩ := h2 q hq
  have jk : j ≠ k := by rintro rfl; exact hpq (hj.unique hk)
  have lj : l ≠ j := by rintro rfl; exact hj.ne i hl.1
  have lk : l ≠ k := by rintro rfl; exact hk.ne i hl.1
  have E : Edge i p q ![t j, t k, t l] := by
    refine ⟨?_, hj, hk, hl.1, hl.2⟩
    intro a a' ha
    fin_cases a <;> fin_cases a' <;> first
      | exact absurd rfl ha
      | exact ho _ _ jk
      | exact ho _ _ jk.symm
      | exact ho _ _ lj
      | exact ho _ _ lj.symm
      | exact ho _ _ lk
      | exact ho _ _ lk.symm
  have S : ∀ a : Fin 3, ∃ j', (![t j, t k, t l] : Fin 3 → Vec) a = t j' := fun a => by
    fin_cases a
    exacts [⟨j, rfl⟩, ⟨k, rfl⟩, ⟨l, rfl⟩]
  exact ⟨_, E, S, all_of E.1 (edge_ne E) S⟩

lemma side_flip {C : Fin 4} {a : Fin 3} {t : Fin 3 → Vec} (h : IsSide a (!pos C a) t) :
    IsSide a false fun j i => sg C i * t j i := by
  have mv := move_flip C
  refine ⟨mv.orth h.1, ?_, fun q hq => ?_⟩
  · obtain ⟨j, h1, h2⟩ := h.2.1
    exact ⟨j, by simp [h1], fun l hl => mul_ne_zero (sg_ne _ _) (h2 l hl)⟩
  · obtain ⟨r, rfl, hr⟩ : ∃ r, xr C r = q ∧ pos r a = !pos C a := by clear h mv; revert q C a; decide
    obtain ⟨j, hj⟩ := h.2.2 r hr
    exact ⟨j, mv.oct _ _ hj⟩

/-- **Sections 2 and 3 from the search**: all rays of the six bases are rays of one of the two systems. -/
theorem rays_of_system (H : EqualitySearch) (h6 : Fintype.card κ = 6) (hw : ∀ k, HasKind (c k) (w k)) (hn : ¬Selectable c)
    (hc : ∀ i, ∃ k b, w k = .inr (i, b)) :
    (∀ k j, IsRayOf peresVec (c k j)) ∨
      ∃ (π : Equiv.Perm (Fin 3)) (σ : Fin 3 → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) ∧
        ∀ k j, IsRayOf (fun v => move π σ (cubicVec v)) (c k j) := by
  have hk : ∀ {k s}, w k = s → HasKind (c k) s := fun {k s} h => h ▸ hw k
  rcases kinds_six h6 hw hn hc with ⟨h1, h2⟩ | ⟨C, h1, h2, h3⟩
  · left
    obtain ⟨k0, k0'⟩ := h1 (0, true)
    obtain ⟨k1, k1'⟩ := h1 (0, false)
    obtain ⟨k2, k2'⟩ := h1 (1, true)
    obtain ⟨k3, k3'⟩ := h1 (1, false)
    obtain ⟨k4, k4'⟩ := h1 (2, true)
    obtain ⟨k5, k5'⟩ := h1 (2, false)
    have inj : Function.Injective w := by
      classical
      have : Function.Bijective fun k => Classical.choose (h2 k) := by
        rw [Fintype.bijective_iff_surjective_and_card]
        refine ⟨fun p => ?_, by rw [h6]; rfl⟩
        obtain ⟨k, hk⟩ := h1 p
        exact ⟨k, Sum.inr_injective ((Classical.choose_spec (h2 k)).symm.trans hk)⟩
      intro k l e
      refine this.1 (Sum.inr_injective (α := Fin 4) ?_)
      rw [← Classical.choose_spec (h2 k), ← Classical.choose_spec (h2 l), e]
    obtain ⟨A, hA, A1, A2⟩ := edge_of (hk k0') (p := 0) (q := 1) (by decide) (by decide) (by decide)
    obtain ⟨B, hB, B1, B2⟩ := edge_of (hk k1') (p := 2) (q := 3) (by decide) (by decide) (by decide)
    obtain ⟨D, hD, D1, D2⟩ := edge_of (hk k2') (p := 0) (q := 2) (by decide) (by decide) (by decide)
    obtain ⟨F, hF, F1, F2⟩ := edge_of (hk k3') (p := 1) (q := 3) (by decide) (by decide) (by decide)
    obtain ⟨G, hG, G1, G2⟩ := edge_of (hk k4') (p := 0) (q := 3) (by decide) (by decide) (by decide)
    obtain ⟨K, hK, K1, K2⟩ := edge_of (hk k5') (p := 1) (q := 2) (by decide) (by decide) (by decide)
    have all : ∀ k, k = k0 ∨ k = k1 ∨ k = k2 ∨ k = k3 ∨ k = k4 ∨ k = k5 := fun k => by
      obtain ⟨⟨a, b⟩, hp⟩ := h2 k
      have go : ∀ {l}, w l = .inr (a, b) → k = l := fun h => inj (hp.trans h.symm)
      fin_cases a <;> cases b
      exacts [Or.inr (Or.inl (go k1')), Or.inl (go k0'), Or.inr (Or.inr (Or.inr (Or.inl (go k3')))),
        Or.inr (Or.inr (Or.inl (go k2'))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (go k5'))))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (go k4')))))]
    have R := H.2 A B D F G K hA hB hD hF hG hK fun hs => hn (Selectable.pull (move_flip 0) (fun k => by
      have z : ∀ u : Vec, (fun i => sg 0 i * u i) = u := fun u => by ext i; fin_cases i <;> simp [sg]
      simp only [z]
      rcases all k with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, A1⟩, ⟨1, B1⟩, ⟨2, D1⟩, ⟨3, F1⟩, ⟨4, G1⟩, ⟨5, K1⟩]) hs)
    intro k j
    have fin : ∀ {t A : Fin 3 → Vec} (l : Fin 6), (∀ j', ∃ j, t j' = A j) → (∀ j, IsRayOf peresVec (A j)) →
        IsRayOf peresVec (t j) := fun {t A} _ h h' => by obtain ⟨i, hi⟩ := h j; rw [hi]; exact h' i
    rcases all k with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [fin 0 A2 (R 0), fin 1 B2 (R 1), fin 2 D2 (R 2), fin 3 F2 (R 3), fin 4 G2 (R 4), fin 5 K2 (R 5)]
  · right
    have mv := move_flip C
    have x0 : ∀ m : Fin 4, m ≠ 0 → ∃ n, n ≠ C ∧ xr C n = m := by clear * -; revert C; decide
    obtain ⟨m3, n3, e3⟩ := x0 3 (by decide)
    obtain ⟨m2, n2, e2⟩ := x0 2 (by decide)
    obtain ⟨m1, n1, e1⟩ := x0 1 (by decide)
    obtain ⟨k0, k0'⟩ := h1 m3 n3
    obtain ⟨k1, k1'⟩ := h1 m2 n2
    obtain ⟨k2, k2'⟩ := h1 m1 n1
    obtain ⟨k3, k3'⟩ := h2 0
    obtain ⟨k4, k4'⟩ := h2 1
    obtain ⟨k5, k5'⟩ := h2 2
    have t0 := mv.triple (hk k0'); rw [e3] at t0
    have t1 := mv.triple (hk k1'); rw [e2] at t1
    have t2 := mv.triple (hk k2'); rw [e1] at t2
    obtain ⟨A, hA, A1⟩ := word_of t0 (p := 0) (q := 1) (r := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨B, hB, B1⟩ := word_of t1 (p := 0) (q := 1) (r := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨D, hD, D1⟩ := word_of t2 (p := 0) (q := 2) (r := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have A2 := all_of hA.1 (word_ne hA) A1
    have B2 := all_of hB.1 (word_ne hB) B1
    have D2 := all_of hD.1 (word_ne hD) D1
    obtain ⟨F, hF, F1, F2⟩ := edge_of (side_flip (hk k3')) (p := 2) (q := 3) (by decide) (by decide) (by decide)
    obtain ⟨G, hG, G1, G2⟩ := edge_of (side_flip (hk k4')) (p := 1) (q := 3) (by decide) (by decide) (by decide)
    obtain ⟨K, hK, K1, K2⟩ := edge_of (side_flip (hk k5')) (p := 1) (q := 2) (by decide) (by decide) (by decide)
    have inj : Function.Injective w := by
      classical
      let S : Finset (Fin 4 ⊕ (Fin 3 × Bool)) :=
        (Finset.univ.filter (· ≠ C)).image Sum.inl ∪ Finset.univ.image fun a => .inr (a, !pos C a)
      have hS : S.card = 6 := by clear * -; revert C; decide +kernel
      have sub : S ⊆ Finset.univ.image w := by
        intro s hs
        rcases Finset.mem_union.1 hs with hs | hs
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hs
          obtain ⟨k, hk⟩ := h1 m (Finset.mem_filter.1 hm).2; exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩
        · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs
          obtain ⟨k, hk⟩ := h2 a; exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩
      have := Finset.card_le_card sub
      rw [hS, ← h6, ← Finset.card_univ] at this
      exact fun k l e => Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le this) (by simp) (by simp) e
    have all : ∀ k, k = k0 ∨ k = k1 ∨ k = k2 ∨ k = k3 ∨ k = k4 ∨ k = k5 := fun k => by
      rcases h3 k with ⟨m, hm, e⟩ | ⟨a, e⟩
      · have : m = m3 ∨ m = m2 ∨ m = m1 := by
          clear * - hm n3 n2 n1 e3 e2 e1; revert C m m1 m2 m3; decide
        rcases this with rfl | rfl | rfl
        exacts [Or.inl (inj (e.trans k0'.symm)), Or.inr (Or.inl (inj (e.trans k1'.symm))),
          Or.inr (Or.inr (Or.inl (inj (e.trans k2'.symm))))]
      · fin_cases a
        exacts [Or.inr (Or.inr (Or.inr (Or.inl (inj (e.trans k3'.symm))))),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (inj (e.trans k4'.symm)))))),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (inj (e.trans k5'.symm))))))]
    obtain ⟨π, R⟩ := H.1 A B D F G K hA hB hD hF hG hK fun hs => hn (Selectable.pull mv (fun k => by
      rcases all k with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, A1⟩, ⟨1, B1⟩, ⟨2, D1⟩, ⟨3, F1⟩, ⟨4, G1⟩, ⟨5, K1⟩]) hs)
    refine ⟨π, sg C, fun i => by unfold sg; split_ifs <;> simp, fun k j => ?_⟩
    have fin : ∀ {t A : Fin 3 → Vec}, (∀ j', ∃ j, (fun i => sg C i * t j' i) = A j) →
        (∀ j, IsRayOf (fun v => move π 1 (cubicVec v)) (A j)) → IsRayOf (fun v => move π (sg C) (cubicVec v)) (t j) := by
      intro t A h h'
      obtain ⟨i, hi⟩ := h j
      obtain ⟨v, s, hs, e⟩ := h' i
      refine ⟨v, s, hs, ?_⟩
      ext l
      have := congrFun (hi.trans e) l
      simp only [move, Pi.one_apply, one_mul, Pi.smul_apply, smul_eq_mul] at this ⊢
      calc t j l = (sg C l * sg C l) * t j l := by rw [sg_sq, one_mul]
        _ = sg C l * (sg C l * t j l) := by ring
        _ = _ := by rw [this]; ring
    rcases all k with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [fin A2 (R 0), fin B2 (R 1), fin D2 (R 2), fin F2 (R 3), fin G2 (R 4), fin K2 (R 5)]

end Kinds

/-! ### Section 4: the copy -/

section Copy
variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The axes after the permutation and the reflections. -/
noncomputable def turn (π : Equiv.Perm (Fin 3)) (σ : Fin 3 → ℝ) (e : Fin 3 → E) (j : Fin 3) : E := σ (π.symm j) • e (π.symm j)

lemma turn_orthonormal (π : Equiv.Perm (Fin 3)) {σ : Fin 3 → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {e : Fin 3 → E}
    (he : Orthonormal ℝ e) : Orthonormal ℝ (turn π σ e) := by
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · simp only [turn]; rw [norm_smul, he.1, mul_one]; rcases hσ (π.symm j) with h | h <;> simp [h]
  · simp only [turn]; rw [real_inner_smul_left, real_inner_smul_right, he.2 (π.symm.injective.ne hij), mul_zero, mul_zero]

lemma turn_coords (π : Equiv.Perm (Fin 3)) {σ : Fin 3 → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (e : Fin 3 → E) (y : E) (u : Vec)
    (s : ℝ) : coords (turn π σ e) y = s • u ↔ coords e y = s • move π σ u := by
  have sq : ∀ i, σ i * σ i = 1 := fun i => by rcases hσ i with h | h <;> simp [h]
  have a : ∀ i, coords (turn π σ e) y (π i) = σ i * coords e y i := fun i => by
    simp only [coords, turn, real_inner_smul_left, Equiv.symm_apply_apply]
  constructor <;> intro h
  · ext i
    have := congrFun h (π i)
    rw [a] at this
    simp only [Pi.smul_apply, smul_eq_mul, move] at this ⊢
    calc _ = (σ i * σ i) * coords e y i := by rw [sq, one_mul]
      _ = σ i * (σ i * coords e y i) := by ring
      _ = _ := by rw [this]; ring
  · ext j
    obtain ⟨i, rfl⟩ := π.surjective j
    rw [a, h]
    simp only [Pi.smul_apply, smul_eq_mul, move]
    calc _ = (σ i * σ i) * (s * u (π i)) := by ring
      _ = _ := by rw [sq, one_mul]

lemma turn_residual (π : Equiv.Perm (Fin 3)) {σ : Fin 3 → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (e : Fin 3 → E) :
    residual x T (turn π σ e) = residual x T e := by
  have sq : ∀ i, σ i * σ i = 1 := fun i => by rcases hσ i with h | h <;> simp [h]
  have l : ∀ i v, OnLine x (turn π σ e (π i)) v ↔ OnLine x (e i) v := fun i v => by
    simp only [OnLine, turn, Equiv.symm_apply_apply]
    constructor
    · rintro ⟨r, hr⟩; exact ⟨r * σ i, by rw [hr, smul_smul]⟩
    · rintro ⟨r, hr⟩; exact ⟨r * σ i, by rw [hr, smul_smul, mul_assoc, sq, mul_one]⟩
  ext t
  rw [mem_residual, mem_residual]
  refine and_congr_right fun _ => ⟨fun h v hv i hi => h v hv (π i) ((l i v).2 hi), fun h v hv j hj => ?_⟩
  obtain ⟨i, rfl⟩ := π.surjective j
  exact h v hv i ((l i v).1 hj)

variable [DecidableEq V]

/-- **Section 4**: if all rays of the remaining bases are rays of the system `m`, then `x` contains a copy of `m`, and its needed
bases are listed. -/
theorem copy_of_rays {W : Type*} [DecidableEq W] {m : W → Vec} {B : Finset (Finset W)} (N : NeededBases m B) (hx : IsRays x)
    (hT : Realizes x T) (hK : VectorUncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e) {π : Equiv.Perm (Fin 3)}
    {σ : Fin 3 → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (h : ∀ t ∈ residual x T e, ∀ v ∈ t, IsRayOf (fun w => move π σ (m w)) (coords e (x v))) : ∃ f, Copy m B x T e f := by
  have he' := turn_orthonormal π hσ he
  have rest : ∀ {t}, t ∈ residual x T (turn π σ e) → ∀ {v}, v ∈ t → ∃ w, On m (coords (turn π σ e) (x v)) w := by
    intro t ht v hv
    rw [turn_residual π hσ] at ht
    obtain ⟨w, s, hs, hw⟩ := h t ht v hv
    exact ⟨w, s, hs, (turn_coords π hσ e _ _ _).2 hw⟩
  have key : ∀ b ∈ B, ∃ t ∈ T, ∀ w ∈ b, ∃ v ∈ t, On m (coords (turn π σ e) (x v)) w := fun b hb => by
    obtain ⟨c, h1, h2⟩ := N.needed b hb
    exact needed_listed N.model hT hK he' (fun t ht v hv => rest ht hv) h1 h2
  have ex : ∀ w, ∃ v, On m (coords (turn π σ e) (x v)) w := fun w => by
    obtain ⟨b, hb, hw⟩ := N.cover w
    obtain ⟨t, -, h⟩ := key b hb
    obtain ⟨v, -, hv⟩ := h w hw
    exact ⟨v, hv⟩
  choose f hf using ex
  have uni : ∀ {v v' w}, On m (coords (turn π σ e) (x v)) w → On m (coords (turn π σ e) (x v')) w → v = v' := by
    rintro v v' w ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    by_contra hne
    refine hx.not_parallel v v' hne (s' / s) ?_
    rw [← sub_eq_zero]
    by_contra h0
    refine coords_ne he' h0 ?_
    ext i
    have a := congrFun h i; have b := congrFun h' i
    simp only [coords, inner_sub_right, inner_smul_right, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at a b ⊢
    rw [a, b]; field_simp; ring
  have inj : Function.Injective f := fun w w' hww => by
    by_contra hne
    obtain ⟨s, hs, h⟩ := hf w
    obtain ⟨s', hs', h'⟩ := hf w'
    rw [hww, h'] at h
    refine N.not_parallel w w' hne (s⁻¹ * s') ?_
    rw [mul_smul, h, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have im : ∀ b ∈ B, ∀ t ∈ T, (∀ w ∈ b, ∃ v ∈ t, On m (coords (turn π σ e) (x v)) w) → b.image f = t := by
      intro b hb t ht h
      refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨v, hv, hv'⟩ := h w hw
        rwa [uni (hf w) hv']
      · rw [Finset.card_image_of_injective _ inj, N.card b hb, (hT t ht).1]
  refine ⟨f, ⟨π, σ, hσ, fun w => ?_⟩, inj, fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨s, hs, h⟩ := hf w
    exact ⟨s, hs, (turn_coords π hσ e _ _ _).1 h⟩
  · obtain ⟨t, ht, h⟩ := key b hb
    rwa [im b hb t ht h]
  · by_contra hne
    have hK' : VectorUncolourable x (T.erase (b.image f)) := fun c hc => by
      by_contra h'
      push Not at h'
      exact hne ⟨c, hc, fun t ht htb => h' t (Finset.mem_erase.2 ⟨htb, ht⟩)⟩
    obtain ⟨c, h1, h2⟩ := N.needed b hb
    obtain ⟨t, ht, h⟩ := needed_listed N.model (fun t ht => hT t (Finset.mem_of_mem_erase ht)) hK' he' (fun t ht v hv => by
      obtain ⟨a1, a2⟩ := mem_residual.1 ht
      exact rest (mem_residual.2 ⟨Finset.mem_of_mem_erase a1, a2⟩) hv) h1 h2
    exact Finset.ne_of_mem_erase ht (im b hb t (Finset.mem_of_mem_erase ht) h).symm

/-- The frame of a copy is listed, and it is essential. -/
theorem Copy.frame {W : Type*} [DecidableEq W] {m : W → Vec} {B : Finset (Finset W)} (N : NeededBases m B)
    {e : Fin 3 → E} (he : Orthonormal ℝ e) {f : W → V} (h : Copy m B x T e f) :
    ∃ t ∈ T, (∀ i, ∃ v ∈ t, OnLine x (e i) v) ∧ Essential x T t := by
  obtain ⟨b, hb, hf⟩ := N.frame
  obtain ⟨π, σ, hσ, hc⟩ := h.coordinates
  have s0 : ∀ i, σ i ≠ 0 := fun i => by rcases hσ i with h | h <;> simp [h]
  refine ⟨_, h.listed b hb, fun i => ?_, h.essential b hb⟩
  obtain ⟨a, ha, h1, h2⟩ := hf (π i)
  obtain ⟨s, hs, e1⟩ := hc a
  refine ⟨f a, Finset.mem_image_of_mem _ ha, onLine_of_ax he ?_⟩
  rw [e1]
  refine ⟨mul_ne_zero hs (mul_ne_zero (s0 i) h1), fun j hj => ?_⟩
  simp [move, h2 (π j) (fun e => hj (π.injective e))]

/-- **The classification of 056d, from the search.**  `e`: any orthonormal frame, its rays need not be present.  Exactly six
listed bases avoid the axes, and every coordinate plane contains a ray of one of them. -/
theorem classification_of_search (H : EqualitySearch) (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T)
    {e : Fin 3 → E} (he : Orthonormal ℝ e) (h6 : (residual x T e).card = 6) (hc : ∀ i, Contact x T e i) :
    (∃ f, Copy peresVec Peres.T13 x T e f) ∨ ∃ f, Copy cubicVec cubicBases x T e f := by
  have h3 : ∀ t : residual x T e, t.1.card = 3 := fun t => (hT _ (mem_residual.1 t.2).1).1
  choose p hp hm hall using fun t : residual x T e => exists_enum (h3 t)
  have hn := residual_not hT hK he (R := residual x T e) (fun t ht => ⟨t, ht, fun v hv => ⟨v, hv, 1, (one_smul _ _).symm⟩⟩) p hm
  choose w hw using fun k => residual_kind hT he k.2 (hp k) (hm k)
  have con : ∀ i, ∃ k b, w k = .inr (i, b) := by
    intro i
    obtain ⟨t, ht, v, hv, h0⟩ := hc i
    obtain ⟨j, rfl⟩ := hall ⟨t, ht⟩ v hv
    refine ⟨⟨t, ht⟩, ?_⟩
    have a := hw ⟨t, ht⟩
    rcases h : w ⟨t, ht⟩ with m | ⟨i', b⟩
    · rw [h] at a; exact absurd h0 (triple_interior a j i)
    · rw [h] at a
      obtain ⟨-, ⟨j', hj'⟩, h2⟩ := a
      have : ∀ j, (∃ q, InOct q (coords e (x (p ⟨t, ht⟩ j)))) ∨ j = j' := by
        obtain ⟨q, q', hqq, hq, hq'⟩ : ∃ q q' : Fin 4, q ≠ q' ∧ pos q i' = b ∧ pos q' i' = b := by clear * -; revert i' b; decide
        obtain ⟨l, hl⟩ := h2 q hq
        obtain ⟨l', hl'⟩ := h2 q' hq'
        have a1 : l ≠ l' := by rintro rfl; exact hqq (hl.unique hl')
        have a2 : l ≠ j' := by rintro rfl; exact hl.ne i' hj'.1
        have a3 : l' ≠ j' := by rintro rfl; exact hl'.ne i' hj'.1
        intro j
        have : j = l ∨ j = l' ∨ j = j' := by omega
        rcases this with rfl | rfl | rfl
        exacts [Or.inl ⟨q, hl⟩, Or.inl ⟨q', hl'⟩, Or.inr rfl]
      rcases this j with ⟨q, hq⟩ | rfl
      · exact absurd h0 (hq.ne i)
      · have : i = i' := by by_contra hne; exact hj'.2 i hne h0
        exact ⟨b, by rw [this]⟩
  have back : ∀ {W : Type} {m : W → Vec}, (∀ k j, IsRayOf m (coords e (x (p k j)))) →
      ∀ t ∈ residual x T e, ∀ v ∈ t, IsRayOf m (coords e (x v)) := fun h t ht v hv => by
    obtain ⟨j, rfl⟩ := hall ⟨t, ht⟩ v hv; exact h _ j
  rcases rays_of_system H (by rw [Fintype.card_coe]; exact h6) hw hn con with h | ⟨π, σ, hσ, h⟩
  · left
    refine copy_of_rays peres_needed hx hT hK he (π := 1) (σ := 1) (fun _ => Or.inl rfl) (back fun k j => ?_)
    obtain ⟨w, s, hs, e⟩ := h k j
    exact ⟨w, s, hs, by rw [e]; congr 1; ext i; simp [move]⟩
  · exact Or.inr (copy_of_rays cubic_needed hx hT hK he hσ (back h))

end Copy

end EssentialBases
