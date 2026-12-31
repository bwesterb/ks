import ThreeColours.Bits
import ThreeColours.Thirteen
import ThreeColours.Data17

/-! The 81 choices and their six shapes; the exceptions with 17 rays. -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace ThreeColours

/-! ### Copies -/

section
variable {V W X : Type}

theorem IsCopy.trans {x : V → E} {y : W → E} {z : X → E} (h : IsCopy x y) (h' : IsCopy y z) : IsCopy x z := by
  obtain ⟨e, U, hU⟩ := h
  obtain ⟨e', U', hU'⟩ := h'
  refine ⟨e'.trans e, U'.trans U, fun i => ?_⟩
  obtain ⟨r, hr⟩ := hU (e' i)
  obtain ⟨s, hs⟩ := hU' i
  exact ⟨r * s, by rw [Equiv.trans_apply, hr, hs, map_smul, smul_smul]; rfl⟩

theorem orth_smul {U : E ≃ₗᵢ[ℝ] E} {v w p q : E} {r s : ℝ} (hv : v = r • U p) (hw : w = s • U q) (v0 : v ≠ 0) (w0 : w ≠ 0) : ⟪v, w⟫_ℝ = 0 ↔ ⟪p, q⟫_ℝ = 0 := by
  have r0 : r ≠ 0 := by rintro rfl; exact v0 (by rw [hv, zero_smul])
  have s0 : s ≠ 0 := by rintro rfl; exact w0 (by rw [hw, zero_smul])
  rw [hv, hw, real_inner_smul_left, real_inner_smul_right, U.inner_map_map]; simp [r0, s0]

/-- A copy has the same graph of right angles. -/
theorem IsCopy.iso {x : V → E} {y : W → E} (hx : ∀ v, x v ≠ 0) (h : IsCopy x y) : Nonempty (orthGraph y ≃g orthGraph x) := by
  obtain ⟨e, U, hU⟩ := h
  refine ⟨⟨e, fun {i j} => ?_⟩⟩
  obtain ⟨r, hr⟩ := hU i
  obtain ⟨s, hs⟩ := hU j
  exact and_congr e.injective.ne_iff (orth_smul hr hs (hx _) (hx _))

theorem IsColouring.iso [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {c : Finset V} (h : IsColouring G c) : IsColouring H (c.map e.toEquiv.toEmbedding) := by
  classical
  constructor
  · intro v hv w hw hvw
    simp only [Finset.mem_map] at hv hw
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨w, hw, rfl⟩ := hw
    exact h.apart v hv w hw (e.map_rel_iff'.1 hvw)
  · intro t ht
    obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    have k : ∀ {a b}, H.Adj a b → G.Adj (e.symm a) (e.symm b) := fun h => e.symm.map_rel_iff'.2 h
    obtain ⟨v, hv, hc⟩ := h.meets _ (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, k hab, k had, k hbd, rfl⟩)
    refine ⟨e v, ?_, by simp only [Finset.mem_map]; exact ⟨v, hc, rfl⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl <;> simp

end

/-! ### The table -/

/-- The entry of the table. -/
def entry (a : Fin 4 → Fin 3) : ℕ × List (List ℤ) × List ℕ := choiceTable.getD (27 * (a 0).val + 9 * (a 1).val + 3 * (a 2).val + (a 3).val) (0, [], [])

/-- The shape in the table. -/
def kind (a : Fin 4 → Fin 3) : Fin 6 := Fin.ofNat 6 (entry a).1

/-- The column `j` of the matrix. -/
def col (a : Fin 4 → Fin 3) (j : ℕ) : Fin 3 → ℤ := fun i => ((entry a).2.1.getD j []).getD i 0

/-- The place `π i`. -/
def place (a : Fin 4 → Fin 3) (i : Fin 17) : Fin 17 := Fin.ofNat 17 ((entry a).2.2.getD i 0)

def dotZ (z w : Fin 3 → ℤ) : ℤ := z 0 * w 0 + z 1 * w 1 + z 2 * w 2

/-- `M z`. -/
def turn (a : Fin 4 → Fin 3) (z : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => z 0 * col a 0 i + z 1 * col a 1 i + z 2 * col a 2 i

set_option maxRecDepth 100000 in
theorem table_frame : ∀ a, (dotZ (col a 0) (col a 0) = 1 ∧ dotZ (col a 1) (col a 1) = 1 ∧ dotZ (col a 2) (col a 2) = 1) ∧ dotZ (col a 0) (col a 1) = 0 ∧ dotZ (col a 0) (col a 2) = 0 ∧ dotZ (col a 1) (col a 2) = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_rays : ∀ a i, rays a (place a i) = turn a (rays (six (kind a)) i) ∨ rays a (place a i) = (-1 : ℤ) • turn a (rays (six (kind a)) i) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_place : ∀ a, Function.Injective (place a) := by decide +kernel

theorem choice_copy (a : Fin 4 → Fin 3) : IsCopy (shape a) (shape (six (kind a))) := by
  obtain ⟨⟨n1, n2, n3⟩, o1, o2, o3⟩ := table_frame a
  have F : IsFrame (rv (col a 0)) (rv (col a 1)) (rv (col a 2)) := by
    have k : ∀ z w, ⟪rv z, rv w⟫_ℝ = (dotZ z w : ℝ) := fun z w => inner_rv z w
    exact ⟨norm_one_of (by rw [k, n1]; simp), norm_one_of (by rw [k, n2]; simp), norm_one_of (by rw [k, n3]; simp), by rw [k, o1]; simp, by rw [k, o2]; simp, by rw [k, o3]; simp⟩
  obtain ⟨U, hU⟩ := ofFrame F
  have hU' : ∀ z, U (rv z) = rv (turn a z) := fun z => by
    rw [hU]; ext i; fin_cases i <;> simp [rv, turn]
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (table_place a)), U, fun i => ?_⟩
  change ∃ r : ℝ, rv (rays a (place a i)) = r • U (rv (rays (six (kind a)) i))
  rw [hU']
  rcases table_rays a i with h | h
  · exact ⟨1, by rw [h, one_smul]⟩
  · exact ⟨((-1 : ℤ) : ℝ), by rw [h, rv_smul]⟩

/-! ### The graphs -/

theorem shape_adj {a : Fin 4 → Fin 3} {i j : Fin 17} : (orthGraph (shape a)).Adj i j ↔ i ≠ j ∧ dotZ (rays a i) (rays a j) = 0 := orthZ

set_option maxRecDepth 100000 in
theorem six_adj : ∀ k i j, (i ≠ j ∧ dotZ (rays (six k) i) (rays (six k) j) = 0) ↔ (i ≠ j ∧ adjb (sixMask k) i j = true) := by decide +kernel

theorem six_graph (k : Fin 6) : orthGraph (shape (six k)) = maskGraph 17 (sixMask k) := by
  ext i j; exact shape_adj.trans (six_adj k i j)

set_option maxRecDepth 100000 in
theorem rays_ne : ∀ a i, rays a i ≠ 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem rays_cr : ∀ a i j, i ≠ j → crZ (rays a i) (rays a j) ≠ 0 := by decide +kernel

theorem shape_real (a : Fin 4 → Fin 3) : RealRays (shape a) := realRays_rv (rays_ne a) (rays_cr a)

theorem choice_iso (a : Fin 4 → Fin 3) : Nonempty (maskGraph 17 (sixMask (kind a)) ≃g orthGraph (shape a)) := by
  rw [← six_graph]; exact (choice_copy a).iso (shape_real a).1

set_option maxRecDepth 100000 in
theorem six_ok : ∀ k, okCover 17 (sixMask k) = true ∧ stuck (sixMask k) 17 0 0 0 0 = true := by decide +kernel

/-- One KS colouring of each shape. -/
def sixCol : Fin 6 → ℕ := ![17539, 17539, 17539, 83075, 83075, 1155]

set_option maxRecDepth 100000 in
theorem sixCol_ok : ∀ k, okCol 17 (sixMask k) (sixCol k) = true := by decide +kernel

theorem allChoices : AllChoices := by
  intro a
  obtain ⟨e⟩ := choice_iso a
  exact ⟨shape_real a, (covered_of (six_ok _).1).iso e, fun h => not_colorable (six_ok _).2 (colorable_iso e.symm h), _, (okCol_iff.1 (sixCol_ok (kind a))).iso e⟩

/-! ### Six different shapes -/

/-- The sum over all vertices of the cube of the sum of the degrees of the neighbours. -/
def inv {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := ∑ v, (∑ w, if G.Adj v w then ∑ u, (if G.Adj w u then 1 else 0) else 0) ^ 3

theorem inv_iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) : inv G = inv H := by
  unfold inv
  rw [← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← e.toEquiv.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← e.toEquiv.sum_comp]
  have k : ∀ a b, H.Adj (e.toEquiv a) (e.toEquiv b) ↔ G.Adj a b := fun a b => e.map_rel_iff'
  simp only [k]

/-- The invariant of the shape `k`. -/
def sixInv : Fin 6 → ℕ := ![74256, 72004, 70688, 70262, 71536, 71116]

set_option maxRecDepth 100000 in
theorem six_inv : ∀ k, inv (maskGraph 17 (sixMask k)) = sixInv k := by decide +kernel

theorem sixInv_inj : Function.Injective sixInv := by decide

theorem kind_unique {V : Type} [Fintype V] {x : V → E} (hx : ∀ v, x v ≠ 0) {k l : Fin 6} (hk : IsCopy x (shape (six k))) (hl : IsCopy x (shape (six l))) : k = l := by
  obtain ⟨e⟩ := hk.iso hx
  obtain ⟨f⟩ := hl.iso hx
  rw [six_graph] at e f
  apply sixInv_inj
  rw [← six_inv, ← six_inv]; exact inv_iso (e.trans f.symm)

theorem copy_iff (a : Fin 4 → Fin 3) (k : Fin 6) : IsCopy (shape a) (shape (six k)) ↔ kind a = k :=
  ⟨fun h => kind_unique (shape_real a).1 (choice_copy a) h, fun h => h ▸ choice_copy a⟩

set_option maxRecDepth 100000 in
theorem kind_count : ∀ k, (Finset.univ.filter fun a => kind a = k).card = sixCount k := by decide +kernel

theorem sixShapes : SixShapes := by
  refine ⟨fun a => ⟨kind a, choice_copy a, fun k h => ((copy_iff a k).1 h).symm⟩, fun k => ?_⟩
  rw [← kind_count k]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact copy_iff a k

/-! ### Seventeen rays -/

/-- The choice named by a list. -/
def ofList (l : List ℕ) : Fin 4 → Fin 3 := fun i => Fin.ofNat 3 (l.getD i 0)

/-- The certificate `(a, σ)` places the rays of the choice `a`, without the pair `(0,1,-1)`, `(0,1,1)`, in the graph `g` with `n` vertices. -/
def Places (n : ℕ) [NeZero n] (g : List ℕ) (C : List ℕ × List ℕ) : Prop :=
  (∀ i j : Fin 17, i ≠ j → C.2.getD i 0 ≠ C.2.getD j 0) ∧ (∀ i : Fin 17, C.2.getD i 0 < n) ∧
    ∀ i j : Fin 17, (i, j) ≠ (1, 3) → (i, j) ≠ (3, 1) → i ≠ j → dotZ (rays (ofList C.1) i) (rays (ofList C.1) j) = 0 → adjb g (C.2.getD i 0) (C.2.getD j 0) = true

instance (n : ℕ) [NeZero n] (g : List ℕ) (C : List ℕ × List ℕ) : Decidable (Places n g C) := by unfold Places; infer_instance

set_option maxRecDepth 100000 in
theorem cores_ok : ∀ g ∈ rows17, ∃ C ∈ cores17, Places 17 g C := by decide +kernel

theorem Places.copy {V : Type} {n : ℕ} [NeZero n] {g : List ℕ} {C : List ℕ × List ℕ} (h : Places n g C) {x : V → E} (hx : RealRays x) (e : maskGraph n g ≃g orthGraph x) :
    ∃ (f : Fin 17 → V) (U : E ≃ₗᵢ[ℝ] E), Function.Injective f ∧ ∀ i, ∃ r : ℝ, x (f i) = r • U (shape (ofList C.1) i) := by
  obtain ⟨h1, h2, h3⟩ := h
  let f : Fin 17 → V := fun i => e ⟨C.2.getD i 0, h2 i⟩
  have hf : Function.Injective f := fun i j hij => by
    by_contra hne
    exact h1 i j hne (Fin.ext_iff.1 (e.injective hij))
  obtain ⟨U, hU⟩ := rigid (ofList C.1) (x ∘ f) (realRays_comp hx hf) fun i j h h' ha => by
    obtain ⟨hne, hd⟩ := shape_adj.1 ha
    exact (e.map_rel_iff'.2 (mkAdj (h2 i) (h2 j) (h1 i j hne) (h3 i j h h' hne hd))).2
  exact ⟨f, U, hf, hU⟩

theorem isCopy_of {V : Type} [Fintype V] (hV : Fintype.card V = 17) {x : V → E} {y : Fin 17 → E} {f : Fin 17 → V} {U : E ≃ₗᵢ[ℝ] E} (hf : Function.Injective f)
    (hU : ∀ i, ∃ r : ℝ, x (f i) = r • U (y i)) : IsCopy x y :=
  ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp [hV]⟩), U, hU⟩

/-- An exception with 17 covered rays is one of the six shapes. -/
theorem isShape_of (hS : Search17) {V : Type} [Fintype V] {x : V → E} (hx : RealRays x) (hV : Fintype.card V = 17) (hc : Covered (orthGraph x)) (h3 : ¬(orthGraph x).Colorable 3) : IsShape x := by
  obtain ⟨g, hg, ⟨e⟩⟩ := Survivors.apply hS hx hc hV h3
  obtain ⟨C, _, hC⟩ := cores_ok g hg
  obtain ⟨f, U, hf, hU⟩ := hC.copy hx e
  exact ⟨_, (isCopy_of hV hf hU).trans (choice_copy _)⟩

theorem shape_fails {V : Type} {x : V → E} (hx : RealRays x) {k : Fin 6} (h : IsCopy x (shape (six k))) : Covered (orthGraph x) ∧ ¬(orthGraph x).Colorable 3 := by
  obtain ⟨e⟩ := h.iso hx.1
  obtain ⟨_, h1, h2, _⟩ := allChoices (six k)
  exact ⟨h1.iso e, fun h => h2 (colorable_iso e.symm h)⟩

/-- **073, second statement.** -/
theorem seventeen (hS : Search17) : Seventeen := fun _ _ _ hx hV => ⟨fun h => isShape_of hS hx hV h.1 h.2, fun ⟨_, h⟩ => shape_fails hx h⟩

end ThreeColours
