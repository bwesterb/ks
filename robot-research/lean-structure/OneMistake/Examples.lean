import OneMistake.General
import Exchange.Examples

/-!
# Controls

* `ck_I`, `ck_J`, `ck_chain_alone_fails`: two assignments of the 31 rays of Conway and Kochen with a single
  mistake each, and a chain between them.  Exchanging **only the chain** is wrong: two orthogonal rays become 1.
  So "everything joined" cannot be left out in `move_mistake`.
* `critical_two_mistakes`: a vertex-critical graph on 8 vertices in which every assignment without joined 1s has
  at least two failing bases.  So "smallest" alone does not give an assignment with one mistake; the count
  in `critical_has_mistake` is needed.  (The graph has a ring of four, so it is not a set of rays.)
* `ck_touching_point`: at a point where the circle of `v` touches that of an orthogonal ray, "just outside the
  circle of `v` at least one base more fails than there are bases through `v`" is false.
* `ck_single`: the direction (2,1,0) lies on an island.
* `k4_swap_false`: Theorem 3 is false in a graph with a ring of four.
-/

open scoped InnerProductSpace symmDiff Topology
open TriangleRules Exchange Exchange.Examples

namespace OneMistake.Examples

open Classical in
/-- All triangles of a graph. -/
noncomputable def triangles {V : Type} [Fintype V] (G : SimpleGraph V) : Finset (Finset V) :=
  G.cliqueFinset 3

open Classical in
theorem mem_triangles {V : Type} [Fintype V] {G : SimpleGraph V} {t : Finset V} :
    t ∈ triangles G ↔ G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff

/-! ### Conway and Kochen -/

theorem ck_tri {t : Finset (Fin 31)} (h : t ∈ bases ck) : ∃ a b d, t = {a, b, d} ∧ a ≠ b ∧ a ≠ d ∧
    b ≠ d ∧ dot (z a) (z b) = 0 ∧ dot (z a) (z d) = 0 ∧ dot (z b) (z d) = 0 :=
  base_iff (mem_bases.1 h)

theorem ck_tri_mk {a b d : Fin 31} (h : a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ dot (z a) (z b) = 0 ∧
    dot (z a) (z d) = 0 ∧ dot (z b) (z d) = 0) : ({a, b, d} : Finset (Fin 31)) ∈ bases ck :=
  mem_bases.2 (SimpleGraph.is3Clique_iff.2 ⟨a, b, d, ⟨h.1, ck_orth.2 h.2.2.2.1⟩,
    ⟨h.2.1, ck_orth.2 h.2.2.2.2.1⟩, ⟨h.2.2.1, ck_orth.2 h.2.2.2.2.2⟩, rfl⟩)

/-- A finite check for "a single mistake". -/
theorem ck_mistake (I A : Finset (Fin 31))
    (h1 : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → dot (z a) (z b) ≠ 0)
    (h2 : ∀ a : Fin 31, a ∉ I → ∀ b, b ∉ I → a ≠ b → dot (z a) (z b) = 0 → ∀ d, d ∉ I → a ≠ d →
      b ≠ d → dot (z a) (z d) = 0 → dot (z b) (z d) = 0 → ({a, b, d} : Finset (Fin 31)) = A) :
    OneMistakeAt (orthGraph ck) (bases ck) (I : Set (Fin 31)) A := by
  refine (oneMistake_iff (ks_uncol ck_isKS) ?_).2 ?_
  · intro v hv w hw e
    exact h1 v (by simpa using hv) w (by simpa using hw) e.1 (ck_orth.1 e.2)
  · intro t ht hne
    obtain ⟨a, b, d, rfl, k1, k2, k3, k4, k5, k6⟩ := ck_tri ht
    by_contra hn
    push Not at hn
    exact hne (h2 a (by simpa using hn a (by simp)) b (by simpa using hn b (by simp)) k1 k4 d
      (by simpa using hn d (by simp)) k2 k3 k5 k6)

def I₁ : Finset (Fin 31) := {3, 4, 5, 7, 8, 9, 21, 22, 24, 25}
def J₁ : Finset (Fin 31) := {3, 4, 5, 7, 8, 9, 10, 24, 25}

/-- `I₁` fails only at the base (0,0,1), (1,-1,0), (1,1,0). -/
theorem ck_I : OneMistakeAt (orthGraph ck) (bases ck) (I₁ : Set (Fin 31)) {0, 10, 20} :=
  ck_mistake _ _ (by decide +kernel) (by decide +kernel)

/-- `J₁` fails only at the base (0,1,-1), (1,1,1), (2,-1,-1). -/
theorem ck_J : OneMistakeAt (orthGraph ck) (bases ck) (J₁ : Set (Fin 31)) {2, 21, 26} :=
  ck_mistake _ _ (by decide +kernel) (by decide +kernel)

/-- The pair (1,-1,0), (1,1,1) is a chain from the first base to the second.  Exchanging only these two
rays leaves (1,-1,0) and (1,1,2), which are orthogonal, both 1. -/
theorem ck_chain_alone_fails :
    IsChain (orthGraph ck) (I₁ : Set (Fin 31)) (J₁ : Set (Fin 31)) {0, 10, 20} {2, 21, 26} 0
      (fun _ => 10) (fun _ => 21) ∧
    ∀ B, ¬OneMistakeAt (orthGraph ck) (bases ck) ((I₁ : Set (Fin 31)) ∆ {10, 21}) B := by
  constructor
  · refine ⟨by decide, by decide, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · simp [I₁, J₁]
    · simp [I₁, J₁]
    · exact ⟨by decide, ck_orth.2 (by decide +kernel)⟩
  · intro B hB
    refine hB.indep 10 ?_ 22 ?_ ⟨by decide, ck_orth.2 (by decide +kernel)⟩
    · simp [Set.mem_symmDiff, I₁]
    · simp [Set.mem_symmDiff, I₁]

/-- The direction (2,1,0) lies on an island. -/
theorem ck_single : vec (2, 1, 0) ∈ single ck := by
  have : failing (bases ck) (cap ck (vec (2, 1, 0))) = {{3, 14, 16}} := by
    ext t
    rw [mem_failing, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact ck_one_gap.2 t (mem_bases.1 h1) h2
    · rintro rfl
      exact ⟨ck_tri_mk (by decide +kernel), ck_one_gap.1⟩
  unfold single
  rw [Set.mem_ofPred_eq, this, Finset.card_singleton]

/-- **Touching circles.**  `v` = (0,0,1) lies in three bases.  The direction (0,1,1) is on the circle of `v`.
As close to it as one likes there are directions outside the circle of `v` for which at most two bases
fail, not `3 + 1`. -/
theorem ck_touching_point :
    OnCircle (vec (0, 1, 1)) (ck 0) ∧ 3 ≤ (through (bases ck) 0).card ∧
      ∃ᶠ p in 𝓝 (vec (0, 1, 1)), ¬Near p (ck 0) ∧ (failing (bases ck) (cap ck p)).card ≤ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold OnCircle ck
    rw [norm_vec, norm_vec, inner_vec]; norm_num [z, rays, dot]
  · have : ({{0, 3, 15}, {0, 10, 20}, {0, 24, 27}} : Finset (Finset (Fin 31))) ⊆
        through (bases ck) 0 := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [mem_through]
      rcases ht with rfl | rfl | rfl <;> exact ⟨ck_tri_mk (by decide +kernel), by decide⟩
    exact le_trans (by decide) (Finset.card_le_card this)
  · -- rays near (0,1,1) stay near
    have h1 : ∀ᶠ p in 𝓝 (vec (0, 1, 1)), ∀ u, Near (vec (0, 1, 1)) (ck u) → Near p (ck u) := by
      rw [Filter.eventually_all]
      intro u
      by_cases hu : Near (vec (0, 1, 1)) (ck u)
      · have ho : IsOpen {p : E | Near p (ck u)} := by
          unfold Near; exact isOpen_lt (by fun_prop) (by fun_prop)
        filter_upwards [ho.mem_nhds hu] with p hp _ using hp
      · exact Filter.Eventually.of_forall fun p h => absurd h hu
    -- the directions (0,1+δ,1)
    let f : ℝ → E := fun δ => vec (0, 1, 1) + δ • vec (0, 1, 0)
    have hf : Filter.Tendsto f (𝓝[>] 0) (𝓝 (vec (0, 1, 1))) := by
      have hc : Continuous f := by fun_prop
      have := hc.tendsto 0
      simp only [f, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine hf.frequently ?_
    refine Filter.Eventually.frequently ?_
    filter_upwards [hf.eventually h1, self_mem_nhdsWithin] with δ hδ hpos
    have hpos : 0 < δ := hpos
    have in0 : ⟪f δ, ck 0⟫_ℝ = 1 := by
      simp only [f, ck, inner_add_left, real_inner_smul_left, inner_vec]; norm_num [z, rays, dot]
    have in3 : ⟪f δ, ck 3⟫_ℝ = 1 + δ := by
      simp only [f, ck, inner_add_left, real_inner_smul_left, inner_vec]; norm_num [z, rays, dot]
    have nf : ‖f δ‖ ^ 2 = 1 + (1 + δ) ^ 2 := by
      simp only [f, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, inner_vec]
      norm_num [dot]; ring
    have n0 : ‖ck 0‖ ^ 2 = 1 := by unfold ck; rw [norm_vec]; norm_num [z, rays, dot]
    have n3 : ‖ck 3‖ ^ 2 = 1 := by unfold ck; rw [norm_vec]; norm_num [z, rays, dot]
    have near3 : Near (f δ) (ck 3) := by
      unfold Near; rw [in3, nf, n3]; nlinarith
    refine ⟨by unfold Near; rw [in0, nf, n0]; nlinarith, ?_⟩
    have hsub : failing (bases ck) (cap ck (f δ)) ⊆ {{0, 10, 20}, {0, 24, 27}} := by
      intro t ht
      obtain ⟨m1, m2⟩ := mem_failing.1 ht
      obtain ⟨a, b, d, rfl, k1, k2, k3, k4, k5, k6⟩ := ck_tri m1
      have g : ∀ u ∈ ({a, b, d} : Finset (Fin 31)), u ≠ 3 ∧
          ¬dot (0, 1, 1) (0, 1, 1) * dot (z u) (z u) < 2 * dot (0, 1, 1) (z u) ^ 2 := by
        intro u hu
        exact ⟨by rintro rfl; exact m2 3 hu near3, fun hn => m2 u hu (hδ u (near_vec.2 hn))⟩
      have ga := g a (by simp)
      have gb := g b (by simp)
      have gd := g d (by simp)
      exact (by decide +kernel : ∀ a : Fin 31, (a ≠ 3 ∧
        ¬dot (0, 1, 1) (0, 1, 1) * dot (z a) (z a) < 2 * dot (0, 1, 1) (z a) ^ 2) → ∀ b, a ≠ b →
        dot (z a) (z b) = 0 → (b ≠ 3 ∧
        ¬dot (0, 1, 1) (0, 1, 1) * dot (z b) (z b) < 2 * dot (0, 1, 1) (z b) ^ 2) → ∀ d, a ≠ d →
        b ≠ d → dot (z a) (z d) = 0 → dot (z b) (z d) = 0 → (d ≠ 3 ∧
        ¬dot (0, 1, 1) (0, 1, 1) * dot (z d) (z d) < 2 * dot (0, 1, 1) (z d) ^ 2) →
        ({a, b, d} : Finset (Fin 31)) ∈ ({{0, 10, 20}, {0, 24, 27}} : Finset (Finset (Fin 31))))
        a ga b k1 k4 gb d k2 k3 k5 k6 gd
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-! ### A critical graph without an assignment with a single mistake -/

/-- The 17 edges. -/
def edges : List (Fin 8 × Fin 8) :=
  [(0, 2), (0, 4), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2, 7), (3, 4),
   (3, 5), (3, 6), (4, 6), (5, 7), (6, 7)]

def adj8 (a b : Fin 8) : Bool := edges.contains (a, b) || edges.contains (b, a)

def g8 : SimpleGraph (Fin 8) where
  Adj a b := adj8 a b = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

/-- Its ten triangles. -/
def tri8 : List (Fin 8 × Fin 8 × Fin 8) :=
  [(0, 2, 4), (0, 2, 7), (0, 4, 6), (0, 6, 7), (1, 2, 4), (1, 2, 5), (1, 3, 4), (1, 3, 5), (2, 5, 7),
   (3, 4, 6)]

theorem two_missed : ∀ s : Finset (Fin 8), (∀ v ∈ s, ∀ w ∈ s, adj8 v w = false) →
    ∃ t ∈ tri8, ∃ t' ∈ tri8, ({t.1, t.2.1, t.2.2} : Finset (Fin 8)) ≠ {t'.1, t'.2.1, t'.2.2} ∧
      (t.1 ∉ s ∧ t.2.1 ∉ s ∧ t.2.2 ∉ s) ∧ (t'.1 ∉ s ∧ t'.2.1 ∉ s ∧ t'.2.2 ∉ s) := by
  decide +kernel

theorem tri8_ok : ∀ t ∈ tri8, adj8 t.1 t.2.1 = true ∧ adj8 t.1 t.2.2 = true ∧
    adj8 t.2.1 t.2.2 = true := by decide +kernel

/-- For each vertex an assignment that meets all triangles without it. -/
def wit : Fin 8 → Finset (Fin 8) := ![{2, 3}, {2, 6}, {0, 3}, {2, 6}, {0, 5}, {4, 7}, {2, 3}, {4, 5}]

theorem wit_ok : ∀ q : Fin 8, q ∉ wit q ∧ ∀ v ∈ wit q, ∀ w ∈ wit q, adj8 v w = false := by
  decide +kernel

theorem wit_meets : ∀ q a b : Fin 8, adj8 a b = true → ∀ d, adj8 a d = true → adj8 b d = true →
    q ≠ a ∧ q ≠ b ∧ q ≠ d → a ∈ wit q ∨ b ∈ wit q ∨ d ∈ wit q := by decide +kernel

theorem g8_two (I : Set (Fin 8)) (hI : Indep g8 I) :
    2 ≤ (failing (triangles g8) I).card := by
  classical
  obtain ⟨t, ht, t', ht', hne, h1, h2⟩ := two_missed (Finset.univ.filter (· ∈ I)) (by
    intro v hv w hw
    have := hI v (by simpa using hv) w (by simpa using hw)
    simpa [g8] using this)
  have mem : ∀ t ∈ tri8, (t.1 ∉ Finset.univ.filter (· ∈ I) ∧ t.2.1 ∉ Finset.univ.filter (· ∈ I) ∧
      t.2.2 ∉ Finset.univ.filter (· ∈ I)) →
      ({t.1, t.2.1, t.2.2} : Finset (Fin 8)) ∈ failing (triangles g8) I := by
    intro t ht h
    obtain ⟨e1, e2, e3⟩ := tri8_ok t ht
    refine mem_failing.2 ⟨mem_triangles.2 (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, e1, e2, e3, rfl⟩), ?_⟩
    simpa using h
  exact Finset.one_lt_card.2 ⟨_, mem t ht h1, _, mem t' ht' h2, hne⟩

/-- **Critical, but never a single mistake.** -/
theorem critical_two_mistakes : Critical g8 ∧
    (∀ I, Indep g8 I → 2 ≤ (failing (triangles g8) I).card) ∧
    ¬∃ I B, OneMistakeAt g8 (triangles g8) I B := by
  refine ⟨⟨fun c hc => ?_, fun q => ?_⟩, g8_two, ?_⟩
  · obtain ⟨t, ht⟩ := Finset.card_pos.1 (lt_of_lt_of_le two_pos (g8_two c hc))
    exact ⟨t, (mem_failing.1 ht).1, (mem_failing.1 ht).2⟩
  · obtain ⟨h1, h2⟩ := wit_ok q
    refine ⟨(wit q : Set (Fin 8)), by simpa using h1, ?_, ?_⟩
    · intro v hv w hw e
      have := h2 v (by simpa using hv) w (by simpa using hw)
      exact Bool.false_ne_true (this.symm.trans e)
    · intro t ht hqt
      obtain ⟨a, b, d, e1, e2, e3, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_triangles.1 ht)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqt
      rcases wit_meets q a b e1 d e2 e3 ⟨hqt.1, hqt.2.1, hqt.2.2⟩ with h | h | h
      · exact ⟨a, by simp, by simpa using h⟩
      · exact ⟨b, by simp, by simpa using h⟩
      · exact ⟨d, by simp, by simpa using h⟩
  · rintro ⟨I, B, hI⟩
    have := g8_two I hI.indep
    rw [hI.fails, Finset.card_singleton] at this
    omega

/-! ### Theorem 3 needs "no ring of four" -/

open Classical in
/-- In the complete graph on four vertices (no colouring for its triangles) the charges of Theorem 3 add up
to 1/2 for `D = {0}`. -/
theorem k4_swap_false :
    GraphUncolourable (⊤ : SimpleGraph (Fin 4)) (triangles (⊤ : SimpleGraph (Fin 4))) ∧
    ¬Star (⊤ : SimpleGraph (Fin 4)) (triangles (⊤ : SimpleGraph (Fin 4)))
      (fun t D => if Repairable ⊤ (triangles (⊤ : SimpleGraph (Fin 4))) D t then 1 / 2 else 1) := by
  refine ⟨k4_critical.uncol, fun hS => ?_⟩
  have h := hS.2 {0} (by rintro v rfl w rfl; exact fun e => e rfl)
  have hF : failing (triangles (⊤ : SimpleGraph (Fin 4))) ({0} : Set (Fin 4)) = {{1, 2, 3}} := by
    ext t
    rw [mem_failing, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have hc := (mem_triangles.1 h1).card_eq
      have h0 : (0 : Fin 4) ∉ t := fun h => h2 0 h rfl
      exact (by decide : ∀ t : Finset (Fin 4), t.card = 3 → 0 ∉ t → t = {1, 2, 3}) t hc h0
    · rintro rfl
      exact ⟨mem_triangles.2 (SimpleGraph.is3Clique_iff.2 ⟨1, 2, 3, by simp, by simp, by simp, rfl⟩), by simp⟩
  have hrep : Repairable (⊤ : SimpleGraph (Fin 4)) (triangles (⊤ : SimpleGraph (Fin 4))) {0}
      {1, 2, 3} := by
    refine Or.inr ⟨1, 0, by simp, rfl, by simp, fun y' hy' _ => hy', fun s hs h0 h1 => ?_⟩
    have hc := (mem_triangles.1 hs).card_eq
    have h2 := (by decide : ∀ t : Finset (Fin 4), t.card = 3 → 0 ∈ t → 1 ∉ t → 2 ∈ t) s hc h0 h1
    exact ⟨2, h2, by simp, fun y' hy' _ => hy'⟩
  rw [hF, Finset.sum_singleton] at h
  simp only [hrep, ite_true] at h
  norm_num at h

end OneMistake.Examples
