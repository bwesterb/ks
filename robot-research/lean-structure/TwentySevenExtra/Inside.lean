import TwentySevenExtra.Choices
import SharedWinner.Main
import ReflectedRepairs.Main
import BlockedCandidates.Marks

/-!
# The internal extra pairs of the core (section 4)

`candidates`: only `u`, `v` with `x₃`, `f₂`, `f₃` (any other pair closes a square of right angles).  `not_crossed`: not both `f₂, a` and `f₃, b` for `{a, b} = {u, v}`.  `only`: at most one
pair.  `exists_type`: after the reflection and the exchange of `u`, `v` one of the three types.
-/

open scoped InnerProductSpace

namespace TwentySevenExtra

open Classical TriangleRules
open FlatBudget (extraGraph)
open NoFourfold (Covered)
open Turns (nx nx_norm nx_zero)
open Polygon (Frame)

variable {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)} {y f : Fin 5 → V} {u w : V} {L : Fin 6 → Finset V}

/-- In a common core base. -/
def cad (i j : Fin 12) : Prop := i ≠ j ∧ ∃ A ∈ coreBases, i ∈ A ∧ j ∈ A
instance : DecidableRel cad := fun i j => by unfold cad; infer_instance

/-- The six pairs. -/
def cand (i j : Fin 12) : Prop := (i = 10 ∨ i = 11) ∧ (j = 3 ∨ j = 7 ∨ j = 8)
instance : DecidableRel cand := fun i j => by unfold cand; infer_instance

theorem squares : ∀ i j : Fin 12, i ≠ j → ¬cad i j → cand i j ∨ cand j i ∨ ∃ k l, k ≠ i ∧ l ≠ j ∧ cad j k ∧ cad k l ∧ cad l i := by decide +kernel

theorem squares2 : ∀ a b a' b' : Fin 12, cand a b → cand a' b' → (a, b) ≠ (a', b') → (a ≠ a' ∧ ((b = 7 ∧ b' = 8) ∨ (b = 8 ∧ b' = 7))) ∨
    (∃ k, k ≠ a ∧ b ≠ b' ∧ a = a' ∧ cad b k ∧ cad k b') ∨ (∃ k, k ≠ b ∧ a ≠ a' ∧ b = b' ∧ cad a k ∧ cad k a') ∨ (a ≠ b' ∧ a' ≠ b ∧ cad a a' ∧ cad b b') := by decide +kernel

omit [Fintype V] in
lemma square (hx : IsEmbedding G x) {a b c d : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) (ac : a ≠ c) (bd : b ≠ d) : False :=
  BowTies.no_ring_of_four (FlatBudget.rays_of hx) ac bd (hx.orth _ _ h1) (hx.orth _ _ h2) (hx.orth _ _ h3) (hx.orth _ _ h4)

omit [Fintype V] in
lemma cad_adj (hT : ∀ t ∈ T, G.IsNClique 3 t) (C : Core T y f u w L) {i j : Fin 12} (h : cad i j) : G.Adj (ray y f u w i) (ray y f u w j) := by
  obtain ⟨ij, A, hA, h1, h2⟩ := h
  exact (hT _ (base_mem C hA)).isClique (Finset.mem_image_of_mem _ h1) (Finset.mem_image_of_mem _ h2) fun e => ij (C.inj e)

/-- An extra pair of core rays is one of the six. -/
lemma candidates (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (C : Core T y f u w L) {i j : Fin 12} (h : (extraGraph G T).Adj (ray y f u w i) (ray y f u w j)) :
    cand i j ∨ cand j i := by
  have ij : i ≠ j := by rintro rfl; exact (extraGraph G T).loopless.irrefl _ h
  have n : ¬cad i j := fun ⟨_, A, hA, h1, h2⟩ => h.1.2 _ (base_mem C hA) (Finset.mem_image_of_mem _ h1) (Finset.mem_image_of_mem _ h2)
  rcases squares i j ij n with g | g | ⟨k, l, ki, lj, a, b, c⟩
  · exact Or.inl g
  · exact Or.inr g
  · exact (square hx h.1.1 (cad_adj hT C a) (cad_adj hT C b) (cad_adj hT C c) (fun e => ki (C.inj e).symm) fun e => lj (C.inj e).symm).elim

/-- The inner product in a frame. -/
lemma inner_frame {a b c : E} (h : Frame a b c) (p q : E) : ⟪p, q⟫_ℝ = ⟪p, a⟫_ℝ * ⟪q, a⟫_ℝ + ⟪p, b⟫_ℝ * ⟪q, b⟫_ℝ + ⟪p, c⟫_ℝ * ⟪q, c⟫_ℝ := by
  have h1 := SharedWinner.norm_sq' h (p + q)
  have h2 := SharedWinner.norm_sq' h p
  have h3 := SharedWinner.norm_sq' h q
  rw [@norm_add_sq_real] at h1
  simp only [inner_add_left] at h1
  nlinarith

lemma frame_zero {a b c : E} (h : Frame a b c) {p : E} (h1 : ⟪p, a⟫_ℝ = 0) (h2 : ⟪p, b⟫_ℝ = 0) (h3 : ⟪p, c⟫_ℝ = 0) : p = 0 := by
  have := SharedWinner.norm_sq' h p
  rw [h1, h2, h3] at this
  simpa using this

/-- The algebra of `not_crossed`: coordinates of `x₂ = (s, 0, σ)`, `x₄ = (0, r, ρ)`, `x₃ = c`, `f₂ = a`, `f₃ = b` along `x₀`, `x₁`, `f₀`. -/
lemma algebra {s σ r ρ c1 c2 c3 a1 a2 a3 b1 b2 b3 : ℝ} (s0 : s ≠ 0) (σ0 : σ ≠ 0) (r0 : r ≠ 0) (ρ0 : ρ ≠ 0) (h1 : s * c1 + σ * c3 = 0) (h2 : r * c2 + ρ * c3 = 0)
    (h3 : s * a1 + σ * a3 = 0) (h4 : a1 * c1 + a2 * c2 + a3 * c3 = 0) (h5 : b1 * c1 + b2 * c2 + b3 * c3 = 0) (h6 : r * b2 + ρ * b3 = 0)
    (h7 : a1 * b1 + a2 * b2 = 0) (c0 : ¬(c1 = 0 ∧ c2 = 0 ∧ c3 = 0)) (a0 : ¬(a1 = 0 ∧ a2 = 0 ∧ a3 = 0)) (b0 : ¬(b1 = 0 ∧ b2 = 0 ∧ b3 = 0)) : False := by
  have e1 : c1 = -(σ * c3) / s := by rw [eq_div_iff s0]; linarith
  have e2 : c2 = -(ρ * c3) / r := by rw [eq_div_iff r0]; linarith
  have e3 : a1 = -(σ * a3) / s := by rw [eq_div_iff s0]; linarith
  have e6 : b2 = -(ρ * b3) / r := by rw [eq_div_iff r0]; linarith
  have c30 : c3 ≠ 0 := fun h => c0 ⟨by rw [e1, h]; simp, by rw [e2, h]; simp, h⟩
  have e4 : a2 = r * a3 * (σ ^ 2 + s ^ 2) / (ρ * s ^ 2) := by
    rw [e1, e2, e3] at h4
    field_simp at h4 ⊢
    have := mul_left_cancel₀ c30 (show c3 * (a2 * ρ * s ^ 2) = c3 * (r * a3 * (σ ^ 2 + s ^ 2)) by linarith)
    linarith
  have e5 : b1 = s * b3 * (ρ ^ 2 + r ^ 2) / (σ * r ^ 2) := by
    rw [e1, e2, e6] at h5
    field_simp at h5 ⊢
    have := mul_left_cancel₀ c30 (show c3 * (b1 * σ * r ^ 2) = c3 * (s * b3 * (ρ ^ 2 + r ^ 2)) by linarith)
    linarith
  have a30 : a3 ≠ 0 := fun h => a0 ⟨by rw [e3, h]; simp, by rw [e4, h]; simp, h⟩
  have b30 : b3 ≠ 0 := fun h => b0 ⟨by rw [e5, h]; simp, by rw [e6, h]; simp, h⟩
  have : a3 * b3 * ((ρ ^ 2 + r ^ 2) / r ^ 2 + (σ ^ 2 + s ^ 2) / s ^ 2) = 0 := by
    rw [e3, e4, e5, e6] at h7
    rw [← neg_eq_zero, ← h7]
    field_simp
    ring
  have pos : 0 < (ρ ^ 2 + r ^ 2) / r ^ 2 + (σ ^ 2 + s ^ 2) / s ^ 2 := by positivity
  exact mul_ne_zero (mul_ne_zero a30 b30) pos.ne' this

/-- **Not both** `f₂, a` and `f₃, b`. -/
lemma not_crossed (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (C : Core T y f u w L) {a b : Fin 12} (ha : a = 10 ∨ a = 11) (hb : b = 10 ∨ b = 11) (ab : a ≠ b)
    (h1 : G.Adj (ray y f u w a) (ray y f u w 7)) (h2 : G.Adj (ray y f u w b) (ray y f u w 8)) : False := by
  set q := ray y f u w with hq
  have adj : ∀ i j, cad i j → G.Adj (q i) (q j) := fun i j h => cad_adj hT C h
  have hP := FlatBudget.pos_of hx
  have hr := FlatBudget.rays_of hx
  have fr : Frame (nx x (q 0)) (nx x (q 1)) (nx x (q 5)) := ReflectedRepairs.frame_of hP (adj 0 1 (by decide)) (adj 0 5 (by decide)) (adj 1 5 (by decide))
  have fr' : Frame (nx x (q 5)) (nx x (q a)) (nx x (q b)) := ReflectedRepairs.frame_of hP (adj 5 a (by rcases ha with rfl | rfl <;> decide)) (adj 5 b (by rcases hb with rfl | rfl <;> decide))
    (adj a b (by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact absurd rfl ab | decide))
  have z : ∀ i j, G.Adj (q i) (q j) → ⟪x (q i), nx x (q j)⟫_ℝ = 0 := fun i j h => by
    unfold Turns.nx; rw [real_inner_smul_right, hx.orth _ _ h, mul_zero]
  have nz : ∀ i j, ⟪x (q i), nx x (q j)⟫_ℝ = 0 → BowTies.Orth x (q i) (q j) := fun i j h => by
    unfold Turns.nx at h; rw [real_inner_smul_right] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero _)))
  have orth : ∀ i j, cad i j → BowTies.Orth x (q i) (q j) := fun i j h => hx.orth _ _ (adj i j h)
  have ne : ∀ i j : Fin 12, i ≠ j → q i ≠ q j := fun i j h e => h (C.inj e)
  have ip := fun i j => inner_frame fr (x (q i)) (x (q j))
  have p23 := (ip 2 3).symm.trans (hx.orth _ _ (adj 2 3 (by decide)))
  have p43 := (ip 4 3).symm.trans (hx.orth _ _ (adj 4 3 (by decide)))
  have p27 := (ip 2 7).symm.trans (hx.orth _ _ (adj 2 7 (by decide)))
  have p73 := (ip 7 3).symm.trans (hx.orth _ _ (adj 7 3 (by decide)))
  have p83 := (ip 8 3).symm.trans (hx.orth _ _ (adj 8 3 (by decide)))
  have p48 := (ip 4 8).symm.trans (hx.orth _ _ (adj 4 8 (by decide)))
  have p78 := (ip 7 8).symm.trans (inner_frame fr' (x (q 7)) (x (q 8)))
  have z21 := z 2 1 (adj 2 1 (by decide))
  have z40 := z 4 0 (adj 4 0 (by decide))
  have z7 := z 7 a h1.symm
  have z8 := z 8 b h2.symm
  have f0 := fun i => frame_zero fr (p := x (q i))
  have g : ∀ i, ¬(⟪x (q i), nx x (q 0)⟫_ℝ = 0 ∧ ⟪x (q i), nx x (q 1)⟫_ℝ = 0 ∧ ⟪x (q i), nx x (q 5)⟫_ℝ = 0) := fun i h => hx.ne_zero _ (f0 i h.1 h.2.1 h.2.2)
  simp only [z21, z40, z7, z8, zero_mul, mul_zero, add_zero, zero_add] at p23 p43 p27 p48 p78
  refine algebra (s := ⟪x (q 2), nx x (q 0)⟫_ℝ) (σ := ⟪x (q 2), nx x (q 5)⟫_ℝ) (r := ⟪x (q 4), nx x (q 1)⟫_ℝ) (ρ := ⟪x (q 4), nx x (q 5)⟫_ℝ) ?_ ?_ ?_ ?_ p23 p43 p27 p73 p83 p48 ?_
    (g 3) (g 7) (g 8)
  · exact fun h => BowTies.no_ring_of_four hr (ne 2 5 (by decide)) (ne 0 1 (by decide)) (nz _ _ h) (orth 0 5 (by decide)) (orth 5 1 (by decide)) (orth 1 2 (by decide))
  · exact fun h => BowTies.no_ring_of_four hr (ne 2 0 (by decide)) (ne 5 1 (by decide)) (nz _ _ h) (orth 5 0 (by decide)) (orth 0 1 (by decide)) (orth 1 2 (by decide))
  · exact fun h => BowTies.no_ring_of_four hr (ne 4 5 (by decide)) (ne 1 0 (by decide)) (nz _ _ h) (orth 1 5 (by decide)) (orth 5 0 (by decide)) (orth 0 4 (by decide))
  · exact fun h => BowTies.no_ring_of_four hr (ne 4 1 (by decide)) (ne 5 0 (by decide)) (nz _ _ h) (orth 5 1 (by decide)) (orth 1 0 (by decide)) (orth 0 4 (by decide))
  · linarith

/-- **At most one internal extra pair.** -/
lemma only (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (C : Core T y f u w L) {a b : Fin 12} (h : (extraGraph G T).Adj (ray y f u w a) (ray y f u w b)) (hc : cand a b)
    (i j : Fin 12) : (extraGraph G T).Adj (ray y f u w i) (ray y f u w j) ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  have key : ∀ i j, (extraGraph G T).Adj (ray y f u w i) (ray y f u w j) → cand i j → i = a ∧ j = b := by
    intro i j g gc
    by_contra n
    have ne : ∀ {i j : Fin 12}, i ≠ j → ray y f u w i ≠ ray y f u w j := fun h e => h (C.inj e)
    rcases squares2 a b i j hc gc (fun e => n (by simp only [Prod.mk.injEq] at e; exact ⟨e.1.symm, e.2.symm⟩)) with ⟨ai, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨k, k1, k2, rfl, k3, k4⟩ |
      ⟨k, k1, k2, rfl, k3, k4⟩ | ⟨k1, k2, k3, k4⟩
    · exact not_crossed hx hT C hc.1 gc.1 ai h.1.1 g.1.1
    · exact not_crossed hx hT C gc.1 hc.1 ai.symm g.1.1 h.1.1
    · exact square hx h.1.1 (cad_adj hT C k3) (cad_adj hT C k4) g.1.1.symm (ne k1.symm) (ne k2)
    · exact square hx h.1.1.symm (cad_adj hT C k3) (cad_adj hT C k4) g.1.1 (ne k1.symm) (ne k2)
    · exact square hx h.1.1 (cad_adj hT C k4) g.1.1.symm (cad_adj hT C k3).symm (ne k1) (ne k2.symm)
  constructor
  · intro g
    rcases candidates hx hT C g with c | c
    · exact Or.inl (key i j g c)
    · exact Or.inr (key j i g.symm c).symm
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h, h.symm]

/-! ### The symmetries -/

/-- The exchange in numbers. -/
def swap12 : Fin 12 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]

omit [Fintype V] in
lemma ray_swap : ∀ k : Fin 12, ray y f w u k = ray y f u w (swap12 k) := by
  intro k; fin_cases k <;> simp only [ray, swap12, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]

omit [Fintype V] in
/-- The exchange of `u` and `v`. -/
lemma Core.swap (C : Core T y f u w L) : Core T y f w u L :=
  ⟨C.ring, by rw [Finset.pair_comm]; exact C.leaf, C.loose, fun t ht => by rw [Finset.pair_comm w u]; exact C.all t ht,
    fun i j h => (show Function.Injective swap12 by decide) (C.inj (by rwa [← ray_swap, ← ray_swap])), fun j k => by rw [ray_swap]; exact C.apart j _, C.disj⟩

/-- The reflection in numbers. -/
def refl12 : Fin 12 → Fin 12 := ![1, 0, 4, 3, 2, 5, 9, 8, 7, 6, 10, 11]

lemma fin5 : (1 - 0 : Fin 5) = 1 ∧ (1 - 1 : Fin 5) = 0 ∧ (1 - 2 : Fin 5) = 4 ∧ (1 - 3 : Fin 5) = 3 ∧ (1 - 4 : Fin 5) = 2 ∧ (-0 : Fin 5) = 0 ∧ (-1 : Fin 5) = 4 ∧
    (-2 : Fin 5) = 3 ∧ (-3 : Fin 5) = 2 ∧ (-4 : Fin 5) = 1 := by decide
lemma fin5' : ∀ i : Fin 5, 1 - (i + 1) = -i ∧ 1 - i = -i + 1 := by decide

omit [Fintype V] in
lemma ray_refl : ∀ k : Fin 12, ray (fun i => y (1 - i)) (fun i => f (-i)) u w k = ray y f u w (refl12 k) := by
  obtain ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩ := fin5
  intro k
  fin_cases k <;> simp only [ray, refl12, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, a0, a1, a2, a3, a4, b0, b1, b2, b3, b4]

omit [Fintype V] in
/-- The reflection. -/
lemma Core.reflect (C : Core T y f u w L) : Core T (fun i => y (1 - i)) (fun i => f (-i)) u w L := by
  have e : ∀ i : Fin 5, ({y (1 - i), y (1 - (i + 1)), f (-i)} : Finset V) = {y (-i), y (-i + 1), f (-i)} := fun i => by
    rw [(fin5' i).1, (fin5' i).2, Finset.insert_comm]
  refine ⟨fun i => by rw [e]; exact C.ring _, C.leaf, C.loose, fun t ht => ?_, fun i j h => ?_, fun j k => by rw [ray_refl]; exact C.apart j _, C.disj⟩
  · rcases C.all t ht with ⟨i, rfl⟩ | h | h
    · exact Or.inl ⟨-i, by rw [e, neg_neg]⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rw [ray_refl, ray_refl] at h
    exact (show Function.Injective refl12 by decide) (C.inj h)

/-- **One of the three types**, after a symmetry. -/
theorem exists_type (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (C : Core T y f u w L) :
    ∃ (y' f' : Fin 5 → V) (u' w' : V) (k : Fin 3), Core T y' f' u' w' L ∧ Internal G T y' f' u' w' k := by
  by_cases h : ∃ i j, (extraGraph G T).Adj (ray y f u w i) (ray y f u w j)
  swap
  · push Not at h
    exact ⟨y, f, u, w, 0, C, fun i j => ⟨fun g => (h i j g).elim, by simp⟩⟩
  -- with `u` at the end
  have one : ∀ {y f : Fin 5 → V} {u w : V}, Core T y f u w L → ∀ b, (b = 3 ∨ b = 7 ∨ b = 8) → (extraGraph G T).Adj (ray y f u w 10) (ray y f u w b) →
      ∃ (y' f' : Fin 5 → V) (u' w' : V) (k : Fin 3), Core T y' f' u' w' L ∧ Internal G T y' f' u' w' k := by
    intro y f u w C b hb h
    rcases hb with rfl | rfl | rfl
    · refine ⟨y, f, u, w, 2, C, fun i j => (only hx hT C h (by decide) i j).trans ?_⟩
      simp only [show ¬((2 : Fin 3) = 1) by decide, false_and, false_or, true_and]; tauto
    · refine ⟨y, f, u, w, 1, C, fun i j => (only hx hT C h (by decide) i j).trans ?_⟩
      simp only [show ¬((1 : Fin 3) = 2) by decide, false_and, or_false, true_and]; tauto
    · have C' := C.reflect
      have h' : (extraGraph G T).Adj (ray (fun i => y (1 - i)) (fun i => f (-i)) u w 10) (ray (fun i => y (1 - i)) (fun i => f (-i)) u w 7) := by
        rw [ray_refl, ray_refl]; simpa only [refl12, Matrix.cons_val] using h
      refine ⟨_, _, u, w, 1, C', fun i j => (only hx hT C' h' (by decide) i j).trans ?_⟩
      simp only [show ¬((1 : Fin 3) = 2) by decide, false_and, or_false, true_and]; tauto
  obtain ⟨a, b, hc, h⟩ : ∃ a b, cand a b ∧ (extraGraph G T).Adj (ray y f u w a) (ray y f u w b) := by
    obtain ⟨i, j, h⟩ := h
    rcases candidates hx hT C h with c | c
    exacts [⟨i, j, c, h⟩, ⟨j, i, c, h.symm⟩]
  obtain ⟨rfl | rfl, hb⟩ := hc
  · exact one C b hb h
  · refine one C.swap b hb ?_
    have e : swap12 b = b := by rcases hb with rfl | rfl | rfl <;> decide
    rw [ray_swap (y := y) (f := f) (u := u) (w := w) 10, ray_swap (y := y) (f := f) (u := u) (w := w) b, e, show swap12 10 = 11 by decide]; exact h

end TwentySevenExtra
