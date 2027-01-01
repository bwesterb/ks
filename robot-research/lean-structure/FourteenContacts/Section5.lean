import FourteenContacts.Rigid
import FourteenContacts.Converse

/-! Section 5, the end: the arrangement is the figure. -/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace FourteenContacts

variable {V : Type} {x : V → E} {e : Fin 9 → Fin 3 → V} {X Y Z : V} {a b n : E} {s : ℝ}

/-- The frame of the figure: `a`, and the two directions between `b` and `n`. -/
noncomputable def fr (s : ℝ) (a b n : E) : Fin 3 → E := ![a, s • (b + n), s • (b - n)]

theorem self (F : IsFrame a b n) : ⟪a, a⟫_ℝ = 1 ∧ ⟪b, b⟫_ℝ = 1 ∧ ⟪n, n⟫_ℝ = 1 ∧ ⟪b, a⟫_ℝ = 0 ∧ ⟪n, a⟫_ℝ = 0 ∧ ⟪n, b⟫_ℝ = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := F
  exact ⟨by rw [real_inner_self_eq_norm_sq, h1]; norm_num, by rw [real_inner_self_eq_norm_sq, h2]; norm_num, by rw [real_inner_self_eq_norm_sq, h3]; norm_num, by rw [real_inner_comm]; exact h4, by rw [real_inner_comm]; exact h5, by rw [real_inner_comm]; exact h6⟩

theorem fr_along (F : IsFrame a b n) (z : Fin 3 → ℤ) : ⟪along (fr s a b n) z, a⟫_ℝ = z 0 ∧ ⟪along (fr s a b n) z, b⟫_ℝ = s * (z 1 + z 2) ∧ ⟪along (fr s a b n) z, n⟫_ℝ = s * (z 1 - z 2) := by
  obtain ⟨aa, bb, nn, ba, na, nb⟩ := self F
  have ab := F.2.2.2.1; have an := F.2.2.2.2.1; have bn := F.2.2.2.2.2
  have e1 : along (fr s a b n) z = (z 0 : ℝ) • a + (z 1 : ℝ) • (s • (b + n)) + (z 2 : ℝ) • (s • (b - n)) := by unfold along; rw [Fin.sum_univ_three]; rfl
  rw [e1]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, aa, bb, nn, ba, na, nb, ab, an, bn]
  refine ⟨by ring, by ring, by ring⟩

theorem fr_orthonormal (F : IsFrame a b n) (s2 : 2 * s ^ 2 = 1) : Orthonormal ℝ (fr s a b n) := by
  obtain ⟨aa, bb, nn, ba, na, nb⟩ := self F
  have ab := F.2.2.2.1; have an := F.2.2.2.2.1; have bn := F.2.2.2.2.2
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [-real_inner_self_eq_norm_sq, -inner_self_eq_norm_sq_to_K, fr, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right, aa, bb, nn, ba, na, nb, ab, an, bn] <;> first | linear_combination s2 | linarith

/-- The ray `v` has the direction `z` of the figure. -/
theorem fit (F : IsFrame a b n) {v : V} {c0 c1 c2 : ℝ} (c : Co x a b n v c0 c1 c2) (z : Fin 3 → ℤ) (t : ℝ) (h0 : c0 = t * z 0) (h1 : c1 = t * (s * (z 1 + z 2))) (h2 : c2 = t * (s * (z 1 - z 2))) :
    ∃ r : ℝ, x v = r • along (fr s a b n) z := by
  obtain ⟨r, -, k0, k1, k2⟩ := c
  obtain ⟨g0, g1, g2⟩ := fr_along (s := s) F z
  exact ⟨r * t, smul_of F _ (by rw [k0, g0, h0]; ring) (by rw [k1, g1, h1]; ring) (by rw [k2, g2, h2]; ring)⟩

/-- The base `k` is the line `i` of the figure. -/
def Row (x : V → E) (e : Fin 9 → Fin 3 → V) (f : Fin 3 → E) (k : Fin 9) (i : Fin 6) : Prop := ∃ τ : Equiv.Perm (Fin 3), ∀ m, ∃ r : ℝ, x (e k (τ m)) = r • along f (lines i m)

theorem row_of (B : Bases x e) {f : Fin 3 → E} {k : Fin 9} {i : Fin 6} {u0 u1 u2 : V} (hT : StrongLinks.setOf e k = {u0, u1, u2}) (h0 : ∃ r : ℝ, x u0 = r • along f (lines i 0)) (h1 : ∃ r : ℝ, x u1 = r • along f (lines i 1))
    (h2 : ∃ r : ℝ, x u2 = r • along f (lines i 2)) : Row x e f k i := by
  let u : Fin 3 → V := ![u0, u1, u2]
  have im : StrongLinks.setOf e k = univ.image u := by
    rw [hT]; ext v; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]; simp [u, eq_comm]
  have inj : Function.Injective u := by
    have c := (B.clique k).card_eq
    rw [im] at c
    exact fun m m' h => card_image_iff.1 (c.trans (by simp : 3 = (univ : Finset (Fin 3)).card)) (mem_coe.2 (mem_univ m)) (mem_coe.2 (mem_univ m')) h
  have ex : ∀ m, ∃ t, e k t = u m := fun m => StrongLinks.mem_setOf.1 (im ▸ mem_image_of_mem u (mem_univ m))
  choose t ht using ex
  have tj : Function.Injective t := fun m m' h => inj (by rw [← ht, ← ht, h])
  refine ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.1 tj), fun m => ?_⟩
  rw [Equiv.ofBijective_apply, ht]
  fin_cases m; exacts [h0, h1, h2]

/-- **A loose base** with `t² = 1`, `a² = b² = 1/2`. -/
theorem loose_row (B : Bases x e) (F : IsFrame a b n) (s2 : 2 * s ^ 2 = 1) {k : Fin 9} {h p q : V} {p1 p2 : ℝ} (hT : StrongLinks.setOf e k = {h, p, q}) (ch : Co x a b n h 0 p2 (-p1)) (cp : Co x a b n p 1 p1 p2) (cq : Co x a b n q 1 (-p1) (-p2))
    (h1 : p1 = s ∨ p1 = -s) : (p1 = p2 → Row x e (fr s a b n) k 0) ∧ (p1 = -p2 → Row x e (fr s a b n) k 1) := by
  have hT' : StrongLinks.setOf e k = {h, q, p} := by rw [hT]; congr 1; exact pair_comm _ _
  constructor
  · intro h2; subst h2
    rcases h1 with rfl | rfl
    · exact row_of B hT (fit F ch _ 1 (by simp [lines]) (by simp [lines]) (by simp [lines])) (fit F cp _ 1 (by simp [lines]) (by simp [lines]) (by simp [lines])) (fit F cq _ 1 (by simp [lines]) (by simp [lines]) (by simp [lines]))
    · exact row_of B hT' (fit F ch _ (-1) (by simp [lines]) (by simp [lines]) (by simp [lines])) (fit F cq _ 1 (by simp [lines]) (by simp [lines]) (by simp [lines])) (fit F cp _ 1 (by simp [lines]) (by simp [lines]) (by simp [lines]))
  · intro h2
    obtain rfl : p2 = -p1 := by linarith
    rcases h1 with rfl | rfl
    · exact row_of B hT (fit F ch _ (-1) (by simp [lines]) (by simp [lines]) (by simp [lines])) (fit F cp _ 1 (by simp [lines]) (by simp [lines]) (by simp [lines])) (fit F cq _ 1 (by simp [lines]) (by simp [lines]) (by simp [lines]))
    · exact row_of B hT' (fit F ch _ 1 (by simp [lines]) (by simp [lines]) (by simp [lines])) (fit F cq _ 1 (by simp [lines]) (by simp [lines]) (by simp [lines])) (fit F cp _ 1 (by simp [lines]) (by simp [lines]) (by simp [lines]))

theorem slope_cases (s2 : 2 * s ^ 2 = 1) {g : ℝ} (h : Slope s g) : g = s ∨ g = -(2 * s) := by
  have s0 : s ≠ 0 := fun k => by rw [k] at s2; norm_num at s2
  rcases h with h | h
  · exact .inl h.symm
  · exact .inr (mul_left_cancel₀ s0 (by rw [h]; linarith))

/-- **A base through `Y`**. -/
theorem y_row (B : Bases x e) (F : IsFrame a b n) (s2 : 2 * s ^ 2 = 1) {k : Fin 9} {W v w : V} {g : ℝ} (hT : StrongLinks.setOf e k = {W, v, w}) (cW : Co x a b n W 0 1 0) (cv : Co x a b n v 1 0 g) (cw : Co x a b n w g 0 (-1)) :
    (Slope s g → Row x e (fr s a b n) k 2) ∧ (Slope (-s) g → Row x e (fr s a b n) k 3) := by
  have hT' : StrongLinks.setOf e k = {W, w, v} := by rw [hT]; congr 1; exact pair_comm _ _
  constructor <;> intro h
  · rcases slope_cases s2 h with hg | hg <;> rw [hg] at cv cw
    · exact row_of B hT (fit F cW _ s (by simp [lines]) (by simp [lines]; linarith) (by simp [lines])) (fit F cv _ (1 / 2) (by simp [lines]) (by simp [lines]) (by simp [lines]; ring)) (fit F cw _ s (by simp [lines]) (by simp [lines]) (by simp [lines]; linarith))
    · exact row_of B hT' (fit F cW _ s (by simp [lines]) (by simp [lines]; linarith) (by simp [lines])) (fit F cw _ (-s) (by simp [lines]; ring) (by simp [lines]) (by simp [lines]; linarith)) (fit F cv _ 1 (by simp [lines]) (by simp [lines]) (by simp [lines]; ring))
  · rcases slope_cases (s := -s) (by linarith) h with hg | hg <;> rw [hg] at cv cw
    · exact row_of B hT (fit F cW _ s (by simp [lines]) (by simp [lines]; linarith) (by simp [lines])) (fit F cv _ (1 / 2) (by simp [lines]) (by simp [lines]) (by simp [lines]; ring)) (fit F cw _ (-s) (by simp [lines]) (by simp [lines]) (by simp [lines]; linarith))
    · exact row_of B hT' (fit F cW _ s (by simp [lines]) (by simp [lines]; linarith) (by simp [lines])) (fit F cw _ s (by simp [lines]; ring) (by simp [lines]) (by simp [lines]; linarith)) (fit F cv _ 1 (by simp [lines]) (by simp [lines]) (by simp [lines]; ring))

/-- **A base through `Z`**. -/
theorem z_row (B : Bases x e) (F : IsFrame a b n) (s2 : 2 * s ^ 2 = 1) {k : Fin 9} {W v w : V} {g : ℝ} (hT : StrongLinks.setOf e k = {W, v, w}) (cW : Co x a b n W 0 0 1) (cv : Co x a b n v 1 g 0) (cw : Co x a b n w g (-1) 0) :
    (Slope s g → Row x e (fr s a b n) k 4) ∧ (Slope (-s) g → Row x e (fr s a b n) k 5) := by
  have hT' : StrongLinks.setOf e k = {W, w, v} := by rw [hT]; congr 1; exact pair_comm _ _
  constructor <;> intro h
  · rcases slope_cases s2 h with hg | hg <;> rw [hg] at cv cw
    · exact row_of B hT (fit F cW _ s (by simp [lines]) (by simp [lines]) (by simp [lines]; linarith)) (fit F cv _ (1 / 2) (by simp [lines]) (by simp [lines]; ring) (by simp [lines])) (fit F cw _ s (by simp [lines]) (by simp [lines]; linarith) (by simp [lines]))
    · exact row_of B hT' (fit F cW _ s (by simp [lines]) (by simp [lines]) (by simp [lines]; linarith)) (fit F cw _ (-s) (by simp [lines]; ring) (by simp [lines]; linarith) (by simp [lines])) (fit F cv _ 1 (by simp [lines]) (by simp [lines]; ring) (by simp [lines]))
  · rcases slope_cases (s := -s) (by linarith) h with hg | hg <;> rw [hg] at cv cw
    · exact row_of B hT (fit F cW _ s (by simp [lines]) (by simp [lines]) (by simp [lines]; linarith)) (fit F cv _ (1 / 2) (by simp [lines]) (by simp [lines]; ring) (by simp [lines])) (fit F cw _ (-s) (by simp [lines]) (by simp [lines]; linarith) (by simp [lines]))
    · exact row_of B hT' (fit F cW _ s (by simp [lines]) (by simp [lines]) (by simp [lines]; linarith)) (fit F cw _ s (by simp [lines]; ring) (by simp [lines]; linarith) (by simp [lines])) (fit F cv _ 1 (by simp [lines]) (by simp [lines]; ring) (by simp [lines]))

/-- The contact of the two loose bases: `D ⟂ D'`. -/
theorem loose_contact (F : IsFrame a b n) {h p q h' p' q' : V} {p1 p2 p1' p2' : ℝ} (n1 : p1 * p2 ≠ 0) (one : p1 ^ 2 + p2 ^ 2 = 1) (k : (p1' = -p1 ∧ p2' = p2) ∨ (p1' = p1 ∧ p2' = -p2))
    (ch : Co x a b n h 0 p2 (-p1)) (cp : Co x a b n p 1 p1 p2) (cq : Co x a b n q 1 (-p1) (-p2)) (ch' : Co x a b n h' 0 p2' (-p1')) (cp' : Co x a b n p' 1 p1' p2') (cq' : Co x a b n q' 1 (-p1') (-p2'))
    {u v : V} (hu : u ∈ ({h, p, q} : Finset V)) (hv : v ∈ ({h', p', q'} : Finset V)) (o : ⟪x u, x v⟫_ℝ = 0) : p1 ^ 2 = p2 ^ 2 := by
  have z1 : 0 < p1 ^ 2 := by have := (mul_ne_zero_iff.1 n1).1; positivity
  have z2 : 0 < p2 ^ 2 := by have := (mul_ne_zero_iff.1 n1).2; positivity
  simp only [mem_insert, mem_singleton] at hu hv
  rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
  first
  | (have := ch.adj F ch' o; linarith)
  | (have := ch.adj F cp' o; exact (n1 (by linarith)).elim)
  | (have := ch.adj F cq' o; exact (n1 (by linarith)).elim)
  | (have := cp.adj F ch' o; exact (n1 (by linarith)).elim)
  | (have := cq.adj F ch' o; exact (n1 (by linarith)).elim)
  | (have := cp.adj F cp' o; exfalso; linarith)
  | (have := cp.adj F cq' o; exfalso; linarith)
  | (have := cq.adj F cp' o; exfalso; linarith)
  | (have := cq.adj F cq' o; exfalso; linarith)

/-- The order of the bases in the figure. -/
theorem order_exists : ∀ u v w : Bool, ∃ ρ : Equiv.Perm (Fin 9), ρ 0 = (bif u then 0 else 1) ∧ ρ 1 = (bif u then 1 else 0) ∧ ρ 2 = (bif v then 2 else 3) ∧ ρ 3 = (bif v then 3 else 2) ∧ ρ 4 = (bif w then 4 else 5) ∧ ρ 5 = (bif w then 5 else 4) ∧
    ρ 6 = 6 ∧ ρ 7 = 7 ∧ ρ 8 = 8 := by
  intro u v w
  refine ⟨(bif u then 1 else Equiv.swap 0 1) * (bif v then 1 else Equiv.swap 2 3) * (bif w then 1 else Equiv.swap 4 5), ?_⟩
  revert u v w; decide +kernel

/-- **Section 5.** -/
theorem figure_of (B : Bases x e) {σ : Equiv.Perm (Fin 9)} (N : Normal x e σ X Y Z) : ∃ f σ', Figure x e f σ' ∧ Free x e f σ' := by
  have hx := B.rays
  have A := axes hx N.XY N.XZ N.YZ
  generalize ‖x X‖⁻¹ • x X = a at A; generalize ‖x Y‖⁻¹ • x Y = b at A; generalize ‖x Z‖⁻¹ • x Z = n at A
  have F := A.F
  obtain ⟨aa, bb, nn, ba, na, nb⟩ := self F
  have ab := F.2.2.2.1; have an := F.2.2.2.2.1; have bn := F.2.2.2.2.2
  have unitco : ∀ {W : V} {c : E}, (∀ u, ⟪u, c⟫_ℝ = 0 → ⟪x W, u⟫_ℝ = 0) → ⟪c, c⟫_ℝ = 1 → ⟪x W, c⟫_ℝ ≠ 0 ∧ x W = ⟪x W, c⟫_ℝ • c := fun {W c} h cc => by
    have e1 : x W - ⟪x W, c⟫_ℝ • c = 0 := by
      have o : ⟪x W - ⟪x W, c⟫_ℝ • c, c⟫_ℝ = 0 := by rw [inner_sub_left, real_inner_smul_left, cc]; ring
      have o2 := h _ o
      have o3 : ⟪c, x W - ⟪x W, c⟫_ℝ • c⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      exact (inner_sub_left _ _ _).trans (by rw [real_inner_smul_left, o2, o3]; ring)
    have e1 := sub_eq_zero.1 e1
    exact ⟨fun k => hx.1 W (by rw [e1, k, zero_smul]), e1⟩
  obtain ⟨X0, eX⟩ := unitco (fun u => (A.X u).1) aa
  obtain ⟨Y0, eY⟩ := unitco (fun u => (A.Y u).1) bb
  obtain ⟨Z0, eZ⟩ := unitco (fun u => (A.Z u).1) nn
  have cX : Co x a b n X 1 0 0 := ⟨_, X0, by ring, by rw [eX, real_inner_smul_left, ab]; ring, by rw [eX, real_inner_smul_left, an]; ring⟩
  have cY : Co x a b n Y 0 1 0 := ⟨_, Y0, by rw [eY, real_inner_smul_left, ba]; ring, by ring, by rw [eY, real_inner_smul_left, bn]; ring⟩
  have cZ : Co x a b n Z 0 0 1 := ⟨_, Z0, by rw [eZ, real_inner_smul_left, na]; ring, by rw [eZ, real_inner_smul_left, nb]; ring, by ring⟩
  have cq := fun k => B.clique (σ k)
  have out : ∀ k : Fin 9, k = 0 ∨ k = 1 → X ∉ StrongLinks.setOf e (σ k) ∧ Y ∉ StrongLinks.setOf e (σ k) ∧ Z ∉ StrongLinks.setOf e (σ k) := fun k hk => by
    rw [N.hX, N.hY, N.hZ]; rcases hk with rfl | rfl <;> decide
  -- a loose base shares no ray
  have alone : ∀ k : Fin 9, k = 0 ∨ k = 1 → ∀ l, k ≠ l → ∀ v, v ∈ StrongLinks.setOf e (σ k) → v ∉ StrongLinks.setOf e (σ l) := fun k hk l kl v h1 h2 => by
    obtain ⟨o1, o2, o3⟩ := out k hk
    rcases N.only v k l kl h1 h2 with rfl | rfl | rfl
    exacts [o1 h1, o2 h1, o3 h1]
  have nosh : ∀ k : Fin 9, k = 0 ∨ k = 1 → ∀ l, k ≠ l → ¬Share e (σ k) (σ l) := fun k hk l kl q => by
    obtain ⟨v, h1, h2⟩ := share_iff.1 q; exact alone k hk l kl v h1 h2
  obtain ⟨h, p, q, p1, p2, q1, q2, T0, O, ch, cp, cq0⟩ := loose_form hx A (cq 0) (out 0 (.inl rfl)).1 (N.useX 0 (.inl rfl)) (N.noY 0 (.inl rfl)) (N.noZ 0 (.inl rfl))
  obtain ⟨h', p', q', p1', p2', q1', q2', T1, O', ch', cp', cq1⟩ := loose_form hx A (cq 1) (out 1 (.inr rfl)).1 (N.useX 1 (.inr rfl)) (N.noY 1 (.inr rfl)) (N.noZ 1 (.inr rfl))
  have yb := fun k (hk : k = 2 ∨ k = 3) => twofold_form hx A (cq k) ((N.hY k).2 hk) (by rw [N.hX]; rcases hk with rfl | rfl <;> decide) (by rw [N.hZ]; rcases hk with rfl | rfl <;> decide) N.XY N.YZ
  have zb := fun k (hk : k = 4 ∨ k = 5) => twofold_form hx A.swap (cq k) ((N.hZ k).2 hk) (by rw [N.hX]; rcases hk with rfl | rfl <;> decide) (by rw [N.hY]; rcases hk with rfl | rfl <;> decide) N.XZ N.YZ.symm
  obtain ⟨v2, w2, g2, T2, g20, cv2, cw2⟩ := yb 2 (.inl rfl); obtain ⟨v3, w3, g3, T3, g30, cv3, cw3⟩ := yb 3 (.inr rfl)
  obtain ⟨v4, w4, g4, T4, g40, cv4, cw4⟩ := zb 4 (.inl rfl); obtain ⟨v5, w5, g5, T5, g50, cv5, cw5⟩ := zb 5 (.inr rfl)
  have p10 : p1 ≠ 0 := fun k => by have := O.one; rw [k] at this; simp at this
  have p20 : p2 ≠ 0 := fun k => by have := O.two; rw [k] at this; simp at this
  have p10' : p1' ≠ 0 := fun k => by have := O'.one; rw [k] at this; simp at this
  have p20' : p2' ≠ 0 := fun k => by have := O'.two; rw [k] at this; simp at this
  -- the slopes
  have sy : ∀ k (hk : k = 0 ∨ k = 1) l (_ : l = 2 ∨ l = 3) {h p q v w : V} {p1 p2 q1 q2 g : ℝ}, StrongLinks.setOf e (σ k) = {h, p, q} → StrongLinks.setOf e (σ l) = {Y, v, w} → p1 ≠ 0 → g ≠ 0 → Co x a b n h 0 p2 (-p1) → Co x a b n p 1 p1 p2 → Co x a b n q 1 q1 q2 →
      Co x a b n v 1 0 g → Co x a b n w g 0 (-1) → Slope p2 g ∨ Slope q2 g := fun k hk l hl {h p q v w p1 p2 q1 q2 g} Tk Tl p0 g0 ch cp cq cv cw => by
    have kl : k ≠ l := by rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> decide
    obtain ⟨u, hu, z, hz, o⟩ := N.hit k l kl (nosh k hk l kl)
    exact slope_hit F (neg_ne_zero.2 p0) g0 ch cp cq cv cw (Tk ▸ hu) (Tl ▸ hz) (N.noY k hk u hu) o
  have sz : ∀ k (hk : k = 0 ∨ k = 1) l (_ : l = 4 ∨ l = 5) {h p q v w : V} {p1 p2 q1 q2 g : ℝ}, StrongLinks.setOf e (σ k) = {h, p, q} → StrongLinks.setOf e (σ l) = {Z, v, w} → p2 ≠ 0 → g ≠ 0 → Co x a b n h 0 p2 (-p1) → Co x a b n p 1 p1 p2 → Co x a b n q 1 q1 q2 →
      Co x a n b v 1 0 g → Co x a n b w g 0 (-1) → Slope p1 g ∨ Slope q1 g := fun k hk l hl {h p q v w p1 p2 q1 q2 g} Tk Tl p0 g0 ch cp cq cv cw => by
    have kl : k ≠ l := by rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> decide
    obtain ⟨u, hu, z, hz, o⟩ := N.hit k l kl (nosh k hk l kl)
    exact slope_hit A.swap.F p0 g0 ch.swap cp.swap cq.swap cv cw (Tk ▸ hu) (Tl ▸ hz) (N.noZ k hk u hu) o
  -- different bases through the same twofold ray
  have apart : ∀ {a b n : E} {k l : Fin 9} {W v w v' w' : V} {g g' : ℝ}, IsFrame a b n → k ≠ l → Co x a b n W 0 1 0 → StrongLinks.setOf e (σ k) = {W, v, w} → StrongLinks.setOf e (σ l) = {W, v', w'} → g' ≠ 0 →
      Co x a b n v 1 0 g → Co x a b n v' 1 0 g' → Co x a b n w' g' 0 (-1) → g ≠ g' ∧ g * g' ≠ -1 := fun {a b n k l W v w v' w' g g'} F kl cW Tk Tl g0 cv cv' cw' => by
    have vW : W ≠ v := fun k => by
      obtain ⟨r, -, h0, -⟩ := cW; obtain ⟨r', r0, h0', -⟩ := cv
      rw [← k, h0] at h0'; exact r0 (by linarith)
    have hv : v ∈ StrongLinks.setOf e (σ k) := by rw [Tk]; simp
    have hW : W ∈ StrongLinks.setOf e (σ k) := by rw [Tk]; simp
    have hW' : W ∈ StrongLinks.setOf e (σ l) := by rw [Tl]; simp
    have no : v ∉ StrongLinks.setOf e (σ l) := fun q => kl (σ.injective (two_common B vW hW hv hW' q))
    refine ⟨fun k => no ?_, fun k => no ?_⟩
    · subst k; rw [cv.same F hx cv', Tl]; simp
    · rw [cv.same F hx (cw'.scale g0 (by ring) (by ring) (by linarith)), Tl]; simp
  obtain ⟨n1, n2⟩ := apart F (by decide) cY T2 T3 g30 cv2 cv3 cw3
  obtain ⟨n3, n4⟩ := apart A.swap.F (by decide) cZ.swap T4 T5 g50 cv4 cv5 cw5
  have hp : p ∈ StrongLinks.setOf e (σ 0) := by rw [T0]; simp
  have hq : q ∈ StrongLinks.setOf e (σ 0) := by rw [T0]; simp
  have hp' : p' ∈ StrongLinks.setOf e (σ 1) := by rw [T1]; simp
  have a0 := sy 0 (.inl rfl) 2 (.inl rfl) T0 T2 p10 g20 ch cp cq0 cv2 cw2
  have a1 := sy 0 (.inl rfl) 3 (.inr rfl) T0 T3 p10 g30 ch cp cq0 cv3 cw3
  have c0 := sz 0 (.inl rfl) 4 (.inl rfl) T0 T4 p20 g40 ch cp cq0 cv4 cw4
  have c1 := sz 0 (.inl rfl) 5 (.inr rfl) T0 T5 p20 g50 ch cp cq0 cv5 cw5
  obtain ⟨e1, e2, one, pm⟩ := second_loose O O' n1 n2 n3 n4 a0 a1 (sy 1 (.inr rfl) 2 (.inl rfl) T1 T2 p10' g20 ch' cp' cq1 cv2 cw2) (sy 1 (.inr rfl) 3 (.inr rfl) T1 T3 p10' g30 ch' cp' cq1 cv3 cw3)
    c0 c1 (sz 1 (.inr rfl) 4 (.inl rfl) T1 T4 p20' g40 ch' cp' cq1 cv4 cw4) (sz 1 (.inr rfl) 5 (.inr rfl) T1 T5 p20' g50 ch' cp' cq1 cv5 cw5)
    (fun k => alone 0 (.inl rfl) 1 (by decide) p hp (by rw [cp.same F hx (by rw [k.1, k.2]; exact cp')]; exact hp'))
    (fun k => alone 0 (.inl rfl) 1 (by decide) q hq (by rw [cq0.same F hx (by rw [k.1, k.2]; exact cp')]; exact hp'))
  subst e1 e2
  obtain ⟨e3, e4, pm'⟩ : q1' = -p1' ∧ q2' = -p2' ∧ ((p1' = -p1 ∧ p2' = p2) ∨ (p1' = p1 ∧ p2' = -p2)) := by
    rcases pm with ⟨r1, r2, r3, r4⟩ | ⟨r1, r2, r3, r4⟩
    · exact ⟨by rw [r3, r1]; ring, by rw [r4, r2], .inl ⟨r1, r2⟩⟩
    · exact ⟨by rw [r3, r1], by rw [r4, r2]; ring, .inr ⟨r1, r2⟩⟩
  subst e3 e4
  have half : p1 ^ 2 = p2 ^ 2 := by
    obtain ⟨u, hu, z, hz, o⟩ := N.hit 0 1 (by decide) (nosh 0 (.inl rfl) 1 (by decide))
    exact loose_contact F (mul_ne_zero p10 p20) one pm' ch cp cq0 ch' cp' cq1 (T0 ▸ hu) (T1 ▸ hz) o.2
  have s2 : 2 * p1 ^ 2 = 1 := by linarith
  have s2' : 2 * p1' ^ 2 = 1 := by rcases pm' with ⟨r, -⟩ | ⟨r, -⟩ <;> rw [r] <;> linarith
  have pmp : p1 = p2 ∨ p1 = -p2 := sq_eq_sq_iff_eq_or_eq_neg.1 half
  let f := fr p1 a b n
  have U := loose_row B F s2 T0 ch cp cq0 (.inl rfl)
  have V' := loose_row (s := p1) B F s2 T1 ch' cp' cq1 (by rcases pm' with ⟨r, -⟩ | ⟨r, -⟩; exacts [.inr r, .inl r])
  have R01 : ∃ u : Bool, Row x e f (σ (bif u then 0 else 1)) 0 ∧ Row x e f (σ (bif u then 1 else 0)) 1 := by
    rcases pmp with k | k
    · exact ⟨true, U.1 k, V'.2 (by rcases pm' with ⟨r, r'⟩ | ⟨r, r'⟩ <;> rw [r, r', k]; ring)⟩
    · exact ⟨false, V'.1 (by rcases pm' with ⟨r, r'⟩ | ⟨r, r'⟩ <;> rw [r, r', k]; ring), U.2 k⟩
  have split : ∀ {t g g' : ℝ}, (t = p1 ∨ t = -p1) → g ≠ g' → g * g' ≠ -1 → (Slope t g ∨ Slope (-t) g) → (Slope t g' ∨ Slope (-t) g') → (Slope p1 g ∧ Slope (-p1) g') ∨ (Slope (-p1) g ∧ Slope p1 g') := fun {t g g'} ht n1 n2 h h' => by
    have m := matching n1 n2 h h'
    rcases ht with rfl | rfl
    · exact m
    · rw [neg_neg] at m; exact m.symm
  have Y2 := y_row B F s2 T2 cY cv2 cw2; have Y3 := y_row B F s2 T3 cY cv3 cw3
  have Z4 := z_row B F s2 T4 cZ cv4.swap cw4.swap; have Z5 := z_row B F s2 T5 cZ cv5.swap cw5.swap
  have R23 : ∃ u : Bool, Row x e f (σ (bif u then 2 else 3)) 2 ∧ Row x e f (σ (bif u then 3 else 2)) 3 := by
    rcases split (pmp.elim (fun k => .inl k.symm) fun k => .inr (by linarith)) n1 n2 a0 a1 with ⟨r, r'⟩ | ⟨r, r'⟩
    exacts [⟨true, Y2.1 r, Y3.2 r'⟩, ⟨false, Y3.1 r', Y2.2 r⟩]
  have R45 : ∃ u : Bool, Row x e f (σ (bif u then 4 else 5)) 4 ∧ Row x e f (σ (bif u then 5 else 4)) 5 := by
    rcases split (.inl rfl) n3 n4 c0 c1 with ⟨r, r'⟩ | ⟨r, r'⟩
    exacts [⟨true, Z4.1 r, Z5.2 r'⟩, ⟨false, Z5.1 r', Z4.2 r⟩]
  obtain ⟨u, r0, r1⟩ := R01; obtain ⟨v, r2, r3⟩ := R23; obtain ⟨w, r4, r5⟩ := R45
  obtain ⟨ρ, o0, o1, o2, o3, o4, o5, o6, o7, o8⟩ := order_exists u v w
  have rows : ∀ i : Fin 6, Row x e f (σ (ρ (Fin.castLE (by decide) i))) i := by
    intro i; fin_cases i
    exacts [(congrArg σ o0) ▸ r0, (congrArg σ o1) ▸ r1, (congrArg σ o2) ▸ r2, (congrArg σ o3) ▸ r3, (congrArg σ o4) ▸ r4, (congrArg σ o5) ▸ r5]
  have high : ∀ i : Fin 3, ρ (Fin.natAdd 6 i) = Fin.natAdd 6 i := by intro i; fin_cases i; exacts [o6, o7, o8]
  have ff := fr_orthonormal F s2
  refine ⟨f, ρ.trans σ, ⟨ff, rows, fun i => ?_⟩, fun i m z hz r k => ?_⟩
  · have : X ∈ StrongLinks.setOf e (σ (Fin.natAdd 6 i)) := (N.hX _).2 (by fin_cases i <;> decide)
    obtain ⟨m, hm⟩ := StrongLinks.mem_setOf.1 this
    exact ⟨m, _, by rw [Equiv.trans_apply, high, hm]; exact eX⟩
  · rw [Equiv.trans_apply, high] at k
    obtain ⟨j, hj⟩ : ∃ j : Fin 6, lines j 0 = z := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨4, rfl⟩]
    obtain ⟨τ, hτ⟩ := rows j
    obtain ⟨r', hr'⟩ := hτ 0
    rw [hj] at hr'
    have r0' : r' ≠ 0 := fun q => hx.1 _ (by rw [hr', q, zero_smul])
    have same : e (σ (Fin.natAdd 6 i)) m = e (σ (ρ (Fin.castLE (by decide) j))) (τ 0) := by
      by_contra ne
      exact hx.2 _ _ (Ne.symm ne) (r / r') (by rw [k, hr', smul_smul, div_mul_cancel₀ _ r0'])
    have m1 : e (σ (Fin.natAdd 6 i)) m ∈ StrongLinks.setOf e (σ (Fin.natAdd 6 i)) := StrongLinks.mem_setOf.2 ⟨m, rfl⟩
    have m2 : e (σ (Fin.natAdd 6 i)) m ∈ StrongLinks.setOf e (σ (ρ (Fin.castLE (by decide) j))) := same ▸ StrongLinks.mem_setOf.2 ⟨_, rfl⟩
    have ne : Fin.natAdd 6 i ≠ ρ (Fin.castLE (by decide) j) := fun q => by
      rw [← high] at q; have := congrArg Fin.val (ρ.injective q); simp at this; omega
    have z0 : z 0 = 0 := by rw [← hj]; revert hz; fin_cases j <;> simp [lines]
    rcases N.only _ _ _ ne m1 m2 with q | q | q
    · rw [q] at k
      have := (fr_along (s := p1) F z).1
      apply X0; rw [k, real_inner_smul_left, this, z0]; simp
    · rw [q, N.hY] at m1; revert m1; fin_cases i <;> decide
    · rw [q, N.hZ] at m1; revert m1; fin_cases i <;> decide

end FourteenContacts
