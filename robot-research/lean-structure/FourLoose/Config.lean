import FourLoose.Types
import FourLoose.Approx

/-!
# The common setting of parts I and II

`Config X y u L`: the 17 active rays `X i`, `i < 17`, and four more bases `y a`, all rays different, in the coordinates `L` of the family for `u`.
`Concl X y`: a selection for all 14 bases.  `Has X y a h`: the base `y a` has the contacts of the head `h`.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FourLoose

/-- The setting. -/
structure Config (X : ℕ → E) (y : Fin 4 → Fin 3 → E) (u : ℝ) (L : E ≃ₗ[ℝ] V3) : Prop where
  rays : Rays 17 X
  off : ∀ a, Off 17 X (y a)
  ap : ∀ a b, a ≠ b → ∀ j k, ∀ r : ℝ, y b k ≠ r • y a j
  adj : ∀ i < 17, ∀ j, Nat.testBit (am i) j = true → j < 17 ∧ ⟪X i, X j⟫_ℝ = 0
  h1 : 1 < u
  h2 : u ^ 2 < 1 + u
  form : ∀ p q, ⟪p, q⟫_ℝ = form u (L p) (L q)
  par : ∀ i < 17, Par (L (X i)) (rv u i)

/-- The ten bases with whole numbers. -/
def tens : List (ℕ × ℕ × ℕ) := [(0, 5, 9), (0, 1, 11), (1, 2, 7), (2, 3, 6), (3, 4, 10), (4, 8, 12), (5, 6, 13), (7, 8, 14), (9, 10, 15), (11, 12, 16)]

/-- **A selection for the 14 bases.** -/
def Concl (X : ℕ → E) (y : Fin 4 → Fin 3 → E) : Prop :=
  ∃ (s : List ℕ) (c : Fin 4 → Fin 3), (∀ i ∈ s, i < 17) ∧ (∀ b ∈ tens, b.1 ∈ s ∨ b.2.1 ∈ s ∨ b.2.2 ∈ s) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪X i, X j⟫_ℝ ≠ 0) ∧ (∀ i ∈ s, ∀ a, ⟪X i, y a (c a)⟫_ℝ ≠ 0) ∧ ∀ a b, a ≠ b → ⟪y a (c a), y b (c b)⟫_ℝ ≠ 0

/-- Three different slots. -/
def D3 (p q r : Fin 3) : Prop := p ≠ q ∧ p ≠ r ∧ q ≠ r

/-- The contacts of the head: kind 2 `a b | c d`, kind 1 `a b | c | d`, kind 3 `a b c | d`. -/
def Has (X : ℕ → E) (z : Fin 3 → E) (k a b c d : ℕ) : Prop := ∃ p q r, D3 p q r ∧ con X z p a ∧ con X z p b ∧
  ((k = 2 ∧ con X z q c ∧ con X z q d) ∨ (k = 1 ∧ con X z q c ∧ con X z r d) ∨ (k = 3 ∧ con X z p c ∧ con X z q d))

/-- `v` and `w` are on one line. -/
def Co (v w : E) : Prop := ∃ c : ℝ, c ≠ 0 ∧ v = c • w

lemma Co.orth {v w v' w' : E} (h : Co v w) (h' : Co v' w') : ⟪v, v'⟫_ℝ = 0 ↔ ⟪w, w'⟫_ℝ = 0 := by
  obtain ⟨c, c0, rfl⟩ := h; obtain ⟨d, d0, rfl⟩ := h'
  rw [inner_smul_left, inner_smul_right]; simp [c0, d0]

lemma Co.refl (v : E) : Co v v := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
lemma Co.symm {v w : E} (h : Co v w) : Co w v := by
  obtain ⟨c, c0, rfl⟩ := h; exact ⟨c⁻¹, inv_ne_zero c0, by rw [smul_smul, inv_mul_cancel₀ c0, one_smul]⟩
lemma Co.ne {v w : E} (h : Co v w) (h0 : w ≠ 0) : v ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h; exact smul_ne_zero c0 h0
lemma Co.np {v w v' w' : E} (h : Co v w) (h' : Co v' w') (n : ∀ r : ℝ, w' ≠ r • w) (r : ℝ) : v' ≠ r • v := by
  obtain ⟨c, c0, rfl⟩ := h; obtain ⟨d, d0, rfl⟩ := h'
  intro e
  refine n (d⁻¹ * (r * c)) ?_
  rw [← smul_smul, ← smul_smul, ← e, smul_smul, inv_mul_cancel₀ d0, one_smul]

variable {X : ℕ → E} {y : Fin 4 → Fin 3 → E} {u : ℝ} {L : E ≃ₗ[ℝ] V3}

lemma Config.inner_gr (h : Config X y u L) {i j : ℕ} (hi : i < 17) (hj : j < 17) : ∃ c : ℝ, c ≠ 0 ∧ ⟪X i, X j⟫_ℝ = c * gr u i j := by
  obtain ⟨c, c0, hc⟩ := h.par i hi; obtain ⟨d, d0, hd⟩ := h.par j hj
  exact ⟨c * d, mul_ne_zero c0 d0, by rw [h.form, hc, hd, form_smul, form_comm, form_smul, form_comm, gr]; ring⟩

/-! ### The equations for the active rays themselves -/

lemma exc {n : ℕ} (hn : n < 17) : n ∈ List.range 17 := List.mem_range.2 hn

/-- The vector `L⁻¹ (rv u i)`. -/
noncomputable def bas (u : ℝ) (L : E ≃ₗ[ℝ] V3) (i : ℕ) : E := L.symm (rv u i)

lemma Config.bas_co (h : Config X y u L) {i : ℕ} (hi : i < 17) : Co (bas u L i) (X i) := by
  obtain ⟨c, c0, hc⟩ := h.par i hi
  exact Co.symm ⟨c, c0, L.injective (by rw [hc, map_smul, bas, L.apply_symm_apply])⟩

lemma Config.bas_inner (h : Config X y u L) (i j : ℕ) : ⟪bas u L i, bas u L j⟫_ℝ = gr u i j := by
  rw [h.form, bas, bas, L.apply_symm_apply, L.apply_symm_apply, gr]

lemma Config.con_bas (h : Config X y u L) {i : ℕ} (hi : i < 17) (a : Fin 4) (j : Fin 3) : con (bas u L) (y a) j i ↔ con X (y a) j i :=
  (h.bas_co hi).orth (Co.refl _)

/-! ### Which contacts exclude each other -/

lemma near_ok : ∀ i < 17, ∀ j < 17, Nat.testBit (nm i) j = true → ∃ k < 17, Nat.testBit (am i) k = true ∧ Nat.testBit (am j) k = true := by
  have : ((List.range 17).all fun i => (List.range 17).all fun j => !Nat.testBit (nm i) j || (List.range 17).any fun k => Nat.testBit (am i) k && Nat.testBit (am j) k)
      = true := by decide +kernel
  intro i hi j hj h
  have := List.all_eq_true.1 (List.all_eq_true.1 this i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  simp only [h, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true] at this
  obtain ⟨k, h1, h2⟩ := this
  exact ⟨k, List.mem_range.1 h1, h2⟩

lemma Config.same (h : Config X y u L) {a : Fin 4} {p : Fin 3} {i j : ℕ} (hi : i < 17) (hj : j < 17) (ne : i ≠ j) (ci : con X (y a) p i) (cj : con X (y a) p j) :
    okS i j = true := by
  simp only [okS, Bool.and_eq_true, Bool.not_eq_true', beqF, ← Bool.not_eq_true (Nat.testBit _ _)]
  refine ⟨ne, fun b => ?_⟩
  obtain ⟨k, hk, k1, k2⟩ := near_ok i hi j hj b
  exact same_slot h.rays (h.off a) hi hj hk ne ci cj (h.adj i hi k k1).2 (h.adj j hj k k2).2

lemma Config.diff (h : Config X y u L) {a : Fin 4} {p q : Fin 3} (pq : p ≠ q) {i j : ℕ} (hi : i < 17) (hj : j < 17) (ci : con X (y a) p i) (cj : con X (y a) q j) :
    okD i j = true := by
  obtain ⟨ne, o⟩ := diff_slot (h.off a) pq hi hj (h.rays.ne i hi) (h.rays.ne j hj) ci cj
  simp only [okD, Bool.and_eq_true, Bool.not_eq_true', beqF, ← Bool.not_eq_true (Nat.testBit _ _)]
  exact ⟨ne, fun b => o (h.adj i hi j b).2⟩

/-- The parameter is at the head, and the base `a` has its contacts. -/
def Hit (X : ℕ → E) (y : Fin 4 → Fin 3 → E) (u : ℝ) (a : Fin 4) (k a' b c d : ℕ) : Prop := AtHead u k a' b c d ∧ Has X (y a) k a' b c d

section
variable (h : Config X y u L) (hP : u ^ 3 - u - 1 ≠ 0) {a : Fin 4}
include h hP

/-- Two and two contacts: one of the four types for all `u`, or a head. -/
lemma Config.two (no : ∀ k a' b c d, ¬Hit X y u a k a' b c d) {p q : Fin 3} (pq : p ≠ q) {i j m n : ℕ} (hi : i < 17) (hj : j < 17) (hm : m < 17) (hn : n < 17)
    (ij : i < j) (mn : m < n) (c1 : con X (y a) p i) (c2 : con X (y a) p j) (c3 : con X (y a) q m) (c4 : con X (y a) q n) :
    z22 i j m n = true ∨ z22 m n i j = true := by
  obtain ⟨r, r1, r2⟩ := fin3_third p q pq
  have e : ∀ {p q i j m n}, p ≠ q → i < 17 → j < 17 → m < 17 → n < 17 → con X (y a) p i → con X (y a) p j → con X (y a) q m → con X (y a) q n →
      gr u i m * gr u j n - gr u i n * gr u j m = 0 := fun pq hi hj hm hn c1 c2 c3 c4 => by
    have := two_two (h.off a).ne (h.off a).orth pq ((h.con_bas hi a _).2 c1) ((h.con_bas hj a _).2 c2) ((h.con_bas hm a _).2 c3) ((h.con_bas hn a _).2 c4)
    simpa only [h.bas_inner] using this
  have dd : ∀ {p q i j m n}, p ≠ q → i < 17 → j < 17 → m < 17 → n < 17 → con X (y a) p i → con X (y a) p j → con X (y a) q m → con X (y a) q n →
      okD i m = true ∧ okD i n = true ∧ okD j m = true ∧ okD j n = true := fun pq hi hj hm hn c1 c2 c3 c4 =>
    ⟨h.diff pq hi hm c1 c3, h.diff pq hi hn c1 c4, h.diff pq hj hm c2 c3, h.diff pq hj hn c2 c4⟩
  have im : i ≠ m := fun e => by have := (dd pq hi hj hm hn c1 c2 c3 c4).1; subst e; simp [okD] at this
  rcases lt_or_gt_of_ne im with lt | lt
  · obtain ⟨d1, d2, d3, d4⟩ := dd pq hi hj hm hn c1 c2 c3 c4
    rcases type2 h.h1 h.h2 hP ij hj mn hn (Or.inl lt) (h.same hi hj ij.ne c1 c2) (h.same hm hn mn.ne c3 c4) d1 d2 d3 d4 (e pq hi hj hm hn c1 c2 c3 c4) with z | z
    · exact Or.inl z
    · exact absurd ⟨z, p, q, r, ⟨pq, r1.symm, r2.symm⟩, c1, c2, Or.inl ⟨rfl, c3, c4⟩⟩ (no _ _ _ _ _)
  · obtain ⟨d1, d2, d3, d4⟩ := dd pq.symm hm hn hi hj c3 c4 c1 c2
    rcases type2 h.h1 h.h2 hP mn hn ij hj (Or.inl lt) (h.same hm hn mn.ne c3 c4) (h.same hi hj ij.ne c1 c2) d1 d2 d3 d4 (e pq.symm hm hn hi hj c3 c4 c1 c2) with z | z
    · exact Or.inr z
    · exact absurd ⟨z, q, p, r, ⟨pq.symm, r2.symm, r1.symm⟩, c3, c4, Or.inl ⟨rfl, c1, c2⟩⟩ (no _ _ _ _ _)

/-- Two, one and one contacts: a head. -/
lemma Config.one (no : ∀ k a' b c d, ¬Hit X y u a k a' b c d) {p q r : Fin 3} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) {i j m n : ℕ} (hi : i < 17) (hj : j < 17)
    (hm : m < 17) (hn : n < 17) (ij : i < j) (c1 : con X (y a) p i) (c2 : con X (y a) p j) (c3 : con X (y a) q m) (c4 : con X (y a) r n) : False := by
  have go : ∀ {q r m n}, p ≠ q → p ≠ r → q ≠ r → m < 17 → n < 17 → m < n → con X (y a) q m → con X (y a) r n → False := fun {q r m n} pq pr qr hm hn mn c3 c4 => by
    have e := two_one_one (h.off a).ne (h.off a).orth pq pr qr ((h.con_bas hi a _).2 c1) ((h.con_bas hj a _).2 c2) ((h.con_bas hm a _).2 c3) ((h.con_bas hn a _).2 c4)
    simp only [h.bas_inner] at e
    exact no _ _ _ _ _ ⟨type1 h.h1 h.h2 hP ij hj mn hn (h.same hi hj ij.ne c1 c2) (h.diff qr hm hn c3 c4) (h.diff pq hi hm c1 c3) (h.diff pr hi hn c1 c4)
      (h.diff pq hj hm c2 c3) (h.diff pr hj hn c2 c4) e, p, q, r, ⟨pq, pr, qr⟩, c1, c2, Or.inr (Or.inl ⟨rfl, c3, c4⟩)⟩
  have mn : m ≠ n := (diff_slot (h.off a) qr hm hn (h.rays.ne m hm) (h.rays.ne n hn) c3 c4).1
  rcases lt_or_gt_of_ne mn with lt | lt
  · exact go pq pr qr hm hn lt c3 c4
  · exact go pr pq qr.symm hn hm lt c4 c3

/-- Three contacts in one slot and one in another: a head. -/
lemma Config.three (no : ∀ k a' b c d, ¬Hit X y u a k a' b c d) {p q : Fin 3} (pq : p ≠ q) {i j m n : ℕ} (hi : i < 17) (hj : j < 17)
    (hm : m < 17) (hn : n < 17) (ij : i < j) (jm : j < m) (c1 : con X (y a) p i) (c2 : con X (y a) p j) (c3 : con X (y a) p m) (c4 : con X (y a) q n) : False := by
  obtain ⟨r, r1, r2⟩ := fin3_third p q pq
  have e := three_one (h.off a).ne (h.off a).orth ((h.con_bas hi a _).2 c1) ((h.con_bas hj a _).2 c2) ((h.con_bas hm a _).2 c3)
  simp only [h.bas_inner] at e
  exact no _ _ _ _ _ ⟨type3 h.h1 h.h2 hP ij jm hm (h.same hi hj ij.ne c1 c2) (h.same hi hm (by omega) c1 c3) (h.same hj hm jm.ne c2 c3) e n hn (h.diff pq hi hn c1 c4)
    (h.diff pq hj hn c2 c4) (h.diff pq hm hn c3 c4), p, q, r, ⟨pq, r1.symm, r2.symm⟩, c1, c2, Or.inr (Or.inr ⟨rfl, c3, c4⟩)⟩
end

end FourLoose
