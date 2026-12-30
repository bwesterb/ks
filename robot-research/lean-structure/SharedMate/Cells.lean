import SharedMate.Leaf

/-!
# The saving of a gap: cells of the gap and of the angle of the nearest neighbour

`chk` checks one triangle over `ℚ`; `half_of`: a list of checked triangles, one for each cell of `θ`, proves `Half s w` for a
range of gaps `s`.  The cells of `θ` (`Cell`, `Good`) are common to all gaps.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace SharedMate

open TriangleRules (E)
open StarBases Polygon Mates BowtieWings

/-- A triangle with rational corners `(y, t)` and upper bounds `n` of the norms of `(1, y, t)`. -/
structure Tri where
  y0 : ℚ
  t0 : ℚ
  y1 : ℚ
  t1 : ℚ
  y2 : ℚ
  t2 : ℚ
  n0 : ℚ
  n1 : ℚ
  n2 : ℚ

/-- The corner `(y, t)` is good at the ends of the ranges. -/
def chkC (r0 r1 u0 u1 y t n : ℚ) : Bool :=
  0 < y && y < 1 && 0 < t && t < 1 && 0 < n && 1 + y * y + t * t ≤ n * n &&
  (1 - r0 * r0) - 2 * r0 * t < y * (1 + r0 * r0) && 2 * r1 + (1 - r1 * r1) * t < y * (1 + r1 * r1) &&
  1 + u0 * u0 < (1 - u0 * u0) * y + 2 * u0 * t && 1 + u1 * u1 < (1 - u1 * u1) * y + 2 * u1 * t

/-- The triangle has share at least `v` for all gaps in `[2 arctan r0, 2 arctan r1]`, `θ` in `[2 arctan u0, 2 arctan u1]`. -/
def chk (r0 r1 u0 u1 v : ℚ) (T : Tri) : Bool :=
  0 ≤ r0 && r1 ≤ 2 / 5 && 0 ≤ u0 && u1 ≤ 1 && 0 ≤ v &&
  chkC r0 r1 u0 u1 T.y0 T.t0 T.n0 && chkC r0 r1 u0 u1 T.y1 T.t1 T.n1 && chkC r0 r1 u0 u1 T.y2 T.t2 T.n2 &&
  v * (4 * (31416 / 10000) * (T.n0 * T.n1 * T.n2)) ≤ |(T.y1 - T.y0) * (T.t2 - T.t0) - (T.y2 - T.y0) * (T.t1 - T.t0)|

lemma chkC_sound {r0 r1 u0 u1 y t n : ℚ} (h : chkC r0 r1 u0 u1 y t n = true) (a0 : 0 ≤ r0) (a1 : r1 ≤ 2 / 5) (a2 : 0 ≤ u0)
    (a3 : u1 ≤ 1) {s θ : ℝ} (h1 : 2 * Real.arctan r0 ≤ s) (h2 : s ≤ 2 * Real.arctan r1) (h3 : 2 * Real.arctan u0 ≤ θ)
    (h4 : θ ≤ 2 * Real.arctan u1) :
    Corner s θ y t ∧ (0:ℝ) < n ∧ 1 + (y:ℝ) ^ 2 + (t:ℝ) ^ 2 ≤ (n:ℝ) ^ 2 := by
  simp only [chkC, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩, b9⟩ := h
  have b5' : 1 + (y:ℝ) * y + (t:ℝ) * t ≤ (n:ℝ) * n := by exact_mod_cast b5
  have b6' : (1 - (r0:ℝ) * r0) - 2 * r0 * t < y * (1 + (r0:ℝ) * r0) := by exact_mod_cast b6
  have b7' : 2 * (r1:ℝ) + (1 - (r1:ℝ) * r1) * t < y * (1 + (r1:ℝ) * r1) := by exact_mod_cast b7
  have b8' : 1 + (u0:ℝ) * u0 < (1 - (u0:ℝ) * u0) * y + 2 * u0 * t := by exact_mod_cast b8
  have b9' : 1 + (u1:ℝ) * u1 < (1 - (u1:ℝ) * u1) * y + 2 * u1 * t := by exact_mod_cast b9
  refine ⟨corner_of (r₀ := r0) (r₁ := r1) (t₀ := u0) (t₁ := u1) (by exact_mod_cast a0)
    (by have : ((r1:ℚ):ℝ) ≤ ((2 / 5 : ℚ) : ℝ) := by exact_mod_cast a1
        push_cast at this; exact this)
    (by exact_mod_cast a2) (by exact_mod_cast a3) h1 h2 h3 h4
    (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast b3) ?_ ?_ ?_ ?_,
    by exact_mod_cast b4, by nlinarith⟩
  · have : (0:ℝ) < 1 + (r0:ℝ) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, ← sub_div, div_lt_iff₀ this]; nlinarith
  · have : (0:ℝ) < 1 + (r1:ℝ) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, ← add_div, div_lt_iff₀ this]; nlinarith
  · have : (0:ℝ) < 1 + (u0:ℝ) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, lt_div_iff₀ this]; nlinarith
  · have : (0:ℝ) < 1 + (u1:ℝ) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, lt_div_iff₀ this]; nlinarith

lemma chk_sound {r0 r1 u0 u1 v : ℚ} {T : Tri} (h : chk r0 r1 u0 u1 v T = true) {s θ : ℝ} (h1 : 2 * Real.arctan r0 ≤ s)
    (h2 : s ≤ 2 * Real.arctan r1) (h3 : 2 * Real.arctan u0 ≤ θ) (h4 : θ ≤ 2 * Real.arctan u1) {a z d : E} (hf : Frame a z d)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : (v:ℝ) ≤ sh (SuppE s ε a z d θ) := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, c0⟩, c1⟩, c2⟩, c3⟩ := h
  obtain ⟨d0, e0, f0⟩ := chkC_sound c0 a0 a1 a2 a3 h1 h2 h3 h4
  obtain ⟨d1, e1, f1⟩ := chkC_sound c1 a0 a1 a2 a3 h1 h2 h3 h4
  obtain ⟨d2, e2, f2⟩ := chkC_sound c2 a0 a1 a2 a3 h1 h2 h3 h4
  have k := suppE_ge hf (s := s) (θ := θ) hε (y := ![(T.y0:ℝ), T.y1, T.y2]) (t := ![(T.t0:ℝ), T.t1, T.t2])
    (by intro i; fin_cases i; exacts [d0, d1, d2])
  refine le_trans ?_ k
  rw [Fin.prod_univ_three]
  simp only [Matrix.cons_val]
  refine tri_close e0 e1 e2 (by exact_mod_cast a4) f0 f1 f2 ⟨by positivity, by positivity, by positivity, ?_⟩
  have : ((v * (4 * (31416 / 10000) * (T.n0 * T.n1 * T.n2)) : ℚ) : ℝ) ≤
    ((|(T.y1 - T.y0) * (T.t2 - T.t0) - (T.y2 - T.y0) * (T.t1 - T.t0)| : ℚ) : ℝ) := by exact_mod_cast c3
  push_cast at this
  refine le_trans (le_of_eq ?_) this
  norm_num

/-- A cell of `θ` with the saving `e` from the unequal spacing. -/
structure Cell where
  u0 : ℚ
  u1 : ℚ
  e : ℚ

/-- The saving of the cell is right. -/
def Cell.Good (c : Cell) : Prop := ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 → 2 * Real.arctan c.u0 ≤ θ → θ ≤ 2 * Real.arctan c.u1 →
  2 * (c.e:ℝ) ≤ f θ + f (Real.pi / 2 - θ) - 1 / 6 + pA ∧ 2 * (c.e:ℝ) ≤ f θ + 2 * f ((Real.pi / 2 - θ) / 2) - 1 / 6 + pA + pB

/-- The cells follow each other from `u` to `1`. -/
def chain : ℚ → List Cell → Bool
  | u, [] => u == 1
  | u, c :: l => c.u0 == u && chain c.u1 l

lemma chain_mem {θ : ℝ} (h : θ ≤ 2 * Real.arctan 1) : ∀ (l : List Cell) (u : ℚ), chain u l = true → 2 * Real.arctan u < θ →
    ∃ c ∈ l, 2 * Real.arctan c.u0 ≤ θ ∧ θ ≤ 2 * Real.arctan c.u1
  | [], u, hc, hu => by
    simp only [chain, beq_iff_eq] at hc; subst hc; push_cast at hu; linarith
  | c :: l, u, hc, hu => by
    simp only [chain, Bool.and_eq_true, beq_iff_eq] at hc
    rcases le_or_gt θ (2 * Real.arctan c.u1) with h1 | h1
    · exact ⟨c, by simp, by rw [hc.1]; exact hu.le, h1⟩
    · obtain ⟨c', m, h2⟩ := chain_mem h l c.u1 hc.2 h1
      exact ⟨c', List.mem_cons_of_mem _ m, h2⟩

/-- Every cell has saving at least `w`, with its triangle or without. -/
def chkAll (r0 r1 w : ℚ) : List Cell → List (Option Tri) → Bool
  | [], _ => true
  | c :: l, [] => w ≤ c.e && chkAll r0 r1 w l []
  | c :: l, none :: L => w ≤ c.e && chkAll r0 r1 w l L
  | c :: l, some T :: L => chk r0 r1 c.u0 c.u1 (w - c.e) T && chkAll r0 r1 w l L

lemma chkAll_sound {r0 r1 w : ℚ} {s : ℝ} (h1 : 2 * Real.arctan r0 ≤ s) (h2 : s ≤ 2 * Real.arctan r1) :
    ∀ (l : List Cell) (L : List (Option Tri)), chkAll r0 r1 w l L = true → ∀ c ∈ l, ∀ θ : ℝ, 2 * Real.arctan c.u0 ≤ θ →
      θ ≤ 2 * Real.arctan c.u1 → ∃ r : ℝ, (w:ℝ) ≤ c.e + r ∧ ∀ {a z d : E}, Frame a z d → ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 →
        r ≤ sh (SuppE s ε a z d θ) := by
  have none' : ∀ {c : Cell} {θ : ℝ}, w ≤ c.e → ∃ r : ℝ, (w:ℝ) ≤ c.e + r ∧ ∀ {a z d : E}, Frame a z d → ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 →
        r ≤ sh (SuppE s ε a z d θ) := fun h => ⟨0, by rw [add_zero]; exact_mod_cast h, fun _ _ _ => sh_nonneg _⟩
  intro l
  induction l with
  | nil => intro L _ c hc; simp at hc
  | cons c l ih =>
    intro L hL c' hc' θ h3 h4
    rcases L with _ | ⟨_ | T, L⟩ <;> simp only [chkAll, Bool.and_eq_true, decide_eq_true_eq] at hL <;>
      rcases List.mem_cons.1 hc' with rfl | hc'
    · exact none' hL.1
    · exact ih _ hL.2 c' hc' θ h3 h4
    · exact none' hL.1
    · exact ih _ hL.2 c' hc' θ h3 h4
    · exact ⟨((w - c'.e : ℚ) : ℝ), by push_cast; linarith, fun hf _ hε => chk_sound hL.1 h1 h2 h3 h4 hf hε⟩
    · exact ih _ hL.2 c' hc' θ h3 h4

theorem half_of {l : List Cell} (hl : ∀ c ∈ l, c.Good) (hc : chain 0 l = true) {r0 r1 w : ℚ} {L : List (Option Tri)}
    (h : (w ≤ 17 / 20000 && chkAll r0 r1 w l L) = true) {s : ℝ} (h1 : 2 * Real.arctan r0 ≤ s) (h2 : s ≤ 2 * Real.arctan r1) :
    Half s w := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, fun θ t0 t1 => ?_⟩
  · have : (w:ℝ) ≤ ((17 / 20000 : ℚ) : ℝ) := by exact_mod_cast h.1
    refine this.trans (by norm_num)
  · obtain ⟨c, hcl, h3, h4⟩ := chain_mem (θ := θ) (by rw [Real.arctan_one]; linarith) l 0 hc (by simpa using t0)
    obtain ⟨r, k1, k2⟩ := chkAll_sound h1 h2 l L h.2 c hcl θ h3 h4
    obtain ⟨g1, g2⟩ := hl c hcl θ t0 t1 h3 h4
    exact ⟨c.e, r, k1, g1, g2, k2⟩

/-! ### The unequal spacing -/

lemma one_nonneg {θ : ℝ} (t0 : 0 < θ) (t1 : θ < Real.pi / 2) : 0 ≤ f θ + f (Real.pi / 2 - θ) - 1 / 6 + pA := by
  have j := joint (k := 1) (l := 1) (K := θ) (L := Real.pi / 2 - θ) one_pos one_pos t0.le (by linarith) (by linarith) (by linarith)
  have e := Mates.s_eq 1
  have b := TwoStars.s_one_ge
  push_cast at e
  rw [show (θ + (Real.pi / 2 - θ)) / (1 + 1) = Real.pi / 2 / (1 + 1) by ring, ← e, div_one, div_one] at j
  unfold pA; linarith

lemma two_nonneg {θ : ℝ} (t0 : 0 < θ) (t1 : θ < Real.pi / 2) : 0 ≤ f θ + 2 * f ((Real.pi / 2 - θ) / 2) - 1 / 6 + pA + pB := by
  have j := joint (k := 1) (l := 2) (K := θ) (L := Real.pi / 2 - θ) one_pos two_pos t0.le (by linarith) (by linarith) (by linarith)
  have e := Mates.s_eq 2
  have b := TwoStars.s_one_ge
  have b' := TwoStars.s_two_step
  push_cast at e
  rw [show (θ + (Real.pi / 2 - θ)) / (1 + 2) = Real.pi / 2 / (2 + 1) by ring, show (1 + 2 : ℝ) = 2 + 1 by norm_num, ← e, div_one] at j
  unfold pA pB; linarith

lemma good_zero (u0 u1 : ℚ) : (Cell.mk u0 u1 0).Good := fun θ t0 t1 _ _ => by
  have := one_nonneg t0 t1; have := two_nonneg t0 t1
  push_cast; constructor <;> linarith

/-- The value at a rational tangent, one line; `x`, `x'` the two arctangents. -/
def V1 (r e : ℝ) : Prop := 2 * e ≤ f (2 * Real.arctan r) + f (Real.pi / 2 - 2 * Real.arctan r) - 1 / 6 + pA

def V2 (r e : ℝ) : Prop := 2 * e ≤ f (2 * Real.arctan r) + 2 * f ((Real.pi / 2 - 2 * Real.arctan r) / 2) - 1 / 6 + pA + pB

/-- Cells on the left: `θ ≤ 2 arctan u1 < π/6`. -/
lemma good_left {u0 u1 e : ℚ} {p : ℝ} (h1 : V2 u1 e) (h2 : V1 u1 e) (u : 0 < (u1:ℝ) ∧ 2 * Real.arctan u1 < Real.pi / 6)
    (hq : V2 p (17 / 20000)) (p1 : Real.pi / 6 < 2 * Real.arctan p ∧ 2 * Real.arctan p < Real.pi / 2) (he : e ≤ 17 / 20000) :
    (Cell.mk u0 u1 e).Good := fun θ t0 t1 _ h4 => by
  have hπ := Real.pi_pos
  have he' : (e:ℝ) ≤ 17 / 20000 := by
    have : (e:ℝ) ≤ ((17 / 20000 : ℚ) : ℝ) := by exact_mod_cast he
    refine this.trans (by norm_num)
  have u' := Real.arctan_pos.2 u.1
  dsimp only at h4 ⊢
  unfold V1 at h2; unfold V2 at h1 hq
  rcases h4.eq_or_lt with rfl | h4
  · constructor <;> linarith
  constructor
  · have := pen_one (θ₁ := Real.pi / 2 - 2 * Real.arctan u1) (N := 2 * (e:ℝ) + 1 / 6 - pA) (by linarith [u.2]) (by linarith)
      (by rw [sub_sub_cancel]; linarith) t0 t1 (Or.inl (by rw [sub_sub_cancel]; exact h4))
    linarith
  · have := pen_two (N := 2 * (e:ℝ) + 1 / 6 - pA - pB) (by linarith) u.2 p1.1 p1.2 (by linarith) (by linarith) t0 t1 (Or.inl h4)
    linarith

/-- Cells on the right: `θ ≥ 2 arctan u0 > π/4`. -/
lemma good_right {u0 u1 e : ℚ} {p : ℝ} (h1 : V1 u0 e) (h2 : V2 u0 e) (u : Real.pi / 4 < 2 * Real.arctan u0)
    (hq : V2 p (17 / 20000)) (p1 : 0 < 2 * Real.arctan p ∧ 2 * Real.arctan p < Real.pi / 6) (he : e ≤ 17 / 20000) :
    (Cell.mk u0 u1 e).Good := fun θ t0 t1 h3 _ => by
  have hπ := Real.pi_pos
  have he' : (e:ℝ) ≤ 17 / 20000 := by
    have : (e:ℝ) ≤ ((17 / 20000 : ℚ) : ℝ) := by exact_mod_cast he
    refine this.trans (by norm_num)
  dsimp only at h3 ⊢
  unfold V1 at h1; unfold V2 at h2 hq
  rcases h3.eq_or_lt with rfl | h3
  · constructor <;> linarith
  constructor
  · have := pen_one (N := 2 * (e:ℝ) + 1 / 6 - pA) u (by linarith) (by linarith) t0 t1 (Or.inr h3)
    linarith
  · have := pen_two (N := 2 * (e:ℝ) + 1 / 6 - pA - pB) p1.1 p1.2 (θ₂ := 2 * Real.arctan u0) (by linarith) (by linarith) (by linarith) (by linarith) t0 t1
      (Or.inr h3)
    linarith

end SharedMate
