import TwoBaseMatrix.Forms
import ForcedProjections.Coplanar

/-! # The two conics with independent parameters (057zzz, sections 1 and 4) -/

open scoped InnerProductSpace Matrix
open TriangleRules ThreeSquares FourAngles ForcedProjections

namespace TwoBaseMatrix

variable {p q s t n m : E} {α β γ α' β' γ' : ℝ}

theorem gram_pos' (p0 : p ≠ 0) (d : Different p q) : 0 < gram p q := gram_pos p0 d

theorem indep (p0 : p ≠ 0) (d : Different p q) {a b : ℝ} (h : a • p + b • q = 0) : a = 0 ∧ b = 0 := by
  have b0 : b = 0 := by
    by_contra b0
    refine d (-(b⁻¹ * a)) ?_
    have := congrArg (fun x => b⁻¹ • x) h
    simp only [smul_add, smul_smul, inv_mul_cancel₀ b0, one_smul, smul_zero] at this
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_right this
  rw [b0, zero_smul, add_zero] at h
  exact ⟨(smul_eq_zero.1 h).resolve_right p0, b0⟩

/-- `(p·x)(q·x) - (p·q)(x·x) = W AB - (p·q)(n·n) U²` for `x = A p + B q + U n`. -/
theorem con_coords (hp : ⟪n, p⟫_ℝ = 0) (hq : ⟪n, q⟫_ℝ = 0) (A B U : ℝ) :
    con p q (A • p + B • q + U • n) = gram p q * (A * B) - ⟪p, q⟫_ℝ * ⟪n, n⟫_ℝ * U ^ 2 := by
  simp only [con, gram, inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left, hp, hq, sw hp, sw hq, real_inner_comm p q]
  ring

theorem exists_coords (p0 : p ≠ 0) (d : Different p q) (n0 : n ≠ 0) (hp : ⟪n, p⟫_ℝ = 0) (hq : ⟪n, q⟫_ℝ = 0) (x : E) :
    ∃ A B U : ℝ, x = A • p + B • q + U • n := by
  have nn : ⟪n, n⟫_ℝ ≠ 0 := inner_self_ne_zero.2 n0
  obtain ⟨A, B, h⟩ := LinearRelations.span_plane n0 hp hq (fun a b h => indep p0 d h) (p := x - (⟪n, x⟫_ℝ / ⟪n, n⟫_ℝ) • n) (by
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ nn, sub_self])
  exact ⟨A, B, ⟪n, x⟫_ℝ / ⟪n, n⟫_ℝ, by rw [← h]; abel⟩

theorem sq_param {A B U : ℝ} (h : A * B = U ^ 2) :
    ∃ a b : ℝ, (A = a ^ 2 ∧ B = b ^ 2 ∧ U = a * b) ∨ (A = -a ^ 2 ∧ B = -b ^ 2 ∧ U = -(a * b)) := by
  have key : ∀ {A B U : ℝ}, 0 ≤ A → 0 ≤ B → A * B = U ^ 2 → ∃ a b : ℝ, A = a ^ 2 ∧ B = b ^ 2 ∧ U = a * b := fun {A B U} hA hB h => by
    have e : U ^ 2 = (√A * √B) ^ 2 := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB, h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
    · exact ⟨√A, √B, (Real.sq_sqrt hA).symm, (Real.sq_sqrt hB).symm, e⟩
    · exact ⟨√A, -√B, (Real.sq_sqrt hA).symm, by rw [neg_sq, Real.sq_sqrt hB], by rw [e]; ring⟩
  by_cases hs : 0 ≤ A ∧ 0 ≤ B
  · obtain ⟨a, b, h⟩ := key hs.1 hs.2 h
    exact ⟨a, b, Or.inl h⟩
  · have hs' : A ≤ 0 ∧ B ≤ 0 := by
      have h0 : 0 ≤ A * B := h ▸ sq_nonneg U
      rcases mul_nonneg_iff.1 h0 with h | h
      · exact absurd h hs
      · exact h
    obtain ⟨a, b, h1, h2, h3⟩ := key (neg_nonneg.2 hs'.1) (neg_nonneg.2 hs'.2) (U := -U) (by linarith)
    exact ⟨a, b, Or.inr ⟨by linarith, by linarith, by linarith⟩⟩

/-- The vector `α a² p + β b² q + γ ab n`. -/
noncomputable def vec (α β γ : ℝ) (p q n : E) (a b : ℝ) : E := (α * a ^ 2) • p + (β * b ^ 2) • q + (γ * (a * b)) • n

/-- What is needed of the coefficients: `W αβ = (p·q)(n·n) γ²`, none 0. -/
structure Fits' (α β γ : ℝ) (p q n : E) : Prop where
  p0 : p ≠ 0
  d : Different p q
  n0 : n ≠ 0
  np : ⟪n, p⟫_ℝ = 0
  nq : ⟪n, q⟫_ℝ = 0
  α0 : α ≠ 0
  β0 : β ≠ 0
  γ0 : γ ≠ 0
  rel : gram p q * (α * β) = ⟪p, q⟫_ℝ * ⟪n, n⟫_ℝ * γ ^ 2

/-- **The parametrization is full and exact**: the nonzero `x` on the first conic are, up to sign, exactly the `vec a b` with `(a,b) ≠ (0,0)`. -/
theorem param_iff (F : Fits' α β γ p q n) (x : E) :
    (x ≠ 0 ∧ con p q x = 0) ↔ ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (x = vec α β γ p q n a b ∨ x = -vec α β γ p q n a b) := by
  have W := gram_pos' F.p0 F.d
  constructor
  · rintro ⟨x0, hx⟩
    obtain ⟨A, B, U, rfl⟩ := exists_coords F.p0 F.d F.n0 F.np F.nq x
    rw [con_coords F.np F.nq] at hx
    have h1 : A * B * γ ^ 2 = U ^ 2 * (α * β) := by
      have : gram p q * (A * B * γ ^ 2 - U ^ 2 * (α * β)) = 0 := by linear_combination γ ^ 2 * hx - U ^ 2 * F.rel
      linarith [(mul_eq_zero.1 this).resolve_left W.ne']
    obtain ⟨a, b, h⟩ := sq_param (A := A / α) (B := B / β) (U := U / γ) (by
      have := F.α0; have := F.β0; have := F.γ0
      field_simp; linarith)
    have ea : A = α * (A / α) := (mul_div_cancel₀ A F.α0).symm
    have eb : B = β * (B / β) := (mul_div_cancel₀ B F.β0).symm
    have eu : U = γ * (U / γ) := (mul_div_cancel₀ U F.γ0).symm
    refine ⟨a, b, ?_, ?_⟩
    · by_contra hn
      push Not at hn
      obtain ⟨rfl, rfl⟩ := hn
      refine x0 ?_
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [ea, eb, eu, h1, h2, h3] <;> simp
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; rw [ea, eb, eu, h1, h2, h3]; rfl
      · right; rw [ea, eb, eu, h1, h2, h3, vec]; module
  · rintro ⟨a, b, hab, h⟩
    have c0 : con p q (vec α β γ p q n a b) = 0 := by
      rw [vec, con_coords F.np F.nq]; linear_combination a ^ 2 * b ^ 2 * F.rel
    have v0 : vec α β γ p q n a b ≠ 0 := fun e => by
      have h1 := congrArg (fun v => ⟪n, v⟫_ℝ) e
      simp only [vec, inner_add_right, real_inner_smul_right, F.np, F.nq, mul_zero, zero_add, inner_zero_right] at h1
      have h2 := ((mul_eq_zero.1 h1).resolve_right (inner_self_ne_zero.2 F.n0))
      rw [vec, h2, zero_smul, add_zero] at e
      obtain ⟨h3, h4⟩ := indep F.p0 F.d e
      exact hab.elim (fun h => h (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h3).resolve_left F.α0)))
        fun h => h (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h4).resolve_left F.β0))
    rcases h with rfl | rfl
    · exact ⟨v0, c0⟩
    · refine ⟨neg_ne_zero.2 v0, ?_⟩
      have := con_smul p q (vec α β γ p q n a b) (-1)
      rw [neg_one_smul] at this
      rw [this, c0, mul_zero]

theorem st_ne (h : ⟪s, t⟫_ℝ ≠ 0) : s ≠ 0 ∧ t ≠ 0 := by constructor <;> rintro rfl <;> simp at h

/-- The two bases exist exactly if some `x`, `y` of the two families are orthogonal. -/
theorem blocks_param (F : Fits' α β γ p q n) (F' : Fits' α' β' γ' s t m) (hq : q ≠ 0) (ht : t ≠ 0) :
    Blocks p q s t ↔ ∃ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (c ≠ 0 ∨ d ≠ 0) ∧ ⟪vec α β γ p q n a b, vec α' β' γ' s t m c d⟫_ℝ = 0 := by
  constructor
  · rintro ⟨f, g, B⟩
    obtain ⟨a, b, hab, h1⟩ := (param_iff F (f 0)).1 ⟨B.f_ne 0, con_of_base B.f_ne B.f_orth B.pu B.qv⟩
    obtain ⟨c, d, hcd, h2⟩ := (param_iff F' (g 0)).1 ⟨B.g_ne 0, con_of_base B.g_ne B.g_orth B.sw B.tz⟩
    refine ⟨a, b, c, d, hab, hcd, ?_⟩
    have := B.xy
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at this <;> simpa using this
  · rintro ⟨a, b, c, d, hab, hcd, o⟩
    obtain ⟨x0, hx⟩ := (param_iff F _).2 ⟨a, b, hab, Or.inl rfl⟩
    obtain ⟨y0, hy⟩ := (param_iff F' _).2 ⟨c, d, hcd, Or.inl rfl⟩
    obtain ⟨u, v, u0, v0, h1, h2, h3, h4, h5⟩ := base_of_con F.p0 hq F.d x0 hx
    obtain ⟨w, z, w0, z0, k1, k2, k3, k4, k5⟩ := base_of_con F'.p0 ht F'.d y0 hy
    exact ⟨![_, u, v], ![_, w, z], all_fin (P := fun a => a ≠ 0) x0 u0 v0, all_fin (P := fun a => a ≠ 0) y0 w0 z0, orth_fin h1 h2 h3,
      orth_fin k1 k2 k3, o, h4, h5, k4, k5⟩

/-! ### The matrix -/

/-- The cone form `2 (h₁ h₄ - h₂ h₃)`. -/
def coneM : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0]

theorem form_cone (v : Fin 4 → ℝ) : form coneM v = 2 * (v 0 * v 3 - v 1 * v 2) := by
  simp [form, coneM, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring

theorem gen_symm (k : ℝ) : (gen α β γ α' β' γ' p q n s t m k).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem cone_symm : coneM.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem gen_add (k k' : ℝ) : gen α β γ α' β' γ' p q n s t m (k + k') = gen α β γ α' β' γ' p q n s t m k + k' • coneM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gen, coneM] <;> ring

theorem gen_line (k : ℝ) : gen α β γ α' β' γ' p q n s t m k = gen α β γ α' β' γ' p q n s t m 0 + k • coneM := by
  rw [← gen_add, zero_add]

/-- `x · y` is the value of the form at `(ac, ad, bc, bd)`, whatever `k`. -/
theorem inner_vec (k a b c d : ℝ) : ⟪vec α β γ p q n a b, vec α' β' γ' s t m c d⟫_ℝ =
    form (gen α β γ α' β' γ' p q n s t m k) ![a * c, a * d, b * c, b * d] := by
  simp only [vec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp [form, gen, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

/-- **The cone**: the nonzero `(h₁,h₂,h₃,h₄)` with `h₁h₄ = h₂h₃` are the `(ac, ad, bc, bd)`. -/
theorem cone_iff (v : Fin 4 → ℝ) : (v ≠ 0 ∧ v 0 * v 3 = v 1 * v 2) ↔
    ∃ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (c ≠ 0 ∨ d ≠ 0) ∧ v = ![a * c, a * d, b * c, b * d] := by
  constructor
  · rintro ⟨h0, h⟩
    have mk : ∀ {a b c d : ℝ}, v 0 = a * c → v 1 = a * d → v 2 = b * c → v 3 = b * d → v = ![a * c, a * d, b * c, b * d] :=
      fun h1 h2 h3 h4 => by ext i; fin_cases i <;> assumption
    by_cases v0 : v 0 = 0
    · rw [v0, zero_mul] at h
      by_cases v1 : v 1 = 0
      · refine ⟨0, 1, v 2, v 3, Or.inr one_ne_zero, ?_, mk (by rw [v0]; ring) (by rw [v1]; ring) (by ring) (by ring)⟩
        by_contra hn
        push Not at hn
        exact h0 (by ext i; fin_cases i; exacts [v0, v1, hn.1, hn.2])
      · have v2 := (mul_eq_zero.1 h.symm).resolve_left v1
        exact ⟨v 1, v 3, 0, 1, Or.inl v1, Or.inr one_ne_zero, mk (by rw [v0]; ring) (by ring) (by rw [v2]; ring) (by ring)⟩
    · exact ⟨v 0, v 2, 1, v 1 / v 0, Or.inl v0, Or.inl one_ne_zero, mk (by ring) (by field_simp) (by ring) (by
        field_simp; linarith)⟩
  · rintro ⟨a, b, c, d, hab, hcd, rfl⟩
    refine ⟨fun e => ?_, by simp; ring⟩
    have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2; have e3 := congrFun e 3
    simp at e0 e1 e2 e3
    rcases hab with h | h <;> rcases hcd with h' | h' <;> simp_all

/-! ### Constant sign -/

theorem binary_sign {A B C : ℝ} (h : ∀ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) → A * s ^ 2 + B * s * t + C * t ^ 2 ≠ 0) :
    (∀ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) → 0 < A * s ^ 2 + B * s * t + C * t ^ 2) ∨ ∀ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) → A * s ^ 2 + B * s * t + C * t ^ 2 < 0 := by
  have D : B ^ 2 - 4 * A * C < 0 := by
    by_contra hn
    obtain ⟨s, t, h1, h2⟩ := exists_zero (not_lt.1 hn)
    exact h s t h1 h2
  have A0 : A ≠ 0 := fun h0 => h 1 0 (Or.inl one_ne_zero) (by rw [h0]; ring)
  have key : ∀ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) → 0 < A * (A * s ^ 2 + B * s * t + C * t ^ 2) := fun s t hst => by
    have e : 4 * (A * (A * s ^ 2 + B * s * t + C * t ^ 2)) = (2 * A * s + B * t) ^ 2 + (4 * A * C - B ^ 2) * t ^ 2 := by ring
    by_cases t0 : t = 0
    · subst t0
      have s0 := hst.resolve_right (fun h => h rfl)
      have : 0 < (A * s) ^ 2 := by positivity
      nlinarith
    · have : 0 < (4 * A * C - B ^ 2) * t ^ 2 := mul_pos (by linarith) (by positivity)
      nlinarith [sq_nonneg (2 * A * s + B * t)]
  rcases lt_or_gt_of_ne A0 with hA | hA
  · exact Or.inr fun s t hst => neg_of_mul_pos_right (key s t hst) hA.le
  · exact Or.inl fun s t hst => pos_of_mul_pos_right (key s t hst) hA.le

/-- **No orthogonal pair: `x · y` has constant sign.**  (In place of continuity on the two circles.) -/
theorem const_sign (p q n s t m : E) (α β γ α' β' γ' : ℝ)
    (h : ∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0) → (c ≠ 0 ∨ d ≠ 0) → ⟪vec α β γ p q n a b, vec α' β' γ' s t m c d⟫_ℝ ≠ 0) :
    (∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0) → (c ≠ 0 ∨ d ≠ 0) → 0 < ⟪vec α β γ p q n a b, vec α' β' γ' s t m c d⟫_ℝ) ∨
      ∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0) → (c ≠ 0 ∨ d ≠ 0) → ⟪vec α β γ p q n a b, vec α' β' γ' s t m c d⟫_ℝ < 0 := by
  have e1 : ∀ (y : E) (a b : ℝ), ⟪vec α β γ p q n a b, y⟫_ℝ = α * ⟪p, y⟫_ℝ * a ^ 2 + γ * ⟪n, y⟫_ℝ * a * b + β * ⟪q, y⟫_ℝ * b ^ 2 := fun y a b => by
    simp only [vec, inner_add_left, real_inner_smul_left]; ring
  have e2 : ∀ (x : E) (c d : ℝ), ⟪x, vec α' β' γ' s t m c d⟫_ℝ = α' * ⟪x, s⟫_ℝ * c ^ 2 + γ' * ⟪x, m⟫_ℝ * c * d + β' * ⟪x, t⟫_ℝ * d ^ 2 := fun x c d => by
    simp only [vec, inner_add_right, real_inner_smul_right]; ring
  have o : (1 : ℝ) ≠ 0 ∨ (0 : ℝ) ≠ 0 := Or.inl one_ne_zero
  have s1 : ∀ c d : ℝ, (c ≠ 0 ∨ d ≠ 0) → _ := fun c d hcd => binary_sign fun a b hab => by
    have := h a b c d hab hcd; rwa [e1] at this
  have s2 := binary_sign fun c d hcd => by have := h 1 0 c d o hcd; rwa [e2] at this
  rcases s2 with s2 | s2
  · refine Or.inl fun a b c d hab hcd => ?_
    rcases s1 c d hcd with s1 | s1
    · rw [e1]; exact s1 a b hab
    · have h1 := s1 1 0 o; have h2 := s2 c d hcd
      rw [← e1] at h1; rw [← e2] at h2; linarith
  · refine Or.inr fun a b c d hab hcd => ?_
    rcases s1 c d hcd with s1 | s1
    · have h1 := s1 1 0 o; have h2 := s2 c d hcd
      rw [← e1] at h1; rw [← e2] at h2; linarith
    · rw [e1]; exact s1 a b hab

/-- **The criterion for any coefficients**: the two bases are impossible exactly if for some `k` the matrix or its negative is positive definite. -/
theorem gen_iff (F : Fits' α β γ p q n) (F' : Fits' α' β' γ' s t m) (hq : q ≠ 0) (ht : t ≠ 0) :
    ¬Blocks p q s t ↔ ∃ k : ℝ, (gen α β γ α' β' γ' p q n s t m k).PosDef ∨ (-gen α β γ α' β' γ' p q n s t m k).PosDef := by
  rw [blocks_param F F' hq ht]
  constructor
  · intro hn
    have u : form coneM ![1, 0, 0, -1] < 0 := by rw [form_cone]; simp
    have w : 0 < form coneM ![1, 0, 0, 1] := by rw [form_cone]; simp
    have cone : ∀ v : Fin 4 → ℝ, v ≠ 0 → form coneM v = 0 → ∃ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (c ≠ 0 ∨ d ≠ 0) ∧ v = ![a * c, a * d, b * c, b * d] :=
      fun v v0 h => (cone_iff v).1 ⟨v0, by rw [form_cone] at h; linarith⟩
    rcases const_sign p q n s t m α β γ α' β' γ' (fun a b c d h1 h2 h3 => hn ⟨a, b, c, d, h1, h2, h3⟩) with h | h
    · obtain ⟨k, hk⟩ := definite_of_cone (gen_symm 0) cone_symm u w (A := gen α β γ α' β' γ' p q n s t m 0) fun v v0 hv => by
        obtain ⟨a, b, c, d, h1, h2, rfl⟩ := cone v v0 hv
        rw [← inner_vec]; exact h a b c d h1 h2
      exact ⟨k, Or.inl (by rwa [gen_line])⟩
    · obtain ⟨k, hk⟩ := definite_of_cone (gen_symm 0).neg cone_symm u w (A := -gen α β γ α' β' γ' p q n s t m 0) fun v v0 hv => by
        obtain ⟨a, b, c, d, h1, h2, rfl⟩ := cone v v0 hv
        rw [form_neg, ← inner_vec]; linarith [h a b c d h1 h2]
      refine ⟨-k, Or.inr ?_⟩
      rwa [gen_line, neg_add, neg_smul, neg_neg]
  · rintro ⟨k, h⟩ ⟨a, b, c, d, h1, h2, h3⟩
    have v0 := ((cone_iff _).2 ⟨a, b, c, d, h1, h2, rfl⟩).1
    rw [inner_vec k] at h3
    rcases h with h | h
    · exact ((posDef_iff (gen_symm k)).1 h _ v0).ne' h3
    · have := (posDef_iff (gen_symm k).neg).1 h _ v0
      rw [form_neg, h3] at this; simp at this

/-- With one positive value, "positive definite" is enough. -/
theorem gen_iff_pos (F : Fits' α β γ p q n) (F' : Fits' α' β' γ' s t m) (hq : q ≠ 0) (ht : t ≠ 0) (h : 0 < α * α' * ⟪p, s⟫_ℝ) :
    ¬Blocks p q s t ↔ ∃ k : ℝ, (gen α β γ α' β' γ' p q n s t m k).PosDef := by
  rw [gen_iff F F' hq ht]
  refine exists_congr fun k => or_iff_left fun hn => ?_
  have := hn.diag_pos (i := 0)
  have e : (-gen α β γ α' β' γ' p q n s t m k) 0 0 = -(α * α' * ⟪p, s⟫_ℝ) := rfl
  rw [e] at this; linarith

end TwoBaseMatrix
