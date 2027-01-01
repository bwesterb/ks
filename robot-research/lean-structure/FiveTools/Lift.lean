import StarFilling.Main
import ThreeProjections.Fill

/-! # Filling stars of a system of rays: words for two stars, sectors for any number -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting FourAngles MissedAngles StarsAndBases StarFilling
open ThreeSquares hiding pr

namespace FiveTools

variable {V : Type} {x : V → E}

theorem isy {a b : E} (h : ⟪a, b⟫_ℝ = 0) : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h

/-- The set `c` keeps `P`, has no right angle, contains no centre and hits every base through a centre. -/
def Filled {ι : Type} (x : V → E) (c : ι → V) (P : Set V) : Prop :=
  ∃ s : Set V, P ⊆ s ∧ NoRightAngle x s ∧ (∀ i, c i ∉ s) ∧ ∀ t, IsBase x t → (∃ i, c i ∈ t) → Hits s t

/-- **From frames to rays**: a rule that fills every family of bases at the centres fills the stars of the system. -/
theorem lift {ι : Type} (hx : IsRays x) {c : ι → V} (cc : ∀ i j, ⟪x (c i), x (c j)⟫_ℝ ≠ 0) {P : Set V} (hP : NoRightAngle x P) (off : ∀ i, c i ∉ P)
    (H : ∀ (K : Type) (k : K → ι) (a : K → Bool → E), Extension.Bases (fun y => nz (x (c (k y)))) a → ∃ s, Extension.Fill a s ∧ ∀ p ∈ P, ∀ y, ⟪x p, a y (s y)⟫_ℝ ≠ 0) : Filled x c P := by
  classical
  let K := {t : Finset V // IsBase x t ∧ ∃ i, c i ∈ t}
  have h1 : ∀ t : K, ∃ i, c i ∈ t.1 := fun t => t.2.2
  choose k hk using h1
  have h2 : ∀ t : K, ∃ b : Bool → V, (∀ m, b m ∈ t.1) ∧ ⟪x (c (k t)), x (b false)⟫_ℝ = 0 ∧ ⟪x (c (k t)), x (b true)⟫_ℝ = 0 ∧ ⟪x (b false), x (b true)⟫_ℝ = 0 := fun t => by
    obtain ⟨b, hb, d, hd, e1, e2, e3, -⟩ := StarFilling.base_split t.2.1 (hk t)
    exact ⟨fun m => bif m then d else b, fun m => by cases m <;> assumption, e1, e2, e3⟩
  choose b hb b1 b2 b3 using h2
  have sc : ∀ v w : V, ⟪nz (x v), nz (x w)⟫_ℝ = ‖x v‖⁻¹ * ‖x w‖⁻¹ * ⟪x v, x w⟫_ℝ := fun v w => by unfold nz; rw [real_inner_smul_left, real_inner_smul_right]; ring
  have z : ∀ {v w : V}, ⟪x v, x w⟫_ℝ = 0 → ⟪nz (x v), nz (x w)⟫_ℝ = 0 := fun h => by rw [sc, h, mul_zero]
  have un : ∀ v, ‖nz (x v)‖ = 1 := fun v => norm_nz (hx.ne_zero v)
  obtain ⟨s, h1, h2⟩ := H K k (fun t m => nz (x (b t m))) fun t => ⟨un _, un _, un _, z (b1 t), z (b2 t), z (b3 t)⟩
  have f1 : ∀ t t', ⟪x (b t (s t)), x (b t' (s t'))⟫_ℝ ≠ 0 := fun t t' e => h1 t t' (z e)
  have f2 : ∀ p ∈ P, ∀ t, ⟪x p, x (b t (s t))⟫_ℝ ≠ 0 := fun p hp t e => h2 p hp t (by change ⟪_, nz _⟫_ℝ = 0; unfold nz; rw [real_inner_smul_right, e, mul_zero])
  refine ⟨P ∪ Set.range fun t => b t (s t), Set.subset_union_left, ?_, ?_, fun t ht hc => ⟨b ⟨t, ht, hc⟩ (s ⟨t, ht, hc⟩), hb _ _, Or.inr ⟨_, rfl⟩⟩⟩
  · rintro v (hv | ⟨t, rfl⟩) w (hw | ⟨t', rfl⟩) n
    exacts [hP v hv w hw n, f2 v hv t', fun e => f2 w hw t (isy e), f1 t t']
  · rintro i (h | ⟨t, h⟩)
    · exact off i h
    · refine cc (k t) i ?_
      rw [← h]; change ⟪_, x (b t (s t))⟫_ℝ = 0
      cases s t
      exacts [b1 t, b2 t]

/-- **Two stars by words**: `N` a common normal of the centres `u`, `v` that is not perpendicular to a prescribed ray.  The three products are those of 064zh for the words `u`, `v`, `uv`, without denominators. -/
theorem two_stars (hx : IsRays x) {u v : V} (uv : ⟪x u, x v⟫_ℝ ≠ 0) (ne : u ≠ v) {P : Set V} (hP : NoRightAngle x P) (hu : u ∉ P) (hv : v ∉ P) {N : E} (Nu : ⟪x u, N⟫_ℝ = 0) (Nv : ⟪x v, N⟫_ℝ = 0)
    (ht : ∀ p ∈ P, 0 < ⟪N, x p⟫_ℝ)
    (w1 : ∀ p ∈ P, ∀ q ∈ P, 0 < ⟪x u, x u⟫_ℝ * ⟪x p, x q⟫_ℝ - ⟪x u, x p⟫_ℝ * ⟪x u, x q⟫_ℝ)
    (w2 : ∀ p ∈ P, ∀ q ∈ P, 0 < ⟪x v, x v⟫_ℝ * ⟪x p, x q⟫_ℝ - ⟪x v, x p⟫_ℝ * ⟪x v, x q⟫_ℝ)
    (w3 : ∀ p ∈ P, ∀ q ∈ P, 0 < ⟪x u, x u⟫_ℝ * ⟪x v, x v⟫_ℝ * ⟪x p, x q⟫_ℝ - ⟪x v, x v⟫_ℝ * (⟪x u, x p⟫_ℝ * ⟪x u, x q⟫_ℝ) - ⟪x u, x u⟫_ℝ * (⟪x v, x p⟫_ℝ * ⟪x v, x q⟫_ℝ) + ⟪x u, x v⟫_ℝ * (⟪x u, x p⟫_ℝ * ⟪x v, x q⟫_ℝ)) :
    Filled x (fun i : Bool => bif i then v else u) P := by
  by_cases emp : P = ∅
  · -- only the two stars: take `N` itself if it is not zero
    subst emp
    obtain ⟨n0, n1⟩ : x u ≠ 0 ∧ x v ≠ 0 := ⟨hx.ne_zero u, hx.ne_zero v⟩
    -- the common normal `cr`
    have M0 : cr (x u) (x v) ≠ 0 := fun e => by
      have l : ⟪cr (x u) (x v), cr (x u) (x v)⟫_ℝ = ⟪x u, x u⟫_ℝ * ⟪x v, x v⟫_ℝ - ⟪x u, x v⟫_ℝ ^ 2 := by simp only [inner_eq]; simp [cr]; ring
      rw [e, inner_zero_left] at l; have := cs_lt hx ne; linarith
    have o1 : ⟪x u, cr (x u) (x v)⟫_ℝ = 0 := by simp only [inner_eq]; simp [cr]; ring
    have o2 : ⟪x v, cr (x u) (x v)⟫_ℝ = 0 := by simp only [inner_eq]; simp [cr]; ring
    refine lift hx ?_ hP (fun i h => h) fun K k a B => ?_
    · rintro (_ | _) (_ | _)
      exacts [(self_pos hx u).ne', uv, fun e => uv (isy e), (self_pos hx v).ne']
    · have D : Extension.Coplanar (fun i : Bool => nz (x (bif i then v else u))) (nz (cr (x u) (x v))) := by
        have sc : ∀ v w : E, ⟪nz v, nz w⟫_ℝ = ‖v‖⁻¹ * ‖w‖⁻¹ * ⟪v, w⟫_ℝ := fun v w => by unfold nz; rw [real_inner_smul_left, real_inner_smul_right]; ring
        have pu := inv_pos.2 (norm_pos_iff.2 n0); have pv := inv_pos.2 (norm_pos_iff.2 n1)
        have df : nz (x u) ≠ nz (x v) ∧ nz (x u) ≠ -nz (x v) := by
          constructor <;> intro e
          · refine hx.not_parallel v u ne.symm (‖x u‖ * ‖x v‖⁻¹) ?_
            have := congrArg (fun z => ‖x u‖ • z) e
            unfold nz at this; simpa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 n0)] using this
          · refine hx.not_parallel v u ne.symm (-(‖x u‖ * ‖x v‖⁻¹)) ?_
            have := congrArg (fun z => ‖x u‖ • z) e
            unfold nz at this; simpa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 n0)] using this
        refine ⟨fun i => norm_nz (hx.ne_zero _), norm_nz M0, ?_, ?_, ?_⟩
        · rintro (_ | _) <;> rw [sc] <;> simp [o1, o2]
        · rintro (_ | _) (_ | _) <;> rw [sc]
          exacts [mul_ne_zero (by positivity) (self_pos hx u).ne', mul_ne_zero (by positivity) uv, mul_ne_zero (by positivity) fun e => uv (isy e), mul_ne_zero (by positivity) (self_pos hx v).ne']
        · rintro (_ | _) (_ | _) n
          exacts [(n rfl).elim, df, ⟨fun e => df.1 e.symm, fun e => df.2 (by change nz (x v) = -nz (x u) at e; rw [e, neg_neg])⟩, (n rfl).elim]
      obtain ⟨s, hs⟩ := Extension.coplanar_fill D k B
      exact ⟨s, hs, fun p hp => hp.elim⟩
  obtain ⟨p0, hp0⟩ := Set.nonempty_iff_ne_empty.2 emp
  have N0 : N ≠ 0 := fun e => by have := ht p0 hp0; rw [e, inner_zero_left] at this; exact lt_irrefl _ this
  have n0 := hx.ne_zero u; have n1 := hx.ne_zero v
  have pu : 0 < ‖x u‖⁻¹ := inv_pos.2 (norm_pos_iff.2 n0)
  have pv : 0 < ‖x v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 n1)
  have pN : 0 < ‖N‖⁻¹ := inv_pos.2 (norm_pos_iff.2 N0)
  have uu : ⟪x u, x u⟫_ℝ * ‖x u‖⁻¹ ^ 2 = 1 := by rw [real_inner_self_eq_norm_sq, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 n0), one_pow]
  have vv : ⟪x v, x v⟫_ℝ * ‖x v‖⁻¹ ^ 2 = 1 := by rw [real_inner_self_eq_norm_sq, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 n1), one_pow]
  let C : Bool → E := fun i => nz (x (bif i then v else u))
  let H := nz N
  have uC : ∀ i, ‖C i‖ = 1 := fun i => norm_nz (hx.ne_zero _)
  have oC : ∀ i, ⟪C i, H⟫_ℝ = 0 := by
    rintro (_ | _) <;> change ⟪nz _, nz _⟫_ℝ = 0 <;> unfold nz <;> rw [real_inner_smul_left, real_inner_smul_right]
    exacts [by rw [show ⟪x (bif false then v else u), N⟫_ℝ = 0 from Nu]; ring, by rw [show ⟪x (bif true then v else u), N⟫_ℝ = 0 from Nv]; ring]
  have fr := fun i => frame_cr (uC i) (norm_nz N0) (oC i)
  have sc : ∀ (v : E) (w : E), ⟪nz v, w⟫_ℝ = ‖v‖⁻¹ * ⟪v, w⟫_ℝ := fun v w => by unfold nz; rw [real_inner_smul_left]
  have wu : ∀ p q : E, ⟪q, Extension.pr C [false] p⟫_ℝ = ‖x u‖⁻¹ ^ 2 * (⟪x u, x u⟫_ℝ * ⟪p, q⟫_ℝ - ⟪x u, p⟫_ℝ * ⟪x u, q⟫_ℝ) := fun p q => by
    change ⟪q, Widening.proj (C false) p⟫_ℝ = _
    rw [(ThreeProjections.adj _ _ _).2, show C false = nz (x u) from rfl, sc, sc, real_inner_comm p q]; linear_combination (-⟪p, q⟫_ℝ) * uu
  have wv : ∀ p q : E, ⟪q, Extension.pr C [true] p⟫_ℝ = ‖x v‖⁻¹ ^ 2 * (⟪x v, x v⟫_ℝ * ⟪p, q⟫_ℝ - ⟪x v, p⟫_ℝ * ⟪x v, q⟫_ℝ) := fun p q => by
    change ⟪q, Widening.proj (C true) p⟫_ℝ = _
    rw [(ThreeProjections.adj _ _ _).2, show C true = nz (x v) from rfl, sc, sc, real_inner_comm p q]; linear_combination (-⟪p, q⟫_ℝ) * vv
  have wuv : ∀ p q : E, ⟪q, Extension.pr C [true, false] p⟫_ℝ = ‖x u‖⁻¹ ^ 2 * ‖x v‖⁻¹ ^ 2 * (⟪x u, x u⟫_ℝ * ⟪x v, x v⟫_ℝ * ⟪p, q⟫_ℝ - ⟪x v, x v⟫_ℝ * (⟪x u, p⟫_ℝ * ⟪x u, q⟫_ℝ) - ⟪x u, x u⟫_ℝ * (⟪x v, p⟫_ℝ * ⟪x v, q⟫_ℝ) + ⟪x u, x v⟫_ℝ * (⟪x u, p⟫_ℝ * ⟪x v, q⟫_ℝ)) := fun p q => by
    change ⟪q, Widening.proj (C true) (Widening.proj (C false) p)⟫_ℝ = _
    rw [(ThreeProjections.adj _ _ _).2, (ThreeProjections.adj _ _ _).2, (ThreeProjections.adj _ _ _).2, show C true = nz (x v) from rfl, show C false = nz (x u) from rfl]
    simp only [sc]
    have : ⟪x u, nz (x v)⟫_ℝ = ‖x v‖⁻¹ * ⟪x u, x v⟫_ℝ := by rw [real_inner_comm, sc, real_inner_comm]
    rw [this, real_inner_comm p q]
    linear_combination (-⟪p, q⟫_ℝ * (⟪x v, x v⟫_ℝ * ‖x v‖⁻¹ ^ 2) + (‖x v‖⁻¹ ^ 2 * ⟪x v, p⟫_ℝ * ⟪x v, q⟫_ℝ)) * uu + (-⟪p, q⟫_ℝ + ‖x u‖⁻¹ ^ 2 * ⟪x u, p⟫_ℝ * ⟪x u, q⟫_ℝ) * vv
  -- the second directions with overlap `p`, possibly negative
  have cc : ∀ i j : Bool, ⟪x (bif i then v else u), x (bif j then v else u)⟫_ℝ ≠ 0 := by
    rintro (_ | _) (_ | _)
    exacts [(self_pos hx u).ne', uv, fun e => uv (isy e), (self_pos hx v).ne']
  have words : ∀ p ∈ P, ∀ q ∈ P, ∀ l : List Bool, l ≠ [] → ⟪x q, Extension.pr C l (x p)⟫_ℝ ≠ 0 := by
    intro p hp q hq l hl
    obtain ⟨i, l, rfl⟩ := List.exists_cons_of_ne_nil hl
    obtain ⟨l', c, r⟩ := Extension.reduce uC (x p) l i
    obtain ⟨a1, a2⟩ := Extension.two_words (W := fun i => cr (C i) H) rfl l' i c
    rw [r, Extension.formula fr, a1, a2]
    have h0 : 0 < ⟪H, x p⟫_ℝ * ⟪H, x q⟫_ℝ := by
      change 0 < ⟪nz N, _⟫_ℝ * ⟪nz N, _⟫_ℝ; rw [sc, sc]; have := ht p hp; have := ht q hq; positivity
    have one : ∀ i, 0 < ⟪H, x p⟫_ℝ * ⟪H, x q⟫_ℝ + ⟪cr (C i) H, x p⟫_ℝ * ⟪cr (C i) H, x q⟫_ℝ := fun i => by
      have e := Extension.formula fr (x p) (x q) i []
      simp only [Extension.along, mul_one, List.getLast_singleton] at e
      rw [← e]
      cases i
      · rw [wu]; exact mul_pos (by positivity) (w1 p hp q hq)
      · rw [wv]; exact mul_pos (by positivity) (w2 p hp q hq)
    have two : ∀ i, 0 < ⟪H, x p⟫_ℝ * ⟪H, x q⟫_ℝ + ⟪cr (C (!i)) H, x p⟫_ℝ * ⟪cr (C i) H, x q⟫_ℝ * ⟪cr (C false) H, cr (C true) H⟫_ℝ := fun i => by
      have e2 := Extension.formula fr (x p) (x q) true [false]
      have e3 := Extension.formula fr (x q) (x p) true [false]
      simp only [Extension.along, mul_one, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton] at e2 e3
      have a2 : 0 < ⟪x q, Extension.pr C [true, false] (x p)⟫_ℝ := by rw [wuv]; exact mul_pos (by positivity) (w3 p hp q hq)
      have a3 : 0 < ⟪x p, Extension.pr C [true, false] (x q)⟫_ℝ := by rw [wuv]; exact mul_pos (by positivity) (w3 q hq p hp)
      rw [e2] at a2; rw [e3] at a3
      rw [real_inner_comm (cr (C false) H) (cr (C true) H)] at a2 a3
      cases i
      · change 0 < _ + ⟪cr (C true) H, x p⟫_ℝ * ⟪cr (C false) H, x q⟫_ℝ * _; linarith
      · exact a2
    obtain ⟨pp, hpp⟩ : ∃ r, r = ⟪cr (C false) H, cr (C true) H⟫_ℝ := ⟨_, rfl⟩
    have p2 : pp ^ 2 ≤ 1 := by
      have := abs_real_inner_le_norm (cr (C false) H) (cr (C true) H)
      rw [(fr false).2.2.1, (fr true).2.2.1, mul_one, ← hpp] at this
      have := pow_le_pow_left₀ (abs_nonneg _) this 2; rwa [sq_abs, one_pow] at this
    have mixed : ∀ {h w c : ℝ}, 0 < h → 0 < h + w → 0 ≤ c → c ≤ 1 → h + w * c ≠ 0 := fun {h w c} h0 h1 c0 c1 e => by
      rcases c0.eq_or_lt with z | z
      · rw [← z] at e; linarith
      · have := mul_pos h1 z; have := mul_nonneg h0.le (sub_nonneg.2 c1); linarith
    rcases Nat.even_or_odd' l'.length with ⟨j, hj | hj⟩
    · rw [hj]
      have : (2 * j).bodd = false := by simp
      rw [this, pow_mul]
      exact mixed h0 (one i) (pow_nonneg (sq_nonneg _) _) (pow_le_one₀ (sq_nonneg _) (by rw [← hpp]; exact p2))
    · rw [hj]
      have : (2 * j + 1).bodd = true := by simp
      rw [this, pow_succ, pow_mul, mul_comm (_ ^ j), ← mul_assoc]
      exact mixed h0 (two i) (pow_nonneg (sq_nonneg _) _) (pow_le_one₀ (sq_nonneg _) (by rw [← hpp]; exact p2))
  refine lift hx cc hP (by rintro (_ | _); exacts [hu, hv]) fun K k a B => ?_
  have sc2 : ∀ v w : E, ⟪nz v, nz w⟫_ℝ = ‖v‖⁻¹ * ‖w‖⁻¹ * ⟪v, w⟫_ℝ := fun v w => by unfold nz; rw [real_inner_smul_left, real_inner_smul_right]; ring
  have D : Extension.Coplanar C H := by
    have df : nz (x u) ≠ nz (x v) ∧ nz (x u) ≠ -nz (x v) := by
      constructor <;> intro e
      · refine hx.not_parallel v u ne.symm (‖x u‖ * ‖x v‖⁻¹) ?_
        have := congrArg (fun z => ‖x u‖ • z) e
        unfold nz at this; simpa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 n0)] using this
      · refine hx.not_parallel v u ne.symm (-(‖x u‖ * ‖x v‖⁻¹)) ?_
        have := congrArg (fun z => ‖x u‖ • z) e
        unfold nz at this; simpa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 n0)] using this
    refine ⟨uC, norm_nz N0, oC, fun i j => ?_, ?_⟩
    · change ⟪nz _, nz _⟫_ℝ ≠ 0
      rw [sc2]
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero _))) (inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero _)))) (cc i j)
    · rintro (_ | _) (_ | _) n
      exacts [(n rfl).elim, df, ⟨fun e => df.1 e.symm, fun e => df.2 (by change nz (x v) = -nz (x u) at e; rw [e, neg_neg])⟩, (n rfl).elim]
  have S0 : ∀ X ∈ x '' P, ∀ i, Widening.proj (C i) X ≠ 0 := by
    rintro _ ⟨p, hp, rfl⟩ i e
    refine words p hp p hp [i] (by simp) ?_
    change ⟪x p, Widening.proj (C i) (x p)⟫_ℝ = 0; rw [e, inner_zero_right]
  have SS : ∀ X ∈ x '' P, ∀ Y ∈ x '' P, ⟪Y, X⟫_ℝ ≠ 0 := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    by_cases e : q = p
    · subst e; exact (self_pos hx q).ne'
    · exact hP q hq p hp e
  obtain ⟨s, h1, h2⟩ := (Extension.coplanar D S0 SS).1 (by rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; exact words p hp q hq) K k a B
  exact ⟨s, h1, fun p hp => h2 _ ⟨p, hp, rfl⟩⟩

/-- **Closed right-angle sectors with a preferred end**: in the plane of every centre two perpendicular vectors `e i`, `f i`.  Products of the `e`s are not zero, all other products have the same sign or are zero.
Then a slot in the sector can be chosen in every base, the end `f i` never. -/
theorem sectors {ι : Type} (hx : IsRays x) {c : ι → V} (cc : ∀ i j, ⟪x (c i), x (c j)⟫_ℝ ≠ 0) {P : Set V} (hP : NoRightAngle x P) (off : ∀ i, c i ∉ P) {e f : ι → E}
    (e0 : ∀ i, e i ≠ 0) (f0 : ∀ i, f i ≠ 0) (ce : ∀ i, ⟪x (c i), e i⟫_ℝ = 0) (cf : ∀ i, ⟪x (c i), f i⟫_ℝ = 0) (ef : ∀ i, ⟪e i, f i⟫_ℝ = 0)
    (pre : ∀ i, ∀ p ∈ P, (0 < ⟪e i, x p⟫_ℝ ∧ 0 ≤ ⟪f i, x p⟫_ℝ) ∨ (⟪e i, x p⟫_ℝ < 0 ∧ ⟪f i, x p⟫_ℝ ≤ 0))
    (cross : ∀ i j, i ≠ j → (0 < ⟪e i, e j⟫_ℝ ∧ 0 ≤ ⟪e i, f j⟫_ℝ ∧ 0 ≤ ⟪f i, e j⟫_ℝ ∧ 0 ≤ ⟪f i, f j⟫_ℝ) ∨ (⟪e i, e j⟫_ℝ < 0 ∧ ⟪e i, f j⟫_ℝ ≤ 0 ∧ ⟪f i, e j⟫_ℝ ≤ 0 ∧ ⟪f i, f j⟫_ℝ ≤ 0)) : Filled x c P := by
  refine lift hx cc hP off fun K k a B => ?_
  have oz : ∀ {v w : E}, ⟪v, w⟫_ℝ = 0 → ⟪nz v, nz w⟫_ℝ = 0 := fun {v w} h => by unfold nz; rw [real_inner_smul_left, real_inner_smul_right, h]; ring
  have fr : ∀ i, IsFrame (nz (x (c i))) (nz (e i)) (nz (f i)) := fun i => ⟨norm_nz (hx.ne_zero _), norm_nz (e0 i), norm_nz (f0 i), oz (ce i), oz (cf i), oz (ef i)⟩
  have ip : ∀ y b (z : E), ⟪z, a y b⟫_ℝ = ⟪a y b, nz (e (k y))⟫_ℝ * ⟪nz (e (k y)), z⟫_ℝ + ⟪a y b, nz (f (k y))⟫_ℝ * ⟪nz (f (k y)), z⟫_ℝ := fun y b z => by
    rw [real_inner_comm, Widening.plane_ip (fr (k y)) (B.leaf y b).2.1, real_inner_comm z (nz (e (k y))), real_inner_comm z (nz (f (k y)))]
  have ch : ∀ y, ∃ b, ⟪a y b, nz (e (k y))⟫_ℝ ≠ 0 ∧ 0 ≤ ⟪a y b, nz (e (k y))⟫_ℝ * ⟪a y b, nz (f (k y))⟫_ℝ := by
    intro y
    suffices h : (⟪a y false, nz (e (k y))⟫_ℝ ≠ 0 ∧ 0 ≤ ⟪a y false, nz (e (k y))⟫_ℝ * ⟪a y false, nz (f (k y))⟫_ℝ) ∨ (⟪a y true, nz (e (k y))⟫_ℝ ≠ 0 ∧ 0 ≤ ⟪a y true, nz (e (k y))⟫_ℝ * ⟪a y true, nz (f (k y))⟫_ℝ) by
      rcases h with h | h
      exacts [⟨_, h⟩, ⟨_, h⟩]
    have n1 := ip y false (a y false); have n2 := ip y true (a y true); have o := ip y true (a y false)
    rw [inner_self_one (B.leaf y false).1, real_inner_comm (a y false) (nz (e (k y))), real_inner_comm (a y false) (nz (f (k y)))] at n1
    rw [inner_self_one (B.leaf y true).1, real_inner_comm (a y true) (nz (e (k y))), real_inner_comm (a y true) (nz (f (k y)))] at n2
    rw [show ⟪a y false, a y true⟫_ℝ = 0 from (B.leaf y false).2.2, real_inner_comm (a y false) (nz (e (k y))), real_inner_comm (a y false) (nz (f (k y)))] at o
    generalize ⟪a y false, nz (e (k y))⟫_ℝ = A at *; generalize ⟪a y false, nz (f (k y))⟫_ℝ = A' at *
    by_cases h : A ≠ 0 ∧ 0 ≤ A * A'
    · exact Or.inl h
    refine Or.inr ?_
    generalize ⟪a y true, nz (e (k y))⟫_ℝ = D at *; generalize ⟪a y true, nz (f (k y))⟫_ℝ = D' at *
    have e1 : D ^ 2 = A' ^ 2 := by linear_combination D ^ 2 * n1 - A' ^ 2 * n2 + (A' * D' - A * D) * o
    have e3 : D * D' + A * A' = 0 := by linear_combination (A * A') * n2 + (D * D') * n1 + (-(A * D') - A' * D) * o
    by_cases z : A = 0
    · subst z
      have a' : A' ≠ 0 := by rintro rfl; norm_num at n1
      refine ⟨?_, by linarith⟩
      rintro rfl; exact a' (by nlinarith)
    · have neg : A * A' < 0 := by by_contra m; exact h ⟨z, not_lt.1 m⟩
      refine ⟨?_, by linarith⟩
      rintro rfl; linarith
  choose s hs using ch
  have pos : ∀ v : E, v ≠ 0 → 0 < ‖v‖⁻¹ := fun v h => inv_pos.2 (norm_pos_iff.2 h)
  -- a chosen slot against a vector with both products of one sign
  have key : ∀ y (z : E), (0 < ⟪e (k y), z⟫_ℝ ∧ 0 ≤ ⟪f (k y), z⟫_ℝ) ∨ (⟪e (k y), z⟫_ℝ < 0 ∧ ⟪f (k y), z⟫_ℝ ≤ 0) →
      (0 < ⟪a y (s y), nz (e (k y))⟫_ℝ * ⟪z, a y (s y)⟫_ℝ ∧ (0 < ⟪e (k y), z⟫_ℝ ∧ 0 ≤ ⟪f (k y), z⟫_ℝ)) ∨ (⟪a y (s y), nz (e (k y))⟫_ℝ * ⟪z, a y (s y)⟫_ℝ < 0 ∧ (⟪e (k y), z⟫_ℝ < 0 ∧ ⟪f (k y), z⟫_ℝ ≤ 0)) := by
    intro y z h
    obtain ⟨h1, h2⟩ := hs y
    have p1 := pos _ (e0 (k y)); have p2 := pos _ (f0 (k y))
    rw [ip y (s y) z]
    have q1 : ⟪nz (e (k y)), z⟫_ℝ = ‖e (k y)‖⁻¹ * ⟪e (k y), z⟫_ℝ := by unfold nz; rw [real_inner_smul_left]
    have q2 : ⟪nz (f (k y)), z⟫_ℝ = ‖f (k y)‖⁻¹ * ⟪f (k y), z⟫_ℝ := by unfold nz; rw [real_inner_smul_left]
    rw [q1, q2]
    generalize ⟪a y (s y), nz (e (k y))⟫_ℝ = A at *; generalize ⟪a y (s y), nz (f (k y))⟫_ℝ = A' at *
    have A2 : 0 < A ^ 2 := by positivity
    rcases h with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · refine Or.inl ⟨?_, g1, g2⟩
      have := mul_pos A2 (mul_pos p1 g1); have := mul_nonneg h2 (mul_nonneg p2.le g2); linarith
    · refine Or.inr ⟨?_, g1, g2⟩
      have := mul_neg_of_pos_of_neg A2 (mul_neg_of_pos_of_neg p1 g1); have := mul_nonpos_of_nonneg_of_nonpos h2 (mul_nonpos_of_nonneg_of_nonpos p2.le g2); linarith
  refine ⟨s, fun y y' => ?_, fun p hp y => ?_⟩
  · by_cases same : k y = k y'
    · -- the same plane
      obtain ⟨h1, h2⟩ := hs y; obtain ⟨h1', h2'⟩ := hs y'
      rw [ip y' (s y'), real_inner_comm (a y (s y)) (nz (e (k y'))), real_inner_comm (a y (s y)) (nz (f (k y'))), ← same]
      rw [← same] at h1' h2'
      generalize ⟪a y (s y), nz (e (k y))⟫_ℝ = A at *; generalize ⟪a y (s y), nz (f (k y))⟫_ℝ = A' at *
      generalize ⟪a y' (s y'), nz (e (k y))⟫_ℝ = D at *; generalize ⟪a y' (s y'), nz (f (k y))⟫_ℝ = D' at *
      intro z
      have : 0 < (A * D) ^ 2 := by positivity
      have := mul_nonneg h2 h2'
      have : (A * D) * (D * A + D' * A') = 0 := by rw [z, mul_zero]
      linarith
    · -- two planes
      have a1 := cross _ _ same
      -- first `a y` against `e (k y')`, `f (k y')`
      have ce' : (0 < ⟪e (k y'), e (k y)⟫_ℝ ∧ 0 ≤ ⟪f (k y'), e (k y)⟫_ℝ ∧ 0 ≤ ⟪e (k y'), f (k y)⟫_ℝ ∧ 0 ≤ ⟪f (k y'), f (k y)⟫_ℝ) ∨ (⟪e (k y'), e (k y)⟫_ℝ < 0 ∧ ⟪f (k y'), e (k y)⟫_ℝ ≤ 0 ∧ ⟪e (k y'), f (k y)⟫_ℝ ≤ 0 ∧ ⟪f (k y'), f (k y)⟫_ℝ ≤ 0) := by
        rw [real_inner_comm (e (k y)) (e (k y')), real_inner_comm (e (k y)) (f (k y')), real_inner_comm (f (k y)) (e (k y')), real_inner_comm (f (k y)) (f (k y'))]; exact a1
      obtain ⟨h1, h2⟩ := hs y; obtain ⟨h1', h2'⟩ := hs y'
      have p1 := pos _ (e0 (k y)); have p2 := pos _ (f0 (k y)); have p1' := pos _ (e0 (k y')); have p2' := pos _ (f0 (k y'))
      have exp : ⟪a y (s y), a y' (s y')⟫_ℝ = ⟪a y' (s y'), nz (e (k y'))⟫_ℝ * (⟪a y (s y), nz (e (k y))⟫_ℝ * (‖e (k y)‖⁻¹ * ‖e (k y')‖⁻¹ * ⟪e (k y'), e (k y)⟫_ℝ) + ⟪a y (s y), nz (f (k y))⟫_ℝ * (‖f (k y)‖⁻¹ * ‖e (k y')‖⁻¹ * ⟪e (k y'), f (k y)⟫_ℝ))
          + ⟪a y' (s y'), nz (f (k y'))⟫_ℝ * (⟪a y (s y), nz (e (k y))⟫_ℝ * (‖e (k y)‖⁻¹ * ‖f (k y')‖⁻¹ * ⟪f (k y'), e (k y)⟫_ℝ) + ⟪a y (s y), nz (f (k y))⟫_ℝ * (‖f (k y)‖⁻¹ * ‖f (k y')‖⁻¹ * ⟪f (k y'), f (k y)⟫_ℝ)) := by
        have s2 : ∀ v w : E, ⟪nz v, nz w⟫_ℝ = ‖v‖⁻¹ * ‖w‖⁻¹ * ⟪w, v⟫_ℝ := fun v w => by unfold nz; rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]; ring
        rw [ip y' (s y'), ip y (s y) (nz (e (k y'))), ip y (s y) (nz (f (k y'))), s2, s2, s2, s2]
      rw [exp]
      generalize ⟪a y (s y), nz (e (k y))⟫_ℝ = A at *; generalize ⟪a y (s y), nz (f (k y))⟫_ℝ = A' at *
      generalize ⟪a y' (s y'), nz (e (k y'))⟫_ℝ = D at *; generalize ⟪a y' (s y'), nz (f (k y'))⟫_ℝ = D' at *
      generalize ⟪e (k y'), e (k y)⟫_ℝ = q1 at *; generalize ⟪f (k y'), e (k y)⟫_ℝ = q2 at *; generalize ⟪e (k y'), f (k y)⟫_ℝ = q3 at *; generalize ⟪f (k y'), f (k y)⟫_ℝ = q4 at *
      generalize ‖e (k y)‖⁻¹ = n1 at *; generalize ‖f (k y)‖⁻¹ = n2 at *; generalize ‖e (k y')‖⁻¹ = n3 at *; generalize ‖f (k y')‖⁻¹ = n4 at *
      intro z
      have z := congrArg (fun r => (A * D) * r) z
      simp only [mul_zero] at z
      have t1 : 0 < (A ^ 2 * D ^ 2) * (n1 * n3) := by positivity
      have t2 : 0 ≤ (A * A') * D ^ 2 * (n2 * n3) := by positivity
      have t3 : 0 ≤ (D * D') * A ^ 2 * (n1 * n4) := by positivity
      have t4 : 0 ≤ (A * A') * (D * D') * (n2 * n4) := by positivity
      rcases ce' with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩
      · have := mul_pos t1 g1; have := mul_nonneg t2 g3; have := mul_nonneg t3 g2; have := mul_nonneg t4 g4; linarith
      · have := mul_neg_of_pos_of_neg t1 g1; have := mul_nonpos_of_nonneg_of_nonpos t2 g3; have := mul_nonpos_of_nonneg_of_nonpos t3 g2; have := mul_nonpos_of_nonneg_of_nonpos t4 g4; linarith
  · rcases key y (x p) (pre _ p hp) with h | h
    · exact right_ne_zero_of_mul h.1.ne'
    · exact right_ne_zero_of_mul h.1.ne

end FiveTools
