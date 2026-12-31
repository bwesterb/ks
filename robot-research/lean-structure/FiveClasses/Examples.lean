import FiveClasses.Independence
import Exchange.Examples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Controls: Conway and Kochen's 31 rays

They use exactly the classes 1, 2, 3, 5, 6; the irrational turns have exactly the classes 1, 2, 5, 6; the rank is exactly 4.
So the three bounds are sharp and their hypotheses can be met.  `axes_one`: without "no colouring" one class is enough.
-/

open scoped InnerProductSpace
open TriangleRules CosineField

namespace FiveClasses.Examples

open Exchange.Examples (ck ck_isKS)

/-- The rays of Conway and Kochen as functions `Fin 3 → ℤ`. -/
def zf (v : Fin 31) : Fin 3 → ℤ := ![(Exchange.Examples.z v).1, (Exchange.Examples.z v).2.1, (Exchange.Examples.z v).2.2]

theorem ck_eq : ck = fun v => intRay (zf v) := by
  funext v; ext i; fin_cases i <;> simp [ck, Exchange.Examples.vec, intRay, zf]

theorem zf_ks : IsKS fun v => intRay (zf v) := by rw [← ck_eq]; exact ck_isKS

theorem model : Model ck 1 1 (fun v => rv (zf v)) fun _ => 1 where
  hp := one_pos
  hq := one_pos
  ne v e := (nocol_of_isKS zf_ks).1 v (funext fun i => by simpa [rv] using congrFun e i)
  hk _ := one_ne_zero
  eq v w := by rw [B_rv, ck_eq, intRay_inner]; push_cast; ring

theorem ck_rational : RationalSquaredCosines ck := fun v w => ⟨_, model.cosSq_eq v w⟩

theorem ck_norms : ∀ v, normSq (zf v) = 1 ∨ normSq (zf v) = 2 ∨ normSq (zf v) = 3 ∨ normSq (zf v) = 5 ∨ normSq (zf v) = 6 := by
  decide +kernel

theorem sqf {n : ℕ} (h : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6) : Squarefree n := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact squarefree_one
  · exact Nat.prime_two.prime.squarefree
  · exact Nat.prime_three.prime.squarefree
  · exact Nat.prime_five.prime.squarefree
  · rw [show 6 = 2 * 3 from rfl, Nat.squarefree_mul (by norm_num)]
    exact ⟨Nat.prime_two.prime.squarefree, Nat.prime_three.prime.squarefree⟩

/-- A squarefree number in the class of a ray is the squared length of the ray. -/
theorem norm_of_class {s : ℕ} (hs : Squarefree s) {v : Fin 31} (h : cls s = lab 1 1 (rv (zf v))) : normSq (zf v) = s := by
  obtain ⟨n, hn, k⟩ : ∃ n : ℕ, normSq (zf v) = n ∧ (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6) := by
    rcases ck_norms v with h | h | h | h | h
    exacts [⟨1, h, by simp⟩, ⟨2, h, by simp⟩, ⟨3, h, by simp⟩, ⟨5, h, by simp⟩, ⟨6, h, by simp⟩]
  rw [lab_rv, hn, Int.cast_natCast] at h
  rw [hn, sqf_inj hs (sqf k) h]

/-- A turn, checked on whole numbers, with the class of its pivot. -/
def T (v y z : Fin 31) (s : ℤ) : Prop :=
  dot (zf v) (zf y) = 0 ∧ dot (zf v) (zf z) = 0 ∧ y ≠ z ∧ dot (zf y) (zf z) ≠ 0 ∧ normSq (zf v) = s

instance (v y z : Fin 31) (s : ℤ) : Decidable (T v y z s) := by unfold T; infer_instance

theorem ck_inner (v w : Fin 31) : ⟪ck v, ck w⟫_ℝ = (dot (zf v) (zf w) : ℤ) := by rw [ck_eq, intRay_inner]

theorem T.turn {v y z : Fin 31} {s : ℕ} (h : T v y z s) (hs : s ≠ 0) : IsTurn ck v y z ∧
    InClass s (Real.tan (turnAngle ck y z) ^ 2) := by
  have t : IsTurn ck v y z := ⟨by rw [ck_inner, h.1]; simp, by rw [ck_inner, h.2.1]; simp, h.2.2.1, by
    rw [ck_inner]; exact_mod_cast h.2.2.2.1⟩
  exact ⟨t, (model.inClass ck_isKS t (by exact_mod_cast hs)).2 (by rw [lab_rv, h.2.2.2.2, Int.cast_natCast])⟩

/-- **Sharpness of five**: the 31 rays have exactly the classes 1, 2, 3, 5, 6. -/
theorem ck_turnClasses : turnClasses ck = {1, 2, 3, 5, 6} := by
  ext s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, v, y, z, ht, hc⟩
    have h := norm_of_class hs ((model.inClass ck_isKS ht (by exact_mod_cast hs.ne_zero)).1 hc)
    have := ck_norms v
    omega
  · intro h
    have w : ∃ v y z, T v y z s := by
      rcases h with rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, 3, 24, by decide +kernel⟩, ⟨2, 4, 9, by decide +kernel⟩, ⟨9, 2, 12, by decide +kernel⟩,
        ⟨1, 7, 25, by decide +kernel⟩, ⟨8, 6, 11, by decide +kernel⟩]
    obtain ⟨v, y, z, hT⟩ := w
    obtain ⟨a, b⟩ := hT.turn (sqf h).ne_zero
    exact ⟨sqf h, v, y, z, a, b⟩

/-- The squared lengths themselves: exactly 1, 2, 3, 5, 6. -/
theorem ck_normClasses : normClasses zf = {1, 2, 3, 5, 6} := by
  ext s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, v, t, e⟩
    have t0 : (t : ℚ) ≠ 0 := by
      intro k; have k : t = 0 := by exact_mod_cast k
      have := normSq_pos ((nocol_of_isKS zf_ks).1 v)
      rw [e, k] at this; simp at this
    have := norm_of_class hs (v := v) (by rw [lab_rv, e]; push_cast; rw [cls_mul_sq t0])
    have := ck_norms v
    omega
  · intro h
    refine ⟨sqf h, ?_⟩
    rcases h with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, 1, by decide +kernel⟩, ⟨2, 1, by decide +kernel⟩, ⟨9, 1, by decide +kernel⟩, ⟨1, 1, by decide +kernel⟩,
      ⟨8, 1, by decide +kernel⟩]

theorem ck_five : (turnClasses ck).encard = 5 ∧ (normClasses zf).encard = 5 := by
  have : ({1, 2, 3, 5, 6} : Set ℕ).encard = 5 := by
    rw [show ({1, 2, 3, 5, 6} : Set ℕ) = (({1, 2, 3, 5, 6} : Finset ℕ) : Set ℕ) by simp, Set.encard_coe_eq_coe_finsetCard]; rfl
  exact ⟨by rw [ck_turnClasses, this], by rw [ck_normClasses, this]⟩

/-! ### The angles -/

theorem ck_cos (y z : Fin 31) : Real.cos (turnAngle ck y z) ^ 2 =
    (((dot (zf y) (zf z) ^ 2 : ℤ) : ℚ) / ((normSq (zf y) * normSq (zf z) : ℤ) : ℚ) : ℚ) := by
  rw [turnAngle, cos_angle_sq, model.cosSq_eq, B_rv, B_rv, B_rv, dot_self, dot_self]; push_cast; rfl

theorem norm_ne (v : Fin 31) : normSq (zf v) ≠ 0 := by rcases ck_norms v with h | h | h | h | h <;> rw [h] <;> decide

theorem cos_of {y z : Fin 31} {a b : ℤ} (hb : b ≠ 0) (h : dot (zf y) (zf z) ^ 2 * b = a * (normSq (zf y) * normSq (zf z))) :
    Real.cos (turnAngle ck y z) ^ 2 = ((a / b : ℚ) : ℝ) := by
  rw [ck_cos]; congr 1
  have h1 : ((normSq (zf y) * normSq (zf z) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero (norm_ne y) (norm_ne z)
  have h2 : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [div_eq_div_iff h1 h2]; exact_mod_cast h

/-- Angles with equal squared cosines agree modulo `π` up to sign. -/
theorem same_cos {θ φ : ℝ} (h : Real.cos θ ^ 2 = Real.cos φ ^ 2) : ∃ k : ℤ, θ = k * Real.pi + φ ∨ θ = k * Real.pi - φ := by
  have : Real.cos (2 * φ) = Real.cos (2 * θ) := by rw [Real.cos_two_mul, Real.cos_two_mul, h]
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 this
  · exact ⟨k, Or.inl (by linarith)⟩
  · exact ⟨k, Or.inr (by linarith)⟩

theorem three_turns : ∀ v y z, T v y z 3 → dot (zf y) (zf z) ^ 2 * 4 = 1 * (normSq (zf y) * normSq (zf z)) ∨
    dot (zf y) (zf z) ^ 2 * 4 = 3 * (normSq (zf y) * normSq (zf z)) := by decide +kernel

theorem T_of {v y z : Fin 31} (h : IsTurn ck v y z) : T v y z (normSq (zf v)) := by
  have a := h.left; have b := h.right; have c := h.not_orth
  rw [ck_inner] at a b c
  exact ⟨by exact_mod_cast a, by exact_mod_cast b, h.ne, by exact_mod_cast c, rfl⟩

/-- **Sharpness of four**: irrational turns have exactly the classes 1, 2, 5, 6; at pivots of class 3 all turns are rational. -/
theorem ck_irrationalTurnClasses : irrationalTurnClasses ck = {1, 2, 5, 6} := by
  ext s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, v, y, z, ht, hi, hc⟩
    have h := norm_of_class hs ((model.inClass ck_isKS ht (by exact_mod_cast hs.ne_zero)).1 hc)
    have h3 : s ≠ 3 := by
      rintro rfl
      have t := T_of ht
      rw [h] at t
      have c3 : Real.cos (Real.pi / 3) ^ 2 = 1 / 4 := by rw [Real.cos_pi_div_three]; norm_num
      have c6 : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
        rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      refine hi ?_
      rcases three_turns v y z t with e | e
      · have := cos_of (by norm_num) e
        obtain ⟨k, hk | hk⟩ := same_cos (φ := Real.pi / 3) (this.trans (by rw [c3]; norm_num))
        · exact ⟨k + 1 / 3, by rw [hk]; push_cast; ring⟩
        · exact ⟨k - 1 / 3, by rw [hk]; push_cast; ring⟩
      · have := cos_of (by norm_num) e
        obtain ⟨k, hk | hk⟩ := same_cos (φ := Real.pi / 6) (this.trans (by rw [c6]; norm_num))
        · exact ⟨k + 1 / 6, by rw [hk]; push_cast; ring⟩
        · exact ⟨k - 1 / 6, by rw [hk]; push_cast; ring⟩
    have := ck_norms v
    omega
  · intro h
    have hs := sqf (n := s) (by tauto)
    have w : ∃ v y z a b, T v y z s ∧ b ≠ 0 ∧ dot (zf y) (zf z) ^ 2 * b = a * (normSq (zf y) * normSq (zf z)) ∧
        ¬((a / b : ℚ) = 0 ∨ (a / b : ℚ) = 1 / 4 ∨ (a / b : ℚ) = 1 / 2 ∨ (a / b : ℚ) = 3 / 4 ∨ (a / b : ℚ) = 1) := by
      rcases h with rfl | rfl | rfl | rfl
      · exact ⟨0, 3, 24, 4, 5, by decide +kernel, by decide, by decide +kernel, by norm_num⟩
      · exact ⟨2, 4, 9, 2, 3, by decide +kernel, by decide, by decide +kernel, by norm_num⟩
      · exact ⟨1, 7, 25, 5, 6, by decide +kernel, by decide, by decide +kernel, by norm_num⟩
      · exact ⟨8, 6, 11, 3, 5, by decide +kernel, by decide, by decide +kernel, by norm_num⟩
    obtain ⟨v, y, z, a, b, hT, hb, e, hn⟩ := w
    obtain ⟨t, c⟩ := hT.turn hs.ne_zero
    exact ⟨hs, v, y, z, t, fun hr => hn (rational_angle hr (cos_of hb e)), c⟩

theorem ck_four : (irrationalTurnClasses ck).encard = 4 := by
  rw [ck_irrationalTurnClasses, show ({1, 2, 5, 6} : Set ℕ) = (({1, 2, 5, 6} : Finset ℕ) : Set ℕ) by simp,
    Set.encard_coe_eq_coe_finsetCard]; rfl

/-! ### The rank of the 31 rays is 4 -/

/-- Four acute angles with squared cosines 4/5, 2/3, 5/6, 3/5. -/
noncomputable def ang (c : ℝ) : ℝ := Real.arccos (√c)

theorem cos_ang {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : Real.cos (ang c) ^ 2 = c := by
  rw [ang, Real.cos_arccos (by have := Real.sqrt_nonneg c; linarith) (Real.sqrt_le_one.2 h1), Real.sq_sqrt h0]

/-- Everything spanned by `π` and the four angles. -/
noncomputable def W : Submodule ℚ ℝ := Submodule.span ℚ {Real.pi, ang (4 / 5), ang (2 / 3), ang (5 / 6), ang (3 / 5)}

/-- All angles with squared cosine `c` are in `W`. -/
def InW (c : ℝ) : Prop := ∀ θ : ℝ, Real.cos θ ^ 2 = c → θ ∈ W

theorem pi_W : Real.pi ∈ W := Submodule.subset_span (by simp)

theorem rat_W (r : ℚ) {θ : ℝ} (h : θ ∈ W) : r * θ ∈ W := by rw [← Rat.smul_def]; exact W.smul_mem r h

theorem inW_of {φ : ℝ} (h : φ ∈ W) : InW (Real.cos φ ^ 2) := by
  intro θ hθ
  obtain ⟨k, hk | hk⟩ := same_cos hθ
  · rw [hk]; exact W.add_mem (by exact_mod_cast rat_W k pi_W) h
  · rw [hk]; exact W.sub_mem (by exact_mod_cast rat_W k pi_W) h

theorem inW_compl {c d : ℝ} (h : InW c) (e : d = 1 - c) : InW d := by
  intro θ hθ
  have := h (Real.pi / 2 - θ) (by rw [Real.cos_pi_div_two_sub, Real.sin_sq, hθ, e]; ring)
  have k := W.sub_mem (rat_W (1 / 2) pi_W) this
  convert k using 1; push_cast; ring

theorem inW_dbl {φ c d : ℝ} (h : φ ∈ W) (hc : Real.cos φ ^ 2 = c) (e : d = (2 * c - 1) ^ 2) : InW d := by
  have := inW_of (φ := 2 * φ) (by exact_mod_cast rat_W 2 h)
  rwa [Real.cos_two_mul, hc, ← e] at this

/-- The squared cosines of all turns of the 31 rays (up to `c ↦ 1 - c`, the list of 081b, section 5). -/
def cosines : List (ℤ × ℤ) := [(1, 2), (1, 4), (3, 4), (4, 5), (1, 5), (1, 10), (9, 10), (9, 25), (16, 25), (2, 3), (1, 3), (1, 9),
  (8, 9), (5, 6), (1, 6), (4, 9), (5, 9), (3, 5), (2, 5), (1, 25), (24, 25)]

theorem ck_cosines : ∀ v y z, T v y z (normSq (zf v)) → ∃ c ∈ cosines,
    dot (zf y) (zf z) ^ 2 * c.2 = c.1 * (normSq (zf y) * normSq (zf z)) := by decide +kernel

theorem cosines_W : ∀ c ∈ cosines, c.2 ≠ 0 ∧ InW ((c.1 / c.2 : ℚ) : ℝ) := by
  have a : ang (4 / 5) ∈ W := Submodule.subset_span (by simp)
  have b : ang (2 / 3) ∈ W := Submodule.subset_span (by simp)
  have c : ang (5 / 6) ∈ W := Submodule.subset_span (by simp)
  have d : ang (3 / 5) ∈ W := Submodule.subset_span (by simp)
  have ca := cos_ang (c := 4 / 5) (by norm_num) (by norm_num)
  have cb := cos_ang (c := 2 / 3) (by norm_num) (by norm_num)
  have cc := cos_ang (c := 5 / 6) (by norm_num) (by norm_num)
  have cd := cos_ang (c := 3 / 5) (by norm_num) (by norm_num)
  have p2 : InW (1 / 2) := by
    have := inW_of (φ := Real.pi / 4) (by have := rat_W (1 / 4) pi_W; convert this using 1; push_cast; ring)
    rwa [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num), show (2 : ℝ) / 2 ^ 2 = 1 / 2 by norm_num] at this
  have p4 : InW (1 / 4) := by
    have := inW_of (φ := Real.pi / 3) (by have := rat_W (1 / 3) pi_W; convert this using 1; push_cast; ring)
    rwa [Real.cos_pi_div_three, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at this
  have pa := inW_of a; have pb := inW_of b; have pc := inW_of c; have pd := inW_of d
  rw [ca] at pa; rw [cb] at pb; rw [cc] at pc; rw [cd] at pd
  have p9 : InW (9 / 10) := by
    have := inW_of (φ := Real.pi / 4 - ang (4 / 5)) (W.sub_mem (by have := rat_W (1 / 4) pi_W; convert this using 1; push_cast; ring) a)
    have e : Real.cos (Real.pi / 4 - ang (4 / 5)) ^ 2 = 9 / 10 := by
      have s1 : Real.sin (ang (4 / 5)) ^ 2 = 1 / 5 := by rw [Real.sin_sq, ca]; norm_num
      have s0 : 0 ≤ Real.sin (ang (4 / 5)) := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
      have c0 : 0 ≤ Real.cos (ang (4 / 5)) := by
        rw [ang, Real.cos_arccos (by have := Real.sqrt_nonneg (4 / 5); linarith) (Real.sqrt_le_one.2 (by norm_num))]
        exact Real.sqrt_nonneg _
      have sc : Real.sin (ang (4 / 5)) * Real.cos (ang (4 / 5)) = 2 / 5 := by
        have q : (Real.sin (ang (4 / 5)) * Real.cos (ang (4 / 5))) ^ 2 = (2 / 5) ^ 2 := by rw [mul_pow, s1, ca]; norm_num
        exact (pow_left_inj₀ (mul_nonneg s0 c0) (by norm_num) two_ne_zero).1 q
      rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have r2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      linear_combination (Real.cos (ang (4 / 5)) + Real.sin (ang (4 / 5))) ^ 2 / 4 * r2 + ca / 2 + s1 / 2 + sc
    rwa [e] at this
  intro t ht
  simp only [cosines, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩ <;> push_cast
  · exact p2
  · exact p4
  · exact inW_compl p4 (by norm_num)
  · exact pa
  · exact inW_compl pa (by norm_num)
  · exact inW_compl p9 (by norm_num)
  · exact p9
  · exact inW_dbl a ca (by norm_num)
  · exact inW_compl (inW_dbl a ca rfl) (by norm_num)
  · exact pb
  · exact inW_compl pb (by norm_num)
  · exact inW_dbl b cb (by norm_num)
  · exact inW_compl (inW_dbl b cb rfl) (by norm_num)
  · exact pc
  · exact inW_compl pc (by norm_num)
  · exact inW_dbl c cc (by norm_num)
  · exact inW_compl (inW_dbl c cc rfl) (by norm_num)
  · exact pd
  · exact inW_compl pd (by norm_num)
  · exact inW_dbl d cd (by norm_num)
  · exact inW_compl (inW_dbl d cd rfl) (by norm_num)

/-- **Sharpness of the rank**: the angles of the 31 rays have rational rank exactly 4 modulo `π`. -/
theorem ck_turnRank : turnRank ck = 4 := by
  classical
  refine le_antisymm ?_ (four_le_turnRank ck_isKS ck_rational)
  set f := (Submodule.span ℚ {Real.pi}).mkQ with hf
  let F : Finset (ℝ ⧸ Submodule.span ℚ {Real.pi}) := {f (ang (4 / 5)), f (ang (2 / 3)), f (ang (5 / 6)), f (ang (3 / 5))}
  have sub : W ≤ (Submodule.span ℚ (F : Set _)).comap f := by
    refine Submodule.span_le.2 ?_
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · have : f Real.pi = 0 := by
        rw [hf, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact Submodule.mem_span_singleton_self _
      change f Real.pi ∈ Submodule.span ℚ (F : Set (ℝ ⧸ Submodule.span ℚ {Real.pi}))
      rw [this]; exact Submodule.zero_mem _
    all_goals exact Submodule.subset_span (by simp [F])
  have le : turnRank ck ≤ Module.rank ℚ (Submodule.span ℚ (F : Set (ℝ ⧸ Submodule.span ℚ {Real.pi}))) := by
    refine Submodule.rank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨θ, ⟨v, y, z, ht, rfl⟩, rfl⟩
    obtain ⟨c, hc, e⟩ := ck_cosines v y z (T_of ht)
    obtain ⟨c0, hW⟩ := cosines_W c hc
    exact sub (hW _ (cos_of c0 e))
  refine le.trans ((rank_span_finset_le F).trans ?_)
  have : F.card ≤ 4 := Finset.card_le_four
  exact_mod_cast this

/-! ### The key hypothesis -/

/-- **Without "no colouring" the bound is false**: the three axes have the single class 1. -/
theorem axes_one : let z : Fin 3 → Fin 3 → ℤ := fun i j => if i = j then 1 else 0
    (∀ i, z i ≠ 0) ∧ normClasses z = {1} := by
  intro z
  refine ⟨by decide, ?_⟩
  have n : ∀ i, normSq (z i) = 1 := by decide
  ext s
  constructor
  · rintro ⟨hs, v, t, e⟩
    rw [n] at e
    have : (s : ℤ) ∣ 1 := ⟨_, e⟩
    exact Set.mem_singleton_iff.2 (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by rw [Nat.cast_one]; exact this)))
  · rintro rfl
    exact ⟨squarefree_one, 0, 1, by rw [n]; norm_num⟩

end FiveClasses.Examples
