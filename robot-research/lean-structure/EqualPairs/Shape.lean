import EqualPairs.Eight
import EqualPairs.Extend
import IntegralRank.Binary

/-!
# One shape for each list (057zzbd, sections 2 and 3)

READ THIS.  `root_one`: except for list 16 only one root has a positive form.  `sixteen`: the two placements of list 16 are the same after renaming.  `oneShape`: so any two placements of a list are the same up to an
isometry and the names.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)
open ParityBlocks

namespace EqualPairs

/-- **Only one root** with a positive form, except for list 16. -/
theorem root_one : ∀ i : Fin 8, i ≠ 7 → ∀ a b, (config i).Root a → (config i).Root b → a = b := by
  intro i i7 a b ⟨ea, _, pa, qa⟩ ⟨eb, _, pb, qb⟩
  by_contra n
  have s := sub_ne_zero.2 n
  have inv : ∀ {c : ℝ}, 0 < c → c * c⁻¹ = 1 ∧ 0 < c⁻¹ := fun h => ⟨mul_inv_cancel₀ h.ne', inv_pos.2 h⟩
  fin_cases i <;> simp [config, list5, list6, list7, list8, list9, list10, list11, list16, Config.form, ev] at ea eb pa pb qa qb i7
  · have : (a - b) * (a * a + a * b + b * b + 4 * (a + b)) = 0 := by linear_combination ea - eb
    have := (mul_eq_zero.1 this).resolve_left s
    have := mul_pos pa pb; nlinarith
  · have : (a - b) * (a * a + a * b + b * b + (a + b) - 49) = 0 := by linear_combination ea - eb
    have := (mul_eq_zero.1 this).resolve_left s
    have := mul_pos qa qb
    have k : 0 < a * a + a - 49 := by by_contra k; nlinarith
    nlinarith
  · obtain ⟨u, u0⟩ := inv qa; obtain ⟨v, v0⟩ := inv qb
    set p := a⁻¹; set q := b⁻¹
    have e1 : 27 * p ^ 4 + 63 * p ^ 3 + 39 * p ^ 2 + 5 * p = 1 := by
      have : p ^ 4 * a ^ 4 = 1 := by rw [← mul_pow, mul_comm p, u, one_pow]
      linear_combination (-p ^ 4) * ea + this - (63 * p ^ 3 + 39 * p ^ 2 * (a * p + 1) + 5 * p * (a ^ 2 * p ^ 2 + a * p + 1)) * u
    have e2 : 27 * q ^ 4 + 63 * q ^ 3 + 39 * q ^ 2 + 5 * q = 1 := by
      have : q ^ 4 * b ^ 4 = 1 := by rw [← mul_pow, mul_comm q, v, one_pow]
      linear_combination (-q ^ 4) * eb + this - (63 * q ^ 3 + 39 * q ^ 2 * (b * q + 1) + 5 * q * (b ^ 2 * q ^ 2 + b * q + 1)) * v
    have : (p - q) * (27 * (p + q) * (p ^ 2 + q ^ 2) + 63 * (p ^ 2 + p * q + q ^ 2) + 39 * (p + q) + 5) = 0 := by linear_combination e1 - e2
    have := (mul_eq_zero.1 this).resolve_right (by positivity)
    exact n (inv_injective (sub_eq_zero.1 this))
  · have : (a - b) * (a + b - 4) = 0 := by linear_combination ea - eb
    have := (mul_eq_zero.1 this).resolve_left s
    have := mul_pos qa qb; nlinarith
  · have : (a - b) * (a * a + a * b + b * b - 12 * (a + b) - 80) = 0 := by linear_combination ea - eb
    have := (mul_eq_zero.1 this).resolve_left s
    have small : ∀ {c : ℝ}, 0 < c → 192 + c * (-80 + c * (-12 + c)) = 0 → 0 < 80 + c * (-24 + c) → c < 4 := fun {c} h e p => by
      by_contra k; push Not at k
      have : 20 < c := by by_contra k'; push Not at k'; nlinarith
      nlinarith [mul_pos (sub_pos.2 this) (sub_pos.2 this), mul_pos (mul_pos (sub_pos.2 this) (sub_pos.2 this)) (sub_pos.2 this)]
    have := small qa ea pa; have := small qb eb pb
    nlinarith [mul_pos qa qb]
  · have : (a - b) * (a * a + a * b + b * b - 4 * (a + b) + 5) = 0 := by linear_combination ea - eb
    have := (mul_eq_zero.1 this).resolve_left s
    have big : ∀ {c : ℝ}, -3 + c * (5 + c * (-4 + c)) = 0 → 2 < c := fun {c} e => by
      have : (c - 2) * (c - 1) ^ 2 = 1 := by linear_combination e
      by_contra k; push Not at k; nlinarith [mul_nonneg (sub_nonneg.2 k) (sq_nonneg (c - 1))]
    have := big ea; have := big eb; nlinarith
  · obtain ⟨u, u0⟩ := inv qa; obtain ⟨v, v0⟩ := inv qb
    set p := a⁻¹; set q := b⁻¹
    have e1 : 3 * p ^ 4 + 19 * p ^ 3 + 21 * p ^ 2 + 5 * p = 1 := by
      have : p ^ 4 * a ^ 4 = 1 := by rw [← mul_pow, mul_comm p, u, one_pow]
      linear_combination (-p ^ 4) * ea + this - (19 * p ^ 3 + 21 * p ^ 2 * (a * p + 1) + 5 * p * (a ^ 2 * p ^ 2 + a * p + 1)) * u
    have e2 : 3 * q ^ 4 + 19 * q ^ 3 + 21 * q ^ 2 + 5 * q = 1 := by
      have : q ^ 4 * b ^ 4 = 1 := by rw [← mul_pow, mul_comm q, v, one_pow]
      linear_combination (-q ^ 4) * eb + this - (19 * q ^ 3 + 21 * q ^ 2 * (b * q + 1) + 5 * q * (b ^ 2 * q ^ 2 + b * q + 1)) * v
    have : (p - q) * (3 * (p + q) * (p ^ 2 + q ^ 2) + 19 * (p ^ 2 + p * q + q ^ 2) + 21 * (p + q) + 5) = 0 := by linear_combination e1 - e2
    have := (mul_eq_zero.1 this).resolve_right (by positivity)
    exact n (inv_injective (sub_eq_zero.1 this))

/-- The renaming for list 16. -/
def swap (v : Fin 25) : Fin 25 := ([0, 1, 2, 3, 5, 4, 7, 6, 10, 11, 8, 9, 14, 15, 12, 13, 16, 18, 17, 21, 20, 19, 22, 24, 23] : List (Fin 25)).getD v 0
def swapE : Equiv.Perm (Fin 25) := ⟨swap, swap, by decide +kernel, by decide +kernel⟩
theorem swap_near : ∀ v w, near list16.bases v w = true → near list16.bases (swap v) (swap w) = true := by decide +kernel

/-- `(5·0)² (4·4) - (4·0)² (5·5)` for list 16. -/
def gap : List ℤ := addL (mulL (mulL (list16.dotL 5 0) (list16.dotL 5 0)) (list16.dotL 4 4)) (smL (-1) (mulL (mulL (list16.dotL 4 0) (list16.dotL 4 0)) (list16.dotL 5 5)))
theorem gap_ok : (rem list16.q gap).length ≤ list16.q.length ∧ isZero (rem list16.q gap) = false := by decide +kernel

theorem congruent_inner {V : Type} {x y : V → E} (h : ParityBlocks.Congruent x y) : ∃ r : V → ℝ, (∀ v, r v ≠ 0) ∧ ∀ v w, ⟪x v, x w⟫_ℝ = r v * r w * ⟪y v, y w⟫_ℝ := by
  obtain ⟨φ, h⟩ := h
  choose r r0 e using h
  exact ⟨r, r0, fun v w => by rw [← φ.inner_map_map, e, e, real_inner_smul_left, real_inner_smul_right]; ring⟩

/-- **List 16**: the two placements are the same after the renaming. -/
theorem sixteen {a b : ℝ} (ha : list16.Root a) (hb : list16.Root b) (n : a ≠ b) : ParityBlocks.Congruent (list16.ray a ∘ swapE) (list16.ray b) := by
  have d := (eightExist 7).2 a ha
  have P : Placed list16.bases (list16.ray a ∘ swapE) := ⟨rays_comp d.rays swapE.injective, fun v w vw => by
    have k := swap_near v w vw
    exact (d.right _ _ fun e => by have := (checked 7).loop (swap v); rw [near_right (D := config 7) (by have e' : swap v = swap w := e; rw [← e'] at k; exact k)] at this; exact absurd this (by decide)).2 (near_right k)⟩
  obtain ⟨c, hc, C⟩ := eightRigid 7 _ P
  have ea : a * a - 10 * a + 18 = 0 := by have := ha.1; simp [list16, ev] at this; linear_combination this
  have eb : b * b - 10 * b + 18 = 0 := by have := hb.1; simp [list16, ev] at this; linear_combination this
  have ec : c * c - 10 * c + 18 = 0 := by have := hc.1; simp [config, list16, ev] at this; linear_combination this
  have ab : a + b - 10 = 0 := (mul_eq_zero.1 (by linear_combination ea - eb : (a - b) * (a + b - 10) = 0)).resolve_left (sub_ne_zero.2 n)
  rcases mul_eq_zero.1 (by linear_combination ea - ec + 0 * ab : (a - c) * (a + c - 10) = 0) with k | k
  · exfalso
    obtain rfl : a = c := sub_eq_zero.1 k
    obtain ⟨r, r0, h⟩ := congruent_inner C
    have h1 := h 4 0; have h2 := h 4 4; have h3 := h 0 0
    have s4 : swapE 4 = 5 := by decide
    have s0 : swapE 0 = 0 := by decide
    have ir := inner_ray (D := list16) ha
    simp only [Function.comp, s4, s0] at h1 h2 h3
    change ⟪list16.ray a 5, list16.ray a 0⟫_ℝ = r 4 * r 0 * ⟪list16.ray a 4, list16.ray a 0⟫_ℝ at h1
    change ⟪list16.ray a 5, list16.ray a 5⟫_ℝ = r 4 * r 4 * ⟪list16.ray a 4, list16.ray a 4⟫_ℝ at h2
    change ⟪list16.ray a 0, list16.ray a 0⟫_ℝ = r 0 * r 0 * ⟪list16.ray a 0, list16.ray a 0⟫_ℝ at h3
    have p0 : ⟪list16.ray a 0, list16.ray a 0⟫_ℝ ≠ 0 := fun k => d.rays.1 0 (inner_self_eq_zero.1 k)
    have r00 : r 0 * r 0 = 1 := mul_right_cancel₀ p0 (by rw [← h3, one_mul])
    have z : ev a gap = 0 := by
      rw [gap, ev_addL, ev_smL]
      simp only [ev_mulL, ← ir]
      rw [h1, h2]; push_cast
      linear_combination (r 4 * r 4 * ⟪list16.ray a 4, list16.ray a 0⟫_ℝ ^ 2 * ⟪list16.ray a 4, list16.ray a 4⟫_ℝ) * r00
    have := (zero_iff irr16 ha.1 gap_ok.1).1 z
    rw [gap_ok.2] at this; exact absurd this (by decide)
  · obtain rfl : b = c := by linarith
    exact C

theorem Congruent.refl' {V : Type} (x : V → E) : ParityBlocks.Congruent x x := ⟨LinearIsometryEquiv.refl ℝ E, fun v => ⟨1, one_ne_zero, by simp⟩⟩

/-- **Any two placements of one list** are the same up to an isometry and the names of the rays. -/
theorem oneShape : OneShape := by
  intro i a b ha hb
  by_cases e : a = b
  · subst e; exact ⟨Equiv.refl _, Congruent.refl' _⟩
  · by_cases k : i = 7
    · subst k; exact ⟨swapE, sixteen ha hb e⟩
    · exact (e (root_one i k a b ha hb)).elim

/-! ### The eight are different -/

/-- Bounds for the squared cosines of the terminals: disjoint intervals. -/
theorem angle_bounds : ∀ i : Fin 8, ∀ s : ℝ, 0 < s → s < 1 → ev s (config i).angle = 0 → ![(3 : ℝ) / 10, 2 / 10, 6 / 100, 15 / 1000, 0, 3 / 100, 6 / 100, 1 / 10] i < s ∧ s < ![(4 : ℝ) / 10, 3 / 10, 8 / 100, 2 / 100, 1 / 100, 5 / 100, 8 / 100, 12 / 100] i := by
  intro i s s0 s1 e
  have ss := mul_pos s0 s0; have s2 : s * s < 1 := by nlinarith
  have sss := mul_pos ss s0; have s3 : s * s * s < 1 := by nlinarith
  fin_cases i <;> simp [config, list5, list6, list7, list8, list9, list10, list11, list16, ev] at e ⊢
  all_goals first
    | (constructor <;> linarith)
    | (constructor <;> nlinarith)
    | (refine ⟨by first | exact s0 | nlinarith, ?_⟩; nlinarith)

theorem colourings_copy {x y : Fin 25 → E} (m : Equiv.Perm (Fin 25)) (h : ParityBlocks.Congruent (x ∘ m) y) : (colourings x).ncard = (colourings y).ncard := by
  obtain ⟨r, r0, k⟩ := congruent_inner h
  have ad : ∀ v w, (orthGraph x).Adj (m v) (m w) ↔ (orthGraph y).Adj v w := fun v w => by
    have := k v w
    refine and_congr m.injective.ne_iff ?_
    change ⟪x (m v), x (m w)⟫_ℝ = 0 ↔ _
    rw [show ⟪x (m v), x (m w)⟫_ℝ = _ from this]; simp [r0]
  have im : ∀ S : Finset (Fin 25), S.map m.toEmbedding ∈ colourings x ↔ S ∈ colourings y := fun S => by
    rw [col_iff, col_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun v hv w hw k => h1 (m v) (by simpa using hv) (m w) (by simpa using hw) ((ad v w).2 k), fun a b c h h' h'' => ?_⟩
      simpa using h2 (m a) (m b) (m c) ((ad _ _).2 h) ((ad _ _).2 h') ((ad _ _).2 h'')
    · rintro ⟨h1, h2⟩
      refine ⟨fun v hv w hw k => ?_, fun a b c h h' h'' => ?_⟩
      · obtain ⟨v, rfl⟩ := m.surjective v; obtain ⟨w, rfl⟩ := m.surjective w
        exact h1 v (by simpa using hv) w (by simpa using hw) ((ad v w).1 k)
      · obtain ⟨a, rfl⟩ := m.surjective a; obtain ⟨b, rfl⟩ := m.surjective b; obtain ⟨c, rfl⟩ := m.surjective c
        simpa using h2 a b c ((ad _ _).1 h) ((ad _ _).1 h') ((ad _ _).1 h'')
  rw [← Set.ncard_image_of_injective (colourings y) (Finset.map_injective m.toEmbedding)]
  congr 1; ext S
  constructor
  · intro hS
    refine ⟨S.map m.symm.toEmbedding, (im _).1 ?_, ?_⟩ <;> simpa [Finset.map_map] using hS
  · rintro ⟨T, hT, rfl⟩; exact (im T).2 hT

theorem count_all {D : Config} {θ : ℝ} (d : Described D θ) : (colourings (D.ray θ)).ncard = D.zeros + D.ones := by
  have fin : (colourings (D.ray θ)).Finite := Set.toFinite _
  rw [← d.zeros, ← d.ones, ← Set.ncard_union_eq ?_ (fin.subset fun S h => h.1) (fin.subset fun S h => h.1)]
  · congr 1; ext S
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro h
      have := d.equal S h
      by_cases k : 0 ∈ S
      · exact .inr ⟨h, k, this.1 k⟩
      · exact .inl ⟨h, k, fun k' => k (this.2 k')⟩
    · rintro (h | h) <;> exact h.1
  · exact Set.disjoint_left.2 fun S h h' => h.2.1 h'.2.1

theorem distinct : Distinct := by
  intro i j a b m ha hb C
  have d := (eightExist i).2 a ha; have d' := (eightExist j).2 b hb
  obtain ⟨r, r0, k⟩ := congruent_inner C
  have k' : ∀ v w, ⟪(config i).ray a (m v), (config i).ray a (m w)⟫_ℝ = r v * r w * ⟪(config j).ray b v, (config j).ray b w⟫_ℝ := k
  have ad : ∀ v w, (orthGraph ((config j).ray b)).Adj v w → (orthGraph ((config i).ray a)).Adj (m v) (m w) := fun v w h => ⟨m.injective.ne h.1, by rw [k', h.2, mul_zero]⟩
  have hT : Bases ((config i).ray a) ((fam (config j).bases).image fun t => t.image m) := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
    obtain ⟨p, q, r, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ((d'.bases s).2 hs)
    exact SimpleGraph.is3Clique_iff.2 ⟨m p, m q, m r, ad _ _ h1, ad _ _ h2, ad _ _ h3, by simp [image_insert]⟩
  have bd : boundary ((fam (config j).bases).image fun t => t.image m) = {m 0, m 1} := by
    ext v; obtain ⟨v, rfl⟩ := m.surjective v
    rw [mem_boundary, IntegralRank.mult_image m.injective, d'.once]
    simp only [mem_insert, mem_singleton, m.injective.eq_iff]
    split_ifs with h
    · simp [h]
    · simp [h]
  have e := d.only _ hT (by rw [bd, card_pair (m.injective.ne (by decide))])
  rw [bd] at e
  have cs : cosSq ((config i).ray a (m 0)) ((config i).ray a (m 1)) = cosSq ((config j).ray b 0) ((config j).ray b 1) := by
    have := r0 0; have := r0 1
    have p0 : ⟪(config j).ray b 0, (config j).ray b 0⟫_ℝ ≠ 0 := fun k => d'.rays.1 0 (inner_self_eq_zero.1 k)
    have p1 : ⟪(config j).ray b 1, (config j).ray b 1⟫_ℝ ≠ 0 := fun k => d'.rays.1 1 (inner_self_eq_zero.1 k)
    rw [cosSq, cosSq, k', k', k']; field_simp
  have cs' : cosSq ((config i).ray a 0) ((config i).ray a 1) = cosSq ((config j).ray b 0) ((config j).ray b 1) := by
    rw [← cs]
    have h0 : m 0 = 0 ∨ m 0 = 1 := by have : m 0 ∈ ({0, 1} : Finset (Fin 25)) := e ▸ (by simp); simpa using this
    have h1 : m 1 = 0 ∨ m 1 = 1 := by have : m 1 ∈ ({0, 1} : Finset (Fin 25)) := e ▸ (by simp); simpa using this
    have h2 : m 0 ≠ m 1 := m.injective.ne (by decide)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] at h2 ⊢
    · exact (h2 rfl).elim
    · rw [cosSq, cosSq, real_inner_comm, mul_comm]
    · exact (h2 rfl).elim
  have A := (d.angle _).2 rfl; have B := (d'.angle _).2 rfl
  have A' := angle_bounds i _ A.1 A.2.1 A.2.2; have B' := angle_bounds j _ B.1 B.2.1 B.2.2
  rw [cs'] at A'
  have n := colourings_copy m C
  rw [count_all d, count_all d'] at n
  generalize cosSq ((config j).ray b 0) ((config j).ray b 1) = s at A' B'
  clear * - A' B' n
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; revert n; decide)
    | (exfalso; simp at A' B'; obtain ⟨h1, h2⟩ := A'; obtain ⟨h3, h4⟩ := B'; linarith)

end EqualPairs
