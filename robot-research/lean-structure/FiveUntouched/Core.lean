import FiveUntouched.Orbit
import TriangleRules.RuleV

/-!
# The four untouched bases, and the three bases through `v` that belong to them (math-model 024d)
-/

open scoped InnerProductSpace
open Classical TriangleRules Ring

namespace FiveUntouched

/-- Exactly four untouched bases, seen from the ray `v`: the slopes `P i` of one of them, the twelve rays, and
the three pairs of horizontal rays. -/
structure Core {V : Type} (F : Flat V) where
  P : Fin 3 → P2
  w : Fin 4 → Fin 3 → V
  /-- `h i 0` is along `J (P i)`, `h i 1` along `P i`. -/
  h : Fin 3 → Fin 2 → V
  prod : ∀ i j, i ≠ j → pd (P i) (P j) = -1
  zw : ∀ q i, F.z (w q i) = 1
  pw : ∀ q i, F.p (w q i) = rot q (P i)
  unt : ∀ t, F.Unt t ↔ ∃ q, t = {w q 0, w q 1, w q 2}
  zh : ∀ i s, F.z (h i s) = 0
  h0 : ∀ i, pd (F.p (h i 0)) (P i) = 0
  h1 : ∀ i, pd (F.p (h i 1)) (J (P i)) = 0

theorem mem_bases {V : Type} [Fintype V] {x : V → E} {t : Finset V} :
    t ∈ bases x ↔ t.card = 3 ∧ ∀ u ∈ t, ∀ w ∈ t, u ≠ w → ⟪x u, x w⟫_ℝ = 0 := by
  unfold bases
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, and_comm]
  refine and_congr_right fun _ => ⟨fun h u hu w hw huw => (h hu hw huw).2, fun h u hu w hw huw => ⟨huw, h u hu w hw huw⟩⟩

/-- Untouched, in space and in the plane. -/
theorem mem_untouched {V : Type} [Fintype V] {x : V → E} {F : Flat V}
    (hor : ∀ u w, ⟪x u, x w⟫_ℝ = 0 ↔ pd (F.p u) (F.p w) + F.z u * F.z w = 0) {t : Finset V} :
    t ∈ untouched x F.o ↔ F.Unt t := by
  have hz : ∀ u, ⟪x F.o, x u⟫_ℝ ≠ 0 ↔ F.z u = 1 := by
    intro u
    rw [Ne, hor, F.po, F.zo]
    have : pd 0 (F.p u) = 0 := by simp [pd]
    rw [this]
    rcases F.z01 u with h | h <;> rw [h] <;> simp
  unfold untouched
  rw [Finset.mem_filter, mem_bases, Flat.Unt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun u hu => (hz u).1 (h3 u hu), fun u hu w hw huw => ?_⟩
    have := (hor u w).1 (h2 u hu w hw huw)
    rw [(hz u).1 (h3 u hu), (hz w).1 (h3 w hw)] at this; linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun u hu w hw huw => (hor u w).2 ?_⟩, fun u hu => (hz u).2 (h2 u hu)⟩
    rw [h3 u hu w hw huw, h2 u hu, h2 w hw]; norm_num

/-- If exactly four bases are untouched by `v`, there is a `Core`. -/
theorem exists_core {V : Type} [Fintype V] {x : V → E} (hx : IsKS x) {F : Flat V}
    (hor : ∀ u w, ⟪x u, x w⟫_ℝ = 0 ↔ pd (F.p u) (F.p w) + F.z u * F.z w = 0)
    (h4 : (untouched x F.o).card = 4) : Nonempty (Core F) := by
  have hU : F.U = untouched x F.o := by ext t; rw [F.mem_U, mem_untouched hor]
  obtain ⟨P, w, hP, zw, pw, unt⟩ := F.single_orbit (hU ▸ h4)
  have hem : IsEmbedding (orthGraph x) x := ⟨hx.ne_zero, hx.not_parallel, fun v w h => h.2⟩
  have hun : GraphUncolourable (orthGraph x) ((orthGraph x).cliqueFinset 3) := by
    intro c hc
    obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx.uncolourable c
      fun u hu w hw huw h => hc u hu w hw ⟨huw, h⟩
    refine ⟨{u, v, w}, ?_, ?_⟩
    · rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
      exact ⟨⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩⟩
    · intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
  have hz : ∀ u, ⟪x F.o, x u⟫_ℝ = 0 → F.z u = 0 := by
    intro u hu
    have := (hor _ _).1 hu
    rw [F.po, F.zo] at this
    simpa [pd] using this
  have mates : ∀ i, ∃ h h' : V, F.z h = 0 ∧ F.z h' = 0 ∧ pd (F.p h) (P i) = 0 ∧ pd (F.p h') (J (P i)) = 0 := by
    intro i
    have wv : F.o ≠ w 0 i := by
      intro e
      have h1 := pw 0 i
      rw [← e, F.po] at h1
      have h2 := hP i (i + 1) (by fin_cases i <;> decide)
      have h3 : P i = 0 := h1.symm
      rw [h3] at h2; simp [pd] at h2
    rcases ruleVFull (orthGraph x) x hem (fun a b h1 h2 => ⟨h1, h2⟩) hun F.o (w 0 i) wv with h | ⟨z, q, h1, h2, h3, h5⟩
    · exfalso
      have ht : ({w 0 0, w 0 1, w 0 2} : Finset V) ∈ untouched x F.o := (mem_untouched hor).2 ((unt _).2 ⟨0, rfl⟩)
      have : ({t ∈ (orthGraph x).cliqueFinset 3 | ∀ u ∈ t, u ≠ F.o ∧ u ≠ w 0 i ∧ ¬(orthGraph x).Adj F.o u} : Finset (Finset V))
          ⊆ (untouched x F.o).erase {w 0 0, w 0 1, w 0 2} := by
        intro t ht
        rw [Finset.mem_filter] at ht
        rw [Finset.mem_erase]
        constructor
        · rintro rfl
          exact (ht.2 (w 0 i) (by fin_cases i <;> simp)).2.1 rfl
        · unfold untouched bases
          rw [Finset.mem_filter]
          exact ⟨ht.1, fun u hu h => (ht.2 u hu).2.2 ⟨(ht.2 u hu).1.symm, h⟩⟩
      have := Finset.card_le_card this
      rw [Finset.card_erase_of_mem ht, h4] at this
      have h' := h.trans this
      norm_num at h'
    · have zz := hz z h1.2
      have zq := hz q h2.2
      have e1 : pd (F.p z) (P i) = 0 := by
        have := (hor _ _).1 h5.2
        rw [zz, mul_zero, add_zero, pw] at this
        rw [pd_comm]; exact this
      refine ⟨z, q, zz, zq, e1, ?_⟩
      have e2 := (hor _ _).1 h3.2
      rw [zz, zero_mul, add_zero] at e2
      have hP0 : P i ≠ 0 := by
        intro h3
        have h2 := hP i (i + 1) (by fin_cases i <;> decide)
        rw [h3] at h2; simp [pd] at h2
      -- `p z` is a multiple of `J (P i)`
      have e3 := orth_J hP0 e1
      set s := pd (F.p z) (J (P i)) / pd (P i) (P i)
      have s0 : s ≠ 0 := by intro h; rw [h, zero_smul] at e3; exact F.p_ne_of_hor zz e3
      rw [e3, pd_smul_left] at e2
      rw [pd_comm]; exact (mul_eq_zero.1 e2).resolve_left s0
  choose h h' m1 m2 m3 m4 using mates
  exact ⟨⟨P, w, fun i => ![h i, h' i], hP, zw, pw, unt, fun i s => by fin_cases s; exacts [m1 i, m2 i], m3, m4⟩⟩

namespace Core
variable {V : Type} {F : Flat V} (C : Core F)

theorem P0 (i : Fin 3) : C.P i ≠ 0 := by
  intro h3
  have h2 := C.prod i (i + 1) (by fin_cases i <;> decide)
  rw [h3] at h2; simp [pd] at h2

/-- The six horizontal directions are different: `P i` and `P j` are neither parallel nor orthogonal. -/
theorem indep {i j : Fin 3} (hij : i ≠ j) : pd (C.P i) (J (C.P j)) ≠ 0 := by
  intro h
  obtain ⟨k, hki, hkj⟩ := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j) i j hij
  have e := par_of_J (C.P0 j) h
  set s := pd (C.P i) (C.P j) / pd (C.P j) (C.P j) with hs
  have sn : s < 0 := by rw [hs, C.prod i j hij]; exact div_neg_of_neg_of_pos (by norm_num) (pd_pos (C.P0 j))
  have h1 := C.prod i k hki.symm
  rw [e, pd_smul_left, C.prod j k hkj.symm] at h1
  linarith

theorem h_par (i : Fin 3) : (∃ s : ℝ, s ≠ 0 ∧ F.p (C.h i 0) = s • J (C.P i)) ∧ ∃ s : ℝ, s ≠ 0 ∧ F.p (C.h i 1) = s • C.P i := by
  constructor
  · have e := orth_J (C.P0 i) (C.h0 i)
    exact ⟨_, fun h => F.p_ne_of_hor (C.zh i 0) (by rw [e, h, zero_smul]), e⟩
  · have e := par_of_J (C.P0 i) (C.h1 i)
    exact ⟨_, fun h => F.p_ne_of_hor (C.zh i 1) (by rw [e, h, zero_smul]), e⟩

theorem h_ne {i j : Fin 3} (hij : i ≠ j) (s t : Fin 2) : C.h i s ≠ C.h j t := by
  intro e
  have hi := C.h_par i; have hj := C.h_par j
  have k1 := C.indep hij
  have k2 := C.prod i j hij
  have k3 : pd (J (C.P i)) (C.P j) ≠ 0 := by
    rw [pd_comm]; exact C.indep hij.symm
  fin_cases s <;> fin_cases t
  · obtain ⟨a, a0, ha⟩ := hi.1
    have := C.h0 j
    simp only [Fin.zero_eta] at e
    rw [← e, ha, pd_smul_left] at this
    exact (mul_eq_zero.1 this).elim a0 k3
  · obtain ⟨a, a0, ha⟩ := hi.1
    have := C.h1 j
    simp only [Fin.zero_eta, Fin.mk_one] at e
    rw [← e, ha, pd_smul_left, pd_J_J, k2] at this
    exact (mul_eq_zero.1 this).elim a0 (by norm_num)
  · obtain ⟨a, a0, ha⟩ := hi.2
    have := C.h0 j
    simp only [Fin.zero_eta, Fin.mk_one] at e
    rw [← e, ha, pd_smul_left, k2] at this
    exact (mul_eq_zero.1 this).elim a0 (by norm_num)
  · obtain ⟨a, a0, ha⟩ := hi.2
    have := C.h1 j
    simp only [Fin.mk_one] at e
    rw [← e, ha, pd_smul_left] at this
    exact (mul_eq_zero.1 this).elim a0 k1

theorem h_ne' (i : Fin 3) : C.h i 0 ≠ C.h i 1 := by
  intro e
  obtain ⟨a, a0, ha⟩ := (C.h_par i).1
  have := C.h1 i
  rw [← e, ha, pd_smul_left, pd_J_J] at this
  exact (mul_eq_zero.1 this).elim a0 (pd_pos (C.P0 i)).ne'

end Core

/-- **The four untouched bases form a single orbit** (math-model 024d). -/
theorem singleOrbit : SingleOrbit := by
  intro V _ x hx v h4
  obtain ⟨F, a, r, rfl, na, ha, r0, hexp, hor⟩ := exists_flat hx v
  obtain ⟨C⟩ := exists_core hx hor h4
  have hn := hat_unit hx F.o
  have ovh : ∀ i s, ⟪x F.o, x (C.h i s)⟫_ℝ = 0 := fun i s => by
    rw [hor, F.po, C.zh]; simp [pd]
  have hoh : ∀ i s, F.o ≠ C.h i s := fun i s e => by
    have := C.zh i s; rw [← e, F.zo] at this; norm_num at this
  have hh : ∀ i, ⟪x (C.h i 0), x (C.h i 1)⟫_ℝ = 0 := fun i => by
    obtain ⟨⟨s, -, hs⟩, t, -, ht⟩ := C.h_par i
    rw [hor, C.zh, hs, ht, pd_smul_smul, pd_self_J]; ring
  refine ⟨C.w, fun i => C.h i 0, fun i => C.h i 1, fun t => by rw [mem_untouched hor, C.unt], ?_, ?_, ?_, ?_⟩
  · intro q i
    refine ⟨r (C.w (q + 1) i) * (r (C.w q i))⁻¹, mul_ne_zero (r0 _) (inv_ne_zero (r0 _)), ?_⟩
    rw [hexp (C.w (q + 1) i), hexp (C.w q i), C.zw, C.zw, C.pw, C.pw, ← J_rot]
    set z := rot q (C.P i)
    rw [TwoStarsOut.turn_smul, smul_smul, inv_mul_cancel_right₀ (r0 _)]
    congr 1
    unfold TwoStarsOut.turn
    simp only [inner_add_right, real_inner_smul_right, na, TwoStarsOut.cross_left, hn,
      TwoStarsOut.cross_add, TwoStarsOut.cross_smul, TwoStarsOut.cross_twice, TwoStarsOut.cross_self]
    simp only [J]
    module
  · intro i
    rw [mem_bases]
    refine ⟨Finset.card_eq_three.2 ⟨_, _, _, hoh i 0, hoh i 1, C.h_ne' i, rfl⟩, ?_⟩
    have e1 := ovh i 0; have e2 := ovh i 1; have e3 := hh i
    have e1' := e1; have e2' := e2; have e3' := e3
    rw [real_inner_comm] at e1' e2' e3'
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | assumption
  · intro i j hij
    exact ⟨C.h_ne hij 0 0, C.h_ne hij 0 1, C.h_ne hij 1 1⟩
  · intro i
    have a0 := C.h0 i; have a1 := C.h1 i
    simp only [hor, C.zh, mul_zero, add_zero, C.pw]
    refine ⟨by rw [pd_comm]; exact a0, by rw [pd_comm]; exact a1, ?_, ?_⟩
    · show pd (-C.P i) _ = 0; rw [pd_neg_left, pd_comm, a0, neg_zero]
    · show pd (-J (C.P i)) _ = 0; rw [pd_neg_left, pd_comm, a1, neg_zero]

end FiveUntouched
