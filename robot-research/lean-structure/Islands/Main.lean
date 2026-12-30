import Islands.Count

/-!
# How much of the sphere can one island occupy? The main theorems (math-model 038)

All definitions and statements are in `Statement.lean`.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules OneMistake

namespace Islands

open StarBases (sh gap g)
open Independent

/-- The left side of the equation for `s` grows. -/
lemma root_mono (k : ℕ) {s u : ℝ} (h0 : 0 < s) (h : s < u) (h1 : u < 1) :
    Real.arctan (s / √((1 - s ^ 2) / 2)) + k * Real.arctan s <
      Real.arctan (u / √((1 - u ^ 2) / 2)) + k * Real.arctan u := by
  have p : 0 < √((1 - u ^ 2) / 2) := Real.sqrt_pos.2 (by nlinarith)
  have q : √((1 - u ^ 2) / 2) ≤ √((1 - s ^ 2) / 2) := Real.sqrt_le_sqrt (by nlinarith)
  exact add_lt_add_of_lt_of_le (Real.arctan_strictMono (div_lt_div₀ h q (by linarith) p))
    (mul_le_mul_of_nonneg_left (Real.arctan_mono h.le) k.cast_nonneg)

/-- **The value of `F`** (math-model 038, "Evaluation"). -/
theorem closedForm : ClosedForm := by
  intro k hk
  have hπ := Real.pi_pos
  let G : ℝ → ℝ := fun s => Real.arctan (s / √((1 - s ^ 2) / 2)) + k * Real.arctan s
  have cG : ContinuousOn G (Icc 0 (1 / √3)) := by
    refine (Real.continuous_arctan.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_)).add
      (by fun_prop)
    have : s ^ 2 ≤ 1 / 3 := by rw [← s0_sq]; exact pow_le_pow_left₀ hs.1 hs.2 2
    exact (Real.sqrt_pos.2 (by linarith)).ne'
  have G1 : Real.pi / 4 ≤ G (1 / √3) := by
    have : √((1 - (1 / √3 : ℝ) ^ 2) / 2) = 1 / √3 := by
      rw [s0_sq, show ((1:ℝ) - 1 / 3) / 2 = (1 / √3) ^ 2 by rw [s0_sq]; norm_num, Real.sqrt_sq s0_pos.le]
    simp only [G]
    rw [this, div_self s0_pos.ne', Real.arctan_one]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Real.arctan_nonneg.2 s0_pos.le)
    linarith
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc s0_pos.le cG
    (show Real.pi / 4 ∈ Icc (G 0) (G (1 / √3)) from ⟨by simp [G]; positivity, G1⟩)
  have s0 : 0 < s := lt_of_le_of_ne hs.1 (by rintro rfl; simp [G] at e; linarith)
  have s2 : s ^ 2 ≤ 1 / 3 := by rw [← s0_sq]; exact pow_le_pow_left₀ hs.1 hs.2 2
  have s1 : s < 1 := by nlinarith
  refine ⟨s, ⟨s0, s1⟩, e, fun u u0 u1 hu => ?_, ?_⟩
  · rcases lt_trichotomy u s with h | h | h
    · have := root_mono k u0 h s1; simp only [G] at e; linarith
    · exact h
    · have := root_mono k s0 h u1; simp only [G] at e; linarith
  · unfold F
    rw [third_exact (m := √((1 - s ^ 2) / 2)) (Real.sqrt_pos.2 (by linarith)) s0.le
      (by rw [Real.sq_sqrt (by linarith)]; ring) k e]

/-- `F(1) = 1/4 - 3 arcsin(1/3)/(π√2) < 0.02053`. -/
theorem valueOne : ValueOne := ⟨F_one, F_one_lt⟩

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- On an island the same base fails everywhere and the rays in bases keep their values: the islands
are the cells of constant selection in the text. -/
theorem island_constant (hU : Uncolourable x T) {p q : E} (hp : p ∈ single x T) (hq : q ∈ island x T p) :
    failing T (cap x q) = failing T (cap x p) ∧
      ∀ v, (∃ t ∈ T, v ∈ t) → (Exchange.Near q (x v) ↔ Exchange.Near p (x v)) := island_same hU hp hq

/-- An island lies in exactly one sector. -/
theorem one_sector (hU : Uncolourable x T) {P : Set E} (h : P ∈ islands x T) :
    ∃! σ, InSector x T P σ := by
  obtain ⟨σ, hσ⟩ := exists_inSector h
  exact ⟨σ, hσ, fun τ hτ => inSector_unique hU hτ hσ⟩

/-- **One island** has at most the share `F(1)`. -/
theorem oneIsland : OneIsland := by
  intro V x T hU P hP
  obtain ⟨σ, hσ⟩ := exists_inSector hP
  have := (sector_bound hU {P} (σ := σ) fun Q hQ => by rw [Finset.mem_singleton.1 hQ]; exact hσ).1
  simpa using this

/-- **All islands in one sector.** -/
theorem oneSector : OneSector := by
  intro V x T hU σ
  have fin : {P | InSector x T P σ}.Finite := (finite_islands hU).subset fun P h => mem_islands h
  have := sector_bound hU fin.toFinset (σ := σ) fun P hP => (fin.mem_toFinset.1 hP)
  rw [ncard_eq_toFinset_card _ fin]
  simpa only [sUnion_eq_biUnion, fin.mem_toFinset] using this

/-- **The count.** -/
theorem count : Count := by
  intro V x T hU
  obtain ⟨I, κ, h1, h2, h3, h4, h5, h6, h7⟩ := summary hU
  have n1 : (islands x T).ncard = I.card := by rw [← h1, ncard_coe_finset]
  have n2 : (occupied x T).ncard = (I.image κ).card := by rw [← h3, ncard_coe_finset]
  have h7' : ∑ σ ∈ I.image κ, ((I.filter fun P => κ P = σ).card : ℝ) = I.card := by exact_mod_cast h7
  refine ⟨h1 ▸ I.finite_toSet, h3 ▸ Finset.finite_toSet _, h4, ?_, by rw [n2]; exact h6, fun q r hr => ?_⟩
  · refine h5.trans ((Finset.sum_le_sum fun σ _ => F_le_mul _).trans (le_of_eq ?_))
    rw [← Finset.sum_mul, h7', n1]
  · rw [n1, n2] at hr
    rw [n2]
    refine h5.trans ((Finset.sum_le_sum fun σ _ => F_tangent _ q).trans (le_of_eq ?_))
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      h7', hr]
    push_cast
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring

/-- With two islands in one sector the bound is smaller. -/
theorem repetition (hU : Uncolourable x T) (h : ¬AllApart x T) :
    2 ≤ (islands x T).ncard ∧ 2 - T.card * g ≤ ((islands x T).ncard - 2) * F 1 + F 2 := by
  obtain ⟨I, κ, h1, h2, h3, h4, h5, h6, h7⟩ := summary hU
  have n1 : (islands x T).ncard = I.card := by rw [← h1, ncard_coe_finset]
  unfold AllApart at h
  push Not at h
  obtain ⟨P, Q, σ, hP, hQ, hne⟩ := h
  rw [h2] at hP hQ
  have two : 2 ≤ (I.filter fun P => κ P = σ).card := by
    rw [← Finset.card_pair hne]
    exact Finset.card_le_card (by
      intro R hR
      rcases Finset.mem_insert.1 hR with rfl | hR
      · exact Finset.mem_filter.2 hP
      · rw [Finset.mem_singleton.1 hR]; exact Finset.mem_filter.2 hQ)
  have m : σ ∈ I.image κ := by rw [← hP.2]; exact Finset.mem_image_of_mem κ hP.1
  have h7' : ∑ σ ∈ I.image κ, ((I.filter fun P => κ P = σ).card : ℝ) = I.card := by exact_mod_cast h7
  rw [n1]
  refine ⟨two.trans (Finset.card_le_card (Finset.filter_subset _ _)), h5.trans ?_⟩
  rw [← Finset.add_sum_erase _ _ m] at h7' ⊢
  have s1 := Finset.sum_le_sum fun τ (_ : τ ∈ (I.image κ).erase σ) => F_le_mul (I.filter fun P => κ P = τ).card
  rw [← Finset.sum_mul] at s1
  have s2 := F_tangent (I.filter fun P => κ P = σ).card 1
  have s3 := F_le_mul 2
  have two' : (2:ℝ) ≤ (I.filter fun P => κ P = σ).card := by exact_mod_cast two
  push_cast at s2 s3

  have f1 := F_nonneg 1
  rw [← h7']
  nlinarith [mul_nonneg (sub_nonneg.2 two') (sub_nonneg.2 s3)]

/-- If different islands lie in different sectors, there are as many occupied sectors as islands. -/
theorem apart_count (hU : Uncolourable x T) (h : AllApart x T) :
    (occupied x T).ncard = (islands x T).ncard := by
  obtain ⟨I, κ, h1, h2, h3, -⟩ := summary hU
  rw [← h1, ← h3, ncard_coe_finset, ncard_coe_finset, Finset.card_image_of_injOn]
  intro P hP Q hQ e
  exact h P Q (κ P) ((h2 _ _).2 ⟨hP, rfl⟩) ((h2 _ _).2 ⟨hQ, e.symm⟩)

lemma g_lt : g < 0.12133 := by unfold StarBases.g; linarith [StarBases.c45_lt]

lemma at_least (hU : Uncolourable x T) {t n : ℕ} (hT : T.card = t) (h : (n:ℝ) * 0.02053 < 2 - t * 0.12133) :
    n + 1 ≤ (islands x T).ncard := by
  by_contra hn
  have h1 := (count x T hU).2.2.2.1
  have h2 : ((islands x T).ncard : ℝ) ≤ n := by exact_mod_cast (show (islands x T).ncard ≤ n by omega)
  have h3 := mul_le_mul h2 F_one_lt.le (F_nonneg 1) n.cast_nonneg
  have h4 := mul_le_mul_of_nonneg_left g_lt.le (Nat.cast_nonneg (α := ℝ) t)
  rw [hT] at h1
  linarith

/-- **The table** for 9 to 16 bases. -/
theorem table : Table := by
  intro V x T hU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> exact at_least hU h (by norm_num)

lemma apart_of (hU : Uncolourable x T) {t n : ℕ} (hT : T.card = t) (hn : (islands x T).ncard = n)
    (h : ((n:ℝ) - 2) * 0.02053 + 0.0258 < 2 - t * 0.12133) :
    AllApart x T ∧ (occupied x T).ncard = n := by
  have : AllApart x T := by
    by_contra hA
    obtain ⟨h0, h1⟩ := repetition hU hA
    rw [hn] at h0 h1
    have h0' : (0:ℝ) ≤ (n:ℝ) - 2 := by have : (2:ℝ) ≤ n := by exact_mod_cast h0
                                       linarith
    have h3 := mul_le_mul_of_nonneg_left F_one_lt.le h0'
    have h4 := mul_le_mul_of_nonneg_left g_lt.le (Nat.cast_nonneg (α := ℝ) t)
    rw [hT] at h1
    linarith [F_two_lt]
  exact ⟨this, by rw [apart_count hU this, hn]⟩

/-- **Eleven bases**: 33 islands, 23 occupied sectors. -/
theorem elevenBases : ElevenBases := by
  intro V x T hU hT
  refine ⟨(table x T hU).2.2.1 hT, ?_, fun hn => apart_of hU hT hn (by norm_num)⟩
  by_contra hL
  have h1 := (count x T hU).2.2.2.2.1
  have h2 : ((occupied x T).ncard : ℝ) ≤ 22 := by exact_mod_cast (show (occupied x T).ncard ≤ 22 by omega)
  rw [hT] at h1
  have h3 := mul_le_mul h2 F_ten_lt.le (F_nonneg 10) (by norm_num)
  norm_num at h1 h3
  linarith [g_lt]

/-- **Ten bases**: 39 islands, 27 occupied sectors. -/
theorem tenBases : TenBases := by
  intro V x T hU hT
  refine ⟨(table x T hU).2.1 hT, ?_, fun hn => apart_of hU hT hn (by norm_num)⟩
  by_contra hL
  have h1 := (count x T hU).2.2.2.2.1
  have h2 : ((occupied x T).ncard : ℝ) ≤ 26 := by exact_mod_cast (show (occupied x T).ncard ≤ 26 by omega)
  rw [hT] at h1
  have h3 := mul_le_mul h2 ((F_mono (show 9 ≤ 10 by norm_num)).trans F_ten_lt.le) (F_nonneg 9) (by norm_num)
  norm_num at h1 h3
  linarith [g_lt]

/-- All orthogonal triples of a Kochen-Specker system have no colouring. -/
theorem uncolourable_of_ks [Fintype V] (h : IsKS x) : Uncolourable x (bases x) :=
  ⟨h.ne_zero, fun _ ht => mem_bases.1 ht, ks_uncol h⟩

/-- **A Kochen-Specker system with eleven bases.** -/
theorem elevenKS : ElevenKS := fun x h hT => elevenBases x (bases x) (uncolourable_of_ks h) hT

end Islands
