import ThreeBowTies.Total
import ThreeBowTies.Cycle

/-!
# What each ray saves

For every private ray `v` and every extra neighbour `u` a number `g v u ≥ 0`, the *gain at the end* `(v, u)`.  The cost
of `v` is at most its allowance minus `58800` times the sum of its gains.  An end that is not *omitted* has at least
`Fd u e = (1 - 2 cos²(u, e))²`, `e` a mate of `v`.  If `v` has two extra neighbours, both not made stronger, its two gains
together are at least `min (1, 2 cos²(u, w))`.
-/

open Classical TriangleRules
open scoped InnerProductSpace

namespace ThreeBowTies

open EndPrices CentreDegrees
open WeightedWinners hiding wt wt_pos cost pr
open StarBases Polygon SharedWinner PatternRule Mates

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- No treated rays. -/
def noTr (_ _ : V) : Prop := False

lemma noTr_treat : IsTreat G x noTr := fun _ _ h => h.elim

lemma chosen0 (v : V) : chosenBy G noTr v = 0 := by
  unfold chosenBy; rw [Finset.card_eq_zero]; exact Finset.filter_eq_empty_iff.2 fun _ _ h => h

/-- A ray that is not made stronger. -/
def Plain (G : SimpleGraph V) (u : V) : Prop := ¬Str7 G u ∧ ¬Str4 G u

/-- The gains `g` and the omitted ends `Om`. -/
structure Gains (G : SimpleGraph V) (x : V → E) (g : V → V → ℝ) (Om : V → V → Prop) : Prop where
  nonneg : ∀ v u, 0 ≤ g v u
  zero : ∀ v u, IsShared G v → g v u = 0
  keep : ∀ v u, ¬IsShared G v → Partner G v u → ¬Om v u → ∀ e ∈ mates G v, Fd (x u) (x e) ≤ g v u
  twice : ∀ v, ¬IsShared G v → mm G v = 2 → ∀ u w, Partner G v u → Partner G v w → u ≠ w → Plain G u → Plain G w →
    min 1 (2 * cosq (x u) (x w)) ≤ g v u + g v w
  few : ∀ v, {u ∈ partners G v | Om v u}.card ≤ 2 * (mm G v - 2)
  cost : ∀ v, ¬IsShared G v → cost G x noTr v ≤ bnd G noTr v - 58800 * ∑ u ∈ partners G v, g v u

/-! ### Two blockers in different quarters -/

lemma two_quarters {C S C' S' : ℝ} (h : C ^ 2 + S ^ 2 = 1) (h' : C' ^ 2 + S' ^ 2 = 1) (n : C * S * (C' * S') < 0) :
    min 1 (2 * (C * C' + S * S') ^ 2) ≤ (1 - 2 * C ^ 2) ^ 2 + (1 - 2 * C' ^ 2) ^ 2 := by
  rcases le_or_gt 1 ((1 - 2 * C ^ 2) ^ 2 + (1 - 2 * C' ^ 2) ^ 2) with k | k
  · exact (min_le_left _ _).trans k
  refine (min_le_right _ _).trans ?_
  set c := 1 - 2 * C ^ 2 with hc
  set c' := 1 - 2 * C' ^ 2 with hc'
  -- `s = 2 C S`, `s' = 2 C' S'`
  have e1 : (2 * (C * S)) ^ 2 = 1 - c ^ 2 := by rw [hc]; linear_combination 4 * C ^ 2 * h
  have e2 : (2 * (C' * S')) ^ 2 = 1 - c' ^ 2 := by rw [hc']; linear_combination 4 * C' ^ 2 * h'
  have e3 : 2 * (C * C' + S * S') ^ 2 = 1 + c * c' + 4 * (C * S * (C' * S')) := by
    rw [hc, hc']; linear_combination 2 * S' ^ 2 * h + 2 * (1 - C ^ 2) * h'
  rw [e3]
  set q := -(4 * (C * S * (C' * S'))) with hq
  have q0 : 0 < q := by rw [hq]; linarith
  have q2 : q ^ 2 = (1 - c ^ 2) * (1 - c' ^ 2) := by rw [← e1, ← e2, hq]; ring
  suffices 1 - c ^ 2 - c' ^ 2 + c * c' ≤ q by linarith
  refine abs_le_of_sq_le_sq' ?_ q0.le |>.2
  rw [q2]
  nlinarith [sq_nonneg (c - c'), mul_pos (sub_pos.2 k) one_pos, mul_nonneg (sub_nonneg.2 k.le) (sq_nonneg (c - c'))]

omit [Fintype V] in
lemma few_aux (P : V → Prop) (s A : Finset V) (h : ∀ u ∈ s, P u → u ∈ A) : {u ∈ s | P u}.card ≤ A.card :=
  Finset.card_le_card fun u hu => h u (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hu).2

/-! ### Mates -/

section
variable (hx : TakeOver.Position G x)
include hx

lemma Fd_mate {v e f u : V} (h1 : G.Adj v e) (h2 : G.Adj v f) (h3 : G.Adj e f) (hu : G.Adj v u) :
    Fd (x u) (x e) = Fd (x u) (x f) := by
  have s := frame_sum hx h1 h2 h3 u
  have z : cosq (x u) (x v) = 0 := by unfold cosq; rw [hx.orth _ _ hu.symm]; simp
  rw [z] at s
  rw [Fd_F, Fd_F]; unfold Boxes.F
  rw [show cosq (x u) (x f) = 1 - cosq (x u) (x e) by linarith]; ring

end

lemma Fd_le_one (a b : E) : Fd a b ≤ 1 := by
  have := cosq_nonneg a b; have := cosq_le a b
  rw [Fd_F]; unfold Boxes.F; nlinarith

namespace Fam
variable {s : ℕ} (S : Fam s G x)
include S

/-- The mates of a private ray. -/
lemma mates_private {v e f : V} (hv : ¬IsShared G v) (h1 : G.Adj v e) (h2 : G.Adj v f) (h3 : G.Adj e f) {z : V}
    (hz : z ∈ mates G v) : z = e ∨ z = f := by
  obtain ⟨h, r, hr, a, b⟩ := mem_mates.1 hz
  have ht := base_of h1 h2 h3
  obtain rfl := SharedWinner.eq_of_not_shared hv hr ht a (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at b
  rcases b with b | b
  · exact absurd b.symm h.ne
  · exact b

/-- Three extra neighbours: the third one, not in the quarter of the first two, keeps its gain. -/
lemma keep_three {v e f u₁ u₂ u₃ : V} (hv : ¬IsShared G v) (h1 : G.Adj v e) (h2 : G.Adj v f) (h3 : G.Adj e f)
    (hm : mm G v = 3) (h : Trip G x v u₁ u₂ u₃) :
    cost G x noTr v ≤ bnd G noTr v - 58800 * Fd (x u₃) (x e) := by
  have ht := base_of h1 h2 h3
  have hp := h.1
  have m1 : u₁ ∈ partners G v := by rw [hp]; simp
  have m2 : u₂ ∈ partners G v := by rw [hp]; simp
  have m3 : u₃ ∈ partners G v := by rw [hp]; simp
  have h' : Trip G x v u₂ u₁ u₃ := by
    obtain ⟨a1, a2, a3, a4, e, f, b1, b2, b3, b4⟩ := h
    exact ⟨by rw [a1]; ext z; simp; tauto, a2.symm, a4, a3, e, f, b1, b2, b3, by rw [mul_comm]; exact b4⟩
  have T := fun {s₁ s₂ B : ℝ} (ok : PairOK s₁ s₂ B) => cost_trip S noTr_treat hv ht (by simp) (by simp) h1.ne' h id ok
  have T' := fun {s₁ s₂ B : ℝ} (ok : PairOK s₁ s₂ B) => cost_trip S noTr_treat hv ht (by simp) (by simp) h1.ne' h' id ok
  have nt : ∀ a b : V, ¬noTr a b := fun _ _ h => h
  have wr : ∀ u, wt G noTr u v / wt G noTr v u = if Str7 G u then 1037 / 1000 else if Str4 G u then 26 / 25 else 1 := by
    intro u; unfold wt
    simp only [hv, not_false_eq_true, and_true, true_and, nt, if_false, hm, le_refl, not_true, and_false, Str7, Str4,
      false_and]
    norm_num
  have pu : pr G noTr v u₃ = if Str7 G u₃ then 189600 else if Str4 G u₃ then 192434 else 311049 / 2 := by
    unfold pr; simp only [nt, if_false, hm, le_refl, and_true]
  have cd : ∀ Q : V → Prop, {u ∈ partners G v | Q u}.card =
      (if Q u₁ then 1 else 0) + (if Q u₂ then 1 else 0) + (if Q u₃ then 1 else 0) := fun Q => by
    rw [Finset.card_filter, hp, Finset.sum_insert (by simp [h.2.1, h.2.2.1]), Finset.sum_insert (by simp [h.2.2.2.1]),
      Finset.sum_singleton]; ring
  have c7 : j7 G v = _ := cd (Str7 G)
  have c4 : j4 G v = (if Str4 G u₁ then 1 else 0) + (if Str4 G u₂ then 1 else 0) + (if Str4 G u₃ then 1 else 0) := by
    rw [← cd]; unfold j4; simp only [hm, le_refl, and_true]
  have jq := j_le S v
  have K : ∀ u ∈ partners G v, kk G v + kk G u ≤ 7 := fun u hu => S.pair (mem_partners.1 hu)
  have k7 : 0 < j7 G v → j7 G v + j4 G v ≤ 1 := fun hj => by
    obtain ⟨u, hu⟩ := Finset.card_pos.1 hj
    obtain ⟨hu, h7⟩ := Finset.mem_filter.1 hu
    have := K u hu; have := h7.2; unfold kk at *; omega
  have k4 : 0 < j4 G v → j7 G v + j4 G v ≤ 2 := fun hj => by
    obtain ⟨u, hu⟩ := Finset.card_pos.1 hj
    obtain ⟨hu, h4, -⟩ := Finset.mem_filter.1 hu
    have := K u hu; have := h4.2.1; unfold kk at *; omega
  have c0 : chosenBy G noTr v = 0 := chosen0 v
  have t0 : ¬Treated noTr v := fun ⟨_, h⟩ => h
  have e1 := wr u₁; have e2 := wr u₂
  unfold bnd
  rw [if_neg t0, c0, hm]
  have s1 := @str_not V _ G u₁; have s2 := @str_not V _ G u₂; have s3 := @str_not V _ G u₃
  by_cases a1 : Str7 G u₁ <;> by_cases a2 : Str7 G u₂ <;> by_cases a3 : Str7 G u₃ <;>
    by_cases b1 : Str4 G u₁ <;> by_cases b2 : Str4 G u₂ <;> by_cases b3 : Str4 G u₃ <;>
    simp only [a1, a2, a3, b1, b2, b3, if_true, if_false, not_true, not_false_eq_true, forall_true_left, imp_false] at c7 c4 s1 s2 s3 e1 e2 pu <;>
    rw [c7, c4] at k7 k4 ⊢ <;>
    first
      | (exfalso; omega)
      | (have t := T pair_ord e1 e2; rw [pu] at t; push_cast; linarith)
      | (have t := T pair_mixed e1 e2; rw [pu] at t; push_cast; linarith)
      | (have t := T' pair_mixed e2 e1; rw [pu] at t; push_cast; linarith)
      | (have t := T pair_four e1 e2; rw [pu] at t; push_cast; linarith)
      | (have t := T' pair_four e2 e1; rw [pu] at t; push_cast; linarith)
      | (have t := T pair_fours e1 e2; rw [pu] at t; push_cast; linarith)

/-- At most two extra neighbours: every end keeps its gain. -/
lemma keep_two {v e f : V} (hv : ¬IsShared G v) (h1 : G.Adj v e) (h2 : G.Adj v f) (h3 : G.Adj e f)
    (hm : mm G v ≤ 2) : cost G x noTr v ≤ bnd G noTr v - 58800 * ∑ u ∈ partners G v, Fd (x u) (x e) := by
  have c := cost_sum S noTr_treat hv (base_of h1 h2 h3) (by simp) (by simp) h1.ne' (fun ⟨_, h⟩ => h)
  have c0 : chosenBy G noTr v = 0 := chosen0 v
  rw [Finset.sum_sub_distrib, sum_pr S noTr_treat, ← Finset.mul_sum, c0] at c
  have key : (311049 / 2 : ℝ) * mm G v ≤ 311049 + ((mm G v : ℝ) - 2) * 26240 - 258569 / 2 * ((2 - mm G v : ℕ) : ℝ) := by
    interval_cases mm G v <;> norm_num
  unfold bnd
  rw [if_neg (fun ⟨_, h⟩ => h), c0]
  linarith

/-- Two extra neighbours in one quarter, not made stronger: both ends have the gain 1. -/
lemma same_quarter {v e f u w : V} (hv : ¬IsShared G v) (h1 : G.Adj v e) (h2 : G.Adj v f) (h3 : G.Adj e f)
    (hp : partners G v = {u, w}) (hm : mm G v = 2) (pu : Plain G u) (pw : Plain G w)
    (hq : 0 ≤ quart x e f u * quart x e f w) : cost G x noTr v ≤ bnd G noTr v - 58800 * 2 := by
  have P : ∀ z, z = u ∨ z = w → Partner G v z := fun z hz => by rw [← mem_partners, hp]; simpa using hz
  have h12 := hit_pair S.pos (base_of h1 h2 h3) h1 h2 h3 rfl hv (P u (by simp)).1 (P w (by simp)).1 hq pair_ord
  have nt : ∀ a b : V, ¬noTr a b := fun _ _ h => h
  have wr : ∀ z, Plain G z → wt G noTr z v / wt G noTr v z = 1 := fun z hz => by
    unfold wt
    rw [if_neg fun h => hz.1 h.1, if_neg fun h => hz.2 h.1, if_neg (nt _ _), if_neg fun h => hv h.1.1,
      if_neg fun h => hv h.1.1, if_neg (nt _ _)]; norm_num
  have sub : BeatenW G (bases G) x (wt G noTr) v ⊆ HitW (bases G) x 1 v u ∪ HitW (bases G) x 1 v w := fun p hp' => by
    obtain ⟨z, hz, h⟩ := beatenW_sub (wt_pos noTr) hp'
    have : z ∈ partners G v := mem_partners.2 (extra_iff.1 hz)
    rw [hp] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · rw [wr _ pu] at h; exact Or.inl h
    · rw [wr _ pw] at h; exact Or.inr h
  have h := (MeasureTheory.measureReal_mono (μ := dir) sub).trans h12
  rw [le_div_iff₀ (by norm_num)] at h
  have c0 : chosenBy G noTr v = 0 := chosen0 v
  unfold bnd cost
  rw [if_neg (fun ⟨_, h⟩ => h), c0, hm]
  have : (0:ℝ) ≤ j7 G v := Nat.cast_nonneg _
  have : (0:ℝ) ≤ j4 G v := Nat.cast_nonneg _
  push_cast; linarith

/-- **The gains of one private ray.** -/
lemma gains_at {v : V} (hv : ¬IsShared G v) : ∃ (g : V → ℝ) (Om : V → Prop), (∀ u, 0 ≤ g u) ∧
    (∀ u, Partner G v u → ¬Om u → ∀ e ∈ mates G v, Fd (x u) (x e) ≤ g u) ∧
    (mm G v = 2 → ∀ u w, Partner G v u → Partner G v w → u ≠ w → Plain G u → Plain G w →
      min 1 (2 * cosq (x u) (x w)) ≤ g u + g w) ∧
    {u ∈ partners G v | Om u}.card ≤ 2 * (mm G v - 2) ∧
    cost G x noTr v ≤ bnd G noTr v - 58800 * ∑ u ∈ partners G v, g u := by
  obtain ⟨t, ht, hvt⟩ := S.cov v
  obtain ⟨e, f, k1, k2, k3, -⟩ := TakeOver.others (Fam.tri t ht) hvt
  have mt : ∀ u, Partner G v u → ∀ z ∈ mates G v, Fd (x u) (x z) = Fd (x u) (x e) := fun u hu z hz => by
    rcases S.mates_private hv k1 k2 k3 hz with rfl | rfl
    · rfl
    · exact (Fd_mate S.pos k1 k2 k3 hu.1).symm
  rcases Nat.lt_or_ge (mm G v) 3 with m | m
  · by_cases sq : ∃ u w, partners G v = {u, w} ∧ mm G v = 2 ∧ Plain G u ∧ Plain G w ∧
      0 ≤ quart x e f u * quart x e f w
    · obtain ⟨u, w, hp, hm, pu, pw, hq⟩ := sq
      refine ⟨fun _ => 1, fun _ => False, fun _ => zero_le_one, fun u _ _ z _ => Fd_le_one _ _,
        fun _ _ _ _ _ _ _ _ => (min_le_left _ _).trans (by norm_num), by simp, ?_⟩
      have := S.same_quarter hv k1 k2 k3 hp hm pu pw hq
      have e : (∑ _u ∈ partners G v, (1:ℝ)) = 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hm
      rw [e]; exact this
    · refine ⟨fun u => Fd (x u) (x e), fun _ => False, fun _ => Fd_nonneg _ _, fun u hu _ z hz => (mt u hu z hz).le,
        fun hm u w hu hw hne pu pw => ?_, by simp, S.keep_two hv k1 k2 k3 (by omega)⟩
      have hp : partners G v = {u, w} := by
        symm
        refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [Finset.card_pair hne]; exact hm.le)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_partners.2 hu
        · exact mem_partners.2 hw
      have q : quart x e f u * quart x e f w < 0 := by
        by_contra h; exact sq ⟨u, w, hp, hm, pu, pw, not_lt.1 h⟩
      obtain ⟨a1, a2⟩ := coords S.pos k1 k2 k3 hu.1
      obtain ⟨b1, b2⟩ := coords S.pos k1 k2 k3 hw.1
      have := two_quarters a2 b2 q
      have fr := frame_of S.pos k1 k2 k3
      have cc : cosq (x u) (x w) = (⟪un (x u), un (x e)⟫_ℝ * ⟪un (x w), un (x e)⟫_ℝ +
          ⟪un (x u), un (x f)⟫_ℝ * ⟪un (x w), un (x f)⟫_ℝ) ^ 2 := by
        rw [← cosq_un]
        congr 1
        conv_lhs => rw [a1]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (un (x w)) (un (x e)),
          real_inner_comm (un (x w)) (un (x f))]
      show _ ≤ Fd (x u) (x e) + Fd (x w) (x e)
      rw [cc, Fd_F, Fd_F, ← cosq_un, ← cosq_un]
      exact this
  rcases Nat.lt_or_ge (mm G v) 4 with m' | m'
  · have hm : mm G v = 3 := by omega
    obtain ⟨u₁, u₂, u₃, h⟩ := S.exists_trip hm
    refine ⟨fun u => if u = u₃ then Fd (x u₃) (x e) else 0, fun u => u = u₁ ∨ u = u₂,
      fun u => by dsimp only; split_ifs; exacts [Fd_nonneg _ _, le_rfl], fun u hu ho z hz => ?_, fun h2 => by omega, ?_, ?_⟩
    · have : u ∈ partners G v := mem_partners.2 hu
      rw [h.1] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      have : u = u₃ := by tauto
      subst this
      simp only [if_true]; exact (mt _ hu z hz).le
    · rw [hm]
      exact (few_aux (fun u => u = u₁ ∨ u = u₂) (partners G v) {u₁, u₂} fun u _ h => by simpa using h).trans
        Finset.card_le_two
    · rw [Finset.sum_ite_eq' (partners G v) u₃ fun _ => Fd (x u₃) (x e), if_pos (by rw [h.1]; simp)]
      exact S.keep_three hv k1 k2 k3 hm h
  · refine ⟨fun _ => 0, fun _ => True, fun _ => le_rfl, fun _ _ h => absurd trivial h, fun h2 => by omega, ?_, ?_⟩
    · exact (few_aux (fun _ => True) (partners G v) (partners G v) fun u h _ => h).trans (by change mm G v ≤ _; omega)
    · simpa using cost_private S noTr_treat hv

/-- **The gains exist.** -/
theorem gains : ∃ g Om, Gains G x g Om := by
  have : ∀ v, ∃ (g : V → ℝ) (Om : V → Prop), (∀ u, 0 ≤ g u) ∧ (IsShared G v → ∀ u, g u = 0) ∧
    {u ∈ partners G v | Om u}.card ≤ 2 * (mm G v - 2) ∧
    (¬IsShared G v → (∀ u, Partner G v u → ¬Om u → ∀ e ∈ mates G v, Fd (x u) (x e) ≤ g u) ∧
    (mm G v = 2 → ∀ u w, Partner G v u → Partner G v w → u ≠ w → Plain G u → Plain G w →
      min 1 (2 * cosq (x u) (x w)) ≤ g u + g w) ∧
    cost G x noTr v ≤ bnd G noTr v - 58800 * ∑ u ∈ partners G v, g u) := fun v => by
    by_cases hv : IsShared G v
    · exact ⟨fun _ => 0, fun _ => False, fun _ => le_rfl, fun _ _ => rfl, by simp, fun h => absurd hv h⟩
    · obtain ⟨g, Om, a, b, c, d, e⟩ := S.gains_at hv
      exact ⟨g, Om, a, fun h => absurd h hv, d, fun _ => ⟨b, c, e⟩⟩
  choose g Om h1 h0 h2 h3 using this
  exact ⟨g, Om, h1, fun v u h => h0 v h u, fun v u hv => (h3 v hv).1 u, fun v hv => (h3 v hv).2.1, h2, fun v hv => (h3 v hv).2.2⟩

end Fam

end ThreeBowTies
