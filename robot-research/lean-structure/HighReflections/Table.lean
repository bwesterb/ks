import HighReflections.Rows
import HighReflections.FineRows
import HighReflections.Eight
import HighReflections.Lone

/-!
# From the certificates to the bounds (written by `num/wtable.py`)

`c_n_N_L_ρ`: `n` rays, `N` bases, `∑ (r-2) = L`, a ray in at least `ρ` bases: at most `E` extra pairs are impossible.
-/

namespace HighReflections

open Classical TriangleRules HighMultiplicity FlatBudget
open NoFourfold (Covered Shared through)
open ReflectedRepairs (ex priv)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {n N L Em : ℕ}

/-- A system with `L ≥ 1` has a high ray. -/
lemma has_high (hL : 1 ≤ excess T) : ∃ v, Shared T v ∧ 3 ≤ mult T v := by
  by_contra no
  push Not at no
  have : excess T = 0 := Finset.sum_eq_zero fun v hv => by have := no v (Finset.mem_filter.1 hv).2; omega
  omega

/-- Two different rays: `r + r' ≤ L + 4`. -/
lemma mult_two {u v : V} (hu : Shared T u) (hv : Shared T v) (n : u ≠ v) : mult T u + mult T v ≤ excess T + 4 := by
  have := Finset.sum_le_sum_of_subset (f := fun v => mult T v - 2) (Finset.insert_subset (show u ∈ Finset.univ.filter (Shared T) by simpa using hu)
    (Finset.singleton_subset_iff.2 (show v ∈ Finset.univ.filter (Shared T) by simpa using hv)))
  rw [Finset.sum_pair n] at this
  change _ ≤ excess T at this
  omega

/-- A ray with the largest number of bases. -/
lemma top_ray (hE : 1 ≤ excess T) : ∃ v, Shared T v ∧ mult T v = topMult T := by
  obtain ⟨a, ha, h3⟩ := has_high hE
  obtain ⟨v, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨a, Finset.mem_univ a⟩ (mult T)
  have : mult T a ≤ topMult T := Finset.le_sup (f := mult T) (Finset.mem_univ a)
  exact ⟨v, shared_iff.2 (by change 2 ≤ mult T v; rw [← h]; change 2 ≤ topMult T; omega), h.symm⟩

/-- At most two ordinary odd rings with at most nine shared rays, one of them high. -/
lemma few_rings (h : Sys x G T n N L Em) (hL : 1 ≤ L) (h9 : numSh T ≤ 9) : (ordRings T).card ≤ 2 := by
  obtain ⟨a, ha, h3⟩ := has_high (h.hL.symm ▸ hL : 1 ≤ excess T)
  refine two_rings h.emb h.base (S := Finset.univ.filter fun v => mult T v = 2) (fun v hv => by simpa using hv) ?_
  have : (Finset.univ.filter fun v => mult T v = 2) ⊆ (Finset.univ.filter (Shared T)).erase a := fun v hv => by
    have hv := (Finset.mem_filter.1 hv).2
    refine Finset.mem_erase.2 ⟨fun e => by subst e; omega, Finset.mem_filter.2 ⟨Finset.mem_univ _, shared_iff.2 hv.ge⟩⟩
  have := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (by simpa using ha)] at this
  change _ ≤ numSh T - 1 at this
  omega

/-- The rays with two wholly shared bases, if there are two such bases. -/
lemma split_two (h : Sys x G T n N L Em) (h8 : numSh T ≤ 8) (h3 : bases T 3 = 2) :
    ∑ v with Shared T v, (if 2 ≤ occ T 3 v then 1 else 0) = 0 ∨ (∑ v with Shared T v, (if 2 ≤ occ T 3 v then 1 else 0) = 1 ∧
      ∑ v with Shared T v, (if occ T 3 v = 1 then occ T 2 v else 0) ≤ 3) := by
  by_cases c : ∃ w, Shared T w ∧ 2 ≤ occ T 3 w
  · right
    obtain ⟨w, hw, cw⟩ := c
    have le := occ_le (T := T) 3 w
    obtain ⟨only, s⟩ := cross h.emb h.base h3 hw (by omega)
    refine ⟨?_, by omega⟩
    rw [Finset.sum_eq_single_of_mem w (by simpa using hw) fun v hv n => ite_eq_right fun g => n (only v (Finset.mem_filter.1 hv).2 g), ite_eq_left cw]
  · left
    push Not at c
    exact Finset.sum_eq_zero fun v hv => ite_eq_right (by have := c v (Finset.mem_filter.1 hv).2; omega)

/-- With `M = 1`, one of the improved inequalities. -/
lemma lone_false {f : Fin3} {X : ℤ} {ρ : ℕ} (h : Sys x G T n N L Em) (hM : ∑ v with Shared T v, ex G T v = 1) (hE : Em = (priv T).card)
    (hq : 0 ≤ f.q.k ∧ 0 ≤ f.q.l2 ∧ 0 ≤ f.q.l3) (ha : 0 ≤ f.a0 ∧ 0 ≤ f.a1 ∧ 0 ≤ f.g ∧ 0 ≤ f.nu ∧ 0 ≤ f.v2) (h2 : f.e2 = 0 ∧ f.v2 = 0)
    (hF : ∀ v, Shared T v → f.cost L (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) ≤
      f.q.val (mult T v) (occ T 2 v) (occ T 3 v) + f.mu * ex G T v + f.y ρ (mult T v) (occ T 2 v) (occ T 3 v))
    (hw : f.Wins n N Em L (bases T 2) (bases T 3) 0 0 1 X) (hρ : ∃ v, Shared T v ∧ ρ ≤ mult T v) (hb : bases T 2 + bases T 3 ≤ 2)
    (hX : Better G T L Em X) : False := by
  refine fine_core (o := 0) (t := 0) (X := X) h hq ha hF (by rw [hM]; exact hw) hρ (no_rings h.base hb).le (Or.inl h2.1) (Or.inl h2.2) ?_
  unfold Better at hX
  rw [hM]
  have : 2 * Em - 1 - 2 * (priv T).card = 0 := by omega
  rw [this, Nat.cast_zero, mul_zero, sub_zero]; exact hX

lemma better_zero (h : Sys x G T n N L Em) (hM : ∑ v with Shared T v, ex G T v = 1) : Better G T L Em 0 := by
  obtain ⟨e1, e2, e3⟩ := h.ends
  have q0 := offer_raw h.pos h.base h.lin h.unc h.act false
  have sv0 : ((sv false : ℕ) : ℤ) = 0 := rfl
  rw [h.hL, sv0] at q0
  simp only [← Nat.cast_sum] at q0
  unfold Better; omega

/-- A certificate for `M = 1`. -/
def w12 : Fin3 := ⟨⟨false, 317656, 260020, 72210, -100000, -100000, 0, 0, 0, 0⟩, 1, 0, 0, 306756, 0, 0, 311048⟩

/-- A certificate for `M = 1`. -/
def w13a : Fin3 := ⟨⟨false, 266483, -45300, 82210, -100000, 287666, 0, 0, 0, 0⟩, 1, 0, 0, 204410, 0, 0, 561607⟩

/-- A certificate for `M = 1`. -/
def w13b : Fin3 := ⟨⟨false, 266483, -45300, 82210, -100000, 287666, 0, 0, 0, 0⟩, 1, 0, 0, 204410, 0, 0, 561607⟩

/-- A certificate for `M = 1`. -/
def w13c : Fin3 := ⟨⟨false, 553009125, -96148986, 120950091, -100000000, 143935104, 0, 0, 0, 0⟩, 0, 1000, 15, 657966907, 0, 0, 511927982⟩

theorem c_29_13_1_0 (h : Sys x G T 29 13 1 19) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_13_1_19_0 h hr
  have sh := h.sh
  have pr := h.pr
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
  rcases m with ⟨m2, m3⟩ | ⟨m2, m3⟩
  · have q := fine_sound (l := l_29_13_1_0_4_3_0) h (by rw [m2, m3]; exact f_29_13_1_0_4_3_0) hr (few_rings h (by norm_num) (by omega)) (Or.inl (by decide)) (Or.inl (by decide))
    simp at q
  · obtain ⟨a, ha, h3⟩ := has_high (by have := h.hL; omega : 1 ≤ excess T)
    refine no_eight h.emb h.base (by omega) m2 m3 ha fun v hv n => ?_
    by_contra c
    exact n (one_high h.hL hv ha c (by omega)).1

theorem c_29_13_2_0 (h : Sys x G T 29 13 2 20) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_13_2_20_0 h hr
  simp at m

theorem c_29_13_3_0 (h : Sys x G T 29 13 3 21) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_13_3_21_0 h hr
  simp at m

theorem c_29_13_3_5 (h : Sys x G T 29 13 3 22) (hr : ∃ v, Shared T v ∧ 5 ≤ mult T v) : False := by
  have m := row_sound r_29_13_3_22_5 h hr
  have sh := h.sh
  have pr := h.pr
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
  rcases m with ⟨m2, m3⟩ | ⟨m2, m3⟩
  · have q := fine_sound (l := l_29_13_3_5_6_1_0) h (by rw [m2, m3]; exact f_29_13_3_5_6_1_0) hr (few_rings h (by norm_num) (by omega)) (Or.inl (by decide)) (Or.inl (by decide))
    simp at q
  · have q := fine_sound (l := l_29_13_3_5_3_2_0) h (by rw [m2, m3]; exact f_29_13_3_5_3_2_0) hr (few_rings h (by norm_num) (by omega)) (Or.inl (by decide)) (Or.inl (by decide))
    simp at q

theorem c_29_13_4_0 (h : Sys x G T 29 13 4 22) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_13_4_22_0 h hr
  simp at m

theorem c_29_13_4_5 (h : Sys x G T 29 13 4 23) (hr : ∃ v, Shared T v ∧ 5 ≤ mult T v) : False := by
  have m := row_sound r_29_13_4_23_5 h hr
  simp at m

theorem c_29_13_5_0 (h : Sys x G T 29 13 5 23) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_13_5_23_0 h hr
  simp at m

theorem c_29_13_5_5 (h : Sys x G T 29 13 5 24) (hr : ∃ v, Shared T v ∧ 5 ≤ mult T v) : False := by
  have m := row_sound r_29_13_5_24_5 h hr
  simp at m

theorem c_29_13_6_0 (h : Sys x G T 29 13 6 25) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_13_6_25_0 h hr
  simp at m

theorem c_29_13_7_0 (h : Sys x G T 29 13 7 26) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_13_7_26_0 h hr
  simp at m

theorem c_29_13_8_0 (h : Sys x G T 29 13 8 27) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_13_8_27_0 h hr
  simp at m

theorem c_29_13_9_0 (h : Sys x G T 29 13 9 28) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_13_9_28_0 h hr
  simp at m

theorem c_29_14_3_5 (h : Sys x G T 29 14 3 16) (hr : ∃ v, Shared T v ∧ 5 ≤ mult T v) : False := by
  have m := row_sound r_29_14_3_16_5 h hr
  simp at m

theorem c_29_14_4_0 (h : Sys x G T 29 14 4 17) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_14_4_17_0 h hr
  simp at m

theorem c_29_14_4_6 (h : Sys x G T 29 14 4 18) (hr : ∃ v, Shared T v ∧ 6 ≤ mult T v) : False := by
  have m := row_sound r_29_14_4_18_6 h hr
  have sh := h.sh
  have pr := h.pr
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
  rcases m with ⟨m2, m3⟩ | ⟨m2, m3⟩
  · obtain ⟨a, ha, h3⟩ := has_high (by have := h.hL; omega : 1 ≤ excess T)
    refine no_eight h.emb h.base (by omega) m2 m3 ha fun v hv n => ?_
    by_contra c
    obtain ⟨u, hu, hu'⟩ := hr
    have k := mult_two (T := T) hu hv; have k' := mult_two (T := T) hu ha; rw [h.hL] at k k'
    have c2 : 2 ≤ mult T v := shared_iff.1 hv
    by_cases e : u = v
    · subst e; exact absurd (k' n) (by omega)
    · exact absurd (k e) (by omega)
  · have q := fine_sound (l := l_29_14_4_6_2_4_0) h (by rw [m2, m3]; exact f_29_14_4_6_2_4_0) hr (few_rings h (by norm_num) (by omega)) (Or.inl (by decide)) (Or.inl (by decide))
    simp at q

theorem c_29_14_5_0 (h : Sys x G T 29 14 5 18) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_14_5_18_0 h hr
  simp at m

theorem c_29_14_5_6 (h : Sys x G T 29 14 5 19) (hr : ∃ v, Shared T v ∧ 6 ≤ mult T v) : False := by
  have m := row_sound r_29_14_5_19_6 h hr
  simp at m

theorem c_29_14_6_0 (h : Sys x G T 29 14 6 20) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_14_6_20_0 h hr
  simp at m

theorem c_29_14_7_0 (h : Sys x G T 29 14 7 21) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_14_7_21_0 h hr
  simp at m

theorem c_29_14_8_0 (h : Sys x G T 29 14 8 23) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_14_8_23_0 h hr
  simp at m

theorem c_29_14_9_0 (h : Sys x G T 29 14 9 24) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_14_9_24_0 h hr
  simp at m

theorem c_29_14_10_0 (h : Sys x G T 29 14 10 25) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_14_10_25_0 h hr
  simp at m

theorem c_29_14_11_0 (h : Sys x G T 29 14 11 26) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_14_11_26_0 h hr
  simp at m

theorem c_29_14_12_0 (h : Sys x G T 29 14 12 27) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_29_14_12_27_0 h hr
  simp at m

theorem c_30_12_2_4 (h : Sys x G T 30 12 2 27) (hr : ∃ v, Shared T v ∧ 4 ≤ mult T v) : False := by
  have m := row_sound r_30_12_2_27_4 h hr
  have sh := h.sh
  have pr := h.pr
  simp only [List.mem_singleton, Prod.mk.injEq] at m
  obtain ⟨m2, m3⟩ := m
  have q := fine_sound (l := l_30_12_2_4_1_1_0) h (by rw [m2, m3]; exact f_30_12_2_4_1_1_0) hr (no_rings h.base (by omega)).le (Or.inl (by decide)) (Or.inl (by decide))
  simp at q

theorem c_30_12_3_4 (h : Sys x G T 30 12 3 28) (hr : ∃ v, Shared T v ∧ 4 ≤ mult T v) : False := by
  have m := row_sound r_30_12_3_28_4 h hr
  have sh := h.sh
  have pr := h.pr
  simp only [List.mem_singleton, Prod.mk.injEq] at m
  obtain ⟨m2, m3⟩ := m
  have q := fine_sound (l := l_30_12_3_4_0_1_0) h (by rw [m2, m3]; exact f_30_12_3_4_0_1_0) hr (no_rings h.base (by omega)).le (Or.inl (by decide)) (Or.inl (by decide))
  simp at q

theorem c_30_12_4_4 (h : Sys x G T 30 12 4 29) (hr : ∃ v, Shared T v ∧ 4 ≤ mult T v) : False := by
  have m := row_sound r_30_12_4_29_4 h hr
  simp at m

theorem c_30_12_5_4 (h : Sys x G T 30 12 5 30) (hr : ∃ v, Shared T v ∧ 4 ≤ mult T v) : False := by
  have m := row_sound r_30_12_5_30_4 h hr
  simp at m

theorem c_30_13_1_0 (h : Sys x G T 30 13 1 21) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_30_13_1_21_0 h hr
  have sh := h.sh
  have pr := h.pr
  simp only [List.mem_singleton, Prod.mk.injEq] at m
  obtain ⟨m2, m3⟩ := m
  rcases split_two h (by omega) m3 with t | ⟨t, s⟩
  · have := fine_sound (l := l_30_13_1_0_5_2_0) h (by rw [m2, m3]; exact f_30_13_1_0_5_2_0) hr (few_rings h (by norm_num) (by omega)) (Or.inr t) (Or.inl (by decide))
    simp at this
  · have := fine_sound (l := l_30_13_1_0_5_2_1) h (by rw [m2, m3]; exact f_30_13_1_0_5_2_1) hr (few_rings h (by norm_num) (by omega)) (Or.inr t) (Or.inr s)
    simp at this

theorem c_30_13_2_0 (h : Sys x G T 30 13 2 22) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_30_13_2_22_0 h hr
  simp at m

theorem c_30_13_3_0 (h : Sys x G T 30 13 3 23) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_30_13_3_23_0 h hr
  simp at m

theorem c_30_13_3_5 (h : Sys x G T 30 13 3 24) (hr : ∃ v, Shared T v ∧ 5 ≤ mult T v) : False := by
  have m := row_sound r_30_13_3_24_5 h hr
  have sh := h.sh
  have pr := h.pr
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
  rcases m with ⟨m2, m3⟩ | ⟨m2, m3⟩
  · have q := fine_sound (l := l_30_13_3_5_4_1_0) h (by rw [m2, m3]; exact f_30_13_3_5_4_1_0) hr (few_rings h (by norm_num) (by omega)) (Or.inl (by decide)) (Or.inl (by decide))
    simp at q
  · have q := fine_sound (l := l_30_13_3_5_1_2_0) h (by rw [m2, m3]; exact f_30_13_3_5_1_2_0) hr (few_rings h (by norm_num) (by omega)) (Or.inl (by decide)) (Or.inl (by decide))
    simp at q

theorem c_30_13_4_0 (h : Sys x G T 30 13 4 24) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_30_13_4_24_0 h hr
  simp at m

theorem c_30_13_4_5 (h : Sys x G T 30 13 4 25) (hr : ∃ v, Shared T v ∧ 5 ≤ mult T v) : False := by
  have m := row_sound r_30_13_4_25_5 h hr
  have sh := h.sh
  have pr := h.pr
  simp only [List.mem_singleton, Prod.mk.injEq] at m
  obtain ⟨m2, m3⟩ := m
  have q := fine_sound (l := l_30_13_4_5_0_2_0) h (by rw [m2, m3]; exact f_30_13_4_5_0_2_0) hr (no_rings h.base (by omega)).le (Or.inl (by decide)) (Or.inl (by decide))
  have hM : ∑ v with Shared T v, ex G T v = 1 := by simpa using q
  rcases lone_cases h hM (by omega) with g | ⟨⟨v, t, a⟩, -⟩
  · exact lone_false (f := w12) h hM (by omega) (by decide) (by decide) (by decide) (fun v hv => all_types h (P := fun r b c m => w12.cost 4 r b c m ≤ w12.q.val r b c + w12.mu * m + w12.y 5 r b c) (M := 1) (by rw [m2, m3]; decide +kernel) hM.le hv) (by rw [m2, m3]; decide +kernel) hr (by omega) g
  · have : 0 < bases T 2 := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨a.tT, a.c2⟩⟩
    omega

theorem c_30_13_5_0 (h : Sys x G T 30 13 5 25) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_30_13_5_25_0 h hr
  simp at m

theorem c_30_13_5_5 (h : Sys x G T 30 13 5 26) (hr : ∃ v, Shared T v ∧ 5 ≤ mult T v) : False := by
  have m := row_sound r_30_13_5_26_5 h hr
  have sh := h.sh
  have pr := h.pr
  simp only [List.mem_singleton, Prod.mk.injEq] at m
  obtain ⟨m2, m3⟩ := m
  have q := fine_sound (l := l_30_13_5_5_1_1_0) h (by rw [m2, m3]; exact f_30_13_5_5_1_1_0) hr (no_rings h.base (by omega)).le (Or.inl (by decide)) (Or.inl (by decide))
  have hM : ∑ v with Shared T v, ex G T v = 1 := by simpa using q
  rcases lone_cases h hM (by omega) with g | ⟨⟨v, t, a⟩, d⟩
  · exact lone_false (f := w13a) h hM (by omega) (by decide) (by decide) (by decide) (fun v hv => all_types h (P := fun r b c m => w13a.cost 5 r b c m ≤ w13a.q.val r b c + w13a.mu * m + w13a.y 5 r b c) (M := 1) (by rw [m2, m3]; decide +kernel) hM.le hv) (by rw [m2, m3]; decide +kernel) hr (by omega) g
  · rcases lone_mixed h hM d (by norm_num) m2 m3 (by omega) a with g | g
    · exact lone_false (f := w13b) h hM (by omega) (by decide) (by decide) (by decide) (fun v hv => all_types h (P := fun r b c m => w13b.cost 5 r b c m ≤ w13b.q.val r b c + w13b.mu * m + w13b.y 5 r b c) (M := 1) (by rw [m2, m3]; decide +kernel) hM.le hv) (by rw [m2, m3]; decide +kernel) hr (by omega) g
    · refine lone_false (f := w13c) (ρ := 5) h hM (by omega) (by decide) (by decide) (by decide) (fun v hv => ?_) (by rw [m2, m3]; decide +kernel) hr (by omega) (better_zero h hM)
      exact all_types h (P := fun r b c m => ¬(r = 2 ∧ b = 1 ∧ c = 0) → w13c.cost 5 r b c m ≤ w13c.q.val r b c + w13c.mu * m + w13c.y 5 r b c) (M := 1)
        (by rw [m2, m3]; decide +kernel) hM.le hv (g v hv)

theorem c_30_13_6_0 (h : Sys x G T 30 13 6 27) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_30_13_6_27_0 h hr
  have sh := h.sh
  have pr := h.pr
  simp only [List.mem_singleton, Prod.mk.injEq] at m
  obtain ⟨m2, m3⟩ := m
  have q := fine_sound (l := l_30_13_6_0_0_1_0) h (by rw [m2, m3]; exact f_30_13_6_0_0_1_0) hr (no_rings h.base (by omega)).le (Or.inl (by decide)) (Or.inl (by decide))
  simp at q

theorem c_30_13_7_0 (h : Sys x G T 30 13 7 28) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_30_13_7_28_0 h hr
  simp at m

theorem c_30_13_8_0 (h : Sys x G T 30 13 8 29) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_30_13_8_29_0 h hr
  simp at m

theorem c_30_14_3_5 (h : Sys x G T 30 14 3 18) (hr : ∃ v, Shared T v ∧ 5 ≤ mult T v) : False := by
  have m := row_sound r_30_14_3_18_5 h hr
  simp at m

theorem c_30_14_4_0 (h : Sys x G T 30 14 4 19) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_30_14_4_19_0 h hr
  simp at m

theorem c_30_14_4_6 (h : Sys x G T 30 14 4 20) (hr : ∃ v, Shared T v ∧ 6 ≤ mult T v) : False := by
  have m := row_sound r_30_14_4_20_6 h hr
  simp at m

theorem c_30_14_5_0 (h : Sys x G T 30 14 5 21) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_30_14_5_21_0 h hr
  simp at m

theorem c_30_14_6_0 (h : Sys x G T 30 14 6 22) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_30_14_6_22_0 h hr
  simp at m

theorem c_30_14_7_0 (h : Sys x G T 30 14 7 23) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_30_14_7_23_0 h hr
  simp at m

theorem c_30_14_8_0 (h : Sys x G T 30 14 8 25) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_30_14_8_25_0 h hr
  simp at m

theorem c_30_14_9_0 (h : Sys x G T 30 14 9 26) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_30_14_9_26_0 h hr
  simp at m

theorem c_30_14_10_0 (h : Sys x G T 30 14 10 27) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_30_14_10_27_0 h hr
  simp at m

theorem c_30_14_11_0 (h : Sys x G T 30 14 11 28) (hr : ∃ v, Shared T v ∧ 0 ≤ mult T v) : False := by
  have m := row_sound r_30_14_11_28_0 h hr
  simp at m

/-- **29 rays, 11 bases.** -/
theorem improved_29_11 (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) (hA : Active G T)
    (hn : (T.biUnion id).card = 29) (hN : T.card = 11) (hE : 1 ≤ excess T) : excess T + 28 + gain 29 11 (excess T) (topMult T) ≤ numExtra G T := by
  have := row_29_11 x G T hx hT hG hA hn hN hE
  simpa [gain] using this

/-- **29 rays, 12 bases.** -/
theorem improved_29_12 (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) (hA : Active G T)
    (hn : (T.biUnion id).card = 29) (hN : T.card = 12) (hE : 1 ≤ excess T) : excess T + 24 + gain 29 12 (excess T) (topMult T) ≤ numExtra G T := by
  have b := row_29_12 x G T hx hT hG hA hn hN hE
  obtain ⟨w, hw, tw⟩ := top_ray hE
  by_contra hlt
  have S : ∀ Em, numExtra G T ≤ Em → Sys x G T 29 12 (excess T) Em := fun Em h => ⟨hx, hT, hG, hA, hn, hN, rfl, h⟩
  have sh := (S _ le_rfl).sh
  have h1 : 1 ≤ numSh T := Finset.card_pos.2 ⟨w, by simpa using hw⟩
  have r3 := mult_le hw
  rw [tw] at r3
  generalize excess T = L at *
  generalize topMult T = R at *
  have hL : L ≤ 6 := by omega
  unfold gain at hlt
  interval_cases L
  · split_ifs at hlt <;> omega
  · split_ifs at hlt <;> omega
  · split_ifs at hlt <;> omega
  · split_ifs at hlt <;> omega
  · split_ifs at hlt <;> omega
  · split_ifs at hlt <;> omega

/-- **29 rays, 13 bases.** -/
theorem improved_29_13 (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) (hA : Active G T)
    (hn : (T.biUnion id).card = 29) (hN : T.card = 13) (hE : 1 ≤ excess T) : excess T + 18 + gain 29 13 (excess T) (topMult T) ≤ numExtra G T := by
  have b := row_29_13 x G T hx hT hG hA hn hN hE
  obtain ⟨w, hw, tw⟩ := top_ray hE
  by_contra hlt
  have S : ∀ Em, numExtra G T ≤ Em → Sys x G T 29 13 (excess T) Em := fun Em h => ⟨hx, hT, hG, hA, hn, hN, rfl, h⟩
  have sh := (S _ le_rfl).sh
  have h1 : 1 ≤ numSh T := Finset.card_pos.2 ⟨w, by simpa using hw⟩
  have r3 := mult_le hw
  rw [tw] at r3
  generalize excess T = L at *
  generalize topMult T = R at *
  have hL : L ≤ 9 := by omega
  unfold gain at hlt
  interval_cases L
  · exact c_29_13_1_0 (S 19 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_29_13_2_0 (S 20 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · rcases Nat.lt_or_ge R 5 with r | r
    swap
    · exact c_29_13_3_5 (S 22 (by split_ifs at hlt <;> omega)) ⟨w, hw, by omega⟩
    exact c_29_13_3_0 (S 21 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · rcases Nat.lt_or_ge R 5 with r | r
    swap
    · exact c_29_13_4_5 (S 23 (by split_ifs at hlt <;> omega)) ⟨w, hw, by omega⟩
    exact c_29_13_4_0 (S 22 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · rcases Nat.lt_or_ge R 5 with r | r
    swap
    · exact c_29_13_5_5 (S 24 (by split_ifs at hlt <;> omega)) ⟨w, hw, by omega⟩
    exact c_29_13_5_0 (S 23 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_29_13_6_0 (S 25 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_29_13_7_0 (S 26 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_29_13_8_0 (S 27 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_29_13_9_0 (S 28 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩

/-- **29 rays, 14 bases.** -/
theorem improved_29_14 (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) (hA : Active G T)
    (hn : (T.biUnion id).card = 29) (hN : T.card = 14) (hE : 1 ≤ excess T) : excess T + 13 + gain 29 14 (excess T) (topMult T) ≤ numExtra G T := by
  have b := row_29_14 x G T hx hT hG hA hn hN hE
  obtain ⟨w, hw, tw⟩ := top_ray hE
  by_contra hlt
  have S : ∀ Em, numExtra G T ≤ Em → Sys x G T 29 14 (excess T) Em := fun Em h => ⟨hx, hT, hG, hA, hn, hN, rfl, h⟩
  have sh := (S _ le_rfl).sh
  have h1 : 1 ≤ numSh T := Finset.card_pos.2 ⟨w, by simpa using hw⟩
  have r3 := mult_le hw
  rw [tw] at r3
  generalize excess T = L at *
  generalize topMult T = R at *
  have hL : L ≤ 12 := by omega
  unfold gain at hlt
  interval_cases L
  · split_ifs at hlt <;> omega
  · split_ifs at hlt <;> omega
  · rcases Nat.lt_or_ge R 5 with r | r
    swap
    · exact c_29_14_3_5 (S 16 (by split_ifs at hlt <;> omega)) ⟨w, hw, by omega⟩
    split_ifs at hlt <;> omega
  · rcases Nat.lt_or_ge R 6 with r | r
    swap
    · exact c_29_14_4_6 (S 18 (by split_ifs at hlt <;> omega)) ⟨w, hw, by omega⟩
    exact c_29_14_4_0 (S 17 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · rcases Nat.lt_or_ge R 6 with r | r
    swap
    · exact c_29_14_5_6 (S 19 (by split_ifs at hlt <;> omega)) ⟨w, hw, by omega⟩
    exact c_29_14_5_0 (S 18 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_29_14_6_0 (S 20 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_29_14_7_0 (S 21 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_29_14_8_0 (S 23 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_29_14_9_0 (S 24 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_29_14_10_0 (S 25 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_29_14_11_0 (S 26 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_29_14_12_0 (S 27 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩

/-- **30 rays, 11 bases.** -/
theorem improved_30_11 (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) (hA : Active G T)
    (hn : (T.biUnion id).card = 30) (hN : T.card = 11) (hE : 1 ≤ excess T) : excess T + 30 + gain 30 11 (excess T) (topMult T) ≤ numExtra G T := by
  have := row_30_11 x G T hx hT hG hA hn hN hE
  simpa [gain] using this

/-- **30 rays, 12 bases.** -/
theorem improved_30_12 (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) (hA : Active G T)
    (hn : (T.biUnion id).card = 30) (hN : T.card = 12) (hE : 1 ≤ excess T) : excess T + 25 + gain 30 12 (excess T) (topMult T) ≤ numExtra G T := by
  have b := row_30_12 x G T hx hT hG hA hn hN hE
  obtain ⟨w, hw, tw⟩ := top_ray hE
  by_contra hlt
  have S : ∀ Em, numExtra G T ≤ Em → Sys x G T 30 12 (excess T) Em := fun Em h => ⟨hx, hT, hG, hA, hn, hN, rfl, h⟩
  have sh := (S _ le_rfl).sh
  have h1 : 1 ≤ numSh T := Finset.card_pos.2 ⟨w, by simpa using hw⟩
  have r3 := mult_le hw
  rw [tw] at r3
  generalize excess T = L at *
  generalize topMult T = R at *
  have hL : L ≤ 5 := by omega
  unfold gain at hlt
  interval_cases L
  · split_ifs at hlt <;> omega
  · rcases Nat.lt_or_ge R 4 with r | r
    swap
    · exact c_30_12_2_4 (S 27 (by split_ifs at hlt <;> omega)) ⟨w, hw, by omega⟩
    split_ifs at hlt <;> omega
  · rcases Nat.lt_or_ge R 4 with r | r
    swap
    · exact c_30_12_3_4 (S 28 (by split_ifs at hlt <;> omega)) ⟨w, hw, by omega⟩
    split_ifs at hlt <;> omega
  · rcases Nat.lt_or_ge R 4 with r | r
    swap
    · exact c_30_12_4_4 (S 29 (by split_ifs at hlt <;> omega)) ⟨w, hw, by omega⟩
    split_ifs at hlt <;> omega
  · rcases Nat.lt_or_ge R 4 with r | r
    swap
    · exact c_30_12_5_4 (S 30 (by split_ifs at hlt <;> omega)) ⟨w, hw, by omega⟩
    split_ifs at hlt <;> omega

/-- **30 rays, 13 bases.** -/
theorem improved_30_13 (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) (hA : Active G T)
    (hn : (T.biUnion id).card = 30) (hN : T.card = 13) (hE : 1 ≤ excess T) : excess T + 20 + gain 30 13 (excess T) (topMult T) ≤ numExtra G T := by
  have b := row_30_13 x G T hx hT hG hA hn hN hE
  obtain ⟨w, hw, tw⟩ := top_ray hE
  by_contra hlt
  have S : ∀ Em, numExtra G T ≤ Em → Sys x G T 30 13 (excess T) Em := fun Em h => ⟨hx, hT, hG, hA, hn, hN, rfl, h⟩
  have sh := (S _ le_rfl).sh
  have h1 : 1 ≤ numSh T := Finset.card_pos.2 ⟨w, by simpa using hw⟩
  have r3 := mult_le hw
  rw [tw] at r3
  generalize excess T = L at *
  generalize topMult T = R at *
  have hL : L ≤ 8 := by omega
  unfold gain at hlt
  interval_cases L
  · exact c_30_13_1_0 (S 21 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_30_13_2_0 (S 22 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · rcases Nat.lt_or_ge R 5 with r | r
    swap
    · exact c_30_13_3_5 (S 24 (by split_ifs at hlt <;> omega)) ⟨w, hw, by omega⟩
    exact c_30_13_3_0 (S 23 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · rcases Nat.lt_or_ge R 5 with r | r
    swap
    · exact c_30_13_4_5 (S 25 (by split_ifs at hlt <;> omega)) ⟨w, hw, by omega⟩
    exact c_30_13_4_0 (S 24 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · rcases Nat.lt_or_ge R 5 with r | r
    swap
    · exact c_30_13_5_5 (S 26 (by split_ifs at hlt <;> omega)) ⟨w, hw, by omega⟩
    exact c_30_13_5_0 (S 25 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_30_13_6_0 (S 27 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_30_13_7_0 (S 28 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_30_13_8_0 (S 29 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩

/-- **30 rays, 14 bases.** -/
theorem improved_30_14 (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) (hA : Active G T)
    (hn : (T.biUnion id).card = 30) (hN : T.card = 14) (hE : 1 ≤ excess T) : excess T + 15 + gain 30 14 (excess T) (topMult T) ≤ numExtra G T := by
  have b := row_30_14 x G T hx hT hG hA hn hN hE
  obtain ⟨w, hw, tw⟩ := top_ray hE
  by_contra hlt
  have S : ∀ Em, numExtra G T ≤ Em → Sys x G T 30 14 (excess T) Em := fun Em h => ⟨hx, hT, hG, hA, hn, hN, rfl, h⟩
  have sh := (S _ le_rfl).sh
  have h1 : 1 ≤ numSh T := Finset.card_pos.2 ⟨w, by simpa using hw⟩
  have r3 := mult_le hw
  rw [tw] at r3
  generalize excess T = L at *
  generalize topMult T = R at *
  have hL : L ≤ 11 := by omega
  unfold gain at hlt
  interval_cases L
  · split_ifs at hlt <;> omega
  · split_ifs at hlt <;> omega
  · rcases Nat.lt_or_ge R 5 with r | r
    swap
    · exact c_30_14_3_5 (S 18 (by split_ifs at hlt <;> omega)) ⟨w, hw, by omega⟩
    split_ifs at hlt <;> omega
  · rcases Nat.lt_or_ge R 6 with r | r
    swap
    · exact c_30_14_4_6 (S 20 (by split_ifs at hlt <;> omega)) ⟨w, hw, by omega⟩
    exact c_30_14_4_0 (S 19 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_30_14_5_0 (S 21 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_30_14_6_0 (S 22 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_30_14_7_0 (S 23 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_30_14_8_0 (S 25 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_30_14_9_0 (S 26 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_30_14_10_0 (S 27 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩
  · exact c_30_14_11_0 (S 28 (by split_ifs at hlt <;> omega)) ⟨w, hw, Nat.zero_le _⟩

end HighReflections
