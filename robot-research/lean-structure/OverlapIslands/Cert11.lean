import OverlapIslands.Area

/-! # The certificate for 11 bases (written by `tools/gen.py`) -/

open Classical TriangleRules OneMistake Islands

namespace OverlapIslands

open StarBases (sh c45)

/-- The certificate for 11 bases: `Q ≤ H` and the test lines. -/
def cert11 : Cert where
  L := [⟨2, 356268495, -1773⟩, ⟨3, 1922327391, -51⟩, ⟨4, 52204976, 4894⟩, ⟨5, 694582026, 291⟩, ⟨7, 342179140, -180⟩, ⟨9, 181396062, 146⟩, ⟨10, 1569202, -2938⟩, ⟨11, 85505298, -251⟩, ⟨13, 30815852, 441⟩, ⟨15, 6279293, -822⟩]
  U := 748885763
  V := 23434959788
  μ := -176787
  μ' := -1507194
  lam := 1118854

lemma cert11_ok : cert11.ok = true := by decide +kernel
lemma cert11_sok : cert11.sok 2661004008998389426421760 620386551070720000000000 32641751449600000000000000 981 = true := by decide +kernel
lemma cert11_Q : cert11.Q.sum = 29911197307228913664 := by decide +kernel
lemma cert11_K : cert11.K.sum = 2661004008998389426421760 := by decide +kernel

/-- 11 bases on at most 29 rays: the area with one failure is more than 0.693376. -/
theorem area11_29 {V : Type} {x : V → E} {T : Finset (Finset V)} (hU : Uncolourable x T) (hT : T.card = 11)
    (hn : (T.biUnion id).card ≤ 29) : (0.693376 : ℝ) < sh (single x T) := by
  have hc := cert11_ok
  have hD := same_ge hU
  obtain ⟨b1, b2⟩ := c45_bounds
  have hQ : pe cert11.Q 1 = 29911197307228913664 := by rw [pe_one, cert11_Q]; norm_num
  have hK : pe cert11.K 1 = 2661004008998389426421760 := by rw [pe_one, cert11_K]; norm_num
  have hD' : (41 : ℝ) * (1 - c45 - pe cert11.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤
      (same T).card * (1 - c45 - pe cert11.Q 1 / (10 ^ 11 * 2 ^ 30)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by rw [hQ]; norm_num; linarith)
    have : ((T.biUnion id).card : ℝ) ≤ 29 := by exact_mod_cast hn
    rw [hT] at hD; push_cast at hD; linarith
  have del : ∀ D : ℝ, cert11.del 11 D = cert11.del 11 0 + D * (1 - c45 - pe cert11.Q 1 / (10 ^ 11 * 2 ^ 30)) := fun D => by
    unfold Cert.del; ring
  have d0 : cert11.del 11 0 + (41 : ℝ) * (1 - c45 - pe cert11.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤ cert11.del 11 (same T).card := by
    rw [del (same T).card]; linarith
  rw [hQ] at d0
  have hR : pe cert11.K 1 ≤ (2661004008998389426421760 / (10 ^ 17 * 2 ^ 30) : ℝ) * (10 ^ 17 * 2 ^ 30) := by rw [hK]; norm_num
  obtain ⟨M, hM, hα⟩ := exists_max x T
  have M11 : M ≤ 11 := by obtain ⟨p, -, h⟩ := hM; rw [← h, ← hT]; exact num_le p
  rcases Nat.lt_or_ge 7 M with h7 | h7
  swap
  · have h := one_point hU hc hM (α := 6) (fun p hp => (hα p hp).trans h7) hR (t := 0) le_rfl
    rw [hT] at h; push_cast at h
    simp only [Cert.del, cert11] at h d0
    norm_num at h d0
    linarith
  have : M = 8 ∨ M = 9 ∨ M = 10 ∨ M = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · by_contra hneg
    push Not at hneg
    have hs : (1039/250000 : ℝ) < sh {p | num x T p = 8} := by
      have h := big_set hU hc hM (α := 6) rfl hα hR (t := 501/500) (by norm_num)
      rw [hT] at h; push_cast at h
      simp only [Cert.del, Cert.q, cert11] at h d0
      norm_num at h d0
      linarith
    have h := spread_bound hU hc cert11_sok (by norm_num) (α := 7) rfl hα (σ := 1039/250000) (by norm_num) (by norm_num) hs
      (z0 := 619/625) (by norm_num) (by norm_num) (n := 5) (e := 498859/500000) (D := 296185394903042920116386) (fun S' h0 hS' => by
      have h1 : Reach S' 1 1 := by
        obtain ⟨p, hp, np⟩ := h0
        exact ⟨fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp, fun _ => hp, by simp [np]⟩
      have h2 : Reach S' 2 (499481/500000) := h1.step (by norm_num) hS' (u := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h3 : Reach S' 3 (998379/1000000) := h2.step (by norm_num) hS' (u := 19/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h4 : Reach S' 4 (498997/500000) := h3.step (by norm_num) hS' (u := 3/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h5 : Reach S' 5 (498859/500000) := h4.step (by norm_num) hS' (u := 13/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact h5) (by norm_num) (by norm_num) (R := 2364818614095346506305374 / (10 ^ 17 * 2 ^ 30)) (by norm_num) (t := 1127/1000) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert11] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 8) hα hR (t := 769/500) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert11] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 9) hα hR (t := 83/40) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert11] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 10) hα hR (t := 653/250) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert11] at h d0
    norm_num at h d0
    linarith

/-- 11 bases on at most 30 rays: the area with one failure is more than 0.689026. -/
theorem area11_30 {V : Type} {x : V → E} {T : Finset (Finset V)} (hU : Uncolourable x T) (hT : T.card = 11)
    (hn : (T.biUnion id).card ≤ 30) : (0.689026 : ℝ) < sh (single x T) := by
  have hc := cert11_ok
  have hD := same_ge hU
  obtain ⟨b1, b2⟩ := c45_bounds
  have hQ : pe cert11.Q 1 = 29911197307228913664 := by rw [pe_one, cert11_Q]; norm_num
  have hK : pe cert11.K 1 = 2661004008998389426421760 := by rw [pe_one, cert11_K]; norm_num
  have hD' : (39 : ℝ) * (1 - c45 - pe cert11.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤
      (same T).card * (1 - c45 - pe cert11.Q 1 / (10 ^ 11 * 2 ^ 30)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by rw [hQ]; norm_num; linarith)
    have : ((T.biUnion id).card : ℝ) ≤ 30 := by exact_mod_cast hn
    rw [hT] at hD; push_cast at hD; linarith
  have del : ∀ D : ℝ, cert11.del 11 D = cert11.del 11 0 + D * (1 - c45 - pe cert11.Q 1 / (10 ^ 11 * 2 ^ 30)) := fun D => by
    unfold Cert.del; ring
  have d0 : cert11.del 11 0 + (39 : ℝ) * (1 - c45 - pe cert11.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤ cert11.del 11 (same T).card := by
    rw [del (same T).card]; linarith
  rw [hQ] at d0
  have hR : pe cert11.K 1 ≤ (2661004008998389426421760 / (10 ^ 17 * 2 ^ 30) : ℝ) * (10 ^ 17 * 2 ^ 30) := by rw [hK]; norm_num
  obtain ⟨M, hM, hα⟩ := exists_max x T
  have M11 : M ≤ 11 := by obtain ⟨p, -, h⟩ := hM; rw [← h, ← hT]; exact num_le p
  rcases Nat.lt_or_ge 6 M with h6 | h6
  swap
  · have h := one_point hU hc hM (α := 5) (fun p hp => (hα p hp).trans h6) hR (t := 0) le_rfl
    rw [hT] at h; push_cast at h
    simp only [Cert.del, cert11] at h d0
    norm_num at h d0
    linarith
  have : M = 7 ∨ M = 8 ∨ M = 9 ∨ M = 10 ∨ M = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · have h := one_point hU hc hM (α := 6) hα hR (t := 93/200) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert11] at h d0
    norm_num at h d0
    linarith
  · by_contra hneg
    push Not at hneg
    have hs : (933/250000 : ℝ) < sh {p | num x T p = 8} := by
      have h := big_set hU hc hM (α := 6) rfl hα hR (t := 501/500) (by norm_num)
      rw [hT] at h; push_cast at h
      simp only [Cert.del, Cert.q, cert11] at h d0
      norm_num at h d0
      linarith
    have h := spread_bound hU hc cert11_sok (by norm_num) (α := 7) rfl hα (σ := 933/250000) (by norm_num) (by norm_num) hs
      (z0 := 619/625) (by norm_num) (by norm_num) (n := 5) (e := 997951/1000000) (D := 265974871555992178560859) (fun S' h0 hS' => by
      have h1 : Reach S' 1 1 := by
        obtain ⟨p, hp, np⟩ := h0
        exact ⟨fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp, fun _ => hp, by simp [np]⟩
      have h2 : Reach S' 2 (249767/250000) := h1.step (by norm_num) hS' (u := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h3 : Reach S' 3 (62409/62500) := h2.step (by norm_num) hS' (u := 19/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h4 : Reach S' 4 (998199/1000000) := h3.step (by norm_num) hS' (u := 3/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h5 : Reach S' 5 (997951/1000000) := h4.step (by norm_num) hS' (u := 13/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact h5) (by norm_num) (by norm_num) (R := 2395029137442397247860901 / (10 ^ 17 * 2 ^ 30)) (by norm_num) (t := 1113/1000) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert11] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 8) hα hR (t := 769/500) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert11] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 9) hα hR (t := 83/40) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert11] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 10) hα hR (t := 653/250) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert11] at h d0
    norm_num at h d0
    linarith

end OverlapIslands
