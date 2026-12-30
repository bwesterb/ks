import OverlapIslands.Area

/-! # The certificate for 13 bases (written by `tools/gen.py`) -/

open Classical TriangleRules OneMistake Islands

namespace OverlapIslands

open StarBases (sh c45)

/-- The certificate for 13 bases: `Q ≤ H` and the test lines. -/
def cert13 : Cert where
  L := [⟨2, 356231177, -2800⟩, ⟨3, 1923314272, -99⟩, ⟨4, 52250869, 6869⟩, ⟨5, 694908895, 423⟩, ⟨7, 341322568, -266⟩, ⟨9, 179782500, 226⟩, ⟨10, 1611611, -4299⟩, ⟨11, 84048169, -393⟩, ⟨13, 30121875, 632⟩, ⟨15, 6198087, -1056⟩]
  U := 748424101
  V := 23436022086
  μ := -275577
  μ' := -2385479
  lam := 1735235

lemma cert13_ok : cert13.ok = true := by decide +kernel
lemma cert13_sok : cert13.sok 5901763560661807091679232 1296983486627840000000000 68257767751680000000000000 981 = true := by decide +kernel
lemma cert13_Q : cert13.Q.sum = 29908258394252247040 := by decide +kernel
lemma cert13_K : cert13.K.sum = 5901763560661807091679232 := by decide +kernel

/-- 13 bases on at most 29 rays: the area with one failure is more than 0.46581. -/
theorem area13_29 {V : Type} {x : V → E} {T : Finset (Finset V)} (hU : Uncolourable x T) (hT : T.card = 13)
    (hn : (T.biUnion id).card ≤ 29) : (0.46581 : ℝ) < sh (single x T) := by
  have hc := cert13_ok
  have hD := same_ge hU
  obtain ⟨b1, b2⟩ := c45_bounds
  have hQ : pe cert13.Q 1 = 29908258394252247040 := by rw [pe_one, cert13_Q]; norm_num
  have hK : pe cert13.K 1 = 5901763560661807091679232 := by rw [pe_one, cert13_K]; norm_num
  have hD' : (59 : ℝ) * (1 - c45 - pe cert13.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤
      (same T).card * (1 - c45 - pe cert13.Q 1 / (10 ^ 11 * 2 ^ 30)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by rw [hQ]; norm_num; linarith)
    have : ((T.biUnion id).card : ℝ) ≤ 29 := by exact_mod_cast hn
    rw [hT] at hD; push_cast at hD; linarith
  have del : ∀ D : ℝ, cert13.del 13 D = cert13.del 13 0 + D * (1 - c45 - pe cert13.Q 1 / (10 ^ 11 * 2 ^ 30)) := fun D => by
    unfold Cert.del; ring
  have d0 : cert13.del 13 0 + (59 : ℝ) * (1 - c45 - pe cert13.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤ cert13.del 13 (same T).card := by
    rw [del (same T).card]; linarith
  rw [hQ] at d0
  have hR : pe cert13.K 1 ≤ (5901763560661807091679232 / (10 ^ 17 * 2 ^ 30) : ℝ) * (10 ^ 17 * 2 ^ 30) := by rw [hK]; norm_num
  obtain ⟨M, hM, hα⟩ := exists_max x T
  have M11 : M ≤ 13 := by obtain ⟨p, -, h⟩ := hM; rw [← h, ← hT]; exact num_le p
  rcases Nat.lt_or_ge 8 M with h8 | h8
  swap
  · have h := one_point hU hc hM (α := 7) (fun p hp => (hα p hp).trans h8) hR (t := 0) le_rfl
    rw [hT] at h; push_cast at h
    simp only [Cert.del, cert13] at h d0
    norm_num at h d0
    linarith
  have : M = 9 ∨ M = 10 ∨ M = 11 ∨ M = 12 ∨ M = 13 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · have h := one_point hU hc hM (α := 8) hα hR (t := 613/1000) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert13] at h d0
    norm_num at h d0
    linarith
  · by_contra hneg
    push Not at hneg
    have hs : (4561/1000000 : ℝ) < sh {p | num x T p = 10} := by
      have h := big_set hU hc hM (α := 8) rfl hα hR (t := 997/1000) (by norm_num)
      rw [hT] at h; push_cast at h
      simp only [Cert.del, Cert.q, cert13] at h d0
      norm_num at h d0
      linarith
    have h := spread_bound hU hc cert13_sok (by norm_num) (α := 9) rfl hα (σ := 4561/1000000) (by norm_num) (by norm_num) hs
      (z0 := 619/625) (by norm_num) (by norm_num) (n := 5) (e := 199499/200000) (D := 648491743313919999999999) (fun S' h0 hS' => by
      have h1 : Reach S' 1 1 := by
        obtain ⟨p, hp, np⟩ := h0
        exact ⟨fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp, fun _ => hp, by simp [np]⟩
      have h2 : Reach S' 2 (998861/1000000) := h1.step (by norm_num) hS' (u := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h3 : Reach S' 3 (998221/1000000) := h2.step (by norm_num) hS' (u := 19/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h4 : Reach S' 4 (498899/500000) := h3.step (by norm_num) hS' (u := 3/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h5 : Reach S' 5 (199499/200000) := h4.step (by norm_num) hS' (u := 13/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact h5) (by norm_num) (by norm_num) (R := 5253271817347887091679233 / (10 ^ 17 * 2 ^ 30)) (by norm_num) (t := 28/25) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert13] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 10) hα hR (t := 1381/1000) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert13] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 11) hα hR (t := 353/200) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert13] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 12) hα hR (t := 2149/1000) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert13] at h d0
    norm_num at h d0
    linarith

/-- 13 bases on at most 30 rays: the area with one failure is more than 0.462477. -/
theorem area13_30 {V : Type} {x : V → E} {T : Finset (Finset V)} (hU : Uncolourable x T) (hT : T.card = 13)
    (hn : (T.biUnion id).card ≤ 30) : (0.462477 : ℝ) < sh (single x T) := by
  have hc := cert13_ok
  have hD := same_ge hU
  obtain ⟨b1, b2⟩ := c45_bounds
  have hQ : pe cert13.Q 1 = 29908258394252247040 := by rw [pe_one, cert13_Q]; norm_num
  have hK : pe cert13.K 1 = 5901763560661807091679232 := by rw [pe_one, cert13_K]; norm_num
  have hD' : (57 : ℝ) * (1 - c45 - pe cert13.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤
      (same T).card * (1 - c45 - pe cert13.Q 1 / (10 ^ 11 * 2 ^ 30)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by rw [hQ]; norm_num; linarith)
    have : ((T.biUnion id).card : ℝ) ≤ 30 := by exact_mod_cast hn
    rw [hT] at hD; push_cast at hD; linarith
  have del : ∀ D : ℝ, cert13.del 13 D = cert13.del 13 0 + D * (1 - c45 - pe cert13.Q 1 / (10 ^ 11 * 2 ^ 30)) := fun D => by
    unfold Cert.del; ring
  have d0 : cert13.del 13 0 + (57 : ℝ) * (1 - c45 - pe cert13.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤ cert13.del 13 (same T).card := by
    rw [del (same T).card]; linarith
  rw [hQ] at d0
  have hR : pe cert13.K 1 ≤ (5901763560661807091679232 / (10 ^ 17 * 2 ^ 30) : ℝ) * (10 ^ 17 * 2 ^ 30) := by rw [hK]; norm_num
  obtain ⟨M, hM, hα⟩ := exists_max x T
  have M11 : M ≤ 13 := by obtain ⟨p, -, h⟩ := hM; rw [← h, ← hT]; exact num_le p
  rcases Nat.lt_or_ge 8 M with h8 | h8
  swap
  · have h := one_point hU hc hM (α := 7) (fun p hp => (hα p hp).trans h8) hR (t := 0) le_rfl
    rw [hT] at h; push_cast at h
    simp only [Cert.del, cert13] at h d0
    norm_num at h d0
    linarith
  have : M = 9 ∨ M = 10 ∨ M = 11 ∨ M = 12 ∨ M = 13 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · have h := one_point hU hc hM (α := 8) hα hR (t := 613/1000) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert13] at h d0
    norm_num at h d0
    linarith
  · by_contra hneg
    push Not at hneg
    have hs : (4307/1000000 : ℝ) < sh {p | num x T p = 10} := by
      have h := big_set hU hc hM (α := 8) rfl hα hR (t := 997/1000) (by norm_num)
      rw [hT] at h; push_cast at h
      simp only [Cert.del, Cert.q, cert13] at h d0
      norm_num at h d0
      linarith
    have h := spread_bound hU hc cert13_sok (by norm_num) (α := 9) rfl hα (σ := 4307/1000000) (by norm_num) (by norm_num) hs
      (z0 := 619/625) (by norm_num) (by norm_num) (n := 5) (e := 498817/500000) (D := 642130214971839263558073) (fun S' h0 hS' => by
      have h1 : Reach S' 1 1 := by
        obtain ⟨p, hp, np⟩ := h0
        exact ⟨fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp, fun _ => hp, by simp [np]⟩
      have h2 : Reach S' 2 (249731/250000) := h1.step (by norm_num) hS' (u := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h3 : Reach S' 3 (12479/12500) := h2.step (by norm_num) hS' (u := 19/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h4 : Reach S' 4 (997921/1000000) := h3.step (by norm_num) hS' (u := 3/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h5 : Reach S' 5 (498817/500000) := h4.step (by norm_num) hS' (u := 13/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact h5) (by norm_num) (by norm_num) (R := 5259633345689967828121159 / (10 ^ 17 * 2 ^ 30)) (by norm_num) (t := 1119/1000) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert13] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 10) hα hR (t := 1381/1000) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert13] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 11) hα hR (t := 353/200) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert13] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 12) hα hR (t := 2149/1000) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert13] at h d0
    norm_num at h d0
    linarith

end OverlapIslands
