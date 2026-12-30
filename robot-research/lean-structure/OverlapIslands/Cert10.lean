import OverlapIslands.Area

/-! # The certificate for 10 bases (written by `tools/gen.py`) -/

open Classical TriangleRules OneMistake Islands

namespace OverlapIslands

open StarBases (sh c45)

/-- The certificate for 10 bases: `Q ≤ H` and the test lines. -/
def cert10 : Cert where
  L := [⟨2, 358049443, -1313⟩, ⟨3, 1919612831, -31⟩, ⟨4, 53303918, 3866⟩, ⟨5, 693597314, 230⟩, ⟨7, 344864550, -141⟩, ⟨9, 187617471, 108⟩, ⟨10, 1753034, -1937⟩, ⟨11, 92430067, -178⟩, ⟨13, 35912741, 319⟩, ⟨15, 8232212, -609⟩]
  U := 750745578
  V := 23431564278
  μ := -133225
  μ' := -1124060
  lam := 844298

lemma cert10_ok : cert10.ok = true := by decide +kernel
lemma cert10_sok : cert10.sok 1586709516763223417683968 381382358466560000000000 20057497272320000000000000 981 = true := by decide +kernel
lemma cert10_Q : cert10.Q.sum = 29933434662538969088 := by decide +kernel
lemma cert10_K : cert10.K.sum = 1586709516763223417683968 := by decide +kernel

/-- 10 bases on at most 29 rays: the area with one failure is more than 0.810744. -/
theorem area10_29 {V : Type} {x : V → E} {T : Finset (Finset V)} (hU : Uncolourable x T) (hT : T.card = 10)
    (hn : (T.biUnion id).card ≤ 29) : (0.810744 : ℝ) < sh (single x T) := by
  have hc := cert10_ok
  have hD := same_ge hU
  obtain ⟨b1, b2⟩ := c45_bounds
  have hQ : pe cert10.Q 1 = 29933434662538969088 := by rw [pe_one, cert10_Q]; norm_num
  have hK : pe cert10.K 1 = 1586709516763223417683968 := by rw [pe_one, cert10_K]; norm_num
  have hD' : (32 : ℝ) * (1 - c45 - pe cert10.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤
      (same T).card * (1 - c45 - pe cert10.Q 1 / (10 ^ 11 * 2 ^ 30)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by rw [hQ]; norm_num; linarith)
    have : ((T.biUnion id).card : ℝ) ≤ 29 := by exact_mod_cast hn
    rw [hT] at hD; push_cast at hD; linarith
  have del : ∀ D : ℝ, cert10.del 10 D = cert10.del 10 0 + D * (1 - c45 - pe cert10.Q 1 / (10 ^ 11 * 2 ^ 30)) := fun D => by
    unfold Cert.del; ring
  have d0 : cert10.del 10 0 + (32 : ℝ) * (1 - c45 - pe cert10.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤ cert10.del 10 (same T).card := by
    rw [del (same T).card]; linarith
  rw [hQ] at d0
  have hR : pe cert10.K 1 ≤ (1586709516763223417683968 / (10 ^ 17 * 2 ^ 30) : ℝ) * (10 ^ 17 * 2 ^ 30) := by rw [hK]; norm_num
  obtain ⟨M, hM, hα⟩ := exists_max x T
  have M11 : M ≤ 10 := by obtain ⟨p, -, h⟩ := hM; rw [← h, ← hT]; exact num_le p
  rcases Nat.lt_or_ge 6 M with h6 | h6
  swap
  · have h := one_point hU hc hM (α := 5) (fun p hp => (hα p hp).trans h6) hR (t := 0) le_rfl
    rw [hT] at h; push_cast at h
    simp only [Cert.del, cert10] at h d0
    norm_num at h d0
    linarith
  have : M = 7 ∨ M = 8 ∨ M = 9 ∨ M = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · by_contra hneg
    push Not at hneg
    have hs : (1127/250000 : ℝ) < sh {p | num x T p = 7} := by
      have h := big_set hU hc hM (α := 5) rfl hα hR (t := 997/1000) (by norm_num)
      rw [hT] at h; push_cast at h
      simp only [Cert.del, Cert.q, cert10] at h d0
      norm_num at h d0
      linarith
    have h := spread_bound hU hc cert10_sok (by norm_num) (α := 6) rfl hα (σ := 1127/250000) (by norm_num) (by norm_num) hs
      (z0 := 619/625) (by norm_num) (by norm_num) (n := 5) (e := 249381/250000) (D := 190691179233279999999999) (fun S' h0 hS' => by
      have h1 : Reach S' 1 1 := by
        obtain ⟨p, hp, np⟩ := h0
        exact ⟨fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp, fun _ => hp, by simp [np]⟩
      have h2 : Reach S' 2 (499437/500000) := h1.step (by norm_num) hS' (u := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h3 : Reach S' 3 (998241/1000000) := h2.step (by norm_num) hS' (u := 19/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h4 : Reach S' 4 (15591/15625) := h3.step (by norm_num) hS' (u := 3/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h5 : Reach S' 5 (249381/250000) := h4.step (by norm_num) hS' (u := 13/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact h5) (by norm_num) (by norm_num) (R := 1396018337529943417683969 / (10 ^ 17 * 2 ^ 30)) (by norm_num) (t := 567/500) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert10] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 7) hα hR (t := 417/250) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert10] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 8) hα hR (t := 1169/500) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert10] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 9) hα hR (t := 3009/1000) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert10] at h d0
    norm_num at h d0
    linarith

/-- 10 bases on at most 30 rays: the area with one failure is more than 0.805822. -/
theorem area10_30 {V : Type} {x : V → E} {T : Finset (Finset V)} (hU : Uncolourable x T) (hT : T.card = 10)
    (hn : (T.biUnion id).card ≤ 30) : (0.805822 : ℝ) < sh (single x T) := by
  have hc := cert10_ok
  have hD := same_ge hU
  obtain ⟨b1, b2⟩ := c45_bounds
  have hQ : pe cert10.Q 1 = 29933434662538969088 := by rw [pe_one, cert10_Q]; norm_num
  have hK : pe cert10.K 1 = 1586709516763223417683968 := by rw [pe_one, cert10_K]; norm_num
  have hD' : (30 : ℝ) * (1 - c45 - pe cert10.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤
      (same T).card * (1 - c45 - pe cert10.Q 1 / (10 ^ 11 * 2 ^ 30)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by rw [hQ]; norm_num; linarith)
    have : ((T.biUnion id).card : ℝ) ≤ 30 := by exact_mod_cast hn
    rw [hT] at hD; push_cast at hD; linarith
  have del : ∀ D : ℝ, cert10.del 10 D = cert10.del 10 0 + D * (1 - c45 - pe cert10.Q 1 / (10 ^ 11 * 2 ^ 30)) := fun D => by
    unfold Cert.del; ring
  have d0 : cert10.del 10 0 + (30 : ℝ) * (1 - c45 - pe cert10.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤ cert10.del 10 (same T).card := by
    rw [del (same T).card]; linarith
  rw [hQ] at d0
  have hR : pe cert10.K 1 ≤ (1586709516763223417683968 / (10 ^ 17 * 2 ^ 30) : ℝ) * (10 ^ 17 * 2 ^ 30) := by rw [hK]; norm_num
  obtain ⟨M, hM, hα⟩ := exists_max x T
  have M11 : M ≤ 10 := by obtain ⟨p, -, h⟩ := hM; rw [← h, ← hT]; exact num_le p
  rcases Nat.lt_or_ge 6 M with h6 | h6
  swap
  · have h := one_point hU hc hM (α := 5) (fun p hp => (hα p hp).trans h6) hR (t := 0) le_rfl
    rw [hT] at h; push_cast at h
    simp only [Cert.del, cert10] at h d0
    norm_num at h d0
    linarith
  have : M = 7 ∨ M = 8 ∨ M = 9 ∨ M = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · by_contra hneg
    push Not at hneg
    have hs : (3783/1000000 : ℝ) < sh {p | num x T p = 7} := by
      have h := big_set hU hc hM (α := 5) rfl hα hR (t := 997/1000) (by norm_num)
      rw [hT] at h; push_cast at h
      simp only [Cert.del, Cert.q, cert10] at h d0
      norm_num at h d0
      linarith
    have h := spread_bound hU hc cert10_sok (by norm_num) (α := 6) rfl hα (σ := 3783/1000000) (by norm_num) (by norm_num) hs
      (z0 := 619/625) (by norm_num) (by norm_num) (n := 5) (e := 498961/500000) (D := 165745282863845724125133) (fun S' h0 hS' => by
      have h1 : Reach S' 1 1 := by
        obtain ⟨p, hp, np⟩ := h0
        exact ⟨fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp, fun _ => hp, by simp [np]⟩
      have h2 : Reach S' 2 (199811/200000) := h1.step (by norm_num) hS' (u := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h3 : Reach S' 3 (249631/250000) := h2.step (by norm_num) hS' (u := 19/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h4 : Reach S' 4 (499087/500000) := h3.step (by norm_num) hS' (u := 3/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h5 : Reach S' 5 (498961/500000) := h4.step (by norm_num) hS' (u := 13/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact h5) (by norm_num) (by norm_num) (R := 1420964233899377693558835 / (10 ^ 17 * 2 ^ 30)) (by norm_num) (t := 557/500) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert10] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 7) hα hR (t := 417/250) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert10] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 8) hα hR (t := 1169/500) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert10] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 9) hα hR (t := 3009/1000) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert10] at h d0
    norm_num at h d0
    linarith

end OverlapIslands
