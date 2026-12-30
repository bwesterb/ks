import OverlapIslands.Area

/-! # The certificate for 12 bases (written by `tools/gen.py`) -/

open Classical TriangleRules OneMistake Islands

namespace OverlapIslands

open StarBases (sh c45)

/-- The certificate for 12 bases: `Q ≤ H` and the test lines. -/
def cert12 : Cert where
  L := [⟨2, 356085219, -2275⟩, ⟨3, 1923558883, -74⟩, ⟨4, 52155276, 5889⟩, ⟨5, 695016361, 355⟩, ⟨7, 341134484, -222⟩, ⟨9, 179241053, 189⟩, ⟨10, 1559733, -3737⟩, ⟨11, 83410792, -332⟩, ⟨13, 29472648, 543⟩, ⟨15, 5804664, -969⟩]
  U := 748212747
  V := 23436420715
  μ := -225035
  μ' := -1933782
  lam := 1420106

lemma cert12_ok : cert12.ok = true := by decide +kernel
lemma cert12_sok : cert12.sok 4099738915456281829441536 927079428259840000000000 48790828482560000000000000 981 = true := by decide +kernel
lemma cert12_Q : cert12.Q.sum = 29905935208860876800 := by decide +kernel
lemma cert12_K : cert12.K.sum = 4099738915456281829441536 := by decide +kernel

/-- 12 bases on at most 29 rays: the area with one failure is more than 0.578697. -/
theorem area12_29 {V : Type} {x : V → E} {T : Finset (Finset V)} (hU : Uncolourable x T) (hT : T.card = 12)
    (hn : (T.biUnion id).card ≤ 29) : (0.578697 : ℝ) < sh (single x T) := by
  have hc := cert12_ok
  have hD := same_ge hU
  obtain ⟨b1, b2⟩ := c45_bounds
  have hQ : pe cert12.Q 1 = 29905935208860876800 := by rw [pe_one, cert12_Q]; norm_num
  have hK : pe cert12.K 1 = 4099738915456281829441536 := by rw [pe_one, cert12_K]; norm_num
  have hD' : (50 : ℝ) * (1 - c45 - pe cert12.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤
      (same T).card * (1 - c45 - pe cert12.Q 1 / (10 ^ 11 * 2 ^ 30)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by rw [hQ]; norm_num; linarith)
    have : ((T.biUnion id).card : ℝ) ≤ 29 := by exact_mod_cast hn
    rw [hT] at hD; push_cast at hD; linarith
  have del : ∀ D : ℝ, cert12.del 12 D = cert12.del 12 0 + D * (1 - c45 - pe cert12.Q 1 / (10 ^ 11 * 2 ^ 30)) := fun D => by
    unfold Cert.del; ring
  have d0 : cert12.del 12 0 + (50 : ℝ) * (1 - c45 - pe cert12.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤ cert12.del 12 (same T).card := by
    rw [del (same T).card]; linarith
  rw [hQ] at d0
  have hR : pe cert12.K 1 ≤ (4099738915456281829441536 / (10 ^ 17 * 2 ^ 30) : ℝ) * (10 ^ 17 * 2 ^ 30) := by rw [hK]; norm_num
  obtain ⟨M, hM, hα⟩ := exists_max x T
  have M11 : M ≤ 12 := by obtain ⟨p, -, h⟩ := hM; rw [← h, ← hT]; exact num_le p
  rcases Nat.lt_or_ge 7 M with h7 | h7
  swap
  · have h := one_point hU hc hM (α := 6) (fun p hp => (hα p hp).trans h7) hR (t := 0) le_rfl
    rw [hT] at h; push_cast at h
    simp only [Cert.del, cert12] at h d0
    norm_num at h d0
    linarith
  have : M = 8 ∨ M = 9 ∨ M = 10 ∨ M = 11 ∨ M = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · have h := one_point hU hc hM (α := 7) hα hR (t := 551/1000) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert12] at h d0
    norm_num at h d0
    linarith
  · by_contra hneg
    push Not at hneg
    have hs : (213/50000 : ℝ) < sh {p | num x T p = 9} := by
      have h := big_set hU hc hM (α := 7) rfl hα hR (t := 999/1000) (by norm_num)
      rw [hT] at h; push_cast at h
      simp only [Cert.del, Cert.q, cert12] at h d0
      norm_num at h d0
      linarith
    have h := spread_bound hU hc cert12_sok (by norm_num) (α := 8) rfl hα (σ := 213/50000) (by norm_num) (by norm_num) hs
      (z0 := 619/625) (by norm_num) (by norm_num) (n := 5) (e := 997661/1000000) (D := 453764554723742763498601) (fun S' h0 hS' => by
      have h1 : Reach S' 1 1 := by
        obtain ⟨p, hp, np⟩ := h0
        exact ⟨fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp, fun _ => hp, by simp [np]⟩
      have h2 : Reach S' 2 (124867/125000) := h1.step (by norm_num) hS' (u := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h3 : Reach S' 3 (499169/500000) := h2.step (by norm_num) hS' (u := 19/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h4 : Reach S' 4 (124743/125000) := h3.step (by norm_num) hS' (u := 3/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h5 : Reach S' 5 (997661/1000000) := h4.step (by norm_num) hS' (u := 13/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact h5) (by norm_num) (by norm_num) (R := 3645974360732539065942935 / (10 ^ 17 * 2 ^ 30)) (by norm_num) (t := 1123/1000) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert12] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 9) hα hR (t := 723/500) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert12] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 10) hα hR (t := 947/500) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert12] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 11) hα hR (t := 2341/1000) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert12] at h d0
    norm_num at h d0
    linarith

/-- 12 bases on at most 30 rays: the area with one failure is more than 0.574874. -/
theorem area12_30 {V : Type} {x : V → E} {T : Finset (Finset V)} (hU : Uncolourable x T) (hT : T.card = 12)
    (hn : (T.biUnion id).card ≤ 30) : (0.574874 : ℝ) < sh (single x T) := by
  have hc := cert12_ok
  have hD := same_ge hU
  obtain ⟨b1, b2⟩ := c45_bounds
  have hQ : pe cert12.Q 1 = 29905935208860876800 := by rw [pe_one, cert12_Q]; norm_num
  have hK : pe cert12.K 1 = 4099738915456281829441536 := by rw [pe_one, cert12_K]; norm_num
  have hD' : (48 : ℝ) * (1 - c45 - pe cert12.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤
      (same T).card * (1 - c45 - pe cert12.Q 1 / (10 ^ 11 * 2 ^ 30)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by rw [hQ]; norm_num; linarith)
    have : ((T.biUnion id).card : ℝ) ≤ 30 := by exact_mod_cast hn
    rw [hT] at hD; push_cast at hD; linarith
  have del : ∀ D : ℝ, cert12.del 12 D = cert12.del 12 0 + D * (1 - c45 - pe cert12.Q 1 / (10 ^ 11 * 2 ^ 30)) := fun D => by
    unfold Cert.del; ring
  have d0 : cert12.del 12 0 + (48 : ℝ) * (1 - c45 - pe cert12.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤ cert12.del 12 (same T).card := by
    rw [del (same T).card]; linarith
  rw [hQ] at d0
  have hR : pe cert12.K 1 ≤ (4099738915456281829441536 / (10 ^ 17 * 2 ^ 30) : ℝ) * (10 ^ 17 * 2 ^ 30) := by rw [hK]; norm_num
  obtain ⟨M, hM, hα⟩ := exists_max x T
  have M11 : M ≤ 12 := by obtain ⟨p, -, h⟩ := hM; rw [← h, ← hT]; exact num_le p
  rcases Nat.lt_or_ge 7 M with h7 | h7
  swap
  · have h := one_point hU hc hM (α := 6) (fun p hp => (hα p hp).trans h7) hR (t := 0) le_rfl
    rw [hT] at h; push_cast at h
    simp only [Cert.del, cert12] at h d0
    norm_num at h d0
    linarith
  have : M = 8 ∨ M = 9 ∨ M = 10 ∨ M = 11 ∨ M = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · have h := one_point hU hc hM (α := 7) hα hR (t := 551/1000) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert12] at h d0
    norm_num at h d0
    linarith
  · by_contra hneg
    push Not at hneg
    have hs : (3977/1000000 : ℝ) < sh {p | num x T p = 9} := by
      have h := big_set hU hc hM (α := 7) rfl hα hR (t := 999/1000) (by norm_num)
      rw [hT] at h; push_cast at h
      simp only [Cert.del, Cert.q, cert12] at h d0
      norm_num at h d0
      linarith
    have h := spread_bound hU hc cert12_sok (by norm_num) (α := 8) rfl hα (σ := 3977/1000000) (by norm_num) (by norm_num) hs
      (z0 := 619/625) (by norm_num) (by norm_num) (n := 5) (e := 124727/125000) (D := 423727525281255080702508) (fun S' h0 hS' => by
      have h1 : Reach S' 1 1 := by
        obtain ⟨p, hp, np⟩ := h0
        exact ⟨fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp, fun _ => hp, by simp [np]⟩
      have h2 : Reach S' 2 (999007/1000000) := h1.step (by norm_num) hS' (u := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h3 : Reach S' 3 (998449/1000000) := h2.step (by norm_num) hS' (u := 19/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h4 : Reach S' 4 (998081/1000000) := h3.step (by norm_num) hS' (u := 3/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h5 : Reach S' 5 (124727/125000) := h4.step (by norm_num) hS' (u := 13/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact h5) (by norm_num) (by norm_num) (R := 3676011390175026748739028 / (10 ^ 17 * 2 ^ 30)) (by norm_num) (t := 557/500) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert12] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 9) hα hR (t := 723/500) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert12] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 10) hα hR (t := 947/500) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert12] at h d0
    norm_num at h d0
    linarith
  · have h := one_point hU hc hM (α := 11) hα hR (t := 2341/1000) (by norm_num)
    rw [hT] at h; push_cast at h
    simp only [Cert.del, Cert.q, cert12] at h d0
    norm_num at h d0
    linarith

end OverlapIslands
