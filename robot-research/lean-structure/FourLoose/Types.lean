import FourLoose.Types0
import FourLoose.Types1
import FourLoose.Types2
import FourLoose.Types3
import FourLoose.Types4
import FourLoose.Types5

/-!
# All types of over-determined contacts

For a parameter with `u³ - u - 1 ≠ 0`: three contacts in one slot, two and two, or two, one and one, are only possible if the type is one of four whose
equation holds for all `u`, or if `u` is the root that belongs to a head in the list `heads`.
-/

namespace FourLoose

theorem certs_ok : zipC crB sprs certs = true := by
  simp only [sprs, certs, zipC, cr_ok0, cr_ok1, cr_ok2, cr_ok3, cr_ok4, cr_ok5, cr_ok6, cr_ok7, cr_ok8, cr_ok9, cr_ok10, cr_ok11, cr_ok12, cr_ok13, cr_ok14, cr_ok15, cr_ok16, cr_ok17, cr_ok18, cr_ok19, cr_ok20, cr_ok21, cr_ok22, cr_ok23, cr_ok24, cr_ok25, cr_ok26, cr_ok27, cr_ok28, cr_ok29, cr_ok30, cr_ok31, cr_ok32, cr_ok33, cr_ok34, cr_ok35, cr_ok36, cr_ok37, cr_ok38, cr_ok39, cr_ok40, cr_ok41, cr_ok42, cr_ok43, cr_ok44, cr_ok45, cr_ok46, cr_ok47, cr_ok48, cr_ok49, cr_ok50, cr_ok51, cr_ok52, cr_ok53, Bool.and_self]

/-- The parameter is the root of the case `(k, a, b, c, d)`. -/
def AtHead (u : ℝ) (k a b c d : ℕ) : Prop := ∃ A : ℤ, HD.mk k a b c d A ∈ heads ∧ (A : ℝ) ≤ 2 ^ 120 * u ∧ 2 ^ 120 * u ≤ A + 1

lemma hdB_eq {k a b c d : ℕ} {A : ℤ} {h : HD} (e : hdB k a b c d A h = true) : h = .mk k a b c d A := by
  obtain ⟨k', a', b', c', d', A'⟩ := h
  simp only [hdB, Bool.and_eq_true, beqT, decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := e; rfl

lemma getD_mem {n k a b c d : ℕ} {A : ℤ} (hk : k ≠ 0) (e : hdB k a b c d A (heads.getD n (.mk 0 0 0 0 0 0)) = true) : HD.mk k a b c d A ∈ heads := by
  have h := hdB_eq e
  by_cases hn : n < heads.length
  · rw [List.getD_eq_getElem _ _ hn] at h; exact h ▸ List.getElem_mem hn
  · rw [List.getD_eq_default _ _ (by omega)] at h
    exact absurd (congrArg (fun h => match h with | .mk k _ _ _ _ _ => k) h).symm hk

section
variable {u : ℝ} (h1 : 1 < u) (h2 : u ^ 2 < 1 + u) (hP : u ^ 3 - u - 1 ≠ 0)
include h1 h2 hP

theorem type3 {a b c : ℕ} (ab : a < b) (bc : b < c) (hc : c < 17) (s1 : okS a b = true) (s2 : okS a c = true) (s3 : okS b c = true)
    (g : gram (gr u a a) (gr u b b) (gr u c c) (gr u a b) (gr u b c) (gr u a c) = 0) :
    ∀ i < 17, okD a i = true → okD b i = true → okD c i = true → AtHead u 3 a b c i := by
  obtain ⟨⟨t₃, t₂, t₁⟩, -, h⟩ := zipC_mem certs_ok (a, b) (sprs_mem ab (by omega) s1)
  simp only [crB, Bool.and_eq_true] at h
  obtain ⟨p, -, hp⟩ := zipC_mem h.1.1 c (by simp [cases3, hc, bc, s2, s3])
  have e : pev (p3 a b c) u = 0 := by
    rw [p3_ev] at g
    have T : u ^ 2 - 1 ≠ 0 := by nlinarith
    have V : 1 + u - u ^ 2 ≠ 0 := by linarith
    simpa [T, V] using g
  rcases pcB_ev hp h1 h2 hP e with h | ⟨A, n, h, l, r⟩
  · simp at h
  · intro i hi d1 d2 d3
    have k := List.all_eq_true.1 h i (List.mem_range.2 hi)
    simp only [d1, d2, d3, Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true] at k
    obtain ⟨x, hx, k⟩ := k
    exact ⟨A, hdB_eq k ▸ hx, l, r⟩

theorem type2 {a b c d : ℕ} (ab : a < b) (hb : b < 17) (cd : c < d) (hd : d < 17) (lt : a < c ∨ a = c ∧ b < d) (s1 : okS a b = true) (s2 : okS c d = true)
    (d1 : okD a c = true) (d2 : okD a d = true) (d3 : okD b c = true) (d4 : okD b d = true) (g : gr u a c * gr u b d - gr u a d * gr u b c = 0) :
    z22 a b c d = true ∨ AtHead u 2 a b c d := by
  obtain ⟨⟨t₃, t₂, t₁⟩, -, h⟩ := zipC_mem certs_ok (a, b) (sprs_mem ab (by omega) s1)
  simp only [crB, Bool.and_eq_true] at h
  obtain ⟨p, -, hp⟩ := zipC_mem h.1.2 (c, d) (List.mem_filter.2 ⟨prs_mem cd hd, by simp [s2, d1, d2, d3, d4, lt]⟩)
  rcases pcB_ev hp h1 h2 hP (by rw [p2_ev u (by omega) hb (by omega) hd]; exact g) with h | ⟨A, n, h, l, r⟩
  · exact Or.inl h
  · exact Or.inr ⟨A, getD_mem (by norm_num) h, l, r⟩

theorem type1 {a b c d : ℕ} (ab : a < b) (hb : b < 17) (cd : c < d) (hd : d < 17) (s1 : okS a b = true) (s2 : okD c d = true)
    (d1 : okD a c = true) (d2 : okD a d = true) (d3 : okD b c = true) (d4 : okD b d = true)
    (g : gr u a a * gr u b c * gr u b d - gr u a b * (gr u a c * gr u b d + gr u a d * gr u b c) + gr u b b * gr u a c * gr u a d = 0) :
    AtHead u 1 a b c d := by
  obtain ⟨⟨t₃, t₂, t₁⟩, -, h⟩ := zipC_mem certs_ok (a, b) (sprs_mem ab (by omega) s1)
  simp only [crB, Bool.and_eq_true] at h
  obtain ⟨p, -, hp⟩ := zipC_mem h.2 (c, d) (List.mem_filter.2 ⟨prs_mem cd hd, by simp [s2, d1, d2, d3, d4]⟩)
  rcases pcB_ev hp h1 h2 hP (by rw [p1_ev u (by omega) hb (by omega) hd]; exact g) with h | ⟨A, n, h, l, r⟩
  · simp at h
  · exact ⟨A, getD_mem (by norm_num) h, l, r⟩
end

end FourLoose
