import CubicSystem.Statement

/-! # The list of right angles as the bits of one number, for quick kernel computations -/

namespace CubicSystem

/-- The number of a ray, 0 to 38. -/
def code (v : Ray) : ℕ := 3 * v.1.val + v.2.val

theorem code_inj {v w : Ray} (h : code v = code w) : v = w := by
  obtain ⟨k, i⟩ := v; obtain ⟨l, j⟩ := w
  simp only [code] at h
  exact Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))

theorem code_lt (v : Ray) : code v < 39 := by unfold code; omega

def key (v w : Ray) : ℕ := 39 * code v + code w

theorem key_inj {v w v' w' : Ray} : key v w = key v' w' ↔ v = v' ∧ w = w' := by
  constructor
  · intro h
    have := code_lt v; have := code_lt w; have := code_lt v'; have := code_lt w'
    unfold key at h
    exact ⟨code_inj (by omega), code_inj (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Bit `key v w` is set if `(v, w)` or `(w, v)` is in the list. -/
def mask : List (Ray × Ray) → ℕ
  | [] => 0
  | a :: l => 2 ^ key a.1 a.2 ||| 2 ^ key a.2 a.1 ||| mask l

theorem testBit_mask (l : List (Ray × Ray)) (v w : Ray) : (mask l).testBit (key v w) = true ↔ (v, w) ∈ l ∨ (w, v) ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons a l ih =>
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq, key_inj, List.mem_cons]
    obtain ⟨a, b⟩ := a
    simp only [Prod.mk.injEq]
    constructor
    · rintro ((⟨h, h'⟩ | ⟨h, h'⟩) | h | h)
      · exact Or.inl (Or.inl ⟨h.symm, h'.symm⟩)
      · exact Or.inr (Or.inl ⟨h'.symm, h.symm⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rintro ((⟨h, h'⟩ | h) | ⟨h, h'⟩ | h)
      · exact Or.inl (Or.inl ⟨h.symm, h'.symm⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr ⟨h'.symm, h.symm⟩)
      · exact Or.inr (Or.inr h)

/-- The 174 bits. -/
def pairsMask : ℕ := 5549456351093737639220319639783722580336740291714969918292517124120968961873714798026287702353541364864948809644105972378195586543266839901835044934458450813595618799405249263315671419561503494282919287131375189322807253161492828099851745531578685703448267302590091093105964992684720126627717914392623608749270695859233346068866175438210086210163510673752886977636704321152647562975605320952971454004508292643877700450247003654221172045934764818169862

set_option maxRecDepth 100000 in
theorem pairsMask_eq : mask pairs = pairsMask := by decide +kernel

theorem listed_iff {v w : Ray} : Listed v w ↔ pairsMask.testBit (key v w) = true := by
  rw [← pairsMask_eq, testBit_mask]; rfl

instance : DecidableRel Listed := fun _ _ => decidable_of_iff _ listed_iff.symm

end CubicSystem
