import HigherCounts.Section3
import HigherCounts.High

/-!
# Higher contact counts on seven twelve-base patterns (math-model 066h): the theorems

Each line with the hypotheses it uses.  `Cited`: six earlier results.  `Sharp41`: one price, `Sharp52`: four prices; all other prices are proved.
-/

open Classical TriangleRules

namespace HigherCounts

open EndPrices (mm qq)
open ThreeLoose (numExtra)

/-- The lines without the code 20, and line 51: no use of section 3 beyond its first paragraph. -/
theorem plain (C : Cited) {i n : ℕ} (hi : i ∈ seven) {tab : ℕ → ℕ → ℕ → ℕ} (snd : Sound false tab)
    (ck : ∀ E, 24 ≤ E → E ≤ n → check tab [none] (line i) E = true)
    (h20 : ∀ y : Fin 29 → E, Sys (line i) y → numExtra (orthGraph y) ≤ n → ∀ v ∈ cen (line i), code (line i) v = 20 → 1 ≤ mm (orthGraph y) v) : AtLeast i (n + 1) := by
  have D := good i hi
  apply atLeast_of D; intro y Y
  by_contra hE
  have hE : numExtra (orthGraph y) ≤ n := by omega
  have K := codes D Y C (h20 y Y hE)
  refine refute D Y (acyclic i hi) K (privates D Y C) (ck _ (least24 D Y C) hE) (o := none) (by simp) ?_ fun P => ?_
  · unfold cond; rw [fits_holds D Y C.highPair K]; rfl
  · have := priced (flat12 D Y) highRows snd K P
    simpa [bonus] using this

/-- No centre has the code 20. -/
theorem no20 : ∀ i ∈ [33, 41, 44, 45, 53], ∀ v ∈ cen (line i), code (line i) v ≠ 20 := by decide +kernel

theorem mem7 {i : ℕ} (h : i ∈ [33, 41, 44, 45, 51, 52, 53]) : i ∈ seven := h

/-- **Line 33**; no price is assumed. -/
theorem line33 (C : Cited) : AtLeast 33 28 :=
  plain C (mem7 (by simp)) proved_sound check33 fun _ _ _ v hv h => absurd h (no20 33 (by simp) v hv)
/-- **Line 44**; no price is assumed. -/
theorem line44 (C : Cited) : AtLeast 44 28 :=
  plain C (mem7 (by simp)) proved_sound check44 fun _ _ _ v hv h => absurd h (no20 44 (by simp) v hv)
/-- **Line 53**; no price is assumed. -/
theorem line53 (C : Cited) : AtLeast 53 29 :=
  plain C (mem7 (by simp)) proved_sound check53 fun _ _ _ v hv h => absurd h (no20 53 (by simp) v hv)
/-- **Line 41**, from one price of 040d. -/
theorem line41 (C : Cited) (H : Sharp41) : AtLeast 41 28 :=
  plain C (mem7 (by simp)) (t41_sound H) check41 fun _ _ _ v hv h => absurd h (no20 41 (by simp) v hv)
/-- **Line 45**; no price is assumed. -/
theorem line45 (C : Cited) : AtLeast 45 29 :=
  plain C (mem7 (by simp)) t45_sound check45 fun _ _ _ v hv h => absurd h (no20 45 (by simp) v hv)

/-- **Line 51**; no price is assumed. -/
theorem line51 (C : Cited) : AtLeast 51 28 :=
  plain C (mem7 (by simp)) t45_sound check51 fun y Y hE v hv h => by
    have D := good 51 (mem7 (by simp))
    by_contra h0
    obtain ⟨B, hB, hc, hG⟩ := twenty D Y hv h (by omega)
    have := (C.redundant y (by simp) (flat12 D Y) B (by rw [Y.eq]; exact List.mem_toFinset.2 hB) (fun v hv => (isShared D Y).2 (hc v hv)) (graph_erase hG)).1
    omega

/-- **Line 52**, with the special edge, from four prices. -/
theorem line52 (C : Cited) (H : Sharp52) : AtLeast 52 29 := by
  have D := good 52 (mem7 (by simp))
  apply atLeast_of D; intro y Y
  by_contra hE
  have hE : numExtra (orthGraph y) ≤ 28 := by omega
  have K := codes D Y C (twenty52 D Y C.redundant (by omega))
  have ck := check52 _ (least24 D Y C) hE
  rcases cases52 D Y C.three K (fits_holds D Y C.highPair K) with h | ⟨h, s, t, s1, t1, st, cs, ms, qs, ct, mt, qt⟩
  · refine refute D Y (acyclic 52 (mem7 (by simp))) K (privates D Y C) ck (o := some false) (by simp) h fun P => ?_
    have := priced (flat12 D Y) highRows (t52_sound H) K P
    simpa [bonus] using this
  · refine refute D Y (acyclic 52 (mem7 (by simp))) K (privates D Y C) ck (o := some true) (by simp) h fun P => ?_
    have := priced_special (flat12 D Y) highRows H.special_zero H.special_twenty (t52_sound H) (by decide) (by decide) K P s1 t1 st cs ms qs ct mt qt
    have e : ((bonus (some true) : ℕ) : ℝ) / 2 = 14000 := by norm_num [bonus]
    rw [e]; exact this

/-- **066h.** -/
theorem sevenPatterns (C : Cited) (H41 : Sharp41) (H52 : Sharp52) : SevenPatterns := by
  constructor
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    exacts [line33 C, line41 C H41, line44 C, line51 C]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    exacts [line45 C, line52 C H52, line53 C]

end HigherCounts
