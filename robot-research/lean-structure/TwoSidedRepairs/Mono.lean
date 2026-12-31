import TwoSidedRepairs.Main
import TwoSidedRepairs.MonoE0
import TwoSidedRepairs.MonoE1
import TwoSidedRepairs.MonoE2
import TwoSidedRepairs.MonoE3

/-!
# The monotone table of 056ae section 2, and monotone tables in general

`Main.lean` uses table 3 as it stands.  Here is the way of the text: monotone widths satisfy the extra conditions with `Γ = 0`
(`row_of_mono`), and table 3 with prefix maxima passes all tests, with the same constants and the same certificates.
-/

open NineRequired

namespace TwoSidedRepairs

/-- **Monotone widths**: both extra conditions hold and no correction is needed. -/
theorem row_of_mono {p θ : ℝ} {w : ℝ → ℝ} (hp : 0 < p) (h0 : ∀ c, 0 ≤ w c) (h1 : ∀ c, w c ≤ p) (t0 : 0 ≤ θ) (t1 : θ < 1 / 2)
    (pos : ∀ c, θ < c → c < 1 → 0 < w c) (mono : ∀ c d, θ < c → c ≤ d → d < 1 → w c ≤ w d) : Row p θ w 0 := by
  refine ⟨hp, h0, h1, t0, t1, fun c a b _ => pos c a b, fun c d hc hd h => ?_, fun c d hc hd h => ?_, le_rfl⟩
  · have := mono d (1 - c) hd (by linarith) (by linarith)
    have := mul_nonneg hp.le (sub_nonneg.2 (D_le_one c d))
    linarith
  · have := mono d (1 - c) hd (by linarith) (by linarith)
    have := mono c (1 - d) hc (by linarith) (by linarith)
    linarith

theorem table3m_ok : table3m.OK 89418754550 88546262452 485674784 := by
  refine ⟨table3m_shape, table3m_knots, fun i hi => ?_⟩
  interval_cases i
  · exact ⟨_, table3m_edge0⟩
  · exact ⟨_, table3m_edge1⟩
  · exact ⟨_, table3m_edge2⟩
  · exact ⟨_, table3m_edge3⟩
  · exact ⟨_, table3m_edge4⟩
  · exact ⟨_, table3m_edge5⟩
  · exact ⟨_, table3m_edge6⟩
  · exact ⟨_, table3m_edge7⟩
  · exact ⟨_, table3m_edge8⟩
  · exact ⟨_, table3m_edge9⟩
  · exact ⟨_, table3m_edge10⟩
  · exact ⟨_, table3m_edge11⟩
  · exact ⟨_, table3m_edge12⟩
  · exact ⟨_, table3m_edge13⟩
  · exact ⟨_, table3m_edge14⟩
  · exact ⟨_, table3m_edge15⟩
  · exact ⟨_, table3m_edge16⟩
  · exact ⟨_, table3m_edge17⟩
  · exact ⟨_, table3m_edge18⟩
  · exact ⟨_, table3m_edge19⟩
  · exact ⟨_, table3m_edge20⟩
  · exact ⟨_, table3m_edge21⟩
  · exact ⟨_, table3m_edge22⟩
  · exact ⟨_, table3m_edge23⟩
  · exact ⟨_, table3m_edge24⟩
  · exact ⟨_, table3m_edge25⟩
  · exact ⟨_, table3m_edge26⟩
  · exact ⟨_, table3m_edge27⟩
  · exact ⟨_, table3m_edge28⟩
  · exact ⟨_, table3m_edge29⟩
  · exact ⟨_, table3m_edge30⟩
  · exact ⟨_, table3m_edge31⟩
  · exact ⟨_, table3m_edge32⟩
  · exact ⟨_, table3m_edge33⟩
  · exact ⟨_, table3m_edge34⟩
  · exact ⟨_, table3m_edge35⟩
  · exact ⟨_, table3m_edge36⟩
  · exact ⟨_, table3m_edge37⟩
  · exact ⟨_, table3m_edge38⟩
  · exact ⟨_, table3m_edge39⟩
  · exact ⟨_, table3m_edge40⟩
  · exact ⟨_, table3m_edge41⟩
  · exact ⟨_, table3m_edge42⟩
  · exact ⟨_, table3m_edge43⟩
  · exact ⟨_, table3m_edge44⟩
  · exact ⟨_, table3m_edge45⟩
  · exact ⟨_, table3m_edge46⟩
  · exact ⟨_, table3m_edge47⟩

theorem table3m_P : table3m.P = 100000000012 := by decide +kernel
theorem pos3m : ActivePairs.posOK table3m = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rep3m : ActivePairs.repOK table3m 485674784 5726800000 = true := by decide +kernel
set_option maxRecDepth 100000 in
/-- All widths are monotone: `Ω = J = Γ = 0`. -/
theorem side3m : sideOK table3m [] [] [] = true := by decide +kernel

theorem sided3m : IsSided (fun t : Fin table3m.m => (table3m.p t : ℝ)) (ActivePairs.width table3m) (ActivePairs.thr table3m) (corr [] table3m.m) :=
  isSided table3m_ok (ActivePairs.isRepair table3m_ok rep3m pos3m) side3m

/-- The numbers of 056ae section 1 are what the monotone table gives. -/
theorem table_arith {b f m : ℕ} (hb : b ≤ 9) (hf : f ≤ 3) (hfb : f ≤ b)
    (h3 : 2 * 100000000012 + (2 * b - f) * 88546262452 + 2 * (9 - b) * 89418754550 ≤ (2 * 9 - f) * 100000000012 + 2 * m * 485674784 + (f - 1) * 0) :
    table b f ≤ m := by
  interval_cases f <;> interval_cases b <;> simp only [table] <;> omega

/-- **The table of 056ae with the monotone table alone**, for any kind of contacts. -/
theorem net_table {V κ : Type} {x : V → TriangleRules.E} {v : V} {F M : Finset (Finset V)} {Bl : Finset V → V → V → Prop} {K : Finset κ} {a b : κ → V}
    {A B : κ → Finset V → Prop} (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, Exchange.IsBase x t ∧ v ∉ t) (N : Net x v F Bl K a b A B) (h9 : F.card = 9)
    (hM : M ⊆ exceptional x v F Bl) (h3 : M.card ≤ 3) : table (ActivePairs.pairs x v F).card M.card ≤ K.card := by
  have a3 := one_nat hx hF N hM h3 (Er := 0) table3m_ok sided3m (by simp [corr])
  rw [table3m_P, h9] at a3
  exact table_arith (h9 ▸ Finset.card_le_card pairs_sub) h3 (Finset.card_le_card (hM.trans exceptional_sub)) a3

end TwoSidedRepairs
