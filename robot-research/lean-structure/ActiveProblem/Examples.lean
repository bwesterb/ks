import ActiveProblem.Pairs
import ActiveProblem.Control
import CommonMate.Examples

/-!
# Controls, and the link to the interval programs

* `rules_met`, `numbers_needed` (`Control.lean`): all rules without the numbers can be met on a shape of the search of 056bd.
* `no_heights`, `no_form`: a box computed from the supports that the interval search excludes shows that there are no numbers.  This is what the two programs do
  with every terminal graph.
* `ck_pair_sharp`: in the 31 rays of Conway and Kochen the hypothesis of the general inequality (2) is met and (2) is an equality.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate HeightSupports

namespace ActiveProblem

/-! ### The interval tests -/

section
variable {L : Type} {B : Finset (Finset L)} {P : Finset L} {F : SimpleGraph L}

/-- **What the interval programs show.**  `Start`: the starting box contains `[0,0]` at retained pairs, `[0,1]` elsewhere and the support intervals at the
pole; `Refuted`: the box is excluded by the rules with bisections (`HeightSupports.Intervals`).  Then no numbers satisfy the conditions of a form. -/
theorem no_heights {b : Box (Option L × Option L)} (hb : Start (retained B P F) none (lift B) b) (hr : Refuted (rulesOf (retained B P F)) b) :
    ¬∃ d, Heights B P F d := by
  rintro ⟨d, h⟩
  have hO := one_pos
  refine sound h.rules hr fun t => ?_
  obtain ⟨p, q⟩ := t
  by_cases a : (retained B P F).Adj p q
  · obtain ⟨h1, h2⟩ := hb.edge p q a
    unfold Iv.Has
    rw [h.zero p q a, zero_mul]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · have key : ∀ v, ¬(retained B P F).Adj none v → ∀ t ∈ ({(none, v), (v, none)} : Set (Option L × Option L)), (b t).Has (d (none, v)) := fun v hv t ht => by
      obtain ⟨h1, h2⟩ := hb.pole v hv t ht
      obtain ⟨h3, h4⟩ := h.supports v
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right h3 hO.le), le_trans (mul_le_mul_of_nonneg_right h4 hO.le) h2⟩
    by_cases hp : p = none
    · subst hp; exact key q a _ (Or.inl rfl)
    by_cases hq : q = none
    · subst hq; rw [h.symm]; exact key p (fun h' => a h'.symm) _ (Or.inr rfl)
    obtain ⟨h1, h2⟩ := hb.other p q a hp hq
    have h3 : ((b (p, q)).lo : ℝ) ≤ 0 := by exact_mod_cast h1
    have h4 : (One : ℝ) ≤ (b (p, q)).hi := by exact_mod_cast h2
    exact ⟨h3.trans (mul_nonneg (h.rules.low _) hO.le), le_trans (by nlinarith [h.rules.high (p, q)]) h4⟩

theorem no_form [Fintype L] {b : Box (Option L × Option L)} (hb : Start (retained B P F) none (lift B) b) (hr : Refuted (rulesOf (retained B P F)) b) :
    ¬Form B P F := fun h => no_heights hb hr h.numbers

end

/-! ### Inequality (2) in the system of Conway and Kochen -/

section
open CommonMate.Examples
open QuadrantSwitches.Examples (sys good full raysOK sets ob)

/-- All right angles in no base between rays that are active for `o`. -/
def activeExtras {V : Type} [Fintype V] (G : SimpleGraph V) (o : V) : SimpleGraph V where
  Adj a b := Extra G a b ∧ Act G o a ∧ Act G o b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.1.ne rfl⟩

def ckAway (o y : Fin 31) : ℕ := (TC.filter fun t => !(t.1 == o || t.2.1 == o || t.2.2 == o) && (t.1 == y || t.2.1 == y || t.2.2 == y)).length
def ckMul (y : Fin 31) : ℕ := (TC.filter fun t => t.1 == y || t.2.1 == y || t.2.2 == y).length
def ckTog (a b : Fin 31) : Bool := TC.any fun t => (t.1 == a || t.2.1 == a || t.2.2 == a) && (t.1 == b || t.2.1 == b || t.2.2 == b)
def ckAct (o a : Fin 31) : Bool := !(a == o) && !ob LC o a
def ckLoad (o v : Fin 31) : ℕ := ((List.finRange 31).map fun y => if ob LC v y then (if ckTog v y then ckAway o y - 1 else if ckAct o v && ckAct o y then ckAway o y else 0) else 0).sum

lemma sets_eq (y : Fin 31) : ((sets TC).filter fun t => y ∈ t).card = ckMul y := by revert y; decide +kernel
lemma away_eq (o y : Fin 31) : (((sets TC).filter fun t => o ∉ t).filter fun t => y ∈ t).card = ckAway o y := by revert o y; decide +kernel
lemma tog_eq (a b : Fin 31) : (∃ t ∈ sets TC, a ∈ t ∧ b ∈ t) ↔ ckTog a b = true := by revert a b; decide +kernel

/-- **Control for inequality (2)**: Conway and Kochen's 31 rays, seventeen bases, the pole 2, the base `{0, 15, 3}`, `F` = all extra pairs between active rays: the
hypothesis of `load_pair_general` holds and the conclusion is an equality. -/
theorem ck_pair_sharp : ∃ o v h w : Fin 31, {v, h, w} ∈ bases (orthGraph Exchange.Examples.ck) ∧ (orthGraph Exchange.Examples.ck).Adj o h ∧
    Act (orthGraph Exchange.Examples.ck) o v ∧
    mul (orthGraph Exchange.Examples.ck) v + loadF (orthGraph Exchange.Examples.ck) o (activeExtras (orthGraph Exchange.Examples.ck) o) v +
      mul (orthGraph Exchange.Examples.ck) o + 4 = (bases (orthGraph Exchange.Examples.ck)).card + 1 ∧
    loadF (orthGraph Exchange.Examples.ck) o (activeExtras (orthGraph Exchange.Examples.ck) o) w =
      mul (orthGraph Exchange.Examples.ck) v + mulAway (orthGraph Exchange.Examples.ck) o h := by
  obtain ⟨g, f, r⟩ := okC
  rw [← ck_eq]
  have m : ∀ y, mul (orthGraph (sys LC : Fin 31 → E)) y = ckMul y := fun y => by rw [mul_eq LC TC g f, ← sets_eq]
  have ma : ∀ o y, mulAway (orthGraph (sys LC : Fin 31 → E)) o y = ckAway o y := fun o y => by
    unfold mulAway HeightSupports.away
    rw [bases_eq LC TC g f, ← away_eq]; congr!
  have tg : ∀ a b, Together (orthGraph (sys LC : Fin 31 → E)) a b ↔ ckTog a b = true := fun a b => (together LC TC g f).trans (tog_eq a b)
  have ac : ∀ o a, Act (orthGraph (sys LC : Fin 31 → E)) o a ↔ ckAct o a = true := fun o a => by rw [act LC r]; unfold ckAct; simp
  have ld : ∀ o v, loadF (orthGraph (sys LC : Fin 31 → E)) o (activeExtras (orthGraph (sys LC : Fin 31 → E)) o) v = ckLoad o v := fun o v => by
    unfold loadF ckLoad
    rw [Finset.sum_filter, ← List.ofFn_eq_map, List.sum_ofFn]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases a1 : ob LC v y = true
    · have a2 := (CommonMate.Examples.adj LC r).2 a1
      rw [ite_eq_left a1, ite_eq_left a2, ma]
      by_cases t1 : ckTog v y = true
      · rw [ite_eq_left t1, ite_eq_left ((tg v y).2 t1)]
      · rw [ite_eq_right t1, ite_eq_right (fun h => t1 ((tg v y).1 h))]
        have : (activeExtras (orthGraph (sys LC : Fin 31 → E)) o).Adj v y ↔ (ckAct o v && ckAct o y) = true := by
          rw [Bool.and_eq_true, ← ac, ← ac]
          exact ⟨fun h => h.2, fun h => ⟨⟨a2, fun h => t1 ((tg v y).1 h)⟩, h⟩⟩
        simp only [this]
    · rw [ite_eq_right a1, ite_eq_right (fun h => a1 ((CommonMate.Examples.adj LC r).1 h))]
  refine ⟨2, 0, 15, 3, ?_, (CommonMate.Examples.adj LC r).2 (by decide +kernel), (ac 2 0).2 (by decide +kernel), ?_, ?_⟩
  · rw [bases_eq LC TC g f]; decide +kernel
  · rw [m, m, ld, bases_eq LC TC g f]; decide +kernel
  · rw [ld, m, ma]; decide +kernel

end
end ActiveProblem
