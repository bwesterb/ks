import SplitSlots.Main
import TwoAverages.Represent

/-!
# Comparison with math-model 045, section 1

The case without a prescribed ray (`D = ∅`, a finite list of different sets) is `TwoAverages.Representatives`, proved before in `TwoAverages`
in another way.  Here it follows from `split`.
-/

namespace SplitSlots

/-- **045, section 1, from 056al, section 1.** -/
theorem representatives : TwoAverages.Representatives := by
  intro V G T hT hs odd
  have odd' : NoOddRing (elig (fun A : {A // A ∈ T} => A.1) ∅) := by
    intro k k1 ho c r h
    refine odd k k1 ho (fun i => (c i).1) r (fun i j e => h.contexts ?_) h.rays (fun i => (c i).2) fun i => ⟨(h.mem i).1.1, (h.mem i).2.1⟩
    have e' : (c i).1 = (c j).1 := e
    simp only [elig, e']
  have main := split (G := G) (T := fun A : {A // A ∈ T} => A.1) (D := ∅) (fun A => (hT A.1 A.2).2) (fun A => hs A.1 A.2) odd'
  constructor
  · intro unc f hf
    by_contra hn
    push Not at hn
    obtain ⟨S, S1, -, S3⟩ := main.2 ⟨f, fun A => ⟨hf A, id⟩, hn⟩
    obtain ⟨t, ht, h⟩ := unc S S1
    obtain ⟨a, ha, -⟩ := S3 ⟨t, ht⟩
    exact h a ha.1 ha.2
  · intro no c hc
    by_contra hn
    push Not at hn
    choose f h1 h2 using hn
    obtain ⟨A, B, -, adj⟩ := no (fun A => f A.1 A.2) fun A => h1 A.1 A.2
    exact hc _ (h2 A.1 A.2) _ (h2 B.1 B.2) adj

end SplitSlots
