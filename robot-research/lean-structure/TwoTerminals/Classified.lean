import TwoTerminals.Patterns
import TwoTerminals.Data.Nodes0
import TwoTerminals.Data.Nodes1
import TwoTerminals.Data.Nodes2
import TwoTerminals.Data.Nodes3
import TwoTerminals.Data.Nodes4
import TwoTerminals.Data.Nodes5
import TwoTerminals.Data.Nodes6
import TwoTerminals.Data.Nodes7
import TwoTerminals.Data.Nodes8
import TwoTerminals.Data.Nodes9

/-!
# The classification, by the kernel
-/

open SevenApart (NoSquare)

namespace TwoTerminals

/-- State `i` says nothing but the five triangles. -/
def rootOK (np i : ℕ) : Bool := match states.get i with
  | (np', r, m) => Nat.beq np' np && allN (fun p => Nat.beq (dig r p) p) 15 &&
      allN (fun a => allN (fun b => !adj m a b || (Nat.beq (a / 3) (b / 3) && !Nat.beq a b)) 15) 15

def roots : List ℕ := [170, 550, 1420, 2904, 3699, 3862]

theorem roots_ok : allN (fun np => rootOK np (roots.getD np 0) && Nat.blt (roots.getD np 0) 3863) 6 = true := by decide +kernel

section
variable {W : Type} {G : SimpleGraph W} {A : Set W}

/-- The first 24 states are the patterns themselves. -/
theorem known_24 : ∀ l < 24, ∀ P : ℕ → W, Holds G A states l P → Concl G A states (states.get l).1 P := fun l hl _ h =>
  Or.inr ⟨l, hl, rfl, id, ⟨fun _ h => h, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ h => h⟩, h⟩

theorem known_424 : ∀ l < 424, ∀ P : ℕ → W, Holds G A states l P → Concl G A states (states.get l).1 P := by
  have h := @known_24 W G A
  replace h := nodesOK_sound nd0_0_ok h
  rw [show nd0_0.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd0_1_ok h
  rw [show nd0_1.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd0_2_ok h
  rw [show nd0_2.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd0_3_ok h
  rw [show nd0_3.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd0_4_ok h
  rw [show nd0_4.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd0_5_ok h
  rw [show nd0_5.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd0_6_ok h
  rw [show nd0_6.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd0_7_ok h
  rw [show nd0_7.length = 50 from by decide +kernel] at h
  exact h

theorem known_824 : ∀ l < 824, ∀ P : ℕ → W, Holds G A states l P → Concl G A states (states.get l).1 P := by
  have h := @known_424 W G A
  replace h := nodesOK_sound nd1_0_ok h
  rw [show nd1_0.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd1_1_ok h
  rw [show nd1_1.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd1_2_ok h
  rw [show nd1_2.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd1_3_ok h
  rw [show nd1_3.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd1_4_ok h
  rw [show nd1_4.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd1_5_ok h
  rw [show nd1_5.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd1_6_ok h
  rw [show nd1_6.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd1_7_ok h
  rw [show nd1_7.length = 50 from by decide +kernel] at h
  exact h

theorem known_1224 : ∀ l < 1224, ∀ P : ℕ → W, Holds G A states l P → Concl G A states (states.get l).1 P := by
  have h := @known_824 W G A
  replace h := nodesOK_sound nd2_0_ok h
  rw [show nd2_0.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd2_1_ok h
  rw [show nd2_1.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd2_2_ok h
  rw [show nd2_2.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd2_3_ok h
  rw [show nd2_3.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd2_4_ok h
  rw [show nd2_4.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd2_5_ok h
  rw [show nd2_5.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd2_6_ok h
  rw [show nd2_6.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd2_7_ok h
  rw [show nd2_7.length = 50 from by decide +kernel] at h
  exact h

theorem known_1624 : ∀ l < 1624, ∀ P : ℕ → W, Holds G A states l P → Concl G A states (states.get l).1 P := by
  have h := @known_1224 W G A
  replace h := nodesOK_sound nd3_0_ok h
  rw [show nd3_0.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd3_1_ok h
  rw [show nd3_1.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd3_2_ok h
  rw [show nd3_2.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd3_3_ok h
  rw [show nd3_3.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd3_4_ok h
  rw [show nd3_4.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd3_5_ok h
  rw [show nd3_5.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd3_6_ok h
  rw [show nd3_6.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd3_7_ok h
  rw [show nd3_7.length = 50 from by decide +kernel] at h
  exact h

theorem known_2024 : ∀ l < 2024, ∀ P : ℕ → W, Holds G A states l P → Concl G A states (states.get l).1 P := by
  have h := @known_1624 W G A
  replace h := nodesOK_sound nd4_0_ok h
  rw [show nd4_0.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd4_1_ok h
  rw [show nd4_1.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd4_2_ok h
  rw [show nd4_2.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd4_3_ok h
  rw [show nd4_3.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd4_4_ok h
  rw [show nd4_4.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd4_5_ok h
  rw [show nd4_5.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd4_6_ok h
  rw [show nd4_6.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd4_7_ok h
  rw [show nd4_7.length = 50 from by decide +kernel] at h
  exact h

theorem known_2424 : ∀ l < 2424, ∀ P : ℕ → W, Holds G A states l P → Concl G A states (states.get l).1 P := by
  have h := @known_2024 W G A
  replace h := nodesOK_sound nd5_0_ok h
  rw [show nd5_0.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd5_1_ok h
  rw [show nd5_1.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd5_2_ok h
  rw [show nd5_2.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd5_3_ok h
  rw [show nd5_3.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd5_4_ok h
  rw [show nd5_4.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd5_5_ok h
  rw [show nd5_5.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd5_6_ok h
  rw [show nd5_6.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd5_7_ok h
  rw [show nd5_7.length = 50 from by decide +kernel] at h
  exact h

theorem known_2824 : ∀ l < 2824, ∀ P : ℕ → W, Holds G A states l P → Concl G A states (states.get l).1 P := by
  have h := @known_2424 W G A
  replace h := nodesOK_sound nd6_0_ok h
  rw [show nd6_0.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd6_1_ok h
  rw [show nd6_1.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd6_2_ok h
  rw [show nd6_2.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd6_3_ok h
  rw [show nd6_3.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd6_4_ok h
  rw [show nd6_4.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd6_5_ok h
  rw [show nd6_5.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd6_6_ok h
  rw [show nd6_6.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd6_7_ok h
  rw [show nd6_7.length = 50 from by decide +kernel] at h
  exact h

theorem known_3224 : ∀ l < 3224, ∀ P : ℕ → W, Holds G A states l P → Concl G A states (states.get l).1 P := by
  have h := @known_2824 W G A
  replace h := nodesOK_sound nd7_0_ok h
  rw [show nd7_0.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd7_1_ok h
  rw [show nd7_1.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd7_2_ok h
  rw [show nd7_2.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd7_3_ok h
  rw [show nd7_3.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd7_4_ok h
  rw [show nd7_4.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd7_5_ok h
  rw [show nd7_5.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd7_6_ok h
  rw [show nd7_6.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd7_7_ok h
  rw [show nd7_7.length = 50 from by decide +kernel] at h
  exact h

theorem known_3624 : ∀ l < 3624, ∀ P : ℕ → W, Holds G A states l P → Concl G A states (states.get l).1 P := by
  have h := @known_3224 W G A
  replace h := nodesOK_sound nd8_0_ok h
  rw [show nd8_0.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd8_1_ok h
  rw [show nd8_1.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd8_2_ok h
  rw [show nd8_2.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd8_3_ok h
  rw [show nd8_3.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd8_4_ok h
  rw [show nd8_4.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd8_5_ok h
  rw [show nd8_5.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd8_6_ok h
  rw [show nd8_6.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd8_7_ok h
  rw [show nd8_7.length = 50 from by decide +kernel] at h
  exact h

theorem known_3863 : ∀ l < 3863, ∀ P : ℕ → W, Holds G A states l P → Concl G A states (states.get l).1 P := by
  have h := @known_3624 W G A
  replace h := nodesOK_sound nd9_0_ok h
  rw [show nd9_0.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd9_1_ok h
  rw [show nd9_1.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd9_2_ok h
  rw [show nd9_2.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd9_3_ok h
  rw [show nd9_3.length = 50 from by decide +kernel] at h
  replace h := nodesOK_sound nd9_4_ok h
  rw [show nd9_4.length = 39 from by decide +kernel] at h
  exact h

end

/-- **The classification of 027g.** -/
theorem classification : Classification := by
  intro W G A np P hn F
  have k := allN_sound roots_ok np (by omega)
  rw [Bool.and_eq_true] at k
  obtain ⟨k1, k2⟩ := k
  unfold rootOK at k1
  simp only [Bool.and_eq_true, Nat.beq_eq] at k1
  obtain ⟨⟨h1, h2⟩, h3⟩ := k1
  have := known_3863 _ (Eq.mp Nat.blt_eq k2) P ⟨by rw [h1]; exact F, fun p hp => ?_, fun a ha b hb h => ?_⟩
  · rwa [h1] at this
  · have : dig (states.get (roots.getD np 0)).2.1 p = p := Eq.mp Nat.beq_eq (allN_sound h2 p hp)
    rw [this]; exact ⟨hp, rfl⟩
  · have := allN_sound (allN_sound h3 a ha) b hb
    rw [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact F.tri a ha b hb (Eq.mp Nat.beq_eq this.1) fun e => by rw [Eq.mpr Nat.beq_eq e] at this; exact Bool.noConfusion this.2

end TwoTerminals
