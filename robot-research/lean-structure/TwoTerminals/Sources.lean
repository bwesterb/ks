import TwoTerminals.Dag
import TwoTerminals.Gen

/-!
# Patterns with sources (027g, "Sources"): the check

`Src`: why a pattern with a choice of sources (bit `k` of `S` for pair `k`) is impossible: all sources equal; two pairs with a common ray and
the same source; a certificate, after renumbering the places by `g` and, for `sw = 1`, interchange of the prescribed rays.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open SevenApart (nn nn_norm nn_orth)

namespace TwoTerminals

theorem swp_swp (s : ℕ) {q : ℕ} (hq : q < 2) : swp s (swp s q) = q ∧ swp s q < 2 := by
  unfold swp
  cases Nat.beq s 0 <;> interval_cases q <;> decide

inductive Src where
  | const
  | clash (p q : ℕ)
  | cert (e sw g : ℕ)

def bit (S k : ℕ) : ℕ := S / 2 ^ k % 2

/-- The configuration `c` of the certificate is the state `(np, r, m)` with the sources `s`; vertex `v` is at the place `sv v`. -/
def fits (np r m : ℕ) (sv : List ℕ) (s : ℕ → ℕ) (c : Cfg) : Bool :=
  allN (fun v => Nat.blt (sv.getD v 0) 15) c.n &&
  (c.full.all fun t => (List.range 5).any fun b => Nat.beq (dig r (sv.getD t.1 0)) (dig r (3 * b)) && Nat.beq (dig r (sv.getD t.2.1 0)) (dig r (3 * b + 1)) &&
    Nat.beq (dig r (sv.getD t.2.2 0)) (dig r (3 * b + 2))) &&
  (c.pair.all fun t => (List.range np).any fun b => Nat.beq (s b) t.1 && Nat.beq (dig r (sv.getD t.2.1 0)) (dig r (3 * b)) &&
    Nat.beq (dig r (sv.getD t.2.2 0)) (dig r (3 * b + 1))) &&
  (c.edge.all fun t => adj m (dig r (sv.getD t.1 0)) (dig r (sv.getD t.2 0))) && c.zero.isEmpty &&
  (c.full.all fun t => Nat.blt (sv.getD t.1 0) 15 && Nat.blt (sv.getD t.2.1 0) 15 && Nat.blt (sv.getD t.2.2 0) 15) &&
  (c.pair.all fun t => Nat.blt (sv.getD t.2.1 0) 15 && Nat.blt (sv.getD t.2.2 0) 15) &&
  (c.edge.all fun t => Nat.blt (sv.getD t.1 0) 15 && Nat.blt (sv.getD t.2 0) 15)

def srcOK (cs : List (Cfg × Cert)) (np r m : ℕ) (sv : List ℕ) (S : ℕ) : Src → Bool
  | .const => allN (fun k => Nat.beq (bit S k) (bit S 0)) np
  | .clash p q => Nat.blt p (3 * np) && Nat.blt q (3 * np) && Nat.blt (p % 3) 2 && Nat.blt (q % 3) 2 && !Nat.beq (p / 3) (q / 3) &&
      Nat.beq (dig r p) (dig r q) && Nat.beq (bit S (p / 3)) (bit S (q / 3))
  | .cert e sw g => homS np r m r m g && match cs[e]? with
      | some c => fits np r m sv (fun k => swp sw (bit S (dig g (3 * k) / 3))) c.1
      | none => false

variable {V : Type} {x : V → E}

theorem holds_places {np r m : ℕ} {A : Set V} {P : ℕ → V} (F : Five (orthGraph x) A np P) (hF : Facts (orthGraph x) r m P) (hx : IsRays x) :
    (∀ b < 5, Base (nn (x (P (3 * b)))) (nn (x (P (3 * b + 1)))) (nn (x (P (3 * b + 2))))) ∧
      (∀ p < 15, ∀ q < 15, dig r p = dig r q → P p = P q) := by
  refine ⟨fun b hb => ?_, fun p hp q hq e => by rw [(hF.eq p hp).2, e, ← (hF.eq q hq).2]⟩
  have o := fun p q hp hq h1 h2 => nn_orth (F.tri p hp q hq h1 h2).2
  exact ⟨nn_norm (hx.ne_zero _), nn_norm (hx.ne_zero _), nn_norm (hx.ne_zero _), o _ _ (by omega) (by omega) (by omega) (by omega),
    o _ _ (by omega) (by omega) (by omega) (by omega), o _ _ (by omega) (by omega) (by omega) (by omega)⟩

/-- The configuration of a certificate from a state with sources. -/
theorem fits_sat {np r m : ℕ} {A : Set V} {P : ℕ → V} (F : Five (orthGraph x) A np P) (hF : Facts (orthGraph x) r m P) (hx : IsRays x)
    (hnp : np ≤ 5) {sv : List ℕ} {s : ℕ → ℕ} {c : Cfg} (h : fits np r m sv s c = true) {u : ℕ → E} (u0 : ‖u 0‖ = 1) (u1 : ‖u 1‖ = 1)
    (hs : ∀ k < np, ⟪u (s k), nn (x (P (3 * k + 2)))⟫_ℝ = 0) : Sat c (fun v => nn (x (P (sv.getD v 0)))) u := by
  obtain ⟨B, eq⟩ := holds_places F hF hx
  have lt : ∀ {a b : ℕ}, Nat.blt a b = true → a < b := fun h => Eq.mp Nat.blt_eq h
  simp only [fits, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, Nat.beq_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨u0, u1, fun j _ => nn_norm (hx.ne_zero _), fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨b, hb, ⟨e1, e2⟩, e3⟩ := h1 t ht
    obtain ⟨⟨l1, l2⟩, l3⟩ := h5 t ht
    have := B b hb
    rwa [eq _ (lt l1) _ (by omega) e1, eq _ (lt l2) _ (by omega) e2, eq _ (lt l3) _ (by omega) e3]
  · obtain ⟨b, hb, ⟨e1, e2⟩, e3⟩ := h2 t ht
    obtain ⟨l1, l2⟩ := h6 t ht
    have := B b (by omega)
    rw [eq _ (lt l1) _ (by omega) e2, eq _ (lt l2) _ (by omega) e3, ← e1]
    exact ⟨_, this, hs b hb⟩
  · obtain ⟨l1, l2⟩ := h7 t ht
    exact nn_orth (hF.at (lt l1) (lt l2) (h3 t ht)).2
  · rw [h4] at ht; simp at ht

/-- **One pattern with one choice of sources.**  No independent set of available rays meets the five bases; then `x·y < B / 10⁹`. -/
theorem srcOK_sound {np r m : ℕ} {A : Set V} {P : ℕ → V} (F : Five (orthGraph x) A np P) (hF : Facts (orthGraph x) r m P) (hx : IsRays x)
    (hnp : np ≤ 5) {cs : List (Cfg × Cert)} {B : ℤ} (hcs : ∀ c ∈ cs, c.2.ok c.1 B = true) {sv : List ℕ} {S : ℕ} {e : Src}
    (h : srcOK cs np r m sv S e = true) {u : ℕ → E} (u0 : ‖u 0‖ = 1) (u1 : ‖u 1‖ = 1)
    (hs : ∀ k < np, ⟪u (bit S k), nn (x (P (3 * k + 2)))⟫_ℝ = 0)
    (hconst : ∀ s < 2, ¬∀ k < np, ⟪u s, nn (x (P (3 * k + 2)))⟫_ℝ = 0)
    (hclash : ∀ s < 2, ∀ i < np, ∀ j < np, i ≠ j → ∀ p < 15, ∀ q < 15, p / 3 = i → q / 3 = j → p % 3 < 2 → q % 3 < 2 → P p = P q →
      ⟪u s, nn (x (P (3 * i + 2)))⟫_ℝ = 0 → ⟪u s, nn (x (P (3 * j + 2)))⟫_ℝ = 0 → False) :
    ⟪u 0, u 1⟫_ℝ < B / 1000000000 := by
  have lt : ∀ {a b : ℕ}, Nat.blt a b = true → a < b := fun h => Eq.mp Nat.blt_eq h
  have b2 : ∀ k, bit S k < 2 := fun k => Nat.mod_lt _ (by norm_num)
  cases e with
  | const =>
    have := allN_sound h
    exact absurd (fun k hk => by rw [← Eq.mp Nat.beq_eq (this k hk)]; exact hs k hk) (hconst (bit S 0) (b2 0))
  | clash p q =>
    simp only [srcOK, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    have h1 := lt h1
    have h2 := lt h2
    have h5 : p / 3 ≠ q / 3 := fun e => by rw [Eq.mpr Nat.beq_eq e] at h5; exact Bool.noConfusion h5
    exact (hclash (bit S (p / 3)) (b2 _) (p / 3) (by omega) (q / 3) (by omega) h5 p (by omega) q (by omega) rfl rfl (lt h3) (lt h4)
      ((holds_places F hF hx).2 p (by omega) q (by omega) h6) (hs _ (by omega)) (by rw [h7]; exact hs _ (by omega))).elim
  | cert e sw g =>
    simp only [srcOK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · rename_i c hc
      obtain ⟨R, k1, k2⟩ := homS_sound h1 hF
      have F' := F.ren R k1
      set σ : ℕ := sw
      have su : ∀ q < 2, swp σ (swp σ q) = q ∧ swp σ q < 2 := fun q hq => swp_swp σ hq
      have := (fits_sat (u := fun q => u (swp σ q)) F' k2 hx hnp h2 (by have := (su 0 (by norm_num)).2; unfold swp; cases Nat.beq σ 0 <;> assumption)
        (by unfold swp; cases Nat.beq σ 0 <;> assumption) fun k hk => by
          rw [(su _ (b2 _)).1]
          have t : isUn np (3 * k + 2) = true := by
            rw [isUn, Bool.and_eq_true]
            exact ⟨Eq.mpr Nat.blt_eq (by omega), Eq.mpr Nat.beq_eq (by omega)⟩
          rw [k1 _ (by omega), isUn, Bool.and_eq_true] at t
          have t1 := lt t.1
          have t2 := Eq.mp Nat.beq_eq t.2
          have bl := (R.block (3 * k) (by omega) (3 * k + 2) (by omega)).1 (by omega)
          rw [bl]
          have := hs _ t1
          rwa [show 3 * (dig g (3 * k + 2) / 3) + 2 = dig g (3 * k + 2) by omega] at this)
      have := Cert.sound this (hcs c (List.mem_of_getElem? hc))
      rwa [inner_swp] at this
    · exact absurd h2 (by simp)

end TwoTerminals
