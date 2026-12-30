import EqualProducts.Symm
import EqualProducts.Search
/-! The search and the 24 signed permutations together: every minimal system in coordinates contains a copy. -/
namespace EqualProducts

/-- No signed permutation of the system has all rays of a block of `X`. -/
def Ex (X : Nat) {W : Type} (y : W → R3) : Prop := ∀ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) →
  ∀ b, bit X b = true → ¬Full b (rays fun w => act σ ε (y w))

theorem lt440 {b : Nat} (h : bit m440 b = true) : b < 440 := by
  by_contra q
  have k : m440 < 2 ^ b := lt_of_lt_of_le (by decide +kernel : m440 < 2 ^ 440) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [bit_iff, Nat.testBit_lt_two_pow k] at h; cases h

theorem step {X X' r : Nat} (hc : Ref (clo r) X) (hr : r < 440) (ho : orbitOK X X' r = true) (hX : sub X' m440 = true)
    {W : Type} [Fintype W] {y : W → R3} (c : Conf y) (H : Ex X y) (no : ¬Has y) : Ex X' y := by
  intro σ ε he b hb hf
  by_cases h0 : bit X b = true
  · exact H σ ε he b h0 hf
  obtain ⟨t, ht, e⟩ := orbit_sound ho (lt440 (sub_iff.1 hX b hb)) hb h0
  have c1 := act_conf (σ := σ) he c
  have hd : ∀ i, sgn (ng (tf t) (tg t) i) = 1 ∨ sgn (ng (tf t) (tg t) i) = -1 := fun i => sgn_or _
  have c2 := act_conf (σ := pm (tp t)) hd c1
  have fr : Full r (rays fun w => act (pm (tp t)) (fun i => sgn (ng (tf t) (tg t) i)) (act σ ε (y w))) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := e z hz
    obtain ⟨w, g⟩ := mem_rays.1 (hf x hx)
    exact mem_rays.2 ⟨w, g.mv ht⟩
  obtain ⟨k, hk, h⟩ := hc _ c2.good (clo_sound c2.good hr fr) (by
    intro b hb
    simp only [act_act]
    refine H _ _ (fun i => ?_) b hb
    rcases hd i with h | h <;> rcases he (pm (tp t) i) with h' | h' <;> simp only [h, h'] <;> norm_num)
  exact no (has_back he (has_back hd (has_of_copy hk h)))

theorem conf_has {W : Type} [Fintype W] {y : W → R3} (c : Conf y) : Has y := by
  by_contra no
  have H0 : Ex orbX0 y := fun _ _ _ b hb => absurd hb not_bit_zero
  have H1 : Ex orbX1 y := step (r := 199) case0 (by norm_num) (by decide +kernel) (by decide +kernel) c H0 no
  have H2 : Ex orbX2 y := step (r := 58) case1 (by norm_num) (by decide +kernel) (by decide +kernel) c H1 no
  have H3 : Ex orbX3 y := step (r := 253) case2 (by norm_num) (by decide +kernel) (by decide +kernel) c H2 no
  have H4 : Ex orbX4 y := step (r := 145) case3 (by norm_num) (by decide +kernel) (by decide +kernel) c H3 no
  have e : (fun w => act (Equiv.refl _) (fun _ => 1) (y w)) = y := by
    funext w i; show 1 * y w i = _; ring
  have := H4 (Equiv.refl _) (fun _ => 1) (fun _ => .inl rfl)
  rw [e] at this
  obtain ⟨k, hk, h⟩ := case4 _ c.good (fun i hi => absurd hi not_bit_zero) this
  exact no (has_of_copy hk h)

end EqualProducts
