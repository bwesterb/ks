import TwoCycles.Graph
import FrameRings.Rings

/-!
# Simple cycles in the graph of rays and frames are simple rings (060l, section 1)

The gain of the cycle is minus the shift of the slots after one turn of the ring, so exactly the unbalanced cycles move all three axes.
-/

open SimpleGraph FrameRings

namespace TwoCycles

section walks
variable {W K : Type*} [AddCommGroup K] {H : SimpleGraph W} {γ : W → W → K} {a b : W}

theorem mem_edges_getVert {e : Sym2 W} : ∀ {a b : W} (p : H.Walk a b), e ∈ p.edges ↔ ∃ i < p.length, e = s(p.getVert i, p.getVert (i + 1))
  | _, _, .nil => by simp
  | _, _, .cons h p => by
    rw [Walk.edges_cons, List.mem_cons, mem_edges_getVert p]
    constructor
    · rintro (h1 | ⟨i, hi, h1⟩)
      · exact ⟨0, by simp, by simpa using h1⟩
      · exact ⟨i + 1, by simpa using hi, by simpa using h1⟩
    · rintro ⟨i, hi, h1⟩
      rcases i with _ | i
      · left; simpa using h1
      · right; exact ⟨i, by simpa using hi, by simpa using h1⟩

theorem gain_eq_sum : ∀ {a b : W} (p : H.Walk a b), gain γ p = ∑ i ∈ Finset.range p.length, γ (p.getVert i) (p.getVert (i + 1))
  | _, _, .nil => by simp [gain]
  | _, _, .cons h p => by rw [gain, gain_eq_sum p, Walk.length_cons, Finset.sum_range_succ', add_comm]; simp

end walks

variable {V : Type} {G : SimpleGraph V} {L : Slots G}

/-- Shifts, one after the other, add. -/
theorem around_shift (F : ℕ → FrameRings.Frame G) (v : ℕ → V) (n : ℕ) (i : Fin 3) :
    around (fun k => shift L (v k) (F k) (F (k + 1))) n i = i + ∑ k ∈ Finset.range n, (L.place (F (k + 1)) (v k) - L.place (F k) (v k)) := by
  induction n with
  | zero => simp [around]
  | succ n ih => rw [around, Equiv.Perm.mul_apply, ih, Finset.sum_range_succ, ← add_assoc]; rfl

/-- **Once around a ring every slot moves by the same amount**: all three axes are moved if it is not 0, none if it is 0. -/
theorem movesAll_shift (F : ℕ → FrameRings.Frame G) (v : ℕ → V) (n : ℕ) :
    MovesAll (around (fun k => shift L (v k) (F k) (F (k + 1))) n) ↔ ∑ k ∈ Finset.range n, (L.place (F (k + 1)) (v k) - L.place (F k) (v k)) ≠ 0 := by
  unfold MovesAll
  simp only [around_shift, ne_eq, add_eq_left, forall_const]

/-- **From a simple cycle with nonzero gain to a coherent ring** through the same rays and frames. -/
theorem ring_of_gain {a : V ⊕ FrameRings.Frame G} {c : (rayFrameGraph G).Walk a a} (hc : c.IsCycle) (hg : gain (slotGain L) c ≠ 0) :
    ∃ n F v, IsCoherentRing L n F v ∧ ∀ w F', s(.inl w, .inr F') ∈ c.edges ↔ (w, F') ∈ incidences n F v := by
  classical
  obtain ⟨F₀, c', hc', hg', he⟩ : ∃ (F₀ : FrameRings.Frame G) (c' : (rayFrameGraph G).Walk (.inr F₀) (.inr F₀)), c'.IsCycle ∧
      gain (slotGain L) c' ≠ 0 ∧ ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := by
    obtain ⟨F₀, hF⟩ : ∃ F₀ : FrameRings.Frame G, .inr F₀ ∈ c.support := by
      rcases a with v | F
      · cases c with
        | nil => exact absurd rfl hc.ne_nil
        | @cons _ w _ h r =>
          rcases w with w | F
          · exact h.elim
          · exact ⟨F, by simp⟩
      · exact ⟨F, by simp⟩
    exact ⟨F₀, c.rotate _ hF, hc.rotate hF, by rwa [gain_rotate], fun e => (c.rotate_edges _ hF).mem_iff⟩
  simp only [← he]
  clear he hg hc c
  have alt := alternate c'
  simp only [Sum.isRight_inr, Bool.not_true] at alt
  have even : c'.length % 2 = 0 := by
    have := alt c'.length le_rfl
    rw [Walk.getVert_length] at this
    by_contra h
    simp [h] at this
  obtain ⟨n, hn⟩ : ∃ n, c'.length = 2 * n := ⟨c'.length / 2, by omega⟩
  have hF : ∀ k, ∃ F, c'.getVert (2 * k) = .inr F := by
    intro k
    by_cases hk : 2 * k ≤ c'.length
    · have := alt _ hk
      rw [ite_eq_left (by omega)] at this
      exact Sum.isRight_iff.1 this
    · exact ⟨F₀, c'.getVert_of_length_le (by omega)⟩
  obtain ⟨a, -⟩ := Finset.card_pos.1 (by have := F₀.two_le; omega : 0 < F₀.1.card)
  have hv : ∀ k, ∃ v, k < n → c'.getVert (2 * k + 1) = .inl v := by
    intro k
    by_cases hk : k < n
    · have := alt (2 * k + 1) (by omega)
      rw [ite_eq_right (by omega)] at this
      rcases e : c'.getVert (2 * k + 1) with v | F
      · exact ⟨v, fun _ => rfl⟩
      · rw [e] at this; simp at this
    · exact ⟨a, fun h => absurd h hk⟩
  choose F hF using hF
  choose v hv using hv
  have a1 : ∀ k < n, v k ∈ F k := fun k hk => by
    have := c'.adj_getVert_succ (i := 2 * k) (by omega)
    rwa [hF k, hv k hk] at this
  have a2 : ∀ k < n, v k ∈ F (k + 1) := fun k hk => by
    have := c'.adj_getVert_succ (i := 2 * k + 1) (by omega)
    rwa [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hF (k + 1), hv k hk] at this
  have hsum : ∀ m ≤ n, ∑ i ∈ Finset.range (2 * m), slotGain L (c'.getVert i) (c'.getVert (i + 1)) =
      -∑ k ∈ Finset.range m, (slotGain L (.inr (F (k + 1))) (.inl (v k)) - slotGain L (.inr (F k)) (.inl (v k))) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have e : slotGain L (.inl (v m)) (.inr (F (m + 1))) = -slotGain L (.inr (F (m + 1))) (.inl (v m)) := rfl
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ,
        show 2 * m + 1 + 1 = 2 * (m + 1) by ring, hF, hF, hv m (by omega), e]
      ring
  refine ⟨n, F, v, ⟨⟨?_, fun k hk l hl e => ?_, fun k hk => ⟨a1 k hk, a2 k hk⟩, fun k hk => ?_, ?_⟩, fun k hk l hl e => ?_⟩, fun w F' => ?_⟩
  · have h1 := hF n
    have h2 := hF 0
    rw [← hn, Walk.getVert_length] at h1
    rw [Nat.mul_zero, Walk.getVert_zero] at h2
    exact Sum.inr_injective (h1.symm.trans h2)
  · have := hc'.getVert_injOn' (x₁ := 2 * k) (x₂ := 2 * l) (by show 2 * k ≤ _; omega) (by show 2 * l ≤ _; omega)
      (by rw [hF, hF, e])
    omega
  · show L.place (F k) (v k) + (L.place (F (k + 1)) (v k) - L.place (F k) (v k)) = _
    abel
  · rw [movesAll_shift]
    intro h0
    apply hg'
    rw [gain_eq_sum, hn, hsum n le_rfl]
    have h1 : ∑ k ∈ Finset.range n, (slotGain L (.inr (F (k + 1))) (.inl (v k)) - slotGain L (.inr (F k)) (.inl (v k))) = 0 := h0
    rw [h1, neg_zero]
  · have := hc'.getVert_injOn' (x₁ := 2 * k + 1) (x₂ := 2 * l + 1) (by show 2 * k + 1 ≤ _; omega)
      (by show 2 * l + 1 ≤ _; omega) (by rw [hv k hk, hv l hl, e])
    omega
  · rw [mem_edges_getVert]
    constructor
    · rintro ⟨i, hi, e⟩
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [hF, hv k (by omega)] at e
        rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · simp at e1
        · exact ⟨k, by omega, Or.inl (by rw [Sum.inl_injective e1, Sum.inr_injective e2])⟩
      · rw [hv k (by omega), show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hF] at e
        rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact ⟨k, by omega, Or.inr (by rw [Sum.inl_injective e1, Sum.inr_injective e2])⟩
        · simp at e1
    · rintro ⟨k, hk, e | e⟩ <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
      · exact ⟨2 * k, by omega, by rw [hF, hv k hk]; exact Sym2.eq_swap⟩
      · exact ⟨2 * k + 1, by omega, by rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hF, hv k hk]⟩

end TwoCycles
