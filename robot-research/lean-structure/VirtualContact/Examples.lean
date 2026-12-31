import VirtualContact.Main

/-!
# Controls

* `ten_exist`: 18 integer vectors with exactly ten bases, so the setting of both assertions (rays, all bases, exactly ten) can be met; they contain two rays
  with `|cos| = 1/6`.
* `needs_forced`: both assertions are false without the assumption that the two rays are forced.
* `needs_two`: `a ≠ b` in `ForcedPair` cannot be used for more: a ray has `|cos| = 1` with itself.
* No ten bases are known that force two rays to 1 at `|cos| ≤ 1/3` (the later text 057j says that there are none if all bases count), so no example can show that
  all hypotheses can be met together.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace VirtualContact.Examples

/-- The vectors (found by `num/example.py`). -/
def M : Fin 18 → Fin 3 → ℤ := ![![0, 0, 1], ![0, 1, -1], ![0, 1, 0], ![0, 1, 1], ![1, -2, 0], ![1, -2, 1], ![1, -1, 0], ![1, 0, -1], ![1, 0, 0], ![1, 0, 1],
  ![1, 1, -2], ![1, 1, -1], ![1, 1, 0], ![1, 1, 1], ![1, 1, 2], ![2, -1, -1], ![2, -1, 1], ![2, 1, 0]]

noncomputable def y (a : Fin 18) : E := WithLp.toLp 2 fun i => (M a i : ℝ)

def ip (a b : Fin 18) : ℤ := M a 0 * M b 0 + M a 1 * M b 1 + M a 2 * M b 2

theorem inner_y (a b : Fin 18) : ⟪y a, y b⟫_ℝ = (ip a b : ℝ) := by
  simp only [y, ip, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  push_cast; ring

theorem inner_y_zero (a b : Fin 18) : ⟪y a, y b⟫_ℝ = 0 ↔ ip a b = 0 := by rw [inner_y]; exact_mod_cast Iff.rfl

theorem rays_y : IsRays y := by
  have cr : ∀ a b : Fin 18, a ≠ b → M a 0 * M b 1 ≠ M a 1 * M b 0 ∨ M a 0 * M b 2 ≠ M a 2 * M b 0 ∨ M a 1 * M b 2 ≠ M a 2 * M b 1 := by decide +kernel
  have co : ∀ a i, y a i = (M a i : ℝ) := fun _ _ => rfl
  refine ⟨fun a h => ?_, fun a b hab r h => ?_⟩
  · have : ∀ a : Fin 18, ip a a ≠ 0 := by decide +kernel
    exact this a ((inner_y_zero a a).1 (by rw [h, inner_zero_left]))
  · have e : ∀ i, (M b i : ℝ) = r * M a i := fun i => by
      have := congrArg (fun v : E => v i) h
      simpa [co] using this
    have k : ∀ i j, M a i * M b j = M a j * M b i := fun i j => by
      have : (M a i : ℝ) * M b j = M a j * M b i := by rw [e i, e j]; ring
      exact_mod_cast this
    rcases cr a b hab with h | h | h
    · exact h (k 0 1)
    · exact h (k 0 2)
    · exact h (k 1 2)

/-- The right angles, as a graph. -/
def g : SimpleGraph (Fin 18) where
  Adj a b := a ≠ b ∧ ip a b = 0
  symm := ⟨fun a b h => ⟨h.1.symm, by have := h.2; unfold ip at *; linarith⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem graph_y : orthGraph y = g := by
  ext a b; exact and_congr_right fun _ => inner_y_zero a b

/-- The ten bases. -/
def L : List (Fin 18 × Fin 18 × Fin 18) := [(0, 2, 8), (0, 4, 17), (0, 6, 12), (1, 3, 8), (1, 13, 15), (2, 7, 9), (3, 11, 16), (5, 7, 13), (6, 10, 13), (6, 11, 14)]

def trip (s : Fin 18 × Fin 18 × Fin 18) : Finset (Fin 18) := {s.1, s.2.1, s.2.2}
def T : Finset (Finset (Fin 18)) := (L.map trip).toFinset

set_option maxRecDepth 100000 in
theorem dec1 : ∀ s ∈ L, (s.1 ≠ s.2.1 ∧ ip s.1 s.2.1 = 0) ∧ (s.1 ≠ s.2.2 ∧ ip s.1 s.2.2 = 0) ∧ s.2.1 ≠ s.2.2 ∧ ip s.2.1 s.2.2 = 0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem dec2 : T.card = 10 := by decide +kernel
def inL (s : Fin 18 × Fin 18 × Fin 18) : Bool := L.elem s
set_option maxRecDepth 100000 in
theorem dec3 : ∀ a b : Fin 18, a ≠ b → ip a b = 0 → ∀ c : Fin 18, a ≠ c → ip a c = 0 → b ≠ c → ip b c = 0 →
    (inL (a, b, c) || inL (a, c, b) || inL (b, a, c) || inL (b, c, a) || inL (c, a, b) || inL (c, b, a)) = true := by decide +kernel

theorem perms {P : Fin 18 × Fin 18 × Fin 18 → Prop} {a b c : Fin 18} (h : ((((P (a, b, c) ∨ P (a, c, b)) ∨ P (b, a, c)) ∨ P (b, c, a)) ∨ P (c, a, b)) ∨ P (c, b, a)) :
    ∃ s, P s ∧ trip s = {a, b, c} := by
  rcases h with ((((h | h) | h) | h) | h) | h <;> refine ⟨_, h, ?_⟩ <;> ext v <;> simp only [trip, Finset.mem_insert, Finset.mem_singleton] <;> tauto

theorem bases_y : Cutting.bases y = T := by
  have mT : ∀ t, t ∈ T ↔ ∃ s ∈ L, trip s = t := fun t => by unfold T; rw [List.mem_toFinset, List.mem_map]
  ext t
  rw [PentagonCut.mem_bases, mT]; unfold IsBase; rw [graph_y]
  constructor
  · intro h
    obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 h
    have h := dec3 a b h1.1 h1.2 c h2.1 h2.2 h3.1 h3.2
    simp only [Bool.or_eq_true, inL, List.elem_eq_mem, decide_eq_true_eq] at h
    exact perms (P := fun s => s ∈ L) h
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h1, h2, h3⟩ := dec1 s hs
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, h1, h2, h3, rfl⟩

theorem angle_y : TwoTerminals.absCos (y 5) (y 14) = 1 / 6 := by
  have n : ∀ a, ‖y a‖ ^ 2 = (ip a a : ℝ) := fun a => by rw [← real_inner_self_eq_norm_sq, inner_y]
  unfold TwoTerminals.absCos ThreeSquares.cosSq
  rw [inner_y, n, n, show ip 5 14 = 1 by decide +kernel, show ip 5 5 = 6 by decide +kernel, show ip 14 14 = 6 by decide +kernel]
  rw [show ((1 : ℤ) : ℝ) ^ 2 / (((6 : ℤ) : ℝ) * ((6 : ℤ) : ℝ)) = (1 / 6) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- **The setting can be met**: exactly ten bases on 18 rays, with two rays at `|cos| = 1/6`. -/
theorem ten_exist : IsRays y ∧ (Cutting.bases y).card = 10 ∧ TwoTerminals.absCos (y 5) (y 14) = 1 / 6 := ⟨rays_y, by rw [bases_y]; exact dec2, angle_y⟩

/-- **Without "forced" both assertions are false.** -/
theorem needs_forced : ¬∀ (V : Type) [Fintype V] (x : V → E) (a b : V), IsRays x → (Cutting.bases x).card = 10 → a ≠ b →
    TwoTerminals.absCos (x a) (x b) ≤ 1 / 3 → 27 ≤ (used (Cutting.bases x)).ncard := by
  intro h
  have h1 := h _ y 5 14 rays_y ten_exist.2.1 (by decide) (by rw [angle_y]; norm_num)
  have h2 := Set.ncard_le_ncard (Set.subset_univ (used (Cutting.bases y))) (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h2
  omega

/-- So one of these two rays is 0 in some colouring. -/
theorem not_both : ¬(PentagonCut.ForcedAt y (Cutting.bases y) 5 ∧ PentagonCut.ForcedAt y (Cutting.bases y) 14) := fun ⟨h1, h2⟩ => by
  have := forcedPair_27 _ y 5 14 rays_y (by simp) ten_exist.2.1 (colours_ten rays_y (fun _ ht => PentagonCut.mem_bases.1 ht) ten_exist.2.1.le) (by decide) h1 h2
  rw [angle_y] at this; norm_num at this

theorem needs_two {v : E} (hv : v ≠ 0) : TwoTerminals.absCos v v = 1 := by
  unfold TwoTerminals.absCos; rw [PentagonCut.cosSq_self hv, Real.sqrt_one]

end VirtualContact.Examples
