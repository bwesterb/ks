import HalfTurn.Bridge
import FrameRings.Main

/-! # Cycling a frame by turns about its own axes costs at least 180 degrees (math-model 060b)

`halfTurn` is the hypothesis `FrameRings.HalfTurn` of the library FrameRings (060), both parts, without any hypothesis.
`IsAxes`, `SameLine`, `turning`, `SameFrame`, `MovesAll` are the definitions of `FrameRings/Statement.lean`. -/

open scoped InnerProductSpace
open Real Quaternion SimpleGraph TriangleRules BowTies FrameRings

namespace HalfTurn

/-- **At least 180 degrees.**  Three axes, at each step one of them stays, and at the end every axis is at a right angle
to where it started.  (It is not even assumed that the last frame has the lines of the first one: this follows.) -/
theorem pi_le_turning (n : ℕ) (f : ℕ → Fin 3 → E) (hf : ∀ k ≤ n, IsAxes (f k))
    (hp : ∀ k < n, ∃ i, SameLine (f k i) (f (k + 1) i)) (he : ∀ i, ⟪f n i, f 0 i⟫_ℝ = 0) :
    π ≤ ∑ k ∈ Finset.range n, turning (f k) (f (k + 1)) := by
  choose! p hp using hp
  obtain ⟨b, hb, h0⟩ := exists_unit3 (hf 0 (Nat.zero_le _))
  obtain ⟨t, h1, h2⟩ := exists_word hb n f p h0 hf hp
  have h3 := pi_le_cost _ (cycling_of_orth hb (normSq_val _) fun i =>
    (h2 i).symm.orth (sym0 ((h0 i).symm.orth (sym0 (he i)))))
  rwa [cost_range, Finset.sum_congr rfl fun k hk => h1 k (Finset.mem_range.1 hk)] at h3

theorem orth_of_moves {n : ℕ} {f : ℕ → Fin 3 → E} (hf : IsAxes (f 0))
    (hπ : ∃ σ : Equiv.Perm (Fin 3), MovesAll σ ∧ ∀ i, SameLine (f n i) (f 0 (σ i))) (i : Fin 3) : ⟪f n i, f 0 i⟫_ℝ = 0 := by
  obtain ⟨σ, h1, h2⟩ := hπ
  exact (h2 i).symm.orth (hf.orth _ _ (h1 i))

/-- No turning: the same three lines. -/
theorem sameFrame_of_zero {f g : Fin 3 → E} (hf : IsAxes f) (hg : IsAxes g) {i : Fin 3} (h : SameLine (f i) (g i))
    (h0 : turning f g = 0) : SameFrame f g := by
  obtain ⟨b, hb, hl⟩ := exists_unit3 hf
  obtain ⟨t, h1, h2⟩ := next_frame hb (map_one normSq) hf hg (fun l => by rw [ax_one]; exact hl l) h
  rw [h0, abs_eq_zero] at h1
  have e : turn i 0 = 1 := by fin_cases i <;> ext <;> simp [turn]
  refine ⟨1, fun l => ?_⟩
  have := h2 l
  rw [h1, e, one_mul, ax_one] at this
  exact (hl l).symm.trans this

/-- Two turns about the same axis are one turn that costs at most as much. -/
theorem turning_add_le {f g h : Fin 3 → E} (hf : IsAxes f) (hg : IsAxes g) (hh : IsAxes h) {i : Fin 3}
    (h1 : SameLine (f i) (g i)) (h2 : SameLine (g i) (h i)) : turning f h ≤ turning f g + turning g h := by
  obtain ⟨j, hj⟩ := exists_other i
  rw [← turning_eq hf hh hj (h1.trans h2), ← turning_eq hf hg hj h1, ← turning_eq hg hh hj h2]
  exact lineAngle_triangle _ _ _

/-- **More than 180 degrees if the frames are different frames of lines.** -/
theorem pi_lt_turning (n : ℕ) : ∀ (f : ℕ → Fin 3 → E), (∀ k ≤ n, IsAxes (f k)) →
    (∀ k < n, ∃ i, SameLine (f k i) (f (k + 1) i)) →
    (∃ σ : Equiv.Perm (Fin 3), MovesAll σ ∧ ∀ i, SameLine (f n i) (f 0 (σ i))) →
    (∀ k < n, ∀ l < n, k ≠ l → ¬SameFrame (f k) (f l)) →
    π < ∑ k ∈ Finset.range n, turning (f k) (f (k + 1)) := by
  induction n with
  | zero =>
    intro f hf _ hπ _
    exact absurd (inner_self_eq_zero.1 (orth_of_moves (hf 0 le_rfl) hπ 0)) ((hf 0 le_rfl).ne_zero 0)
  | succ n ih =>
    intro f hf hp hπ hd
    choose! p hp using hp
    -- at least two steps
    have n0 : n ≠ 0 := by
      rintro rfl
      have h1 := orth_of_moves (n := 0 + 1) (hf 0 (by omega)) hπ (p 0)
      exact (hf 0 (by omega)).ne_zero _ (inner_self_eq_zero.1 ((hp 0 (by omega)).symm.orth h1))
    -- every turn is strictly between 0 and 90 degrees
    have hs : ∀ k < n + 1, ¬SameFrame (f k) (f (k + 1)) := by
      intro k hk h
      by_cases k1 : k + 1 < n + 1
      · exact hd k hk (k + 1) k1 (by omega) h
      · have : k + 1 = n + 1 := by omega
        rw [this] at h
        obtain ⟨σ, -, h2⟩ := hπ
        obtain ⟨τ, h3⟩ := h
        exact hd k hk 0 (by omega) (by omega) ⟨τ.trans σ, fun i => (h3 i).trans (h2 _)⟩
    have h0 : ∀ k < n + 1, turning (f k) (f (k + 1)) ≠ 0 := fun k hk h =>
      hs k hk (sameFrame_of_zero (hf k hk.le) (hf (k + 1) hk) (hp k hk) h)
    have h90 : ∀ k < n + 1, turning (f k) (f (k + 1)) < π / 2 := fun k hk =>
      lt_of_le_of_ne (turning_le (hf k hk.le) (hf (k + 1) hk) (hp k hk)) fun h =>
        hs k hk (sameFrame_of_quarter (hf k hk.le) (hf (k + 1) hk) (hp k hk) h)
    by_cases hm : ∃ k, k + 1 < n + 1 ∧ p k = p (k + 1)
    · -- two turns about the same axis: leave out the frame between them
      obtain ⟨k, hk, hpk⟩ := hm
      let g : ℕ → Fin 3 → E := fun m => if m ≤ k then f m else f (m + 1)
      have g1 : ∀ m ≤ k, g m = f m := fun m hm => ite_eq_left hm
      have g2 : ∀ m, k < m → g m = f (m + 1) := fun m hm => ite_eq_right (by omega)
      have hk2 : SameLine (f k (p k)) (f (k + 2) (p k)) :=
        (hp k (by omega)).trans (by have := hp (k + 1) hk; rwa [← hpk] at this)
      have le : ∀ m, k + 1 ≤ m → m ≤ n → ∑ l ∈ Finset.range m, turning (g l) (g (l + 1)) ≤
          ∑ l ∈ Finset.range (m + 1), turning (f l) (f (l + 1)) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          intro _
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, g1 k le_rfl, g2 (k + 1) (by omega)]
          have a := turning_add_le (hf k (by omega)) (hf (k + 1) (by omega)) (hf (k + 2) (by omega)) (hp k (by omega))
            (by have := hp (k + 1) hk; rwa [← hpk] at this)
          have b : ∑ l ∈ Finset.range k, turning (g l) (g (l + 1)) = ∑ l ∈ Finset.range k, turning (f l) (f (l + 1)) :=
            Finset.sum_congr rfl fun l hl => by
              have := Finset.mem_range.1 hl
              rw [g1 l (by omega), g1 (l + 1) (by omega)]
          rw [b]
          linarith
        | succ m hm ih' =>
          intro hmn
          rw [Finset.sum_range_succ, Finset.sum_range_succ _ (m + 1), g2 m (by omega), g2 (m + 1) (by omega)]
          linarith [ih' (by omega)]
      refine lt_of_lt_of_le (ih g ?_ ?_ ?_ ?_) (le n (by omega) le_rfl)
      · intro m hm
        rcases le_or_gt m k with h | h
        · rw [g1 m h]; exact hf m (by omega)
        · rw [g2 m h]; exact hf (m + 1) (by omega)
      · intro m hm
        rcases lt_trichotomy m k with h | rfl | h
        · rw [g1 m h.le, g1 (m + 1) h]; exact ⟨_, hp m (by omega)⟩
        · rw [g1 m le_rfl, g2 (m + 1) (by omega)]; exact ⟨_, hk2⟩
        · rw [g2 m h, g2 (m + 1) (by omega)]; exact ⟨_, hp (m + 1) (by omega)⟩
      · rw [g1 0 (Nat.zero_le _), g2 n (by omega)]; exact hπ
      · intro m hm l hl hml
        have : ∀ m, ∃ m', g m = f m' ∧ (m' = m ∧ m ≤ k ∨ m' = m + 1 ∧ k < m) := fun m => by
          rcases le_or_gt m k with h | h
          exacts [⟨m, g1 m h, Or.inl ⟨rfl, h⟩⟩, ⟨m + 1, g2 m h, Or.inr ⟨rfl, h⟩⟩]
        obtain ⟨m', e1, c1⟩ := this m
        obtain ⟨l', e2, c2⟩ := this l
        rw [e1, e2]
        exact hd m' (by omega) l' (by omega) (by omega)
    · -- next turns are about different axes
      push Not at hm
      obtain ⟨b, hb, hl⟩ := exists_unit3 (hf 0 (Nat.zero_le _))
      obtain ⟨t, h1, h2⟩ := exists_word hb (n + 1) f p hl hf hp
      have hc := cycling_of_orth hb (normSq_val _) fun i =>
        (h2 i).symm.orth (sym0 ((hl i).symm.orth (sym0 (orth_of_moves (hf 0 (Nat.zero_le _)) hπ i))))
      have t0 : ∀ k < n + 1, t k ≠ 0 := fun k hk h => h0 k hk (by rw [← h1 k hk, h, abs_zero])
      rw [← Finset.sum_congr rfl fun k hk => h1 k (Finset.mem_range.1 hk), ← cost_range (n + 1) p t]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rcases m with _ | m
      · exfalso
        have e : (List.range (0 + 1 + 1)).map (fun k => (p k, t k)) = [(p 0, t 0), (p 1, t 1)] := rfl
        rw [e, val_cons, val_one] at hc
        exact not_two (hm 0 (by omega)) (t0 0 (by omega)) (by rw [h1 0 (by omega)]; exact h90 0 (by omega)) hc
      · have e : (List.range (m + 1 + 1 + 1)).map (fun k => (p k, t k)) = (p 0, t 0) :: (p 1, t 1) :: (p 2, t 2) ::
            (List.range m).map fun k => (p (k + 3), t (k + 3)) := by
          rw [List.range_succ_eq_map, List.range_succ_eq_map, List.range_succ_eq_map]
          simp [Function.comp_def]
        rw [e] at hc ⊢
        exact loop_lt (hm 0 (by omega)) (hm 1 (by omega)) (t0 0 (by omega)) (t0 1 (by omega)) (t0 2 (by omega))
          (by rw [h1 1 (by omega)]; exact h90 1 (by omega)) _ hc

/-- **060b, the hypothesis of FrameRings**: at least 180 degrees, and more if the frames are different. -/
theorem halfTurn : FrameRings.HalfTurn := fun n f hf hp hπ =>
  ⟨pi_le_turning n f hf hp (orth_of_moves (hf 0 (Nat.zero_le _)) hπ), pi_lt_turning n f hf hp hπ⟩

/-! ### The theorems of 060 without hypothesis -/

variable {V : Type} {x : V → E}

/-- A ring of different frames that moves all three axes turns by more than 180 degrees. -/
theorem ring_half {n : ℕ} {F : ℕ → Frame (orthGraph x)} {v : ℕ → V} {β : ℕ → Equiv.Perm (Fin 3)} (hx : IsRays x) {L : Axes x}
    (h : IsRing L.toSlots n F v β) : π < L.total n F β := h.half halfTurn hx

/-- **Both versions of 060 for a system without a cut ray** in which every ray has a neighbour outside its frames: for
all shortest turns, and for all incidence maps, a ring that turns by more than 180 degrees. -/
theorem rings_of_noCut (hx : IsKS x) (h2 : NoCut (orthGraph x)) (h3 : LeavesFrames (orthGraph x)) (L : Axes x) :
    (∀ σ, IsShortest L σ → ∃ n F v, IsRing L.toSlots n F v (fun k => σ.map (F k) (F (k + 1))) ∧
      π < L.total n F (fun k => σ.map (F k) (F (k + 1))) ∧ 5 ≤ n) ∧
    ∀ m, IsIncidence L.toSlots m → ∃ n F v, let β := fun k => (m (v k) (F (k + 1)))⁻¹ * m (v k) (F k)
      IsRing L.toSlots n F v β ∧ (∀ k < n, ∀ l < n, v k = v l → k = l) ∧ 5 ≤ n ∧
      (∀ k, k + 1 < n → Orth x (v k) (v (k + 1))) ∧ (∀ k < n, L.turn (F k) (F (k + 1)) (β k) < π / 2) ∧
      π < L.total n F β := by
  obtain ⟨a, b⟩ := hasRings_of_noCut hx h2 h3 L
  refine ⟨fun σ hσ => ?_, fun m hm => ?_⟩
  · obtain ⟨n, F, v, h1, -, h4⟩ := a σ hσ
    exact ⟨n, F, v, h1, h4 halfTurn⟩
  · obtain ⟨n, F, v, h1, h4, h5, h6, h7, -, h8⟩ := b m hm
    exact ⟨n, F, v, h1, h4, h5, h6, h7, h8 halfTurn⟩

/-- Every smallest Kochen-Specker system. -/
theorem rings_of_smallest [Fintype V] (hx : IsSmallestKS x) (L : Axes x) :
    (∀ σ, IsShortest L σ → ∃ n F v, IsRing L.toSlots n F v (fun k => σ.map (F k) (F (k + 1))) ∧
      π < L.total n F (fun k => σ.map (F k) (F (k + 1))) ∧ 5 ≤ n) ∧
    ∀ m, IsIncidence L.toSlots m → ∃ n F v, let β := fun k => (m (v k) (F (k + 1)))⁻¹ * m (v k) (F k)
      IsRing L.toSlots n F v β ∧ (∀ k < n, ∀ l < n, v k = v l → k = l) ∧ 5 ≤ n ∧
      (∀ k, k + 1 < n → Orth x (v k) (v (k + 1))) ∧ (∀ k < n, L.turn (F k) (F (k + 1)) (β k) < π / 2) ∧
      π < L.total n F β := by
  have hc := OneCut.rayCritical_of_smallest hx
  exact rings_of_noCut hc.ks (fun v => (OneCut.connected_of_smallest hx v).preconnected) (leavesFrames_of_critical hc) L

end HalfTurn
