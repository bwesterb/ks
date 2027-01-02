import FieldRecovered.Kept

/-! # Sections 3 and 4: the chain at one axis when the squared coordinates of the blockers change -/

open TriangleRules OneFailure AnyDeletion

namespace FieldRecovered

variable {V : Type} {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

/-- Section 3: all blockers have squared coordinates `p`, `1 - p`, and these are exchanged in the second placement.  Coordinates are counted cyclically. -/
def Turn (S : Set V) (a b : V → Fin 3 → ℝ) (p : ℝ) : Prop := ∀ i, ∀ s ∈ S, a s i = 0 → a s (i + 1) ^ 2 = 1 - p ∧ a s (i + 2) ^ 2 = p ∧ b s (i + 1) ^ 2 = p ∧ b s (i + 2) ^ 2 = 1 - p

theorem Turn.cyc {p : ℝ} (D : Turn S a b p) : Turn S (fun v i => a v (i + 1)) (fun v i => b v (i + 1)) p := fun i s hs h => by
  have := D (i + 1) s hs h
  rwa [show i + 1 + 2 = i + 2 + 1 from (by decide : ∀ i : Fin 3, i + 1 + 2 = i + 2 + 1) i] at this

theorem Turn.symm {p : ℝ} (T : Two G F S a b) (D : Turn S a b p) : Turn S b a (1 - p) := fun i s hs h => by
  have := D i s hs ((T.zero hs i).1 h)
  exact ⟨by rw [sub_sub_cancel]; exact this.2.2.1, this.2.2.2, this.1, by rw [sub_sub_cancel]; exact this.2.1⟩

/-- If one squared coordinate of two blockers of a plane is not the same, then nothing changes. -/
theorem kept_of_differ (T : Two G F S a b) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {s s' : V} (hs : s ∈ S) (hs' : s' ∈ S) (z : a s i = 0) (z' : a s' i = 0)
    (ne : a s j ^ 2 ≠ a s' j ^ 2) : Kept S a b := by
  -- the squared cosine of blockers of different planes
  have cr : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → ∀ {s t : V}, s ∈ S → t ∈ S → a s i = 0 → a t j = 0 → b s k ^ 2 * b t k ^ 2 = a s k ^ 2 * a t k ^ 2 := fun {i j k} ij ik jk {s t} hs ht s0 t0 => by
    have q := T.sq s hs t ht
    rw [dt3 _ _ ij ik jk, dt3 _ _ ij ik jk, s0, t0, (T.zero hs i).2 s0, (T.zero ht j).2 t0] at q
    linear_combination q
  have un : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → ∀ {s : V}, s ∈ S → a s i = 0 → a s j ^ 2 + a s k ^ 2 = 1 ∧ b s j ^ 2 + b s k ^ 2 = 1 := fun {i j k} ij ik jk {s} hs s0 => by
    have h1 := T.A.unit s; have h2 := T.B.unit s
    rw [dt3 _ _ ij ik jk, s0] at h1; rw [dt3 _ _ ij ik jk, (T.zero hs i).2 s0] at h2
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  have sd : ∀ {i j : Fin 3}, i ≠ j → ∀ {s : V}, s ∈ S → a s i = 0 → a s j ^ 2 ≠ 0 := fun {i j} ij {s} hs s0 => pow_ne_zero 2 (T.side hs ij s0)
  obtain ⟨t, ht, -, -, -, t0, -⟩ := T.pair j
  obtain ⟨r, hr, -, -, -, r0, -⟩ := T.pair k
  have h1 := cr ij ik jk hs ht z t0; have h1' := cr ij ik jk hs' ht z' t0
  have h2 := cr ik ij jk.symm hs hr z r0; have h2' := cr ik ij jk.symm hs' hr z' r0
  obtain ⟨u1, u2⟩ := un ij ik jk hs z; obtain ⟨u1', u2'⟩ := un ij ik jk hs' z'
  have nt : a t k ^ 2 ≠ 0 := sd jk ht t0
  have nr : a r j ^ 2 ≠ 0 := sd jk.symm hr r0
  have nt' : b t k ^ 2 ≠ 0 := pow_ne_zero 2 fun e => nt (by rw [(T.zero ht k).1 e]; norm_num)
  have nr' : b r j ^ 2 ≠ 0 := pow_ne_zero 2 fun e => nr (by rw [(T.zero hr j).1 e]; norm_num)
  have e1 : a s k ^ 2 * b s' k ^ 2 = a s' k ^ 2 * b s k ^ 2 := mul_right_cancel₀ (mul_ne_zero nt nt') (by linear_combination (a s k ^ 2 * a t k ^ 2) * h1' - (a s' k ^ 2 * a t k ^ 2) * h1)
  have e2 : a s j ^ 2 * b s' j ^ 2 = a s' j ^ 2 * b s j ^ 2 := mul_right_cancel₀ (mul_ne_zero nr nr') (by linear_combination (a s j ^ 2 * a r j ^ 2) * h2' - (a s' j ^ 2 * a r j ^ 2) * h2)
  have e3 : b s j ^ 2 = a s j ^ 2 := by
    refine mul_left_cancel₀ (sub_ne_zero.2 ne) ?_
    have q1 : a s k ^ 2 = 1 - a s j ^ 2 := by linarith
    have q2 : a s' k ^ 2 = 1 - a s' j ^ 2 := by linarith
    have q3 : b s k ^ 2 = 1 - b s j ^ 2 := by linarith
    have q4 : b s' k ^ 2 = 1 - b s' j ^ 2 := by linarith
    rw [q1, q2, q3, q4] at e1
    linear_combination (1 - a s j ^ 2) * e2 + (a s j ^ 2) * e1
  have e4 : b s k ^ 2 = a s k ^ 2 := by linarith
  -- a blocker of another plane
  have step : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → ∀ {s t : V}, s ∈ S → t ∈ S → a s i = 0 → a t j = 0 → b s k ^ 2 = a s k ^ 2 → b t k ^ 2 = a t k ^ 2 ∧ b t i ^ 2 = a t i ^ 2 := fun {i j k} ij ik jk {s t} hs ht s0 t0 e => by
    have h := cr ij ik jk hs ht s0 t0
    rw [e] at h
    have h' := mul_left_cancel₀ (sd ik hs s0) h
    have := un jk ij.symm ik.symm ht t0
    exact ⟨h', by linarith⟩
  have J : ∀ t ∈ S, a t j = 0 → b t k ^ 2 = a t k ^ 2 ∧ b t i ^ 2 = a t i ^ 2 := fun t ht t0 => step ij ik jk hs ht z t0 e4
  have R : ∀ t ∈ S, a t k = 0 → b t j ^ 2 = a t j ^ 2 ∧ b t i ^ 2 = a t i ^ 2 := fun t ht t0 => step ik ij jk.symm hs ht z t0 e3
  have I : ∀ t ∈ S, a t i = 0 → b t k ^ 2 = a t k ^ 2 ∧ b t j ^ 2 = a t j ^ 2 := fun s hs s0 => step ij.symm jk ik ht hs t0 s0 (J t ht t0).1
  intro v hv m hm l
  have z2 : ∀ {l}, a v l = 0 → b v l ^ 2 = a v l ^ 2 := fun h => by rw [h, (T.zero hv _).2 h]
  rcases all3 ij ik jk m with rfl | rfl | rfl <;> rcases all3 ij ik jk l with rfl | rfl | rfl
  exacts [z2 hm, (I v hv hm).2, (I v hv hm).1, (J v hv hm).2, z2 hm, (J v hv hm).1, (R v hv hm).2, (R v hv hm).1, z2 hm]

theorem exists_turn (T : Two G F S a b) (K : ¬Kept S a b) : ∃ p, 0 < p ∧ p < 1 ∧ p ≠ 1 / 2 ∧ Turn S a b p := by
  have i1 : ∀ i : Fin 3, i ≠ i + 1 := by decide
  have i2 : ∀ i : Fin 3, i ≠ i + 2 := by decide
  have i3 : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
  have eq : ∀ i, ∀ s ∈ S, ∀ s' ∈ S, a s i = 0 → a s' i = 0 → a s (i + 1) ^ 2 = a s' (i + 1) ^ 2 := fun i s hs s' hs' z z' => by
    by_contra n; exact K (kept_of_differ T (i1 i) (i2 i) (i3 i) hs hs' z z' n)
  have eqb : ∀ i, ∀ s ∈ S, ∀ s' ∈ S, a s i = 0 → a s' i = 0 → b s (i + 1) ^ 2 = b s' (i + 1) ^ 2 := fun i s hs s' hs' z z' => by
    by_contra n
    have := kept_of_differ T.symm (i1 i) (i2 i) (i3 i) hs hs' ((T.zero hs i).2 z) ((T.zero hs' i).2 z') n
    exact K fun v hv i h j => (this v hv i ((T.zero hv i).2 h) j).symm
  have un : ∀ i, ∀ s ∈ S, a s i = 0 → a s (i + 1) ^ 2 + a s (i + 2) ^ 2 = 1 ∧ b s (i + 1) ^ 2 + b s (i + 2) ^ 2 = 1 := fun i s hs s0 => by
    have h1 := T.A.unit s; have h2 := T.B.unit s
    rw [dt3 _ _ (i1 i) (i2 i) (i3 i), s0] at h1; rw [dt3 _ _ (i1 i) (i2 i) (i3 i), (T.zero hs i).2 s0] at h2
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  choose s hs s' hs' n z z' using T.pair
  -- the parameters of the planes
  let q : Fin 3 → ℝ := fun i => a (s i) (i + 2) ^ 2
  let q' : Fin 3 → ℝ := fun i => b (s i) (i + 2) ^ 2
  have A : ∀ i, ∀ v ∈ S, a v i = 0 → a v (i + 1) ^ 2 = 1 - q i ∧ a v (i + 2) ^ 2 = q i ∧ b v (i + 1) ^ 2 = 1 - q' i ∧ b v (i + 2) ^ 2 = q' i := fun i v hv h => by
    have h1 := eq i v hv _ (hs i) h (z i); have h2 := eqb i v hv _ (hs i) h (z i)
    have h3 := un i v hv h; have h4 := un i _ (hs i) (z i)
    simp only [q, q']
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have q0 : ∀ i, 0 < q i := fun i => by have := T.side (hs i) (i2 i) (z i); simp only [q]; positivity
  have q1 : ∀ i, 0 < 1 - q i := fun i => by have := T.side (hs i) (i1 i) (z i); rw [← (A i _ (hs i) (z i)).1]; positivity
  have half : ∀ i, q i ≠ 1 / 2 ∧ (q' i = q i ∨ q' i = 1 - q i) := fun i => by
    obtain ⟨g1, g2, g3, g4⟩ := A i _ (hs i) (z i); obtain ⟨g1', g2', g3', g4'⟩ := A i _ (hs' i) (z' i)
    have opp : ∀ {c : V → Fin 3 → ℝ}, Co G F c → c (s i) i = 0 → c (s' i) i = 0 → c (s i) (i + 1) ^ 2 = c (s' i) (i + 1) ^ 2 → c (s i) (i + 2) ^ 2 = c (s' i) (i + 2) ^ 2 →
        c (s i) (i + 1) * c (s' i) (i + 1) * (c (s i) (i + 2) * c (s' i) (i + 2)) = -(c (s i) (i + 1) ^ 2 * c (s i) (i + 2) ^ 2) := fun {c} C c0 c0' e1 e2 => by
      have h : (c (s i) (i + 1) * c (s' i) (i + 2) - c (s i) (i + 2) * c (s' i) (i + 1)) * (c (s i) (i + 1) * c (s' i) (i + 2) + c (s i) (i + 2) * c (s' i) (i + 1)) = 0 := by
        linear_combination (c (s' i) (i + 2) ^ 2) * e1 - (c (s' i) (i + 1) ^ 2) * e2
      have h' := (mul_eq_zero.1 h).resolve_left fun k => n i (C.para (i1 i) (i2 i) (i3 i) c0 c0' (by linarith))
      linear_combination (c (s i) (i + 1) * c (s' i) (i + 2)) * h' + c (s i) (i + 1) ^ 2 * e2
    have sq := T.sq _ (hs i) _ (hs' i)
    have fr := T.free (hs i) (hs' i)
    rw [dt3 _ _ (i1 i) (i2 i) (i3 i), z i, z' i] at fr
    rw [dt3 _ _ (i1 i) (i2 i) (i3 i), dt3 _ _ (i1 i) (i2 i) (i3 i), z i, z' i, (T.zero (hs i) i).2 (z i)] at sq
    have o1 := opp T.A (z i) (z' i) (by rw [g1, g1']) (by rw [g2, g2'])
    have o2 := opp T.B ((T.zero (hs i) i).2 (z i)) ((T.zero (hs' i) i).2 (z' i)) (by rw [g3, g3']) (by rw [g4, g4'])
    have e1 : (a (s i) (i + 1) * a (s' i) (i + 1) + a (s i) (i + 2) * a (s' i) (i + 2)) ^ 2 = (1 - 2 * q i) ^ 2 := by
      have : (a (s i) (i + 1) * a (s' i) (i + 1) + a (s i) (i + 2) * a (s' i) (i + 2)) ^ 2 = a (s i) (i + 1) ^ 2 * a (s' i) (i + 1) ^ 2 + a (s i) (i + 2) ^ 2 * a (s' i) (i + 2) ^ 2 + 2 *
        (a (s i) (i + 1) * a (s' i) (i + 1) * (a (s i) (i + 2) * a (s' i) (i + 2))) := by ring
      rw [this, o1, g1, g1', g2, g2']; ring
    have e2 : (b (s i) (i + 1) * b (s' i) (i + 1) + b (s i) (i + 2) * b (s' i) (i + 2)) ^ 2 = (1 - 2 * q' i) ^ 2 := by
      have : (b (s i) (i + 1) * b (s' i) (i + 1) + b (s i) (i + 2) * b (s' i) (i + 2)) ^ 2 = b (s i) (i + 1) ^ 2 * b (s' i) (i + 1) ^ 2 + b (s i) (i + 2) ^ 2 * b (s' i) (i + 2) ^ 2 + 2 *
        (b (s i) (i + 1) * b (s' i) (i + 1) * (b (s i) (i + 2) * b (s' i) (i + 2))) := by ring
      rw [this, o2, g3, g3', g4, g4']; ring
    refine ⟨fun k => fr ?_, ?_⟩
    · rw [k] at e1
      have : a (s i) (i + 1) * a (s' i) (i + 1) + a (s i) (i + 2) * a (s' i) (i + 2) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by rw [e1]; norm_num)
      linarith
    · have e3 : (1 - 2 * q' i) ^ 2 = (1 - 2 * q i) ^ 2 := by rw [← e1, ← e2]; linear_combination sq
      have : (q' i - q i) * (q' i - (1 - q i)) = 0 := by linear_combination (1 / 4) * e3
      exact (mul_eq_zero.1 this).imp (fun h => by linarith) fun h => by linarith
  -- between two planes: the coordinate `i + 2`
  have cr : ∀ i, q' i * (1 - q' (i + 1)) = q i * (1 - q (i + 1)) := fun i => by
    have e := T.sq _ (hs i) _ (hs (i + 1))
    have w0 := z (i + 1)
    obtain ⟨-, g2, -, g4⟩ := A i _ (hs i) (z i); obtain ⟨g1', -, g3', -⟩ := A (i + 1) _ (hs (i + 1)) (z (i + 1))
    rw [show i + 1 + 1 = i + 2 from (by decide : ∀ i : Fin 3, i + 1 + 1 = i + 2) i] at g1' g3'
    rw [dt3 _ _ (i1 i) (i2 i) (i3 i), dt3 _ _ (i1 i) (i2 i) (i3 i), z i, (T.zero (hs i) i).2 (z i), w0, (T.zero (hs (i + 1)) (i + 1)).2 w0] at e
    rw [← g2, ← g4, ← g1', ← g3']; linear_combination e
  have same : ∀ i, q' i = q i → q' (i + 1) = q (i + 1) := fun i h => by
    have := cr i; rw [h] at this; have := mul_left_cancel₀ (q0 i).ne' this; linarith
  by_cases k : ∃ i, q' i = q i
  · refine absurd (fun v hv i h j => ?_) K
    obtain ⟨i₀, k⟩ := k
    have all : ∀ i, q' i = q i := fun i => by
      have h1 := same _ k; have h2 := same _ h1
      rcases all3 (i1 i₀) (i2 i₀) (i3 i₀) i with rfl | rfl | rfl
      exacts [k, h1, by rwa [show i₀ + 1 + 1 = i₀ + 2 from (by decide : ∀ i : Fin 3, i + 1 + 1 = i + 2) i₀] at h2]
    obtain ⟨g1, g2, g3, g4⟩ := A i v hv h
    rw [all] at g3 g4
    rcases all3 (i1 i) (i2 i) (i3 i) j with rfl | rfl | rfl
    exacts [by rw [h, (T.zero hv _).2 h], by rw [g1, g3], by rw [g2, g4]]
  push Not at k
  have c : ∀ i, q' i = 1 - q i := fun i => (half i).2.resolve_left (k i)
  have e : ∀ i, q (i + 1) = q i := fun i => by have := cr i; rw [c, c] at this; linarith
  have e0 : ∀ i, q i = q 0 := fun i => by
    have h1 : q 1 = q 0 := e 0
    have h2 : q 2 = q 1 := e 1
    fin_cases i
    exacts [rfl, h1, h2.trans h1]
  refine ⟨q 0, q0 0, by have := q1 0; linarith, (half 0).1, fun i v hv h => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := A i v hv h
  rw [c] at g3 g4; rw [e0] at g1 g2 g3 g4
  exact ⟨g1, g2, by linarith, g4⟩

/-- **The interiors are body diagonals.** -/
theorem diagonal (T : Two G F S a b) {p : ℝ} (D : Turn S a b p) (half : p ≠ 1 / 2) {t : V} (ht : t ∈ S) (int : ∀ i, a t i ≠ 0) :
    (∀ i, a t i ^ 2 = 1 / 3) ∧ (∀ i, b t i ^ 2 = 1 / 3) ∧ ∀ i, ∀ s ∈ S, a s i = 0 → b s (i + 1) * b s (i + 2) * (b t (i + 1) * b t (i + 2)) = a s (i + 1) * a s (i + 2) * (a t (i + 1) * a t (i + 2)) := by
  have i1 : ∀ i : Fin 3, i ≠ i + 1 := by decide
  have i2 : ∀ i : Fin 3, i ≠ i + 2 := by decide
  have i3 : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
  have key : ∀ i, (∀ s ∈ S, a s i = 0 → b s (i + 1) * b s (i + 2) * (b t (i + 1) * b t (i + 2)) = a s (i + 1) * a s (i + 2) * (a t (i + 1) * a t (i + 2))) ∧
      (b t (i + 1) * b t (i + 2)) ^ 2 = (a t (i + 1) * a t (i + 2)) ^ 2 ∧ (1 - p) * a t (i + 1) ^ 2 + p * a t (i + 2) ^ 2 = p * b t (i + 1) ^ 2 + (1 - p) * b t (i + 2) ^ 2 := fun i => by
    obtain ⟨s, hs, s', hs', n, z, z'⟩ := T.pair i
    have opp : ∀ {c : V → Fin 3 → ℝ}, Co G F c → c s i = 0 → c s' i = 0 → c s (i + 1) ^ 2 = c s' (i + 1) ^ 2 → c s (i + 2) ^ 2 = c s' (i + 2) ^ 2 → c s (i + 1) ≠ 0 → c s (i + 2) ≠ 0 →
        c s' (i + 1) * c s' (i + 2) = -(c s (i + 1) * c s (i + 2)) := fun {c} C c0 c0' e1 e2 n1 n2 => by
      have h : (c s' (i + 1) * c s' (i + 2) - c s (i + 1) * c s (i + 2)) * (c s' (i + 1) * c s' (i + 2) + c s (i + 1) * c s (i + 2)) = 0 := by
        linear_combination -(c s (i + 2) ^ 2) * e1 - (c s' (i + 1) ^ 2) * e2
      refine eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h).resolve_left fun k => n (C.para (i1 i) (i2 i) (i3 i) c0 c0' ?_))
      have n1' : c s' (i + 1) ≠ 0 := fun k => n1 (by rw [k] at e1; exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [e1]; norm_num))
      refine mul_right_cancel₀ n1' ?_
      linear_combination (c s (i + 1)) * k + (c s (i + 2)) * e1
    have sq : ∀ s ∈ S, a s i = 0 → p * b t (i + 1) ^ 2 + (1 - p) * b t (i + 2) ^ 2 + 2 * (b s (i + 1) * b s (i + 2) * (b t (i + 1) * b t (i + 2))) =
        (1 - p) * a t (i + 1) ^ 2 + p * a t (i + 2) ^ 2 + 2 * (a s (i + 1) * a s (i + 2) * (a t (i + 1) * a t (i + 2))) := fun s hs z => by
      have q := T.sq s hs t ht
      rw [dt3 _ _ (i1 i) (i2 i) (i3 i), dt3 _ _ (i1 i) (i2 i) (i3 i), z, (T.zero hs i).2 z] at q
      obtain ⟨g1, g2, g3, g4⟩ := D i s hs z
      linear_combination q - (b t (i + 1) ^ 2) * g3 - (b t (i + 2) ^ 2) * g4 + (a t (i + 1) ^ 2) * g1 + (a t (i + 2) ^ 2) * g2
    have n1 := T.side hs (i1 i) z; have n2 := T.side hs (i2 i) z
    have n1b : b s (i + 1) ≠ 0 := fun k => n1 ((T.zero hs _).1 k)
    have n2b : b s (i + 2) ≠ 0 := fun k => n2 ((T.zero hs _).1 k)
    obtain ⟨g1, g2, g3, g4⟩ := D i s hs z; obtain ⟨g1', g2', g3', g4'⟩ := D i s' hs' z'
    have o1 := opp T.A z z' (by rw [g1, g1']) (by rw [g2, g2']) n1 n2
    have o2 := opp T.B ((T.zero hs i).2 z) ((T.zero hs' i).2 z') (by rw [g3, g3']) (by rw [g4, g4']) n1b n2b
    have h := sq s hs z; have h' := sq s' hs' z'
    rw [o1, o2] at h'
    have av : (1 - p) * a t (i + 1) ^ 2 + p * a t (i + 2) ^ 2 = p * b t (i + 1) ^ 2 + (1 - p) * b t (i + 2) ^ 2 := by linarith
    have pr : b s (i + 1) * b s (i + 2) * (b t (i + 1) * b t (i + 2)) = a s (i + 1) * a s (i + 2) * (a t (i + 1) * a t (i + 2)) := by linarith
    refine ⟨fun r hr r0 => by have := sq r hr r0; linarith, ?_, av⟩
    have e : (b s (i + 1) * b s (i + 2)) ^ 2 = (a s (i + 1) * a s (i + 2)) ^ 2 := by rw [mul_pow, mul_pow, g1, g2, g3, g4]; ring
    refine mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero n1 n2)) ?_
    have h := congrArg (· ^ 2) pr; simp only [mul_pow _ (b t _ * _), mul_pow _ (a t _ * _), e] at h; exact h
  have h0 := (key 0).2.1; have h1 := (key 1).2.1; have h2 := (key 2).2.1
  have k0 := (key 0).2.2; have k1 := (key 1).2.2; have k2 := (key 2).2.2
  change (b t 1 * b t 2) ^ 2 = (a t 1 * a t 2) ^ 2 at h0
  change (b t 2 * b t 0) ^ 2 = (a t 2 * a t 0) ^ 2 at h1
  change (b t 0 * b t 1) ^ 2 = (a t 0 * a t 1) ^ 2 at h2
  change (1 - p) * a t 1 ^ 2 + p * a t 2 ^ 2 = p * b t 1 ^ 2 + (1 - p) * b t 2 ^ 2 at k0
  change (1 - p) * a t 2 ^ 2 + p * a t 0 ^ 2 = p * b t 2 ^ 2 + (1 - p) * b t 0 ^ 2 at k1
  have pos : ∀ i, 0 < a t i ^ 2 := fun i => by have := int i; positivity
  have sq : ∀ {x y z X Y Z : ℝ}, 0 < x → 0 < y → 0 < z → 0 ≤ X → X * Y = x * y → Y * Z = y * z → Z * X = z * x → X = x := fun {x y z X Y Z} hx hy hz hX e1 e2 e3 => by
    have n : 0 < y * z := mul_pos hy hz
    have : X ^ 2 * (y * z) = x ^ 2 * (y * z) := by linear_combination -(X ^ 2) * e2 + (Z * X) * e1 + (x * y) * e3
    exact (pow_left_inj₀ hX hx.le two_ne_zero).1 (mul_right_cancel₀ n.ne' this)
  have b0 : b t 0 ^ 2 = a t 0 ^ 2 := sq (Y := b t 1 ^ 2) (Z := b t 2 ^ 2) (pos 0) (pos 1) (pos 2) (sq_nonneg _) (by linear_combination h2) (by linear_combination h0) (by linear_combination h1)
  have b1 : b t 1 ^ 2 = a t 1 ^ 2 := sq (Y := b t 2 ^ 2) (Z := b t 0 ^ 2) (pos 1) (pos 2) (pos 0) (sq_nonneg _) (by linear_combination h0) (by linear_combination h1) (by linear_combination h2)
  have b2 : b t 2 ^ 2 = a t 2 ^ 2 := sq (Y := b t 0 ^ 2) (Z := b t 1 ^ 2) (pos 2) (pos 0) (pos 1) (sq_nonneg _) (by linear_combination h1) (by linear_combination h2) (by linear_combination h0)
  rw [b1, b2] at k0; rw [b2, b0] at k1
  have n : 1 - 2 * p ≠ 0 := fun h => half (by linarith)
  have f1 : a t 1 ^ 2 = a t 2 ^ 2 := mul_left_cancel₀ n (by linear_combination k0)
  have f2 : a t 2 ^ 2 = a t 0 ^ 2 := mul_left_cancel₀ n (by linear_combination k1)
  have u := T.A.unit t; unfold dt at u
  have a0 : a t 0 ^ 2 = 1 / 3 := by nlinarith
  refine ⟨fun i => ?_, fun i => ?_, fun i => (key i).1⟩
  · fin_cases i
    exacts [a0, f1.trans (f2.trans a0), f2.trans a0]
  · fin_cases i
    exacts [b0.trans a0, b1.trans (f1.trans (f2.trans a0)), b2.trans (f2.trans a0)]

end FieldRecovered
