import EndpointCaps.Centres
import EndPrices.Main

/-!
# The three certificates of math-model 031

The prices are the three arrays of `check_prices.py`.  Everything is checked by the kernel
(`decide +kernel`, whole-number arithmetic).  The weights of the text at the shared rays are replaced by a
linear function `A - B z` that is at least as large; this loses nothing in the totals.
-/

namespace EndpointCaps

/-- Row 1 (line 1). -/
def first : Cert where
  h := 8
  α := 0
  β := 0
  γ := 1
  δ := 0
  f := [[0, 0, 0, 0, 0], [0, 0, 4, 16, 0], [0, 0, 4, 8, 16],
    [-16, -16, -16, -8, 0], [-2, -2, 0, 0, 2], [-16, -16, -2, 0, 4],
    [-16, -16, -8, -4, 0], [-16, -4, 0, 2, 16], [-3, -3, -1, 1, 3]]

/-- Row 2 (lines 2 to 7). -/
def general : Cert where
  h := 210
  α := 32
  β := 12
  γ := 0
  δ := 51
  f := [[-9, -9, -9, 9, 9], [38, 138, 190, 358, 0], [14, 114, 150, 168, 510],
    [-358, -358, -358, -190, -138], [-100, -100, -42, 42, 100],
    [-306, -306, -54, 30, 150], [-510, -510, -270, -150, -114],
    [-510, -150, -30, 54, 306], [-78, -78, -30, 30, 78]]

/-- Row 3 (lines 4 and 5, no extra pair of shared rays). -/
def separate : Cert where
  h := 42
  α := 2
  β := 1
  γ := 0
  δ := 0
  f := [[0, 0, 0, 0, 0], [8, 25, 32, 67, 0], [6, 23, 30, 35, 102],
    [-67, -67, -67, -32, -25], [-31, -31, -7, 7, 31], [-64, -64, -6, 6, 30],
    [-102, -102, -54, -30, -23], [-102, -30, -6, 6, 64],
    [-24, -24, -6, 6, 24]]

theorem first_ok : first.Ok 11 := by decide +kernel
theorem general_ok : general.Ok 11 := by decide +kernel
theorem separate_ok : separate.Ok 11 := by decide +kernel

/-- Weights: `A - B z` at a shared ray, `w.getD z` at a private one. -/
def weight (A B : ℤ) (w : List ℤ) (a z : ℕ) : ℤ := if a = 0 then A - B * z else w.getD z 0

/-- What is known of the numbers at a ray, 11 bases, besides an extra condition `P`. -/
def Possible (a z q r s : ℕ) : Prop :=
  z + (q + r + s) + q + (if a = 0 then 2 else 1) ≤ 6 ∧ (if a = 0 then z ≤ 3 else if a = 1 then z = 1 ∨ z = 2 else z = 0)

instance (a z q r s : ℕ) : Decidable (Possible a z q r s) := by unfold Possible; infer_instance

/-- Every value is at most the weight. -/
def Cert.Fits (R : Cert) (A B : ℤ) (w : List ℤ) (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a < 3, ∀ z < 4, ∀ q < 6, ∀ r < 6, ∀ s < 6, Possible a z q r s → P a z q r s →
    R.value a z q r s ≤ weight A B w a z

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 400000 in
instance (R : Cert) (A B : ℤ) (w : List ℤ) (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) [∀ a z q r s, Decidable (P a z q r s)] :
    Decidable (R.Fits A B w P) := by unfold Cert.Fits; infer_instance

/-- Extra condition for row 1. -/
def P1 (a z q r _ : ℕ) : Prop := r + 2 * q + z + (2 - a) ≤ 5 ∧ (a = 0 → z ≠ 0)
/-- No extra condition for row 2. -/
def P2 (_ _ _ _ _ : ℕ) : Prop := True
/-- Extra condition for row 3. -/
def P3 (a z q _ _ : ℕ) : Prop := (a = 0 → q = 0 ∧ z ≤ 2) ∧ (a = 1 → q ≤ 1)

instance (a z q r s : ℕ) : Decidable (P1 a z q r s) := by unfold P1; infer_instance
instance (a z q r s : ℕ) : Decidable (P2 a z q r s) := by unfold P2; infer_instance
instance (a z q r s : ℕ) : Decidable (P3 a z q r s) := by unfold P3; infer_instance

theorem first_fits : first.Fits 12 4 [24, 24, 16] P1 := by decide +kernel
theorem general_fits : general.Fits 172 100 [720, 504, 272] P2 := by decide +kernel
theorem separate_fits : separate.Fits 34 14 [144, 105, 66] P3 := by decide +kernel

open Classical TriangleRules
open EndPrices
open SharedWinner (basesAt Shared)
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- What is known of the graph: all that the counting uses. -/
structure Facts (G : SimpleGraph V) : Prop where
  noSquare : NoSquare G
  flat : EndPrices.Flat G
  pair : ∀ v u, Partner G v u → kk G v + kk G u + 4 ≤ (bases G).card
  five : ∀ v, kk G v + (if IsShared G v then 2 else 1) + 5 ≤ (bases G).card
  card : (bases G).card = 11
  four : (Sh G).card = 4

theorem Eleven.facts (h : Eleven G x) : Facts G where
  noSquare := noSquare_of h.emb
  flat := h.flat
  pair := EndPrices.pairTheorem G x h.emb h.uncol h.flat
  five := kk_five h.emb h.uncol h.flat
  card := h.card
  four := by
    obtain ⟨c1, c2⟩ := counts h.flat
    have := h.rays; have := h.card
    rw [numShared_eq]; omega

theorem possible (F : Facts G) (v : V) :
    Possible (kind G v) (zz G v) (ends G 0 v) (ends G 1 v) (ends G 2 v) := by
  have h5 := F.five v
  rw [← kk_eq, F.card] at h5
  refine ⟨by simp only [kind_zero]; omega, ?_⟩
  have hz := zz_le F.noSquare F.flat (fun t ht => dd_le ht) v
  by_cases hs : IsShared G v
  · rw [if_pos (kind_zero.2 hs)]; exact zz_le_three F.four hs
  · rw [show cls G v = false from decide_eq_false hs] at hz
    simp only [maxz] at hz
    unfold kind
    split_ifs <;> omega

/-- **The three kinds of terms put together**, for 11 bases and four shared rays. -/
theorem bound (F : Facts G) {R : Cert} (hR : R.Ok 11) {A B : ℤ} {w : List ℤ}
    {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop} (hw : R.Fits A B w P)
    (hP : ∀ v, P (kind G v) (zz G v) (ends G 0 v) (ends G 1 v) (ends G 2 v)) :
    2 * R.h * numExtra G ≤ 4 * A + numWith G 0 * (3 * w.getD 0 0) + numWith G 1 * (2 * w.getD 1 0)
      + numWith G 2 * (w.getD 2 0 - 2 * B) - numWith G 3 * (6 * B) + 12 * R.α
      + R.β * (numWith G 0 * (11 - numWith G 0)) + R.γ * (numWith G 0 * (numWith G 0 - 1))
      + R.δ * (6 - 4 * numWith G 3 - 2 * numWith G 2) := by
  have h1 := cert F.noSquare F.flat F.pair (fun v => by have := F.five v; split_ifs at this <;> omega) (R := R) (by rw [F.card]; exact hR)
  have h2 : ∑ v, valueAt R G v ≤ ∑ v, (if IsShared G v then A - B * zz G v else w.getD (zz G v) 0) := by
    refine Finset.sum_le_sum fun v _ => ?_
    have p := possible F v
    have q1 : zz G v + (ends G 0 v + ends G 1 v + ends G 2 v) + ends G 0 v + 1 ≤ 6 := by
      have := p.1; split_ifs at this <;> omega
    have z4 : zz G v < 4 := by have := p.2; split_ifs at this <;> omega
    have := hw _ (kind_lt v) _ z4 _ (by omega) _ (by omega) _ (by omega) p (hP v)
    simp only [weight, kind_zero] at this
    exact this
  rw [sum_weights F.noSquare F.flat A B fun z => w.getD z 0,
    sum_numWith (G := G) (fun d => (3 - (d : ℤ)) * w.getD d 0 - B * ((d : ℤ) * (d - 1)))] at h2
  have s4 : numShared G = 4 := by rw [← numShared_eq]; exact F.four
  have e1 : ((NL G).card : ℤ) = 11 - numWith G 0 := by
    have := card_Lo_NL (G := G); rw [card_Lo, F.card] at this; omega
  have h3 : ∑ v, (if IsShared G v then (qq G v : ℤ) else 0) ≤ 6 - 4 * numWith G 3 - 2 * numWith G 2 := by
    have a := centre_pairs F.noSquare F.four
    rw [Finset.sum_add_distrib, sum_zz F.noSquare F.flat] at a
    rw [← Finset.sum_filter]
    change ∑ v ∈ Sh G, (qq G v : ℤ) ≤ _
    have : (∑ v ∈ Sh G, (qq G v : ℤ)) = ((∑ v ∈ Sh G, qq G v : ℕ) : ℤ) := by push_cast; rfl
    omega
  have h4 := mul_le_mul_of_nonneg_left h3 hR.2.2.2.1
  rw [card_Lo, e1, s4] at h1
  rw [s4] at h2
  push_cast at h1 h2 ⊢
  linarith

/-- The six possibilities. -/
theorem profile (F : Facts G) :
    (numWith G 0, numWith G 1, numWith G 2, numWith G 3) ∈
      ({(6, 3, 1, 1), (5, 5, 0, 1), (6, 2, 3, 0), (5, 4, 2, 0), (4, 6, 1, 0), (3, 8, 0, 0)} :
        Finset (ℕ × ℕ × ℕ × ℕ)) := by
  obtain ⟨c1, c2⟩ := profile_counts F.flat
  have a := centre_pairs F.noSquare F.four
  rw [Finset.sum_add_distrib, sum_zz F.noSquare F.flat] at a
  have b := three_le F.noSquare F.four
  rw [F.card] at c1
  rw [← numShared_eq, F.four] at c2
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  generalize numWith G 0 = t0 at *
  generalize numWith G 1 = t1 at *
  generalize numWith G 2 = t2 at *
  generalize numWith G 3 = t3 at *
  have b2 : t2 ≤ 3 := by omega
  interval_cases t3 <;> interval_cases t2 <;> simp <;> omega

theorem first_bound (F : Facts G) (h3 : numWith G 3 = 1) (h2 : numWith G 2 = 1) : 16 * numExtra G ≤ 638 := by
  have p := profile F
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at p
  have h := bound F first_ok first_fits fun v => ⟨?_, fun hk => zz_pos F.noSquare F.flat F.four h3 h2 (kind_zero.1 hk)⟩
  · rw [h3, h2, show numWith G 0 = 6 by omega, show numWith G 1 = 3 by omega] at h
    simp [first] at h; omega
  · have := touched_NL F.noSquare F.flat v
    have e := card_Lo_NL (G := G)
    rw [card_Lo, F.card] at e; omega

/-- Row 2 for all structures; it gives 39, and 38 if at most one base has two or more shared rays. -/
theorem general_bound (F : Facts G) :
    420 * (numExtra G : ℤ) ≤ 688 + 2160 * numWith G 0 + 1008 * numWith G 1 + 72 * numWith G 2
      - 600 * numWith G 3 + 384 + 12 * (numWith G 0 * (11 - numWith G 0))
      + 51 * (6 - 4 * numWith G 3 - 2 * numWith G 2) := by
  have h := bound F general_ok general_fits fun _ => trivial
  simp [general] at h
  linarith

theorem separate_bound (F : Facts G) (h3 : numWith G 3 = 0) (h2 : numWith G 2 = 2) (hc : NoCentrePair G) :
    84 * numExtra G ≤ 3266 := by
  have p := profile F
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at p
  have h := bound F separate_ok separate_fits fun v => ⟨fun hk => ⟨?_, ?_⟩, fun hk => ?_⟩
  · rw [h3, h2, show numWith G 0 = 5 by omega, show numWith G 1 = 4 by omega] at h
    simp [separate] at h; omega
  · rw [ends_zero]
    exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu =>
      hc v u (Finset.mem_filter.1 hu).2 (kind_zero.1 hk))
  · have hv := kind_zero.1 hk
    have hz := zz_sum F.noSquare v
    have hr := numBases_eq F.flat v
    rw [if_pos hv] at hz hr
    have : ∑ t ∈ basesAt (bases G) v, dd G t ≤ (basesAt (bases G) v).card • 2 := by
      refine Finset.sum_le_card_nsmul _ _ _ fun t ht => ?_
      have ht := (mem_basesAt.1 ht).1
      have := dd_le ht
      have : dd G t ≠ 3 := fun h => by
        have : t ∈ {t ∈ bases G | ({u ∈ t | IsShared G u} : Finset V).card = 3} := Finset.mem_filter.2 ⟨ht, h⟩
        exact Finset.card_ne_zero_of_mem this h3
      omega
    change _ ≤ numBases G v • 2 at this
    rw [hr] at this hz
    simp only [smul_eq_mul] at this
    omega
  · rw [ends_zero]
    unfold kind at hk
    split_ifs at hk with h5 h6
    · exact absurd hk (by norm_num)
    · exact one_centre F.noSquare F.flat F.four h3 h2 hc h5 h6

/-- **031 for graphs**: all that is used of the embedding and of "no colouring" is in `Facts`. -/
theorem cap_graph (F : Facts G) : numExtra G ≤ 39 := by
  have p := profile F
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at p
  have h := general_bound F
  rcases p with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · have := first_bound F d c; omega
  all_goals rw [a, b, c, d] at h; norm_num at h; omega

/-- At most one base with more than one shared ray, and it has two: at most 38. -/
theorem six_graph (F : Facts G) (h2 : numWith G 2 ≤ 1) (h3 : numWith G 3 = 0) : numExtra G ≤ 38 := by
  have p := profile F
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at p
  have h := general_bound F
  rcases p with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  all_goals first | omega | (rw [a, b, c, d] at h; norm_num at h; omega)

end EndpointCaps
