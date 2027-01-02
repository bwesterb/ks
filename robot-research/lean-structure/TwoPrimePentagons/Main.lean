import TwoPrimePentagons.Geometry
import TwoPrimePentagons.Table
import PrimeClearing.Two

/-!
# Pentagons of rational vectors with denominators at 3 and 5 only (math-model 110f)
-/

open PrimeClearing

namespace TwoPrimePentagons

/-- A cycle of five different rays, consecutive ones at a right angle: rational vectors of squared lengths 1, 2, 3, 5, 6, integral away from 3 and 5. -/
structure Pentagon (x : Fin 5 → Q3) (L : Fin 5 → ℤ) : Prop where
  len : ∀ i, dq (x i) (x i) = L i
  labels : ∀ i, L i = 1 ∨ L i = 2 ∨ L i = 3 ∨ L i = 5 ∨ L i = 6
  away : ∀ q : ℕ, q.Prime → q ≠ 3 → q ≠ 5 → ∀ i, AtV q (x i)
  adj : ∀ i, dq (x i) (x (i + 1)) = 0
  apart : ∀ i j, i ≠ j → Apart (x i) (x j)

/-- The squared cosine of the two neighbours of `x i`. -/
noncomputable def tt (x : Fin 5 → Q3) (i : Fin 5) : ℚ := co (x (i + 4)) (x (i + 1))

variable {x : Fin 5 → Q3} {L : Fin 5 → ℤ}

theorem Pentagon.shift (P : Pentagon x L) (s : Fin 5) : Pentagon (fun i => x (i + s)) fun i => L (i + s) where
  len i := P.len _
  labels i := P.labels _
  away q hq h3 h5 i := P.away q hq h3 h5 _
  adj i := by have := P.adj (i + s); rwa [show i + s + 1 = i + 1 + s by abel] at this
  apart i j h := P.apart _ _ fun e => h (add_right_cancel e)

theorem tt_shift (s i : Fin 5) : tt (fun i => x (i + s)) i = tt x (i + s) := by
  unfold tt; rw [show i + s + 4 = i + 4 + s by abel, show i + s + 1 = i + 1 + s by abel]

theorem Pentagon.pos (P : Pentagon x L) (i : Fin 5) : dq (x i) (x i) ≠ 0 := by
  rw [P.len]; have := P.labels i; exact_mod_cast (by omega : L i ≠ 0)

theorem Pentagon.prev (P : Pentagon x L) (i : Fin 5) : dq (x i) (x (i + 4)) = 0 := by
  have := P.adj (i + 4); rw [(by decide : ∀ i : Fin 5, i + 4 + 1 = i) i] at this; rw [dcomm]; exact this

/-- Every value lies strictly between nought and one. -/
theorem Pentagon.range (P : Pentagon x L) (i : Fin 5) : 0 < tt x i ∧ tt x i < 1 := by
  have a := P.pos (i + 4); have b := P.pos (i + 1)
  have a' := lt_of_le_of_ne (dq_nonneg _) a.symm; have b' := lt_of_le_of_ne (dq_nonneg _) b.symm
  have ne : ∀ i : Fin 5, i + 4 ≠ i + 1 ∧ i + 2 ≠ i + 4 ∧ i + 3 ≠ i + 1 := by decide
  constructor
  · refine div_pos (lt_of_le_of_ne (sq_nonneg _) fun e => ?_) (mul_pos a' b')
    have z : dq (x (i + 4)) (x (i + 1)) = 0 := pow_eq_zero_iff two_ne_zero |>.1 e.symm
    have h12 := P.adj (i + 1); have h23 := P.adj (i + 2); have h34 := P.adj (i + 3)
    rw [show i + 1 + 1 = i + 2 by abel] at h12; rw [show i + 2 + 1 = i + 3 by abel] at h23; rw [show i + 3 + 1 = i + 4 by abel] at h34
    obtain ⟨c, hc⟩ := no_four (a := x (i + 1)) (b := x (i + 3)) (u := x (i + 2)) (v := x (i + 4)) b (cr_ne a (P.apart _ _ (ne i).2.1)) h12 (by rw [dcomm]; exact z) (by rw [dcomm]; exact h23) h34
    exact P.apart _ _ (ne i).2.2 c hc
  · have g := cr_sq (x (i + 4)) (x (i + 1))
    have p := lt_of_le_of_ne (dq_nonneg _) (cr_ne b (P.apart _ _ (ne i).1)).symm
    unfold tt co; rw [div_lt_one (mul_pos a' b')]; linarith

/-- **The recurrence.** -/
theorem Pentagon.recur (P : Pentagon x L) (i : Fin 5) : tt x i = (1 - tt x (i + 3)) * (1 - tt x (i + 2)) := by
  have h12 := P.adj (i + 1); have h23 := P.adj (i + 2); have h34 := P.adj (i + 3)
  rw [show i + 1 + 1 = i + 2 by abel] at h12; rw [show i + 2 + 1 = i + 3 by abel] at h23; rw [show i + 3 + 1 = i + 4 by abel] at h34
  have r := recurrence (y := x (i + 4)) (z := x (i + 1)) (u := x (i + 3)) (v := x (i + 2)) (P.pos _) (P.pos _) (P.pos _) (P.pos _) (by rw [dcomm]; exact h34) h12 (by rw [dcomm]; exact h23)
  have e : ∀ i : Fin 5, i + 3 + 4 = i + 2 ∧ i + 3 + 1 = i + 4 ∧ i + 2 + 4 = i + 1 ∧ i + 2 + 1 = i + 3 := by decide
  unfold tt; rw [(e i).1, (e i).2.1, (e i).2.2.1, (e i).2.2.2]; exact r

theorem sqf {q : ℕ} (hq : q.Prime) {d : ℤ} (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6) : ¬(q : ℤ) ^ 2 ∣ d := fun h => by
  have := Int.le_of_dvd (by omega) h
  have q2 := hq.two_le
  have q3 : q ≤ 2 := by by_contra k; have : (3 : ℤ) ≤ q := by exact_mod_cast not_le.1 k
                        have d6 : d ≤ 6 := by omega
                        nlinarith
  have : q = 2 := by omega
  subst this; norm_num at h; omega

/-- **Trace denominators** at one position. -/
theorem Pentagon.at4 (P : Pentagon x L) (i : Fin 5) {r : ℕ} (hr : r.Prime) (c : r = 3 ∨ r = 5 → Nonsplit r (L i) ∨ (r : ℤ) ∣ L i ∧ ¬(r : ℤ) ^ 2 ∣ L i) : At r (4 * tt x i) := by
  have l1 := P.labels (i + 4); have l2 := P.labels (i + 1)
  by_cases h : r = 3 ∨ r = 5
  · exact at_mul hr (by simpa using at_int hr 4) (cos_at hr (P.len i) (P.len _) (P.len _) (c h) (sqf hr l1) (sqf hr l2) (P.prev i) (P.adj i))
  push Not at h
  have yz := at_dq hr (P.away r hr h.1 h.2 (i + 4)) (P.away r hr h.1 h.2 (i + 1))
  have e : 4 * tt x i = dq (x (i + 4)) (x (i + 1)) ^ 2 * (2 / (L (i + 4) : ℚ)) * (2 / (L (i + 1) : ℚ)) := by unfold tt co; rw [P.len, P.len]; ring
  have r3 : ¬(r : ℤ) ∣ 3 := fun k => h.1 ((Nat.prime_dvd_prime_iff_eq hr p3).1 (by exact_mod_cast k))
  have r5 : ¬(r : ℤ) ∣ 5 := fun k => h.2 ((Nat.prime_dvd_prime_iff_eq hr p5).1 (by exact_mod_cast k))
  have half : ∀ {l : ℤ}, (l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 5 ∨ l = 6) → At r (2 / (l : ℚ)) := fun hl => by
    rcases hl with e | e | e | e | e <;> subst e
    · simpa using at_int hr 2
    · simpa using at_int hr 1
    · exact at_cancel hr r3 (by have := at_int hr 2; push_cast at this ⊢; convert this using 1; norm_num)
    · exact at_cancel hr r5 (by have := at_int hr 2; push_cast at this ⊢; convert this using 1; norm_num)
    · exact at_cancel hr r3 (by have := at_int hr 1; push_cast at this ⊢; convert this using 1; norm_num)
  rw [e]; exact at_mul hr (at_mul hr (at_pow hr yz 2) (half l1)) (half l2)

theorem Pentagon.square (P : Pentagon x L) (i : Fin 5) : ∃ s : ℚ, tt x i * (1 - tt x i) = L i * s ^ 2 :=
  square_class (by have := P.labels i; omega) (P.len i) (P.pos _) (P.pos _) (P.prev i) (P.adj i)

/-- The value of a position, with the exponent of its denominator. -/
def Kind (d : ℤ) (k : ℕ) (t : ℚ) : Prop := k = 0 ∧ Quarter t ∨ 0 < k ∧ (d = 1 ∧ Value 1 (5 : ℕ) (-4) 3 k t ∨ d = 6 ∧ Value 6 (5 : ℕ) (-1) 2 k t ∨ d = 5 ∧ Value 5 (3 : ℕ) (-2) 1 k t ∨ d = 2 ∧ Value 2 (3 : ℕ) 1 2 k t)

theorem Pentagon.kind (P : Pentagon x L) (i : Fin 5) : ∃ k : ℕ, Pos (o 3 (tt x i)) (o 3 (1 - tt x i)) (o 5 (tt x i)) (o 5 (1 - tt x i)) k ∧ Kind (L i) k (tt x i) := by
  obtain ⟨t0, t1⟩ := P.range i
  have sq := P.square i
  have A := fun {r : ℕ} hr c => P.at4 i (r := r) hr c
  rcases P.labels i with e | e | e | e | e <;> rw [e] at sq A
  · obtain ⟨k, h1, h2⟩ := rowA ⟨t0, t1, sq, fun r hr ne => A hr fun h => by rcases h with rfl | rfl; exacts [Or.inl ns31, absurd rfl ne]⟩
    exact ⟨k, h1, h2.imp id fun h => ⟨h.1, Or.inl ⟨e, h.2⟩⟩⟩
  · obtain ⟨k, h1, h2⟩ := rowC ⟨t0, t1, sq, fun r hr ne => A hr fun h => by rcases h with rfl | rfl; exacts [absurd rfl ne, Or.inl ns52]⟩
    exact ⟨k, h1, h2.imp id fun h => ⟨h.1, Or.inr (Or.inr (Or.inr ⟨e, h.2⟩))⟩⟩
  · -- `W`: an integral trace
    have int := at_all_int (a := fun _ => 4 * tt x i) fun q hq _ => A hq fun h => by rcases h with rfl | rfl; exacts [Or.inr (by decide), Or.inl ns53]
    obtain ⟨z, hz⟩ := int
    have q := quarter_of_int t0 t1 (n := z 0 - 2) (by have := hz 0; push_cast; rw [← this])
    exact ⟨0, quarter_orders q, Or.inl ⟨rfl, q⟩⟩
  · obtain ⟨k, h1, h2⟩ := rowB ⟨t0, t1, sq, fun r hr ne => A hr fun h => by rcases h with rfl | rfl; exacts [absurd rfl ne, Or.inr (by decide)]⟩
    exact ⟨k, h1, h2.imp id fun h => ⟨h.1, Or.inr (Or.inr (Or.inl ⟨e, h.2⟩))⟩⟩
  · obtain ⟨k, h1, h2⟩ := rowD ⟨t0, t1, sq, fun r hr ne => A hr fun h => by rcases h with rfl | rfl; exacts [Or.inr (by decide), absurd rfl ne]⟩
    exact ⟨k, h1, h2.imp id fun h => ⟨h.1, Or.inr (Or.inl ⟨e, h.2⟩)⟩⟩

/-- **No exponent exceeds four** (section 3). -/
theorem exponents (P : Pentagon x L) (i : Fin 5) : ∃ k : ℕ, k ≤ 4 ∧ Kind (L i) k (tt x i) := by
  haveI := Fact.mk p3; haveI := Fact.mk p5
  wlog i0 : i = 0 generalizing i x L
  · have := this (P.shift i) 0 rfl
    rwa [tt_shift, zero_add] at this
  subst i0
  choose k hk hK using P.kind
  have sum : ∀ (q : ℕ) [Fact q.Prime] (i : Fin 5), o q (tt x i) = o q (1 - tt x (i + 3)) + o q (1 - tt x (i + 2)) := fun q _ i => by
    rw [P.recur i]; exact padicValRat.mul (by linarith [(P.range (i + 3)).2]) (by linarith [(P.range (i + 2)).2])
  have b := bound (fun j => o 3 (1 - tt x (2 * j))) (fun j => o 5 (1 - tt x (2 * j))) (fun j => k (2 * j))
    (by have := hk 0; rw [sum 3, sum 5] at this; exact this)
    (by have := hk 2; rw [sum 3, sum 5] at this; exact this)
    (by have := hk 4; rw [sum 3, sum 5] at this; exact this)
    (by have := hk 1; rw [sum 3, sum 5] at this; exact this)
    (by have := hk 3; rw [sum 3, sum 5] at this; exact this)
  exact ⟨k 0, by exact_mod_cast b, hK 0⟩

theorem quarter_label {d : ℤ} (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6) {t : ℚ} (q : Quarter t) (sq : ∃ s : ℚ, t * (1 - t) = d * s ^ 2) : (d, t) ∈ values := by
  obtain ⟨s, hs⟩ := sq
  have small : ∀ {m n : ℤ}, m * m = n → n ≤ 18 → m ∈ Finset.Icc (-4 : ℤ) 4 := fun {m n} h hn => by rw [Finset.mem_Icc]; constructor <;> nlinarith
  rcases q with rfl | rfl | rfl
  · obtain ⟨m, hm⟩ := int_square (n := 3 * d) (r := 4 * d * s) (by push_cast; linear_combination (-16 * (d : ℚ)) * hs)
    have := small hm (by omega)
    have no : ∀ d ∈ ({1, 2, 3, 5, 6} : Finset ℤ), ∀ m ∈ Finset.Icc (-4 : ℤ) 4, m * m = 3 * d → (d, (1 / 4 : ℚ)) ∈ values := by decide +kernel
    exact no d (by simp; omega) m this hm
  · obtain ⟨m, hm⟩ := int_square (n := d) (r := 2 * d * s) (by push_cast; linear_combination (-4 * (d : ℚ)) * hs)
    have := small hm (by omega)
    have no : ∀ d ∈ ({1, 2, 3, 5, 6} : Finset ℤ), ∀ m ∈ Finset.Icc (-4 : ℤ) 4, m * m = d → (d, (1 / 2 : ℚ)) ∈ values := by decide +kernel
    exact no d (by simp; omega) m this hm
  · obtain ⟨m, hm⟩ := int_square (n := 3 * d) (r := 4 * d * s) (by push_cast; linear_combination (-16 * (d : ℚ)) * hs)
    have := small hm (by omega)
    have no : ∀ d ∈ ({1, 2, 3, 5, 6} : Finset ℤ), ∀ m ∈ Finset.Icc (-4 : ℤ) 4, m * m = 3 * d → (d, (3 / 4 : ℚ)) ∈ values := by decide +kernel
    exact no d (by simp; omega) m this hm

/-- The values with exponent from one to four, for one basic solution and all units. -/
def good (d : ℤ) (p : ℕ) (a0 b0 : ℤ) : Prop := ∀ k ∈ Finset.Icc 1 4, ∀ u ∈ Finset.Icc (-1 : ℤ) 1, ∀ v ∈ Finset.Icc (-1 : ℤ) 1, u ^ 2 + d * v ^ 2 = 1 →
  (d, (1 + ((u * (pw d a0 b0 k).1 - d * v * (pw d a0 b0 k).2 : ℤ) : ℚ) / (p : ℚ) ^ k) / 2) ∈ values
instance (d : ℤ) (p : ℕ) (a0 b0 : ℤ) : Decidable (good d p a0 b0) := by unfold good; infer_instance

theorem value_mem {d : ℤ} {p : ℕ} {a0 b0 : ℤ} (d1 : 1 ≤ d) (p0 : p ≠ 0) (g : good d p a0 b0) {k : ℕ} (k0 : 0 < k) (k4 : k ≤ 4) {t : ℚ} (h : Value d p a0 b0 k t) : (d, t) ∈ values := by
  obtain ⟨u, v, un, e⟩ := h
  have pk : (p : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast p0)
  have hu : u ^ 2 ≤ 1 := by nlinarith [mul_nonneg (by omega : 0 ≤ d) (sq_nonneg v)]
  have hv : v ^ 2 ≤ 1 := by nlinarith [sq_nonneg u, mul_le_mul_of_nonneg_right d1 (sq_nonneg v)]
  have m := g k (Finset.mem_Icc.2 ⟨k0, k4⟩) u (Finset.mem_Icc.2 ⟨by nlinarith, by nlinarith⟩) v (Finset.mem_Icc.2 ⟨by nlinarith, by nlinarith⟩) un
  have : t = (1 + ((u * (pw d a0 b0 k).1 - d * v * (pw d a0 b0 k).2 : ℤ) : ℚ) / (p : ℚ) ^ k) / 2 := by
    rw [← e]; push_cast; field_simp; ring
  rw [this]; exact m

/-- **Every value is one of 43** (section 4). -/
theorem Pentagon.mem (P : Pentagon x L) (i : Fin 5) : (L i, tt x i) ∈ values := by
  obtain ⟨k, k4, h⟩ := exponents P i
  rcases h with ⟨-, q⟩ | ⟨k0, h⟩
  · exact quarter_label (P.labels i) q (P.square i)
  · rcases h with ⟨e, v⟩ | ⟨e, v⟩ | ⟨e, v⟩ | ⟨e, v⟩ <;> rw [e]
    · exact value_mem (by decide) (by decide) (by decide +kernel) k0 k4 v
    · exact value_mem (by decide) (by decide) (by decide +kernel) k0 k4 v
    · exact value_mem (by decide) (by decide) (by decide +kernel) k0 k4 v
    · exact value_mem (by decide) (by decide) (by decide +kernel) k0 k4 v

/-- **The theorem of 110f**: the word of labels with the five squared cosines is one of the twelve rows, up to the starting point and the direction. -/
theorem twelve (P : Pentagon x L) : InRows [(L 0, tt x 0), (L 1, tt x 1), (L 2, tt x 2), (L 3, tt x 3), (L 4, tt x 4)] := by
  have r1 := P.recur 1; have r3 := P.recur 3; have r2 := P.recur 2; have r4 := P.recur 4; have r0 := P.recur 0
  have f : (1 : Fin 5) + 3 = 4 ∧ (1 : Fin 5) + 2 = 3 ∧ (3 : Fin 5) + 3 = 1 ∧ (3 : Fin 5) + 2 = 0 ∧ (2 : Fin 5) + 3 = 0 ∧ (2 : Fin 5) + 2 = 4 ∧ (4 : Fin 5) + 3 = 2 ∧ (4 : Fin 5) + 2 = 1 ∧ (0 : Fin 5) + 3 = 3 ∧ (0 : Fin 5) + 2 = 2 := by decide
  rw [f.1, f.2.1] at r1; rw [f.2.2.1, f.2.2.2.1] at r3; rw [f.2.2.2.2.1, f.2.2.2.2.2.1] at r2; rw [f.2.2.2.2.2.2.1, f.2.2.2.2.2.2.2.1] at r4; rw [f.2.2.2.2.2.2.2.2.1, f.2.2.2.2.2.2.2.2.2] at r0
  have n3 : 1 - tt x 3 ≠ 0 := by linarith [(P.range 3).2]
  refine finite (P.mem 0) (P.mem 1) (P.mem 2) (P.mem 3) (P.mem 4) ?_ ?_ ?_
  · simp only; linarith
  · simp only; rw [eq_div_iff n3]; linear_combination (1 - tt x 3) * r2 - (1 - tt x 0) * r1
  · simp only; rw [eq_div_iff n3]; linear_combination (1 - tt x 3) * r4 - (1 - tt x 1) * r0
end TwoPrimePentagons
