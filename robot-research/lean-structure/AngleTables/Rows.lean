import AngleTables.Local
import AngleTables.Tasks
import MarkedComparisons.Local

/-!
# From finished problems to rows of the tables

Labels, normalisation of the positions (rotation by 90 degrees, reflection), and the list of the problems needed for each
row.  A problem counts as finished if `PT` or `CT` holds; `Estimates.lean` puts in the runs.
-/

namespace AngleTables

open Finset hiding fold
open WeightedWinners
open TurnsHarmonic (Pairing cnt)
open MarkedComparisons (Nbr lratio lres lmult lmove cnum PrivateBound CentreBound cratio)

/-- A finished problem for private rays with the bound `C`. -/
structure PT (C : ℤ) (t : Task) : Prop where
  good : t.good
  cen : t.cen = false
  z : t.z = false
  ok : t.OK 0 0
  cap : (t.cap : ℤ) = 768 * (C - (t.sl.map Lab.mv).sum) + 2772000 * (t.sl.map fun l => (l.mu : ℤ)).sum

/-- A finished problem for centres with the bound `C`. -/
structure CT (z0 : ℕ) (C : ℤ) (t : Task) : Prop where
  good : t.good
  cen : t.cen = true
  z : t.z = decide (z0 = 1)
  ok : ∀ a, 0 ≤ a → a < 192 → t.OK a (a + 1)
  win : ∀ v ∈ t.win, v.1 = 0 ∧ v.2.1 = 768
  res : ∀ l ∈ t.sl, l.res = 0
  cap : (t.cap : ℤ) = 768 * C + 2772000 * (z0 + 2 * (t.sl.map fun l => (l.mu : ℤ)).sum)

/-- The label of a blocker. -/
def labOf : Nbr → Bool → Bool → Lab
  | .low, _, _ => .b
  | .high, _, _ => .a
  | .priv, false, false => .n
  | .priv, true, false => .t
  | .priv, false, true => .r
  | .priv, true, true => .d

theorem labOf_ratio (k : Nbr) (s r : Bool) : (labOf k s r).ratio = lratio k s r := by
  cases k <;> cases s <;> cases r <;> simp [labOf, Lab.ratio, lratio]
theorem labOf_res (k : Nbr) (s r : Bool) : ((labOf k s r).res : ℝ) = lres k s r := by
  cases k <;> cases s <;> cases r <;> simp [labOf, Lab.res, lres]
theorem labOf_mu (k : Nbr) (s r : Bool) : ((labOf k s r).mu : ℝ) = lmult k := by
  cases k <;> cases s <;> cases r <;> simp [labOf, Lab.mu, lmult]
theorem labOf_mv {m : ℕ} (hm : 2 ≤ m) (k : Nbr) (s r : Bool) : ((labOf k s r).mv : ℝ) = lmove m k s r := by
  cases k <;> cases s <;> cases r <;> simp [labOf, Lab.mv, lmove, hm]

theorem sum_perm {m : ℕ} {lab : Fin m → Lab} {l : List Lab} (hp : (List.ofFn lab).Perm l) (f : Lab → ℤ) :
    ∑ i, (f (lab i) : ℝ) = ((l.map f).sum : ℤ) := by
  rw [← (hp.map f).sum_eq, List.map_ofFn, List.sum_ofFn]; push_cast; rfl

/-- One finished problem, for one choice of the marks. -/
theorem priv_row {m : ℕ} (hm : 2 ≤ m) {t : Task} {C : ℤ} (ht : PT C t) {k : Fin m → Nbr} {S R : Fin m → Bool}
    (hp : (List.ofFn fun i => labOf (k i) (S i) (R i)).Perm t.sl) {a b c : TriangleRules.E} (hF : Polygon.Frame a b c) (θ : Fin m → ℝ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (q : ℤ)
    (hw : ∀ i, ∃ w : ℤ, ((t.wof (labOf (k i) (S i) (R i))).1 : ℝ) ≤ ε * (θ i / hh 768) + 384 * q + 768 * w ∧
      ε * (θ i / hh 768) + 384 * q + 768 * w ≤ (t.wof (labOf (k i) (S i) (R i))).2.1) :
    ∃ M : Finset (Fin m × Fin m), Pairing M ∧
      10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c (fun _ : Fin 1 => 0) θ fun i => lratio (k i) (S i) (R i))
        + ∑ i, max 0 (18000 * MarkedComparisons.pen (θ i) - lres (k i) (S i) (R i))
        + 3000 * ∑ i, lmult (k i) * TurnsHarmonic.jc (TurnsHarmonic.F2 (θ i))
        - ∑ p ∈ M, max 0 (18000 * MarkedComparisons.rew (θ p.1) (θ p.2) - lres (k p.1) (S p.1) (R p.1) - lres (k p.2) (S p.2) (R p.2))
        + ∑ i, lmove m (k i) (S i) (R i) ≤ C := by
  have : NeZero m := ⟨by omega⟩
  have e1 := sum_perm hp Lab.mv
  have e2 := sum_perm hp fun l => (l.mu : ℤ)
  have hc : (t.cap : ℝ) = 768 * (C - ∑ i, ((labOf (k i) (S i) (R i)).mv : ℝ)) + 2772000 * ∑ i, ((labOf (k i) (S i) (R i)).mu : ℝ) := by
    have : (t.cap : ℝ) = ((t.cap : ℤ) : ℝ) := by norm_cast
    rw [this, ht.cap, e1]
    simp only [Int.cast_natCast] at e2
    rw [e2]; push_cast; ring
  obtain ⟨M, h1, h2⟩ := private_task (lab := fun i => labOf (k i) (S i) (R i)) ht.good ht.cen ht.z ht.ok hp hc hF θ hε q hw
  refine ⟨M, h1, ?_⟩
  simp only [labOf_ratio, labOf_res, labOf_mu, labOf_mv hm] at h2
  linarith

/-- All blockers on the full circle. -/
theorem full {m : ℕ} {t : Task} {lab : Fin m → Lab} (θ : Fin m → ℝ) (h : ∀ i, t.wof (lab i) = (0, 768, 10)) (i : Fin m) :
    ∃ w : ℤ, ((t.wof (lab i)).1 : ℝ) ≤ (1 : ℤ) * (θ i / hh 768) + 384 * (0 : ℤ) + 768 * w ∧
      (1 : ℤ) * (θ i / hh 768) + 384 * (0 : ℤ) + 768 * w ≤ (t.wof (lab i)).2.1 := by
  obtain ⟨w, h1, h2⟩ := norm_theta (θ i / hh 768)
  exact ⟨w, by rw [h]; push_cast; linarith, by rw [h]; push_cast; linarith⟩

def nb (k : Nbr) : ℕ := if k = .priv then 0 else 1

theorem cnum_eq {m : ℕ} (k : Fin m → Nbr) : cnum k = ∑ i, nb (k i) := by
  unfold cnum nb
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k i = .priv <;> simp [h]

def allN : List Nbr := [.priv, .low, .high]
theorem mem_allN (k : Nbr) : k ∈ allN := by cases k <;> simp [allN]

/-! ### Two extra neighbours -/

def ts2 : List Task := [p_nn, p_bn, p_bb, p_an, p_rn, p_rr, p_ar, p_br]

theorem dec2 : ∀ a ∈ allN, ∀ b ∈ allN, ∀ r ∈ [false, true], ∀ s ∈ [false, true], (r = true → a = .priv) → (s = true → b = .priv) →
    (a = .high ∨ b = .high → 2 + (nb a + nb b) ≤ 3) →
    ∃ t ∈ ts2, [labOf a false r, labOf b false s].Perm t.sl ∧ t.wof (labOf a false r) = (0, 768, 10) ∧
      t.wof (labOf b false s) = (0, 768, 10) := by decide +kernel

theorem mem_bool (b : Bool) : b ∈ [false, true] := by cases b <;> simp

theorem row2 (H : ∀ t ∈ ts2, PT 289060 t) (k : Fin 2 → Nbr) (hh' : ∀ i, k i = .high → 2 + cnum k ≤ 3) : PrivateBound k 289060 := by
  intro a b c hF θ
  refine ⟨fun _ => false, by simp, fun R hR => ?_⟩
  rw [cnum_eq, Fin.sum_univ_two] at hh'
  obtain ⟨t, ht, h1, h2, h3⟩ := dec2 _ (mem_allN (k 0)) _ (mem_allN (k 1)) _ (mem_bool (R 0)) _ (mem_bool (R 1))
    (fun h => (hR 0 h).1) (fun h => (hR 1 h).1) (fun h => h.elim (hh' 0) (hh' 1))
  exact_mod_cast priv_row le_rfl (H t ht) (S := fun _ => false) (R := R) (by simpa [List.ofFn_succ] using h1) hF θ (Or.inl rfl) 0
    (full θ fun i => by fin_cases i; exacts [h2, h3])

/-! ### Three -/

theorem perm3 {α : Type} (f : Fin 3 → α) {i j l : Fin 3} (h1 : i ≠ j) (h2 : l ≠ i) (h3 : l ≠ j) : (List.ofFn f).Perm [f i, f j, f l] := by
  have : ∀ i j l : Fin 3, i ≠ j → l ≠ i → l ≠ j → (List.finRange 3).Perm [i, j, l] := by decide
  have := (this i j l h1 h2 h3).map f
  rwa [← List.ofFn_eq_map] at this

def ts3 : List Task := [q_bnn, q_bnr, q_brr, p_ttn, p_ttr, p_ttb, p_tdn, p_tdr, p_tdb, p_ddn, p_ddr, p_ddb, p_btn, p_btr, p_bdn, p_bdr]

/-- The window of a blocker of the pair in one quarter. -/
def wp (l : Lab) : ℕ × ℕ × ℕ := if l = .b then (36, 348, 9) else (0, 384, 9)

/-- A centre near a mate. -/
theorem dec3a : ∀ r ∈ [false, true], ∀ s ∈ [false, true], ∃ t ∈ ts3,
    [Lab.b, labOf .priv false r, labOf .priv false s].Perm t.sl ∧ t.wof .b = (0, 36, 6) ∧
      t.wof (labOf .priv false r) = (0, 768, 10) ∧ t.wof (labOf .priv false s) = (0, 768, 10) := by decide +kernel

/-- The private ones of a pair are marked. -/
def pm (k : Nbr) : Bool := match k with | .priv => true | _ => false

theorem dec3b : ∀ a ∈ allN, ∀ b ∈ allN, ∀ c ∈ allN, nb a + nb b + nb c ≤ 1 → a ≠ .high → b ≠ .high → c ≠ .high →
    ∀ r ∈ [false, true], ∀ s ∈ [false, true], ∀ u ∈ [false, true],
    (r = true → a = .priv) → (s = true → b = .priv) → (u = true → c = .priv) → ∃ t ∈ ts3,
    [labOf a (pm a) r, labOf b (pm b) s, labOf c false u].Perm t.sl ∧ t.wof (labOf a (pm a) r) = wp (labOf a (pm a) r) ∧
      t.wof (labOf b (pm b) s) = wp (labOf b (pm b) s) ∧ t.wof (labOf c false u) = (0, 768, 10) := by decide +kernel

theorem wp_of {k : Nbr} {r : Bool} (h' : k ≠ .high) {x : ℝ} {ε : ℤ} (q w : ℤ) (h0 : 0 ≤ ε * x + 384 * q + 768 * w) (h1 : ε * x + 384 * q + 768 * w ≤ 384)
    (h2 : k = .low → 36 ≤ ε * x + 384 * q + 768 * w ∧ ε * x + 384 * q + 768 * w ≤ 348) :
    ((wp (labOf k (pm k) r)).1 : ℝ) ≤ ε * x + 384 * q + 768 * w ∧ ε * x + 384 * q + 768 * w ≤ (wp (labOf k (pm k) r)).2.1 := by
  cases k with
  | high => exact absurd rfl h'
  | low => have := h2 rfl; simpa [wp, labOf] using this
  | priv => cases r <;> simpa [wp, labOf, pm] using And.intro h0 h1

theorem fin3_cover (i j l : Fin 3) : i ≠ j → l ≠ i → l ≠ j → ∀ x, x = i ∨ x = j ∨ x = l := by
  revert i j l; decide
theorem fin3_third (i j : Fin 3) : i ≠ j → ∃ l, l ≠ i ∧ l ≠ j := by revert i j; decide
theorem fin3_two (i : Fin 3) : ∃ j l, i ≠ j ∧ l ≠ i ∧ l ≠ j := by revert i; decide
theorem fin3_pigeon (p : Fin 3 → Bool) : ∃ i j, i ≠ j ∧ p i = p j := by revert p; decide

theorem row3 (H : ∀ t ∈ ts3, PT 333980 t) (k : Fin 3 → Nbr) (hq : cnum k ≤ 1) (hh' : ∀ i, k i ≠ .high) : PrivateBound k 333980 := by
  intro a b c hF θ
  rw [cnum_eq] at hq
  have hs3 : ∀ {i j l : Fin 3}, i ≠ j → l ≠ i → l ≠ j → nb (k i) + nb (k j) + nb (k l) ≤ 1 := fun h1 h2 h3 => by
    have := (perm3 (fun i => nb (k i)) h1 h2 h3).sum_eq
    rw [List.sum_ofFn] at this
    simp at this; omega
  by_cases near : ∃ i, k i = .low ∧ ∃ ε q : ℤ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * (θ i / hh 768) + 384 * q ∧ ε * (θ i / hh 768) + 384 * q ≤ 36
  · obtain ⟨i, hi, ε, q, hε, q0, q1⟩ := near
    obtain ⟨j, l, d1, d2, d3⟩ := fin3_two i
    have s := hs3 d1 d2 d3
    have kj : k j = .priv := by by_contra hn; simp [nb, hi, hn] at s; omega
    have kl : k l = .priv := by by_contra hn; simp [nb, hi, hn] at s
    refine ⟨fun _ => false, by simp, fun R hR => ?_⟩
    obtain ⟨t, ht, h1, h2, h3, h4⟩ := dec3a _ (mem_bool (R j)) _ (mem_bool (R l))
    have li : labOf (k i) false (R i) = .b := by rw [hi]; rfl
    refine mod_cast priv_row (by norm_num) (H t ht) (S := fun _ => false) (R := R)
      ((perm3 (fun i => labOf (k i) false (R i)) d1 d2 d3).trans (by rw [li, kj, kl]; exact h1)) hF θ hε q fun x => ?_
    rcases fin3_cover i j l d1 d2 d3 x with rfl | rfl | rfl
    · exact ⟨0, by rw [li, h2]; push_cast; linarith, by rw [li, h2]; push_cast; linarith⟩
    · obtain ⟨w, w1, w2⟩ := norm_theta (ε * (θ x / hh 768) + 384 * q)
      exact ⟨w, by rw [kj, h3]; push_cast; linarith, by rw [kj, h3]; push_cast; linarith⟩
    · obtain ⟨w, w1, w2⟩ := norm_theta (ε * (θ x / hh 768) + 384 * q)
      exact ⟨w, by rw [kl, h4]; push_cast; linarith, by rw [kl, h4]; push_cast; linarith⟩
  · choose w w1 w2 using fun i => norm_theta (θ i / hh 768)
    obtain ⟨i, j, d1, hp⟩ := fin3_pigeon fun i => decide (θ i / hh 768 + 768 * w i < 384)
    obtain ⟨l, d2, d3⟩ := fin3_third i j d1
    obtain ⟨q, hqq⟩ : ∃ q : ℤ, ∀ x, x = i ∨ x = j → 0 ≤ ((1 : ℤ) : ℝ) * (θ x / hh 768) + 384 * q + 768 * w x ∧
        ((1 : ℤ) : ℝ) * (θ x / hh 768) + 384 * q + 768 * w x ≤ 384 := by
      by_cases hc : θ i / hh 768 + 768 * w i < 384
      · have hc' : θ j / hh 768 + 768 * w j < 384 := by simpa [hc] using hp
        refine ⟨0, ?_⟩
        rintro x (rfl | rfl)
        · have := w1 x; push_cast; constructor <;> linarith
        · have := w1 x; push_cast; constructor <;> linarith
      · have hc' : ¬ θ j / hh 768 + 768 * w j < 384 := by simpa [hc] using hp
        refine ⟨-1, ?_⟩
        rintro x (rfl | rfl)
        · have := w2 x; push_cast; constructor <;> linarith
        · have := w2 x; push_cast; constructor <;> linarith
    have far : ∀ x, x = i ∨ x = j → k x = .low → 36 ≤ ((1 : ℤ) : ℝ) * (θ x / hh 768) + 384 * q + 768 * w x ∧
        ((1 : ℤ) : ℝ) * (θ x / hh 768) + 384 * q + 768 * w x ≤ 348 := fun x hx hk => by
      obtain ⟨u1, u2⟩ := hqq x hx
      constructor
      · by_contra hn
        exact near ⟨x, hk, 1, q + 2 * w x, Or.inl rfl, by push_cast at u1 ⊢; linarith, by push_cast at hn ⊢; linarith⟩
      · by_contra hn
        exact near ⟨x, hk, -1, 1 - q - 2 * w x, Or.inr rfl, by push_cast at u2 ⊢; linarith, by push_cast at hn ⊢; linarith⟩
    let S : Fin 3 → Bool := fun x => if x = l then false else pm (k x)
    have Sl : S l = false := by simp [S]
    have Si : S i = pm (k i) := by simp [S, d2.symm]
    have Sj : S j = pm (k j) := by simp [S, d3.symm]
    refine ⟨S, fun x hx => ⟨?_, by omega⟩, fun R hR => ?_⟩
    · simp only [S] at hx
      split_ifs at hx
      cases hk : k x <;> simp [hk, pm] at hx ⊢
    obtain ⟨t, ht, h1, h2, h3, h4⟩ := dec3b _ (mem_allN (k i)) _ (mem_allN (k j)) _ (mem_allN (k l)) (hs3 d1 d2 d3) (hh' i) (hh' j) (hh' l)
      _ (mem_bool (R i)) _ (mem_bool (R j)) _ (mem_bool (R l)) (fun h => (hR i h).1) (fun h => (hR j h).1) (fun h => (hR l h).1)
    refine mod_cast priv_row (by norm_num) (H t ht) (S := S) (R := R)
      ((perm3 (fun i => labOf (k i) (S i) (R i)) d1 d2 d3).trans (by rw [Sl, Si, Sj]; exact h1)) hF θ (Or.inl rfl) q fun x => ?_
    rcases fin3_cover i j l d1 d2 d3 x with rfl | rfl | rfl
    · refine ⟨w x, ?_⟩
      rw [Si, h2]
      exact wp_of (hh' x) q (w x) (hqq x (Or.inl rfl)).1 (hqq x (Or.inl rfl)).2 (far x (Or.inl rfl))
    · refine ⟨w x, ?_⟩
      rw [Sj, h3]
      exact wp_of (hh' x) q (w x) (hqq x (Or.inr rfl)).1 (hqq x (Or.inr rfl)).2 (far x (Or.inr rfl))
    · obtain ⟨w', u1, u2⟩ := norm_theta (((1 : ℤ) : ℝ) * (θ x / hh 768) + 384 * q)
      exact ⟨w', by rw [Sl, h4]; push_cast at u1 ⊢; linarith, by rw [Sl, h4]; push_cast at u2 ⊢; linarith⟩

theorem dec32 : ∀ a ∈ allN, ∀ b ∈ allN, ∀ c ∈ allN, nb a + nb b + nb c = 2 → a ≠ .high → b ≠ .high → c ≠ .high →
    [labOf a false false, labOf b false false, labOf c false false].Perm p_bbn.sl := by decide +kernel

/-- The labels that occur are on the full circle. -/
theorem full_of {m : ℕ} {t : Task} {lab : Fin m → Lab} (hp : (List.ofFn lab).Perm t.sl)
    (h : ∀ l ∈ t.sl, t.wof l = (0, 768, 10)) (i : Fin m) : t.wof (lab i) = (0, 768, 10) :=
  h _ (hp.mem_iff.1 (List.mem_ofFn.2 ⟨i, rfl⟩))

theorem not_marked {m : ℕ} {k : Fin m → Nbr} {R : Fin m → Bool} (hR : ∀ i, R i = true → k i = .priv ∧ m + cnum k ≤ 4)
    (h : 5 ≤ m + cnum k) : R = fun _ => false := by
  funext i
  by_contra hn
  have := (hR i (by simpa using hn)).2
  omega

theorem row32 (H : PT 339700 p_bbn) (k : Fin 3 → Nbr) (hq : cnum k = 2) (hh' : ∀ i, k i ≠ .high) : PrivateBound k 339700 := by
  intro a b c hF θ
  refine ⟨fun _ => false, by simp, fun R hR => ?_⟩
  obtain rfl := not_marked hR (by omega)
  rw [cnum_eq, Fin.sum_univ_three] at hq
  have h1 := dec32 _ (mem_allN (k 0)) _ (mem_allN (k 1)) _ (mem_allN (k 2)) hq (hh' 0) (hh' 1) (hh' 2)
  have hp : (List.ofFn fun i => labOf (k i) false false).Perm p_bbn.sl := by simpa [List.ofFn_succ] using h1
  exact_mod_cast priv_row (by norm_num) H (S := fun _ => false) (R := fun _ => false) hp hF θ (Or.inl rfl) 0
    (full θ (full_of hp (by decide +kernel)))

/-! ### Four and five -/

def ts4 : List Task := [p_tttt, p_dttt, p_ddtt, p_dddt, p_dddd]

theorem dec4 : ∀ a ∈ [false, true], ∀ b ∈ [false, true], ∀ c ∈ [false, true], ∀ d ∈ [false, true], ∃ t ∈ ts4,
    [labOf .priv true a, labOf .priv true b, labOf .priv true c, labOf .priv true d].Perm t.sl := by decide +kernel
theorem full4 : ∀ t ∈ ts4, ∀ l ∈ t.sl, t.wof l = (0, 768, 10) := by decide +kernel

theorem privs {m : ℕ} {k : Fin m → Nbr} (h : cnum k = 0) (i : Fin m) : k i = .priv := by
  rw [cnum_eq, Finset.sum_eq_zero_iff] at h
  have := h i (Finset.mem_univ _)
  by_contra hn
  simp [nb, hn] at this

theorem row4 (H : ∀ t ∈ ts4, PT 378900 t) (k : Fin 4 → Nbr) (hq : cnum k = 0) : PrivateBound k 378900 := by
  intro a b c hF θ
  have hk : k = fun _ => .priv := funext (privs hq)
  subst hk
  refine ⟨fun _ => true, fun i _ => ⟨rfl, by omega⟩, fun R _ => ?_⟩
  obtain ⟨t, ht, h1⟩ := dec4 _ (mem_bool (R 0)) _ (mem_bool (R 1)) _ (mem_bool (R 2)) _ (mem_bool (R 3))
  have hp : (List.ofFn fun i => labOf .priv true (R i)).Perm t.sl := by simpa [List.ofFn_succ] using h1
  exact_mod_cast priv_row (by norm_num) (H t ht) (k := fun _ => .priv) (S := fun _ => true) (R := R) hp hF θ (Or.inl rfl) 0
    (full θ (full_of hp (full4 t ht)))

theorem dec41 : ∀ a ∈ allN, ∀ b ∈ allN, ∀ c ∈ allN, ∀ d ∈ allN, nb a + nb b + nb c + nb d = 1 → a ≠ .high → b ≠ .high → c ≠ .high →
    d ≠ .high → [labOf a false false, labOf b false false, labOf c false false, labOf d false false].Perm p_bnnn.sl := by decide +kernel

theorem row41 (H : PT 378900 p_bnnn) (k : Fin 4 → Nbr) (hq : cnum k = 1) (hh' : ∀ i, k i ≠ .high) : PrivateBound k 378900 := by
  intro a b c hF θ
  refine ⟨fun _ => false, by simp, fun R hR => ?_⟩
  obtain rfl := not_marked hR (by omega)
  rw [cnum_eq, Fin.sum_univ_four] at hq
  have h1 := dec41 _ (mem_allN (k 0)) _ (mem_allN (k 1)) _ (mem_allN (k 2)) _ (mem_allN (k 3)) hq (hh' 0) (hh' 1) (hh' 2) (hh' 3)
  have hp : (List.ofFn fun i => labOf (k i) false false).Perm p_bnnn.sl := by simpa [List.ofFn_succ] using h1
  exact_mod_cast priv_row (by norm_num) H (S := fun _ => false) (R := fun _ => false) hp hF θ (Or.inl rfl) 0
    (full θ (full_of hp (by decide +kernel)))

theorem row5 (H : PT 423820 p_nnnnn) (k : Fin 5 → Nbr) (hq : cnum k = 0) : PrivateBound k 423820 := by
  intro a b c hF θ
  refine ⟨fun _ => false, by simp, fun R hR => ?_⟩
  obtain rfl := not_marked hR (by omega)
  have hk : k = fun _ => .priv := funext (privs hq)
  subst hk
  have hp : (List.ofFn fun _ : Fin 5 => labOf .priv false false).Perm p_nnnnn.sl := by decide
  exact_mod_cast priv_row (by norm_num) H (k := fun _ => .priv) (S := fun _ => false) (R := fun _ => false) hp hF θ (Or.inl rfl) 0
    (full θ (full_of hp (by decide +kernel)))

/-! ### Centres -/

/-- The label of a neighbour of a centre with `k` neighbours. -/
def labC (k : ℕ) (s : Bool) : Lab := if s then .q else if k ≤ 3 then .p else .n

theorem centre_row {m z : ℕ} (hm : 1 ≤ m) (hz : z ≤ 1) {t : Task} {C : ℤ} (ht : CT z C t) (s : Fin m → Bool)
    (hp : (List.ofFn fun i => labC (z + m + cnt s) (s i)).Perm t.sl) : CentreBound z s (cratio (z + m + cnt s)) C := by
  have : NeZero m := ⟨by omega⟩
  have e2 := sum_perm hp fun l => (l.mu : ℤ)
  refine centre_task (lab := fun i => labC (z + m + cnt s) (s i)) hz ht.good ht.cen ht.z ht.ok hp ht.win (fun i => ?_) (fun i => ?_) ht.res ?_
  · unfold labC cratio
    cases s i
    · by_cases h : z + m + cnt s ≤ 3 <;> simp [h, Lab.ratio]
    · simp [Lab.ratio]
  · unfold labC
    cases s i
    · by_cases h : z + m + cnt s ≤ 3 <;> simp [h, Lab.mu]
    · simp [Lab.mu]
  · have : (t.cap : ℝ) = ((t.cap : ℤ) : ℝ) := by norm_cast
    rw [this, ht.cap]
    simp only [Int.cast_natCast] at e2
    rw [e2]; push_cast; ring

theorem cnt_eq {m : ℕ} (s : Fin m → Bool) : cnt s = ∑ i, if s i then 1 else 0 := by
  unfold cnt; rw [Finset.card_filter]

/-- For one row of the table: the labels fit, whatever the order of the neighbours. -/
theorem centre_rows {m z q : ℕ} (hm : 1 ≤ m) (hz : z ≤ 1) {t : Task} {C : ℤ} (ht : CT z C t)
    (dec : ∀ s : Fin m → Bool, (∑ i, if s i then 1 else 0) = q → (List.ofFn fun i => labC (z + m + q) (s i)).Perm t.sl)
    (s : Fin m → Bool) (hq : cnt s = q) : CentreBound z s (cratio (z + m + q)) C := by
  have := centre_row hm hz ht s (by rw [hq]; exact dec s (by rw [← cnt_eq]; exact hq))
  rwa [hq] at this

end AngleTables
