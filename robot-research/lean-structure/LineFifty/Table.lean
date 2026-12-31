import LineFifty.Rows
import HigherCounts.Main

/-!
# From the rows of the price table to the sum over the rays, with the code 21 (as `HigherCounts.Centre`)
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace LineFifty

open HigherCounts hiding lo mlists check text proved rows slack Sound cases proved_sound Codes Codes.eq centre_row priced
open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq capP_le total_count gain gainN gainN_le
open MarkedComparisons hiding cost_private cost_centre CentreBound PrivateBound capC CentreTable PrivateTable LocalBounds
  ExtraPairs total_raw exists_marks kd kd_priv kd_ne kd_eq_priv
open ManyMates hiding dv dv_mixed dv_pair sum_dv_le contacts_at untouched_eq Flat11 costS cost_private cost_centre rat
open Turns hiding mates
open SharedWinner (basesAt Shared)
open WeightedWinners EndPrices
open EndpointCaps (numWith Sh mem_Sh)
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- **The table `tab` is a table of upper bounds after the transfers.**  `A`: ordinary strengths at the code 20 also for `k = 3`. -/
def Sound (A : Bool) (tab : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a b m q : ℕ, 10 * a + b ∈ [0, 10, 11, 20, 21] → b ≤ 1 → lo (10 * a + b) ≤ m → q ≤ m → a + b + m + q ≤ 4 →
    ∃ cap : ℝ, Row a b m q (decide (a + b + m + q = 4) || (A && decide (a = 2))) cap ∧
      cap + ((m : ℝ) - q) * move (decide (a + b + m + q = 4) || (A && decide (a = 2))) ≤ tab (10 * a + b) m q

/-- The finite list of rows. -/
theorem cases {P : ℕ → ℕ → ℕ → ℕ → Prop} (h : ∀ r ∈ [(0,0,2,0), (0,0,2,1), (0,0,2,2), (0,0,3,0), (0,0,3,1), (0,0,4,0), (1,0,1,0), (1,0,1,1), (1,0,2,0), (1,0,2,1), (1,0,3,0),
      (1,1,0,0), (1,1,1,0), (1,1,1,1), (1,1,2,0), (2,0,1,0), (2,0,1,1), (2,0,2,0), (2,1,0,0), (2,1,1,0)], P r.1 r.2.1 r.2.2.1 r.2.2.2)
    (a b m q : ℕ) (hc : 10 * a + b ∈ [0, 10, 11, 20, 21]) (hb : b ≤ 1) (hm : lo (10 * a + b) ≤ m) (hq : q ≤ m) (hk : a + b + m + q ≤ 4) : P a b m q := by
  have h1 : (a, b, m, q) ∈ [(0,0,2,0), (0,0,2,1), (0,0,2,2), (0,0,3,0), (0,0,3,1), (0,0,4,0), (1,0,1,0), (1,0,1,1), (1,0,2,0), (1,0,2,1), (1,0,3,0),
      (1,1,0,0), (1,1,1,0), (1,1,1,1), (1,1,2,0), (2,0,1,0), (2,0,1,1), (2,0,2,0), (2,1,0,0), (2,1,1,0)] := by
    have key : ∀ a ∈ List.range 5, ∀ b ∈ List.range 2, ∀ m ∈ List.range 5, ∀ q ∈ List.range 5, 10 * a + b ∈ [0, 10, 11, 20, 21] → lo (10 * a + b) ≤ m → q ≤ m → a + b + m + q ≤ 4 →
      (a, b, m, q) ∈ [(0,0,2,0), (0,0,2,1), (0,0,2,2), (0,0,3,0), (0,0,3,1), (0,0,4,0), (1,0,1,0), (1,0,1,1), (1,0,2,0), (1,0,2,1), (1,0,3,0),
      (1,1,0,0), (1,1,1,0), (1,1,1,1), (1,1,2,0), (2,0,1,0), (2,0,1,1), (2,0,2,0), (2,1,0,0), (2,1,1,0)] := by decide +kernel
    exact key a (List.mem_range.2 (by omega)) b (List.mem_range.2 (by omega)) m (List.mem_range.2 (by omega)) q (List.mem_range.2 (by omega)) hc hm hq hk
  exact h _ h1

/-- **The prices of `proved` are theorems**: the table of 040d and two rows of `HigherCounts`. -/
theorem proved_sound : Sound false proved := cases (by
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;>
    first
    | (refine old (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
       norm_num [ManyMates.capC, MarkedComparisons.capC, move, proved, HigherCounts.proved]
       done)
    | (refine ⟨_, row_zero_one, ?_⟩
       norm_num [move, proved]
       done)
    | (refine ⟨_, row_ten, ?_⟩
       norm_num [move, proved]
       done))

variable (x) in
/-- What is used about the centres: `cd v` is the code. -/
structure Codes (cd : V → ℕ) : Prop where
  mem : ∀ v, IsShared 𝔾 v → cd v ∈ [0, 10, 11, 20, 21]
  mates : ∀ v, IsShared 𝔾 v → zz 𝔾 v = cd v / 10 + cd v % 10
  tri : ∀ v, IsShared 𝔾 v → (cd v / 10 = 2 ↔ Tri x v)
  low : ∀ v, IsShared 𝔾 v → lo (cd v) ≤ mm 𝔾 v
  load : ∀ v, IsShared 𝔾 v → kk 𝔾 v ≤ 4

theorem Codes.eq {cd : V → ℕ} (C : Codes x cd) {v : V} (hv : IsShared 𝔾 v) {a b : ℕ} (hb : b ≤ 1) (hba : b ≤ a) (ha : a ≤ 2) (hab : a + b = zz 𝔾 v)
    (ht : a = 2 ↔ Tri x v) : cd v = 10 * a + b := by
  have h1 := C.mem v hv
  have h2 := C.mates v hv
  have h3 := (C.tri v hv).trans ht.symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with h | h | h | h | h <;> rw [h] at h2 h3 ⊢ <;> omega

/-- A centre with the row of the table. -/
theorem centre_row {A : Bool} {tab : ℕ → ℕ → ℕ → ℕ} (snd : Sound A tab) {cd : V → ℕ} (C : Codes x cd) {v : V} (hv : IsShared 𝔾 v) : ∃ cap : ℝ,
    cap + ((mm 𝔾 v : ℝ) - qq 𝔾 v) * gets (sats x A) v ≤ tab (cd v) (mm 𝔾 v) (qq 𝔾 v) ∧
    ∀ a b : ℕ, b ≤ 1 → b ≤ a → a ≤ 2 → a + b = zz 𝔾 v → (a = 2 ↔ Tri x v) → ∀ g : Fin (mm 𝔾 v) ≃ {u // u ∈ partners 𝔾 v},
      CentrePrice a b (fun i => decide (IsShared 𝔾 (g i).1)) (decide (sats x A v)) (fun i => if IsShared 𝔾 (g i).1 then 1 else if sats x A v then 1 else 20 / 21) cap := by
  have hc := C.mem v hv
  have hz := C.mates v hv
  have hk := C.load v hv
  have hb : cd v % 10 ≤ 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; omega
  have e : cd v = 10 * (cd v / 10) + cd v % 10 := by omega
  unfold kk at hk
  obtain ⟨cap, h1, h2⟩ := snd (cd v / 10) (cd v % 10) (mm 𝔾 v) (qq 𝔾 v) (by rw [← e]; exact hc) hb (by rw [← e]; exact C.low v hv) (qq_le v) (by omega)
  have es : (decide (cd v / 10 + cd v % 10 + mm 𝔾 v + qq 𝔾 v = 4) || (A && decide (cd v / 10 = 2))) = decide (sats x A v) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, sats, C.tri v hv, kk, hz]
  rw [es, ← e] at h2
  rw [es] at h1
  refine ⟨cap, ?_, fun a b b1 ba a2 ab ht g => ?_⟩
  · refine le_trans (le_of_eq ?_) h2
    by_cases h : sats x A v <;> simp [gets, move, h]
  · have h3 := C.eq hv b1 ba a2 ab ht
    obtain rfl : a = cd v / 10 := by omega
    obtain rfl : b = cd v % 10 := by omega
    have := h1 _ (listing_cnt g)
    simpa using this

/-- **The necessary inequality with the table `tab`.** -/
theorem priced (S : Flat12 x) (R : HighRows) {A : Bool} {tab : ℕ → ℕ → ℕ → ℕ} (snd : Sound A tab) {cd : V → ℕ} (C : Codes x cd) (P : Privates x) :
    (10 : ℝ) ^ 7 ≤ ∑ v ∈ Sh 𝔾, (tab (cd v) (mm 𝔾 v) (qq 𝔾 v) : ℝ) + ∑ v with ¬IsShared 𝔾 v, (pr (mm 𝔾 v) : ℝ) + 15850 * (untouched x (bases 𝔾) : ℝ) + 94500 := by
  have h : ∀ v, ∃ cap : ℝ, IsShared 𝔾 v → cap + ((mm 𝔾 v : ℝ) - qq 𝔾 v) * gets (sats x A) v ≤ tab (cd v) (mm 𝔾 v) (qq 𝔾 v) ∧
    ∀ a b : ℕ, b ≤ 1 → b ≤ a → a ≤ 2 → a + b = zz 𝔾 v → (a = 2 ↔ Tri x v) → ∀ g : Fin (mm 𝔾 v) ≃ {u // u ∈ partners 𝔾 v},
      CentrePrice a b (fun i => decide (IsShared 𝔾 (g i).1)) (decide (sats x A v)) (fun i => if IsShared 𝔾 (g i).1 then 1 else if sats x A v then 1 else 20 / 21) cap := by
    intro v
    by_cases hv : IsShared 𝔾 v
    · obtain ⟨cap, h⟩ := centre_row snd C hv; exact ⟨cap, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose cS hc using h
  have h1 := averaged S (sat := sats x A) (σ := fun _ _ => 1) (by simp) (by simp) (cS := cS) (cp := fun v => (pr (mm 𝔾 v) : ℝ)) (fun v hv => by
      have := C.load v hv; unfold kk at this
      have h2 := C.mem v hv; have h3 := C.mates v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; omega)
    (fun v hv a b b1 ba a2 ab ht => by
      obtain ⟨g⟩ := listing (x := x) v
      refine ⟨g, ?_⟩
      have := (hc v hv).2 a b b1 ba a2 ab ht g
      simpa using this)
    (fun v hv => private_all R _ (P v hv).1 (P v hv).2.1 (P v hv).2.2)
  have h2 : ∑ v ∈ Sh 𝔾, (cS v + ((mm 𝔾 v : ℝ) - qq 𝔾 v) * gets (sats x A) v) ≤ ∑ v ∈ Sh 𝔾, (tab (cd v) (mm 𝔾 v) (qq 𝔾 v) : ℝ) :=
    Finset.sum_le_sum fun v hv => (hc v (mem_Sh.1 hv)).1
  linarith

end LineFifty
