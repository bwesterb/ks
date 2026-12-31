import HigherCounts.Count
import HigherCounts.Private
import HigherCounts.Checks
import HigherCounts.CentreRows
import ManyMates.Table

/-!
# From the rows of the price table to the sum over the rays
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace HigherCounts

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

/-- What a centre with the code `10 a + b` receives per private extra neighbour. -/
noncomputable def move (st : Bool) : ℝ := if st then -3100 else 43400

/-- **The table `tab` is a table of upper bounds after the transfers.**  `A`: ordinary strengths at the code 20 also for `k = 3`. -/
def Sound (A : Bool) (tab : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a b m q : ℕ, 10 * a + b ∈ [0, 10, 11, 20] → b ≤ 1 → lo (10 * a + b) ≤ m → q ≤ m → a + b + m + q ≤ 4 →
    ∃ cap : ℝ, Row a b m q (decide (a + b + m + q = 4) || (A && decide (a = 2))) cap ∧
      cap + ((m : ℝ) - q) * move (decide (a + b + m + q = 4) || (A && decide (a = 2))) ≤ tab (10 * a + b) m q

theorem row_of_table {a b m q : ℕ} (hb : b ≤ 1) (hba : b ≤ a) (ha : a ≤ 2) (hk : a + b + m + q ≤ 4) :
    Row a b m q (decide (a + b + m + q = 4)) (ManyMates.capC a b m q) := by
  rintro s rfl
  have h := ManyMates.centreTable a b m s hb hba ha hk
  rw [price_iff] at h
  convert h using 2
  rename_i i
  by_cases h1 : s i <;> by_cases h2 : a + b + m + TurnsHarmonic.cnt s = 4
  · simp [h1]
  · simp [h1]
  · simp [h1, h2, cratio]
  · have : a + b + m + TurnsHarmonic.cnt s ≤ 3 := by omega
    simp [h1, h2, cratio, this]

/-- The finite list of rows. -/
theorem cases {P : ℕ → ℕ → ℕ → ℕ → Prop} (h : ∀ r ∈ [(0,0,2,0), (0,0,2,1), (0,0,2,2), (0,0,3,0), (0,0,3,1), (0,0,4,0), (1,0,1,0), (1,0,1,1), (1,0,2,0), (1,0,2,1), (1,0,3,0),
      (1,1,0,0), (1,1,1,0), (1,1,1,1), (1,1,2,0), (2,0,1,0), (2,0,1,1), (2,0,2,0)], P r.1 r.2.1 r.2.2.1 r.2.2.2)
    (a b m q : ℕ) (hc : 10 * a + b ∈ [0, 10, 11, 20]) (hb : b ≤ 1) (hm : lo (10 * a + b) ≤ m) (hq : q ≤ m) (hk : a + b + m + q ≤ 4) : P a b m q := by
  have h1 : (a, b, m, q) ∈ [(0,0,2,0), (0,0,2,1), (0,0,2,2), (0,0,3,0), (0,0,3,1), (0,0,4,0), (1,0,1,0), (1,0,1,1), (1,0,2,0), (1,0,2,1), (1,0,3,0),
      (1,1,0,0), (1,1,1,0), (1,1,1,1), (1,1,2,0), (2,0,1,0), (2,0,1,1), (2,0,2,0)] := by
    have key : ∀ a ∈ List.range 5, ∀ b ∈ List.range 2, ∀ m ∈ List.range 5, ∀ q ∈ List.range 5, 10 * a + b ∈ [0, 10, 11, 20] → lo (10 * a + b) ≤ m → q ≤ m → a + b + m + q ≤ 4 →
      (a, b, m, q) ∈ [(0,0,2,0), (0,0,2,1), (0,0,2,2), (0,0,3,0), (0,0,3,1), (0,0,4,0), (1,0,1,0), (1,0,1,1), (1,0,2,0), (1,0,2,1), (1,0,3,0),
      (1,1,0,0), (1,1,1,0), (1,1,1,1), (1,1,2,0), (2,0,1,0), (2,0,1,1), (2,0,2,0)] := by decide +kernel
    exact key a (List.mem_range.2 (by omega)) b (List.mem_range.2 (by omega)) m (List.mem_range.2 (by omega)) q (List.mem_range.2 (by omega)) hc hm hq hk
  exact h _ h1

/-- One row from the table of 040d. -/
theorem old {A : Bool} {a b m q : ℕ} {t : ℕ} (hb : b ≤ 1) (hba : b ≤ a) (ha : a ≤ 2) (hk : a + b + m + q ≤ 4) (hA : (A && decide (a = 2)) = false ∨ a + b + m + q = 4)
    (h : ManyMates.capC a b m q + ((m : ℝ) - q) * move (decide (a + b + m + q = 4)) ≤ t) :
    ∃ cap : ℝ, Row a b m q (decide (a + b + m + q = 4) || (A && decide (a = 2))) cap ∧
      cap + ((m : ℝ) - q) * move (decide (a + b + m + q = 4) || (A && decide (a = 2))) ≤ t := by
  have e : (decide (a + b + m + q = 4) || (A && decide (a = 2))) = decide (a + b + m + q = 4) := by
    rcases hA with h | h
    · rw [h, Bool.or_false]
    · simp [h]
  rw [e]
  exact ⟨_, row_of_table hb hba ha hk, h⟩

macro "old_row" : tactic => `(tactic| (refine old (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
                                       norm_num [ManyMates.capC, MarkedComparisons.capC, move, proved, t41, t45, t52]
                                       done))
macro "new_row" h:term : tactic => `(tactic| (refine ⟨_, $h, ?_⟩
                                              norm_num [move, t41, t45, t52]
                                              done))

theorem proved_sound : Sound false proved := cases (by
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> old_row)

theorem t41_sound (H : Sharp41) : Sound false t41 := cases (by
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> first | old_row | new_row row_ten | new_row H)

theorem t45_sound : Sound false t45 := cases (by
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> first | old_row | new_row row_zero_two)

theorem t52_sound (H : Sharp52) : Sound true t52 := cases (by
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;>
    first | old_row | new_row row_zero_one | new_row row_zero_two | new_row H.twenty | new_row H.twenty_one)

/-- The price of a private ray with `m` extra neighbours. -/
def pr : ℕ → ℕ
  | 1 => 155200
  | 2 => 289060
  | _ => 366900

/-- The private rays, for any choice of the labels. -/
theorem private_all (R : HighRows) (sat : V → Prop) {v : V} (h1 : 1 ≤ mm 𝔾 v) (h3 : mm 𝔾 v ≤ 3) (h5 : mm 𝔾 v + qq 𝔾 v ≤ 5) :
    ∃ g : Fin (mm 𝔾 v) ≃ {u // u ∈ partners 𝔾 v}, PrivatePrice (fun i => kd x sat (g i).1) (pr (mm 𝔾 v)) := by
  obtain ⟨g⟩ := listing (x := x) v
  refine ⟨g, ?_⟩
  have hq : cnum (fun i => kd x sat (g i).1) = qq 𝔾 v := by
    unfold cnum qq
    refine Finset.card_bij (fun i _ => (g i).1) ?_ (fun i _ j _ h => g.injective (Subtype.ext h)) ?_
    · intro i hi
      refine Finset.mem_filter.2 ⟨(g i).2, ?_⟩
      by_contra hn
      exact (Finset.mem_filter.1 hi).2 (kd_priv hn)
    · intro u hu
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
      exact ⟨g.symm ⟨u, h1⟩, by simp [kd_ne h2], by simp⟩
  generalize mm 𝔾 v = m at *
  have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact_mod_cast price_one _
  · exact_mod_cast price_two R _
  · exact_mod_cast price_three _ (by omega)

variable (x) in
/-- What is used about the centres: `cd v` is the code. -/
structure Codes (cd : V → ℕ) : Prop where
  mem : ∀ v, IsShared 𝔾 v → cd v ∈ [0, 10, 11, 20]
  mates : ∀ v, IsShared 𝔾 v → zz 𝔾 v = cd v / 10 + cd v % 10
  tri : ∀ v, IsShared 𝔾 v → (cd v / 10 = 2 ↔ Tri x v)
  low : ∀ v, IsShared 𝔾 v → lo (cd v) ≤ mm 𝔾 v
  load : ∀ v, IsShared 𝔾 v → kk 𝔾 v ≤ 4

/-- What is used about the private rays. -/
def Privates (x : V → E) : Prop := ∀ v, ¬IsShared (orthGraph x) v → 1 ≤ mm (orthGraph x) v ∧ mm (orthGraph x) v ≤ 3 ∧ mm (orthGraph x) v + qq (orthGraph x) v ≤ 5

theorem Codes.eq {cd : V → ℕ} (C : Codes x cd) {v : V} (hv : IsShared 𝔾 v) {a b : ℕ} (hb : b ≤ 1) (hba : b ≤ a) (ha : a ≤ 2) (hab : a + b = zz 𝔾 v)
    (ht : a = 2 ↔ Tri x v) : cd v = 10 * a + b := by
  have h1 := C.mem v hv
  have h2 := C.mates v hv
  have h3 := (C.tri v hv).trans ht.symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with h | h | h | h <;> rw [h] at h2 h3 ⊢ <;> omega

/-- The label of the text: ordinary strengths for `k = 4` and, if `A`, for the centres in a base of three centres. -/
def sats (x : V → E) (A : Bool) (v : V) : Prop := kk (orthGraph x) v = 4 ∨ (A = true ∧ Tri x v)

theorem listing_cnt {v : V} (g : Fin (mm 𝔾 v) ≃ {u // u ∈ partners 𝔾 v}) : TurnsHarmonic.cnt (fun i => decide (IsShared 𝔾 (g i).1)) = qq 𝔾 v := TurnsHarmonic.cnt_eq g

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

end HigherCounts
