import HigherCounts.Centre

/-!
# The special edge (066h, section 3)

One comparison between two centres gets the factor 1.05, for the end `s` with the code 00; the sum over the centres falls by
`461000 + 470000 - 401500 - 515500 = 14000`.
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

theorem special_zero' (h : SpecialZero) {m : ℕ} (hm : m = 2) {s : Fin m → Bool} {ρ : Fin m → ℝ} (hs : ∀ i, s i = true) (hρ : ∀ i, ρ i = if (i : ℕ) = 0 then 20 / 21 else 1) :
    CentrePrice 0 0 s true ρ 401500 := by
  subst hm
  obtain rfl : s = fun _ => true := funext hs
  obtain rfl : ρ = ![20 / 21, 1] := funext fun i => by rw [hρ]; fin_cases i <;> simp
  exact h

theorem special_twenty' (h : SpecialTwenty) {m : ℕ} (hm : m = 1) {s : Fin m → Bool} {ρ : Fin m → ℝ} (hs : ∀ i, s i = true) (hρ : ∀ i, ρ i = 21 / 20) :
    CentrePrice 2 0 s true ρ 515500 := by
  subst hm
  obtain rfl : s = fun _ => true := funext hs
  obtain rfl : ρ = fun _ => 21 / 20 := funext hρ
  exact h

/-- A numbering that starts with `t`. -/
theorem first {m : ℕ} {P : Type} (hm : 0 < m) (g : Fin m ≃ P) (t : P) : ∃ g' : Fin m ≃ P, g' ⟨0, hm⟩ = t :=
  ⟨(Equiv.swap ⟨0, hm⟩ (g.symm t)).trans g, by simp⟩

/-- **The inequality with the special edge** `s`, `t`. -/
theorem priced_special (S : Flat12 x) (R : HighRows) (H0 : SpecialZero) (H20 : SpecialTwenty) {tab : ℕ → ℕ → ℕ → ℕ} (snd : Sound true tab) (t0 : tab 0 2 2 = 461000)
    (t20 : tab 20 1 1 = 470000) {cd : V → ℕ} (C : Codes x cd) (P : Privates x) {s t : V} (hs : IsShared 𝔾 s) (ht : IsShared 𝔾 t) (st : Partner 𝔾 s t)
    (cs : cd s = 0) (ms : mm 𝔾 s = 2) (qs : qq 𝔾 s = 2) (ct : cd t = 20) (mt : mm 𝔾 t = 1) (qt : qq 𝔾 t = 1) :
    (10 : ℝ) ^ 7 + 14000 ≤ ∑ v ∈ Sh 𝔾, (tab (cd v) (mm 𝔾 v) (qq 𝔾 v) : ℝ) + ∑ v with ¬IsShared 𝔾 v, (pr (mm 𝔾 v) : ℝ)
      + 15850 * (untouched x (bases 𝔾) : ℝ) + 94500 := by
  have nst : s ≠ t := st.1.1
  have h : ∀ v, ∃ cap : ℝ, IsShared 𝔾 v → cap + ((mm 𝔾 v : ℝ) - qq 𝔾 v) * gets (sats x true) v ≤ tab (cd v) (mm 𝔾 v) (qq 𝔾 v) ∧
    ∀ a b : ℕ, b ≤ 1 → b ≤ a → a ≤ 2 → a + b = zz 𝔾 v → (a = 2 ↔ Tri x v) → ∀ g : Fin (mm 𝔾 v) ≃ {u // u ∈ partners 𝔾 v},
      CentrePrice a b (fun i => decide (IsShared 𝔾 (g i).1)) (decide (sats x true v)) (fun i => if IsShared 𝔾 (g i).1 then 1 else if sats x true v then 1 else 20 / 21) cap := by
    intro v
    by_cases hv : IsShared 𝔾 v
    · obtain ⟨cap, h⟩ := centre_row snd C hv; exact ⟨cap, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose cS hc using h
  -- all extra neighbours of `s` and `t` are centres
  have all : ∀ v, qq 𝔾 v = mm 𝔾 v → ∀ u ∈ partners 𝔾 v, IsShared 𝔾 u := fun v h u hu => by
    have := Finset.eq_of_subset_of_card_le (Finset.filter_subset (IsShared 𝔾) (partners 𝔾 v)) h.ge
    rw [← this] at hu; exact (Finset.mem_filter.1 hu).2
  have ss : sats x true s := Or.inl (by unfold kk; rw [C.mates s hs, cs, ms, qs])
  have tt : sats x true t := Or.inl (by unfold kk; rw [C.mates t ht, ct, mt, qt])
  let σ : V → V → ℝ := fun v u => if v = s ∧ u = t then 21 / 20 else 1
  let cS' : V → ℝ := fun v => if v = s then 401500 else if v = t then 515500 else cS v
  have h1 := averaged S (sat := sats x true) (σ := σ) (fun a b => by simp only [σ]; split_ifs <;> norm_num) (fun v u _ _ hn => by
      have h1 : ¬(v = s ∧ u = t) := by rintro ⟨rfl, rfl⟩; exact hn st
      have h2 : ¬(u = s ∧ v = t) := by rintro ⟨rfl, rfl⟩; exact hn (partner_symm st)
      simp [σ, h1, h2]) (cS := cS') (cp := fun v => (pr (mm 𝔾 v) : ℝ)) (fun v hv => by
      have := C.load v hv; unfold kk at this
      have h2 := C.mem v hv; have h3 := C.mates v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; omega)
    (fun v hv a b b1 ba a2 ab hT => by
      obtain ⟨g⟩ := listing (x := x) v
      have e := C.eq hv b1 ba a2 ab hT
      by_cases vs : v = s
      · subst vs
        obtain ⟨g', hg⟩ := first (by omega) g ⟨t, mem_par.2 st⟩
        refine ⟨g', ?_⟩
        obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
        have e1 : cS' v = 401500 := by simp [cS']
        rw [e1, show decide (sats x true v) = true from decide_eq_true ss]
        refine special_zero' H0 ms (fun i => decide_eq_true (all v (by omega) _ (g' i).2)) fun i => ?_
        rw [ite_eq_left (all v (by omega) _ (g' i).2)]
        by_cases i0 : (i : ℕ) = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext i0
          rw [this, hg]; norm_num [σ, nst.symm, nst]
        · have : (g' i).1 ≠ t := fun h => i0 (by
            have h' : g' i = g' ⟨0, by omega⟩ := by rw [hg]; exact Subtype.ext h
            exact congrArg Fin.val (g'.injective h'))
          simp [σ, i0, this, nst]
      · by_cases vt : v = t
        · subst vt
          refine ⟨g, ?_⟩
          obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 0 := by omega
          have e1 : cS' v = 515500 := by simp [cS', vs]
          rw [e1, show decide (sats x true v) = true from decide_eq_true tt]
          refine special_twenty' H20 mt (fun i => decide_eq_true (all v (by omega) _ (g i).2)) fun i => ?_
          rw [ite_eq_left (all v (by omega) _ (g i).2)]
          have : (g i).1 = s := Finset.card_le_one.1 (show (partners 𝔾 v).card ≤ 1 from mt.le) _ (g i).2 _ (mem_par.2 (partner_symm st))
          rw [this]; simp [σ, vs]
        · refine ⟨g, ?_⟩
          have := (hc v hv).2 a b b1 ba a2 ab hT g
          simpa [cS', σ, vs, vt] using this)
    (fun v hv => private_all R _ (P v hv).1 (P v hv).2.1 (P v hv).2.2)
  have h2 : ∑ v ∈ Sh 𝔾, (cS' v + ((mm 𝔾 v : ℝ) - qq 𝔾 v) * gets (sats x true) v) ≤
      ∑ v ∈ Sh 𝔾, ((tab (cd v) (mm 𝔾 v) (qq 𝔾 v) : ℝ) + (if v = s then -59500 else 0) + if v = t then 45500 else 0) := by
    refine Finset.sum_le_sum fun v hv => ?_
    by_cases vs : v = s
    · subst vs; simp only [cS', ite_true, nst, ite_false, cs, ms, qs, t0]; norm_num
    · by_cases vt : v = t
      · subst vt; simp only [cS', ite_true, vs, ite_false, ct, mt, qt, t20]; norm_num
      · simp only [cS', vs, vt, ite_false, add_zero]; exact (hc v (mem_Sh.1 hv)).1
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_Sh.2 hs, mem_Sh.2 ht, ite_true] at h1 h2
  linarith

end HigherCounts
