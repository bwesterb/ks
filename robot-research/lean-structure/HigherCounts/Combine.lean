import HigherCounts.System
import HigherCounts.Checks
import HigherCounts.Statement

/-!
# From the kernel check to a contradiction (066h, sections 1, 3 first paragraph, 4)
-/

open Classical TriangleRules

namespace HigherCounts

open ReflectedRepairs (surplus pOne)
open EndPrices (IsShared zz mm qq kk partners)
open EndpointCaps (Sh mem_Sh)
open ThreeLoose (numExtra)

/-! ### Lists -/

theorem mem_mlists {W : Type} {c m : W → ℕ} : ∀ l : List W, (∀ v ∈ l, lo (c v) ≤ m v ∧ m v + zc (c v) ≤ 4) → l.map m ∈ mlists (l.map c)
  | [], _ => by simp [mlists]
  | v :: l, h => by
    have h1 := h v (by simp)
    simp only [List.map_cons, mlists, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨m v - lo (c v), by omega, l.map m, mem_mlists l fun u hu => h u (List.mem_cons_of_mem _ hu), by rw [Nat.sub_add_cancel h1.1]⟩

theorem mem_qlists {W : Type} {c m q : W → ℕ} : ∀ l : List W, (∀ v ∈ l, q v ≤ m v ∧ zc (c v) + m v + q v ≤ 4) → l.map q ∈ qlists (l.map c) (l.map m)
  | [], _ => by simp [qlists]
  | v :: l, h => by
    have h1 := h v (by simp)
    simp only [List.map_cons, qlists, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨q v, by omega, l.map q, mem_qlists l fun u hu => h u (List.mem_cons_of_mem _ hu), rfl⟩

theorem s3_eq {W : Type} (f : ℕ → ℕ → ℕ → ℕ) (c m q : W → ℕ) : ∀ l : List W, s3 f (l.map c) (l.map m) (l.map q) = (l.map fun v => f (c v) (m v) (q v)).sum
  | [] => rfl
  | v :: l => by
    have := s3_eq f c m q l
    unfold s3 at this ⊢
    simp only [List.map_cons, List.zip_cons_cons, List.zipWith_cons_cons, List.sum_cons, this]

theorem mem_rowsOf {cs S1 S2 ms : List ℕ} {E d H : ℕ} {ls : List (List ℕ)} (hm : ms ∈ ls) (hd : d + ms.sum = 2 * E) (h22 : 22 ≤ d) (h1 : d ≤ 44 + H) (h2 : H + 22 ≤ d)
    (ht : two S1 S2 ms.sum (s2 uprice cs ms) (s2 rcap cs ms) (cs.map zc).sum d H = true) : (ms, H) ∈ rowsOf cs S1 S2 E ls := by
  unfold rowsOf
  rw [List.mem_flatMap]
  refine ⟨ms, hm, ?_⟩
  obtain rfl : d = 2 * E - ms.sum := by omega
  have t1 := ht
  unfold two at t1
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at t1
  dsimp only
  rw [ite_eq_left (by rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact ⟨by omega, h22⟩)]
  refine List.mem_map.2 ⟨H, List.mem_filter.2 ⟨List.mem_range.2 (by omega), ?_⟩, rfl⟩
  rw [Bool.and_eq_true, Nat.ble_eq]
  exact ⟨h1, ht⟩

/-! ### The graph of extra pairs of centres -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The extra pairs of centres. -/
def pairs : SimpleGraph V where
  Adj v u := Partner G v u ∧ IsShared G v ∧ IsShared G u
  symm := ⟨fun _ _ h => ⟨EndPrices.partner_symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.1.ne rfl⟩

variable {G}

theorem deg_pairs {v : V} (hv : IsShared G v) : (pairs G).degree v = qq G v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold qq
  congr 1; ext u
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, partners, Finset.mem_filter]
  exact ⟨fun h => ⟨⟨Finset.mem_univ _, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, hv, h.2⟩⟩

theorem deg_zero {v : V} (hv : ¬IsShared G v) : (pairs G).degree v = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  exact hv ((SimpleGraph.mem_neighborFinset _ _ _).1 hu).2.1

theorem sum_deg : ∑ v, (pairs G).degree v = ∑ v ∈ Sh G, qq G v := by
  rw [← Finset.sum_subset (Finset.subset_univ (Sh G)) fun v _ h => deg_zero fun h' => h (mem_Sh.2 h')]
  exact Finset.sum_congr rfl fun v hv => deg_pairs (mem_Sh.1 hv)

/-- **Parity.** -/
theorem even_sum : (∑ v ∈ Sh G, qq G v) % 2 = 0 := by
  rw [← sum_deg, (pairs G).sum_degrees_eq_twice_card_edges]; omega

/-- The degrees over `A`, if all neighbours lie in `B`. -/
theorem double (H : SimpleGraph V) (A B : Finset V) (h : ∀ v ∈ A, ∀ u, H.Adj v u → u ∈ B) : ∑ v ∈ A, H.degree v ≤ ∑ u ∈ B, H.degree u := by
  have e : ∀ v, H.degree v = ∑ u, if H.Adj v u then 1 else 0 := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]; congr 1; ext u; simp
  calc ∑ v ∈ A, H.degree v = ∑ v ∈ A, ∑ u ∈ B, if H.Adj v u then 1 else 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [e]
        exact (Finset.sum_subset (Finset.subset_univ B) fun u _ hu => ite_eq_right fun a => hu (h v hv u a)).symm
    _ = ∑ u ∈ B, ∑ v ∈ A, if H.Adj u v then 1 else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by simp only [H.adj_comm]
    _ ≤ ∑ u ∈ B, H.degree u := Finset.sum_le_sum fun u _ => by
        rw [e]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ A)

/-- No entry is more than half of the sum. -/
theorem half {v : V} (hv : IsShared G v) : 2 * qq G v ≤ ∑ v ∈ Sh G, qq G v := by
  have h := double (pairs G) {v} (Sh G \ {v}) fun w hw u a => by
    rw [Finset.mem_singleton] at hw; subst hw
    exact Finset.mem_sdiff.2 ⟨mem_Sh.2 a.2.2, by simpa using a.ne.symm⟩
  rw [Finset.sum_singleton, deg_pairs hv, Finset.sum_congr rfl fun u hu => deg_pairs (mem_Sh.1 (Finset.mem_sdiff.1 hu).1)] at h
  have := Finset.sum_sdiff (f := qq G) (Finset.singleton_subset_iff.2 (mem_Sh.2 hv))
  rw [Finset.sum_singleton] at this
  omega

end

/-! ### On a line -/

section
variable {L : Bases} {y : Fin 29 → E} (D : Good L) (Y : Sys L y)

local notation "𝔾" => orthGraph y
local notation "𝕋" => List.toFinset L

include D Y

theorem sum_cen' (f : Fin 29 → ℕ) : ((cen L).map f).sum = ∑ v ∈ Sh 𝔾, f v := (sum_cen D Y f).symm

/-- The conditions for `q` that hold on every line. -/
theorem fits_holds (HP : HighPair) (C : Codes y (code L)) : fits (codesOf L) ((cen L).map (mm 𝔾)) ((cen L).map (qq 𝔾)) = true := by
  unfold fits codesOf
  dsimp only
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.ble_eq, s3_eq, s3_eq, sum_cen' D Y, sum_cen' D Y, sum_cen' D Y]
  refine ⟨⟨even_sum, fun q hq => ?_⟩, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq
    rw [Nat.ble_eq]; exact half ((isShared D Y).2 hv)
  · have h := double (pairs 𝔾) ((Sh 𝔾).filter fun v => ¬(code L v = 0 ∨ (code L v = 10 ∧ mm 𝔾 v = 1))) ((Sh 𝔾).filter fun v => code L v = 0) fun v hv u a => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
      refine Finset.mem_filter.2 ⟨mem_Sh.2 a.2.2, ?_⟩
      by_contra hu
      push Not at h2
      have m1 := C.mates v a.2.1; have m2 := C.mates u a.2.2
      have c1 := C.mem v a.2.1; have c2 := C.mem u a.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at c1 c2
      obtain ⟨⟨z1, m⟩, -⟩ := HP y (by simp) (flat12 D Y) v u a.2.1 a.2.2 a.1 (by omega) (by omega)
      exact h2.2 (by omega) m
    rw [Finset.sum_congr rfl fun v hv => deg_pairs (mem_Sh.1 (Finset.mem_filter.1 hv).1), Finset.sum_congr rfl fun v hv => deg_pairs (mem_Sh.1 (Finset.mem_filter.1 hv).1),
      Finset.sum_filter, Finset.sum_filter] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) h
    by_cases h : code L v = 0 ∨ (code L v = 10 ∧ mm 𝔾 v = 1) <;> simp [h]

/-- The private rays. -/
theorem sum_pr (P : Privates y) : (∑ v with ¬IsShared 𝔾 v, (pr (mm 𝔾 v) : ℝ)) = 22 * 289060 - 133860 * pOne 𝔾 𝕋 + 77840 * surplus 𝔾 𝕋 := by
  have h0 := card_priv D Y
  have e1 : surplus 𝔾 𝕋 = ∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v - 2) := by
    unfold surplus; rw [sum_priv D Y]; exact Finset.sum_congr rfl fun v _ => by rw [ex_eq D Y]
  have e2 : pOne 𝔾 𝕋 = ∑ v with ¬IsShared 𝔾 v, if mm 𝔾 v = 1 then 1 else 0 := by
    unfold pOne; rw [Finset.card_filter, sum_priv D Y]; exact Finset.sum_congr rfl fun v _ => by rw [ex_eq D Y]
  have h : ∑ v with ¬IsShared 𝔾 v, (pr (mm 𝔾 v) + 133860 * if mm 𝔾 v = 1 then 1 else 0) = ∑ v with ¬IsShared 𝔾 v, (289060 + 77840 * (mm 𝔾 v - 2)) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have := P v (Finset.mem_filter.1 hv).2
    have : mm 𝔾 v = 1 ∨ mm 𝔾 v = 2 ∨ mm 𝔾 v = 3 := by omega
    rcases this with h | h | h <;> rw [h] <;> rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← e1, ← e2, Finset.sum_const, h0, smul_eq_mul] at h
  have h' : ((∑ v with ¬IsShared 𝔾 v, pr (mm 𝔾 v) : ℕ) : ℝ) + 133860 * pOne 𝔾 𝕋 = 22 * 289060 + 77840 * surplus 𝔾 𝕋 := by exact_mod_cast h
  push_cast at h'
  linarith

/-- **The end of the proof**: the check, one of its cases `o`, and the necessary inequality with the bonus of that case. -/
theorem refute (A : Acyclic L) (C : Codes y (code L)) (hp : ∀ v, ¬IsShared 𝔾 v → 1 ≤ mm 𝔾 v ∧ kk 𝔾 v ≤ 5) {tab : ℕ → ℕ → ℕ → ℕ} {os : List (Option Bool)}
    (ck : check tab os L (numExtra 𝔾) = true) {o : Option Bool} (ho : o ∈ os) (hc : cond o (codesOf L) ((cen L).map (mm 𝔾)) ((cen L).map (qq 𝔾)) = true)
    (hI : Privates y → (10 : ℝ) ^ 7 + (bonus o : ℝ) / 2 ≤ ∑ v ∈ Sh 𝔾, (tab (code L v) (mm 𝔾 v) (qq 𝔾 v) : ℝ) + ∑ v with ¬IsShared 𝔾 v, (pr (mm 𝔾 v) : ℝ)
      + 15850 * (Turns.untouched y (EndPrices.bases 𝔾) : ℝ) + 94500) : False := by
  obtain ⟨n1, n2, n3⟩ := numbers D Y fun v hv => (hp v hv).1
  have h22 : 22 ≤ ∑ v with ¬IsShared 𝔾 v, mm 𝔾 v := by
    have := Finset.card_nsmul_le_sum (Finset.univ.filter fun v => ¬IsShared 𝔾 v) (mm 𝔾) 1 fun v hv => (hp v (Finset.mem_filter.1 hv).2).1
    rwa [card_priv D Y] at this
  have lm : ∀ v ∈ cen L, lo (code L v) ≤ mm 𝔾 v ∧ mm 𝔾 v + zc (code L v) ≤ 4 := fun v hv => by
    have hv := (isShared D Y).2 hv
    have := C.load v hv; have := C.mates v hv; unfold kk at *; unfold zc
    exact ⟨C.low v hv, by omega⟩
  have r := mem_rowsOf (E := numExtra 𝔾) (mem_mlists (cen L) lm) n1 h22 (by omega) (by omega) (two_holds D Y A (fun v hv => (hp v hv).1) fun v hv => (lm v hv).1)
  unfold check at ck
  rw [List.all_eq_true] at ck
  have c1 := ck _ r
  rw [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at c1
  obtain ⟨H1, c2⟩ := c1
  dsimp only at H1
  have c3 := c2 ((cen L).map (qq 𝔾)) (mem_qlists (cen L) fun v hv => by
    have hv := (isShared D Y).2 hv
    have := C.load v hv; have := C.mates v hv; unfold kk at *; unfold zc
    exact ⟨EndPrices.qq_le v, by omega⟩)
  rw [List.all_eq_true] at c3
  have c4 := c3 o ho
  rw [hc, Bool.not_true, Bool.false_or, Nat.blt_eq] at c4
  have e1 : surplus 𝔾 𝕋 = ∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v - 2) := by
    unfold surplus; rw [sum_priv D Y]; exact Finset.sum_congr rfl fun v _ => by rw [ex_eq D Y]
  have P : Privates y := fun v hv => by
    have h1 := Finset.single_le_sum (f := fun v => mm 𝔾 v - 2) (fun _ _ => Nat.zero_le _) (show v ∈ Finset.univ.filter fun v => ¬IsShared 𝔾 v from Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
    rw [← e1] at h1
    have := (hp v hv).2; unfold kk at this
    exact ⟨(hp v hv).1, by omega, by omega⟩
  have I := hI P
  have hU := U_eq (flat12 D Y)
  have hs : (Sh 𝔾).card = 7 := by
    have := sum_cen D Y fun _ => 1
    rw [Finset.sum_const, smul_eq_mul, mul_one] at this
    rw [this]; simp [D.seven]
  have zS : ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) = (((codesOf L).map zc).sum : ℕ) := by
    unfold codesOf; rw [List.map_map, sum_cen' D Y]; push_cast
    exact Finset.sum_congr rfl fun v hv => by rw [C.mates v (mem_Sh.1 hv)]; simp [zc]
  have tS : ∑ v ∈ Sh 𝔾, (tab (code L v) (mm 𝔾 v) (qq 𝔾 v) : ℝ) = (s3 tab (codesOf L) ((cen L).map (mm 𝔾)) ((cen L).map (qq 𝔾)) : ℕ) := by
    unfold codesOf; rw [s3_eq, sum_cen' D Y]; push_cast; rfl
  have mS : ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) = (((cen L).map (mm 𝔾)).sum : ℕ) := by rw [sum_cen' D Y]; push_cast; rfl
  have qS : ∑ v ∈ Sh 𝔾, (qq 𝔾 v : ℝ) = (((cen L).map (qq 𝔾)).sum : ℕ) := by rw [sum_cen' D Y]; push_cast; rfl
  rw [hs, zS, mS, qS] at hU
  rw [tS, sum_pr D Y P, hU] at I
  have eD : 44 + surplus 𝔾 𝕋 + ((cen L).map (mm 𝔾)).sum - 2 * numExtra 𝔾 = pOne 𝔾 𝕋 := by omega
  unfold upper lower at c4
  dsimp only at c4
  rw [eD] at c4
  have c5 : ((2 * s3 tab (codesOf L) ((cen L).map (mm 𝔾)) ((cen L).map (qq 𝔾)) + 14777940 + 155680 * surplus 𝔾 𝕋 : ℕ) : ℝ) <
    ((20000000 + (31700 * (numExtra 𝔾 + ((cen L).map (mm 𝔾)).sum) + 15850 * (((cen L).map (qq 𝔾)).sum + ((codesOf L).map zc).sum) + 267720 * pOne 𝔾 𝕋) + bonus o : ℕ) : ℝ) := by
    exact_mod_cast c4
  push_cast at c5 I
  linarith

end

end HigherCounts
