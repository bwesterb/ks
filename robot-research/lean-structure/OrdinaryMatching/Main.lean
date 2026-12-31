import OrdinaryMatching.Form

/-!
# The extra pairs of ordinary rays are a matching (066i, with 066g)

READ THIS.  `highPair`: 066g, from the finite `PairSearch`; `ordinaryMatching`: 066i, from `PairSearch` and `LinkSearch`.  Consequences: `three_pairs` (at most three such pairs), `private_end`,
`ordinary_row` (what `z`, `m`, `q` can be at every ordinary ray), `extra_total`: the sum of `m` over the seven ordinary rays is at most `E + 3`.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold hiding sides triples
open CommonMate
open HigherCounts (Flat12)
open EndPrices (zz mm qq kk IsShared)
open TwoHighStars (sharedMates)

namespace OrdinaryMatching

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- Both ends have `k = 3` if the form for `k(a) + k(b) ≥ 7` does not exist. -/
theorem three_of (A : Earlier) (S : Covered x) {v u : V} (hv : IsShared 𝔾 v) (hu : IsShared 𝔾 u) (p : Partner 𝔾 v u) (h : ¬7 ≤ kk 𝔾 v + kk 𝔾 u) : kk 𝔾 v ≤ 3 ∧ kk 𝔾 u ≤ 3 := by
  have F := flat12 A S
  have := at_least_three F A S.order hv hu p; have := at_least_three F A S.order hu hv (EndPrices.partner_symm p)
  omega

/-- The search of 066g excludes `k(a) + k(b) ≥ 7` if both ends have an ordinary mate. -/
theorem no_seven_high (A : Earlier) (H : PairSearch) (S : Covered x) {a b : V} (ha : IsShared 𝔾 a) (hb : IsShared 𝔾 b) (p : Partner 𝔾 a b) (za : 1 ≤ zz 𝔾 a) (zb : 1 ≤ zz 𝔾 b)
    (hab : kk 𝔾 a ≤ kk 𝔾 b) : ¬7 ≤ kk 𝔾 a + kk 𝔾 b := fun h7 => by
  obtain ⟨place, l, s, R⟩ := rules A S ha hb p h7 hab
  rw [zz_eq] at za zb
  have n := H (orthGraph x) place l a b s R za zb
  exact n (TwoThreefold.unc S.ks)

/-- **066g**: an extra pair of ordinary rays, both with an ordinary mate: each has one ordinary mate and no other extra neighbour. -/
theorem highPair (A : Earlier) (H : PairSearch) : HigherCounts.HighPair := by
  intro V _ x h29 F v u hv hu p zv zu
  have S := covered F h29
  have h : ¬7 ≤ kk (orthGraph x) v + kk (orthGraph x) u := by
    rcases le_total (kk (orthGraph x) v) (kk (orthGraph x) u) with k | k
    · exact no_seven_high A H S hv hu p zv zu k
    · rw [add_comm]; exact no_seven_high A H S hu hv (EndPrices.partner_symm p) zu zv k
  have t := three_of A S hv hu p h
  have a := q_pos hu p; have b := q_pos hv (EndPrices.partner_symm p)
  unfold EndPrices.kk at t
  omega

/-- **The rules of 066i hold**, if one end has no ordinary mate. -/
theorem linkRules (A : Earlier) (H : PairSearch) (S : Covered x) {a b : V} (hz : zz 𝔾 a = 0 ∨ zz 𝔾 b = 0) {place : V → Place} {l : Fin 3 → V → ℝ} {s : Fin 3 → ℕ} (R : Rules 𝔾 place l a b s) :
    LinkRules 𝔾 place l a b s := by
  have F := flat12 A S
  refine { R with bare := by rw [← zz_eq, ← zz_eq]; exact hz, two_extra := fun v hv h0 => ?_, high := fun v w hvw hv hw zv zw => ?_ }
  · rw [← mm_eq]; exact two_extra F A S.order (shared_iff.2 hv.ge) (by rw [zz_eq]; exact h0)
  · rw [← zz_eq] at zv zw
    have p := partner_extra.2 hvw
    have sv : IsShared 𝔾 v := shared_iff.2 hv.ge; have sw : IsShared 𝔾 w := shared_iff.2 hw.ge
    have h := highPair A H x S.order F v w sv sw p zv zw
    have a := q_pos sw p; have b := q_pos sv (EndPrices.partner_symm p)
    rw [load_kk F, load_kk F]; unfold EndPrices.kk; omega

/-- **`k = 3` at both ends of every extra pair of ordinary rays.** -/
theorem no_seven (A : Earlier) (H : PairSearch) (L : LinkSearch) (S : Covered x) {v u : V} (hv : IsShared 𝔾 v) (hu : IsShared 𝔾 u) (p : Partner 𝔾 v u) : ¬7 ≤ kk 𝔾 v + kk 𝔾 u := by
  intro h7
  have F := flat12 A S
  by_cases hz : zz 𝔾 v = 0 ∨ zz 𝔾 u = 0
  · rcases le_total (kk 𝔾 v) (kk 𝔾 u) with k | k
    · obtain ⟨place, l, s, R⟩ := rules A S hv hu p h7 k
      have n := L (orthGraph x) place l v u s (linkRules A H S hz R)
      exact n (TwoThreefold.unc S.ks)
    · obtain ⟨place, l, s, R⟩ := rules A S hu hv (EndPrices.partner_symm p) (by omega) k
      have n := L (orthGraph x) place l u v s (linkRules A H S hz.symm R)
      exact n (TwoThreefold.unc S.ks)
  · have h := highPair A H x S.order F v u hv hu p (by omega) (by omega)
    have a := q_pos hu p; have b := q_pos hv (EndPrices.partner_symm p)
    unfold EndPrices.kk at h7; omega

theorem small_ends (A : Earlier) (H : PairSearch) (L : LinkSearch) (S : Covered x) {v u : V} (hv : IsShared 𝔾 v) (hu : IsShared 𝔾 u) (p : Partner 𝔾 v u) : SmallEnd 𝔾 v ∧ SmallEnd 𝔾 u := by
  have F := flat12 A S
  have t := three_of A S hv hu p (no_seven A H L S hv hu p)
  exact ⟨small_of F A S.order hv hu p t.1, small_of F A S.order hu hv (EndPrices.partner_symm p) t.2⟩

/-- **THEOREM 066i.** -/
theorem ordinaryMatching (A : Earlier) (H : PairSearch) (L : LinkSearch) : OrdinaryMatching := by
  intro V _ x S
  refine ⟨fun v u w hv hu hw p p' => ?_, fun v u hv hu p => small_ends A H L S hv hu p⟩
  have h1 : qq (orthGraph x) v = 1 := by rcases (small_ends A H L S hv hu p).1 with h | h <;> exact h.2.2
  refine Finset.card_le_one.1 (le_of_eq h1) u ?_ w ?_ <;> unfold EndPrices.partners <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exacts [⟨p, hu⟩, ⟨p', hw⟩]

/-! ### Consequences -/

/-- The degree in the graph of these pairs is `q` at an ordinary ray, else 0. -/
theorem pairs_degree (v : V) : (ordinaryPairs 𝔾).degree v = if IsShared 𝔾 v then qq 𝔾 v else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  split_ifs with h
  · unfold EndPrices.qq EndPrices.partners
    congr 1; ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun k => ⟨k.1, k.2.2⟩, fun k => ⟨k.1, h, k.2⟩⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    exact h ((SimpleGraph.mem_neighborFinset _ _ _).1 hu).2.1

theorem shared_card (F : Flat12 x) (h : Fintype.card V = 29) : (Finset.univ.filter fun v => IsShared 𝔾 v).card = 7 := by
  rw [← ordinary_seven (mul_two F) F.twelve h]
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨shared_two F, fun k => shared_iff.2 k.ge⟩

theorem twice_pairs : ∑ v with IsShared 𝔾 v, qq 𝔾 v = 2 * (ordinaryPairs 𝔾).edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, Finset.sum_filter]
  exact Finset.sum_congr rfl fun v _ => (pairs_degree v).symm

theorem q_le (A : Earlier) (H : PairSearch) (L : LinkSearch) (S : Covered x) {v : V} (hv : IsShared 𝔾 v) : qq 𝔾 v ≤ 1 := by
  by_contra hn
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < qq 𝔾 v by omega)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
  have p : Partner 𝔾 v u := by unfold EndPrices.partners at h1; exact (Finset.mem_filter.1 h1).2
  rcases (small_ends A H L S hv h2 p).1 with h | h <;> omega

/-- **At most three extra pairs of ordinary rays.** -/
theorem three_pairs (A : Earlier) (H : PairSearch) (L : LinkSearch) (S : Covered x) : (ordinaryPairs 𝔾).edgeFinset.card ≤ 3 := by
  have h := Finset.sum_le_card_nsmul (Finset.univ.filter fun v => IsShared 𝔾 v) (qq 𝔾) 1 fun v hv => q_le A H L S (Finset.mem_filter.1 hv).2
  rw [twice_pairs, shared_card (flat12 A S) S.order] at h
  simp only [smul_eq_mul] at h; omega

/-- **Every other extra pair has an end in just one base.** -/
theorem private_end (A : Earlier) (S : Covered x) {v u : V} (p : Partner 𝔾 v u) (h : ¬(ordinaryPairs 𝔾).Adj v u) : mul 𝔾 v = 1 ∨ mul 𝔾 u = 1 := by
  have a := mul_two (flat12 A S) v; have b := mul_two (flat12 A S) u
  by_contra hn
  exact h ⟨p, shared_iff.2 (by omega), shared_iff.2 (by omega)⟩

/-- **Every ordinary ray**: a small end with one ordinary partner, or all its extra neighbours are private and `z + m ≤ 4`, with `m ≥ 2` if `z = 0` and `m ≥ 1` if `z = 1`. -/
theorem ordinary_row (A : Earlier) (H : PairSearch) (L : LinkSearch) (S : Covered x) {v : V} (hv : IsShared 𝔾 v) :
    SmallEnd 𝔾 v ∨ qq 𝔾 v = 0 ∧ zz 𝔾 v + mm 𝔾 v ≤ 4 ∧ (zz 𝔾 v = 0 → 2 ≤ mm 𝔾 v) ∧ (zz 𝔾 v = 1 → 1 ≤ mm 𝔾 v) := by
  have F := flat12 A S
  by_cases q : qq 𝔾 v = 0
  · refine Or.inr ⟨q, ?_, two_extra F A S.order hv, fun z => ?_⟩
    · have := at_most_four F A S.order hv; unfold EndPrices.kk at this; omega
    · rw [mm_eq]; exact TwoHighStars.ordinary_extra S.ks (needed A.twelve S) (mul_two F v).1 (by rw [← zz_eq]; omega)
  · obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero q)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    have p : Partner 𝔾 v u := by unfold EndPrices.partners at h1; exact (Finset.mem_filter.1 h1).2
    exact Or.inl (small_ends A H L S hv h2 p).1

/-- The number of extra pairs from `P` to `Q`, as ordered pairs. -/
noncomputable def ends {V : Type} [Fintype V] (G : SimpleGraph V) (P Q : V → Prop) : ℕ := ∑ v, ∑ u, if P v ∧ Q u ∧ Partner G v u then 1 else 0

theorem ends_symm {V : Type} [Fintype V] (G : SimpleGraph V) (P Q : V → Prop) : ends G P Q = ends G Q P := by
  unfold ends
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have : Partner G v u ↔ Partner G u v := ⟨EndPrices.partner_symm, EndPrices.partner_symm⟩
  exact if_congr (by rw [this]; tauto) rfl rfl

theorem ends_split {V : Type} [Fintype V] (G : SimpleGraph V) (P Q : V → Prop) : ends G P (fun _ => True) = ends G P Q + ends G P fun v => ¬Q v := by
  unfold ends
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases a : P v <;> by_cases b : Q u <;> by_cases c : Partner G v u <;> simp [a, b, c]

theorem ends_mm {V : Type} [Fintype V] (G : SimpleGraph V) (P : V → Prop) : ∑ v with P v, mm G v = ends G P fun _ => True := by
  unfold ends EndPrices.mm EndPrices.partners
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : P v <;> simp [h]

theorem ends_qq {V : Type} [Fintype V] (G : SimpleGraph V) (P : V → Prop) : ∑ v with P v, qq G v = ends G P (IsShared G) := by
  unfold ends EndPrices.qq EndPrices.partners
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : P v
  · rw [if_pos h, Finset.filter_filter, Finset.card_filter]
    exact Finset.sum_congr rfl fun u _ => if_congr (by tauto) rfl rfl
  · simp [h]

/-- For any graph: the sum of `m` over the ordinary rays is at most `E` plus the number of extra pairs of ordinary rays. -/
theorem extra_general {V : Type} [Fintype V] (G : SimpleGraph V) : 2 * ∑ v with IsShared G v, mm G v ≤ 2 * ThreeLoose.numExtra G + ∑ v with IsShared G v, qq G v := by
  have e : ends G (fun _ => True) (fun _ => True) = 2 * ThreeLoose.numExtra G := by rw [← ends_mm, ← EndPrices.sum_mm]; simp
  rw [ends_mm, ends_qq]
  have h1 := ends_split G (IsShared G) (IsShared G)
  have h2 := ends_split G (fun _ => True) (IsShared G)
  have h3 := ends_split G (fun v => ¬IsShared G v) (IsShared G)
  rw [ends_symm G (fun _ => True) (IsShared G), ends_symm G (fun _ => True) fun v => ¬IsShared G v] at h2
  rw [ends_symm G (fun v => ¬IsShared G v) (IsShared G)] at h3
  omega

/-- **For `E`**: the sum of `m` over the seven ordinary rays is at most `E + 3`. -/
theorem extra_total (A : Earlier) (H : PairSearch) (L : LinkSearch) (S : Covered x) : ∑ v with IsShared 𝔾 v, mm 𝔾 v ≤ ThreeLoose.numExtra 𝔾 + 3 := by
  have h := extra_general 𝔾
  rw [twice_pairs] at h
  have := three_pairs A H L S
  omega

end OrdinaryMatching
