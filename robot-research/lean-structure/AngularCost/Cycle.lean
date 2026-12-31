import AngularCost.Bound
import AngularCost.Turn
import TriangleRules.FrameGraph
import WindingNumber.Main

/-! Equality: the rays that are not horizontal lie on rings of right angles that turn round the pole in equal steps (section 3). -/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting QuadrantSwitches WindingNumber

attribute [-instance] Subtype.instBEq Subtype.instDecidableEq

namespace AngularCost

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {A : Set V} {p a b : E}

theorem Capped.isFlat (C : Capped x T A p) {t : Finset V} (ht : t ∈ T) {u : V} (hu : u ∈ t) (uA : u ∉ A) : Flat p (x u) := by
  obtain ⟨v, w, s, n, vs, ws, e, sA, vA, wA, -⟩ := C.names ht
  have hv : v ∈ t := by simp [e]
  have hw : w ∈ t := by simp [e]
  have hs : s ∈ t := by simp [e]
  have o := C.orth t ht
  obtain ⟨⟨h1, h2⟩, -, -⟩ := two_tilts C.unit (C.ne_zero v) (C.ne_zero w) (C.ne_zero s) (o v hv w hw n) (o v hv s hs vs) (o w hw s hs ws) (C.cap s sA)
  rw [e] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨C.ne_zero _, h1⟩
  · exact ⟨C.ne_zero _, h2⟩
  · exact absurd sA uA

theorem Capped.loss_eq (C : Capped x T A p) {t : Finset V} (ht : t ∈ T) : loss x A p t = ∑ v ∈ t with v ∉ A, tilt p (x v) := by
  obtain ⟨u, w, s, n, -, -, -, -, -, -, f⟩ := C.names ht
  unfold loss; rw [f, Finset.sum_pair n, Finset.sum_pair n]; ring

/-- An unmarked ray that is not horizontal, in a required base. -/
def High (x : V → E) (T : Finset (Finset V)) (A : Set V) (p : E) (u : V) : Prop := (∃ t ∈ T, u ∈ t) ∧ u ∉ A ∧ ⟪p, x u⟫_ℝ ≠ 0

/-- With a horizontal ray in every base, a high ray lies in one base only. -/
theorem Capped.one_base (C : Capped x T A p) (hx : Cutting.IsRays x) (hor : ∀ t ∈ T, ∃ w ∈ t, w ∉ A ∧ ⟪p, x w⟫_ℝ = 0) {u : V} (uz : ⟪p, x u⟫_ℝ ≠ 0) (uA : u ∉ A)
    {t t' : Finset V} (ht : t ∈ T) (ht' : t' ∈ T) (hu : u ∈ t) (hu' : u ∈ t') : t = t' := by
  have hb : BowTies.IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  have p0 := unit_ne C.unit
  have F := C.isFlat ht hu uA
  have hd : ∀ r : ℝ, x u ≠ r • p := fun r e => by
    have := F.low
    rw [e, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, C.unit] at this
    have r0 : r ≠ 0 := fun h => uz (by rw [e, h]; simp)
    norm_num [r0] at this
  have three : ∀ {t : Finset V}, t ∈ T → u ∈ t → ∃ w s, w ∈ t ∧ s ∈ t ∧ t = {u, w, s} ∧ ⟪p, x w⟫_ℝ = 0 ∧ ⟪x u, x w⟫_ℝ = 0 ∧ ⟪x u, x s⟫_ℝ = 0 ∧ ⟪x w, x s⟫_ℝ = 0 ∧ u ≠ w := by
    intro t ht hu
    obtain ⟨w, hw, wA, wz⟩ := hor t ht
    obtain ⟨s, hs, sA⟩ := C.marked t ht
    have uw : u ≠ w := fun h => uz (h ▸ wz)
    have us : u ≠ s := fun h => uA (h ▸ sA)
    have ws : w ≠ s := fun h => wA (h ▸ sA)
    have o := C.orth t ht
    refine ⟨w, s, hw, hs, (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm, wz, o u hu w hw uw, o u hu s hs us, o w hw s hs ws, uw⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> assumption
    · rw [(C.base t ht).2, Finset.card_eq_three.2 ⟨u, w, s, uw, us, ws, rfl⟩]
  obtain ⟨w, s, -, -, e, wz, uw, us, ws, n⟩ := three ht hu
  obtain ⟨w', s', -, -, e', wz', uw', us', ws', -⟩ := three ht' hu'
  obtain rfl := ray_unique hb p0 hd wz uw wz' uw'
  obtain rfl := ray_unique hb (C.ne_zero u) (hx.not_parallel u w n) us ws us' ws'
  rw [e, e']

/-- **A ring round the pole**: different high rays with one height `f = d`, each one longitude `-(π/2 + d)` after the one before. -/
structure Around (x : V → E) (T : Finset (Finset V)) (A : Set V) (p a b : E) (R : List V) (d : ℝ) : Prop where
  ne : R ≠ []
  nodup : R.Nodup
  pos : 0 < d
  high : ∀ u ∈ R, High x T A p u ∧ tilt p (x u) = d
  next : ∀ i (h : i < R.length), up p a b (x (R[(i + 1) % R.length]'(Nat.mod_lt _ (by omega)))) = up p a b (x R[i]) - ((Real.pi / 2 + d : ℝ) : Real.Angle)

section cover
variable (T A)

/-- The rays of the required bases. -/
abbrev Used : Type := ↥(T.biUnion id)

/-- Right angles between unmarked used rays. -/
def freeGraph (x : V → E) : SimpleGraph (Used T) where
  Adj u w := (u.1 ∉ A ∧ w.1 ∉ A) ∧ u ≠ w ∧ ⟪x u.1, x w.1⟫_ℝ = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, by rw [real_inner_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.2.1 rfl⟩

/-- The number of required bases through an unmarked ray; 0 for marks. -/
noncomputable def freeTimes (u : Used T) : ℕ := if u.1 ∈ A then 0 else times T u.1

variable {T A}

theorem free_sum (f : V → ℝ) : ∑ u : Used T, (freeTimes T A u : ℝ) * f u.1 = ∑ t ∈ T, ∑ v ∈ t with v ∉ A, f v := by
  refine (Finset.sum_coe_sort (T.biUnion id) (fun v => ((if v ∈ A then 0 else times T v : ℕ) : ℝ) * f v)).trans ?_
  have e : ∀ v, ((if v ∈ A then 0 else times T v : ℕ) : ℝ) * f v = ∑ t ∈ T, if v ∈ t ∧ v ∉ A then f v else 0 := by
    intro v
    by_cases vA : v ∈ A
    · simp [vA]
    · simp only [vA, ite_false, not_false_eq_true, and_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v; simp only [Finset.mem_filter, Finset.mem_biUnion, id]
  exact ⟨fun h => h.2, fun h => ⟨⟨t, ht, h.1⟩, h⟩⟩

theorem total_source {W : Type} [Fintype W] (d : W → ℝ) (L : List (List W)) : total (fun u _ => d u) L = ∑ u, (ringVisits L u : ℝ) * d u := by
  rw [sum_ringVisits]; unfold total
  exact congrArg _ (List.map_congr_left fun C _ => by rw [along_source, along_target])

theorem total_mean {W : Type} [Fintype W] (d : W → ℝ) (L : List (List W)) : total (fun u w => d u / 2 + d w / 2) L = ∑ u, (ringVisits L u : ℝ) * d u := by
  rw [total_add, total_source (fun u => d u / 2), ← sum_ringVisits (fun u => d u / 2), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Two costs with the same total, one below the other on the steps, agree on the steps. -/
theorem steps_eq {W : Type} [Fintype W] {G : SimpleGraph W} {q q' : W → W → ℝ} {L : List (List W)} (hL : ∀ C ∈ L, WindingNumber.IsRing G C)
    (le : ∀ u w, G.Adj u w → q u w ≤ q' u w) (e : total q L = total q' L) {C : List W} (hC : C ∈ L) {s : W × W} (hs : s ∈ nexts C) : q s.1 s.2 = q' s.1 s.2 := by
  have h1 : ∀ C ∈ L, along q C = along q' C := by
    intro C hC
    by_contra n
    have lt : along q C < along q' C := lt_of_le_of_ne (along_mono (hL C hC) le) n
    exact (List.sum_lt_sum (along q) (along q') (fun C hC => along_mono (hL C hC) le) ⟨C, hC, lt⟩).ne e
  by_contra n
  have lt : q s.1 s.2 < q' s.1 s.2 := lt_of_le_of_ne (le _ _ ((hL C hC).2.2 s hs)) n
  exact (List.sum_lt_sum (fun e : W × W => q e.1 e.2) (fun e => q' e.1 e.2) (fun s hs => le _ _ ((hL C hC).2.2 s hs)) ⟨s, hs, lt⟩).ne (h1 C hC)

theorem mem_nexts {W : Type} (C : List W) (i : ℕ) (h : i < C.length) : (C[i], C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) ∈ nexts C := by
  unfold nexts
  rw [List.mem_iff_getElem]
  refine ⟨i, by simp [h], ?_⟩
  rw [List.getElem_zip, List.getElem_rotate]

/-- The rings, on the used rays. -/
theorem Capped.used_rings (C : Capped x T A p) (X : Axes p a b) (h : ¬CanSwitchOff x T A) (eq : ∑ t ∈ T, loss x A p t = Real.pi) :
    ∃ L : List (List (Used T)), (∀ R ∈ L, WindingNumber.IsRing (freeGraph T A x) R) ∧ (∀ u : Used T, u.1 ∉ A → ringVisits L u = times T u.1) ∧
      ∀ R ∈ L, ∀ s ∈ nexts R, tilt p (x s.1.1) = tilt p (x s.2.1) ∧
        (0 < tilt p (x s.1.1) → up p a b (x s.2.1) = up p a b (x s.1.1) - ((Real.pi / 2 + tilt p (x s.1.1) : ℝ) : Real.Angle)) := by
  have hpi := Real.pi_pos
  have used : ∀ u : Used T, ∃ t ∈ T, u.1 ∈ t := fun u => Finset.mem_biUnion.1 u.2
  have fl : ∀ u : Used T, u.1 ∉ A → Flat p (x u.1) := fun u uA => by obtain ⟨t, ht, hu⟩ := used u; exact C.isFlat ht hu uA
  let α : Used T → ℝ := fun u => place a b (x u.1)
  let g : V → ℝ := fun v => 1 / 2 - tilt p (x v) / Real.pi
  have step := fun (u w : Used T) (o : (freeGraph T A x).Adj u w) => step_turn C.unit X (fl u o.1.1) (fl w o.1.2) o.2.2
  have low : ∀ u w, (freeGraph T A x).Adj u w → g u.1 / 2 + g w.1 / 2 ≤ turnFrac α u w := fun u w o => by
    refine le_trans (le_of_eq ?_) (step u w o).1
    simp only [g]; field_simp; ring
  obtain ⟨L, ⟨hL, hv⟩, S, hS, e⟩ := gallai (G := freeGraph T A x) (r := freeTimes T A) (α := α) (fun u w o => (step u w o).2.1) (by
    intro u hu
    have uA : u.1 ∉ A := fun h => hu (by simp [freeTimes, h])
    obtain ⟨t, ht, hut⟩ := used u
    obtain ⟨v, w, s, n, -, -, et, -, vA, wA, -⟩ := C.names ht
    have hvt : v ∈ t := by simp [et]
    have hwt : w ∈ t := by simp [et]
    by_cases k : u.1 = v
    · have nn : u.1 ≠ w := k ▸ n
      exact ⟨⟨w, by simpa using ⟨t, ht, hwt⟩⟩, ⟨uA, wA⟩, fun e => nn (congrArg Subtype.val e), C.orth t ht _ hut _ hwt nn⟩
    · exact ⟨⟨v, by simpa using ⟨t, ht, hvt⟩⟩, ⟨uA, vA⟩, fun e => k (congrArg Subtype.val e), C.orth t ht _ hut _ hvt k⟩)
  have up1 : ∑ u ∈ S, (freeTimes T A u : ℝ) ≤ T.card - 1 := by
    let c : Set V := {v | v ∉ A ∧ ∃ u ∈ S, u.1 = v}
    obtain ⟨t₀, h₀, m₀⟩ : ∃ t ∈ T, ∀ v ∈ t, v ∉ c := by
      by_contra! k
      refine h ⟨c, ?_, fun s hs k => k.1 hs, k⟩
      rintro _ ⟨vA, v, hv, rfl⟩ _ ⟨wA, w, hw, rfl⟩ n o
      exact hS hv hw (fun e => n (congrArg Subtype.val e)) ⟨⟨vA, wA⟩, fun e => n (congrArg Subtype.val e), o⟩
    have e1 : ∑ u ∈ S, (freeTimes T A u : ℝ) = ∑ t ∈ T, ∑ v ∈ t with v ∉ A, if v ∈ c then (1 : ℝ) else 0 := by
      rw [← free_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ S)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter fun u => u ∉ S), add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · refine Finset.sum_congr rfl fun u hu => ?_
        by_cases uA : u.1 ∈ A
        · simp [freeTimes, uA]
        · rw [ite_eq_left (show u.1 ∈ c from ⟨uA, u, hu, rfl⟩), mul_one]
      · intro u hu
        rw [ite_eq_right, mul_zero]
        rintro ⟨-, w, hw, k⟩
        exact (Finset.mem_filter.1 hu).2 (Subtype.ext k ▸ hw)
    rw [e1, ← Finset.add_sum_erase T _ h₀, Finset.sum_eq_zero (s := t₀.filter _) fun v hv => ite_eq_right (m₀ v (Finset.mem_filter.1 hv).1), zero_add]
    have c1 : ((T.erase t₀).card : ℝ) = T.card - 1 := by
      rw [Finset.card_erase_of_mem h₀, Nat.cast_sub (Finset.card_pos.2 ⟨t₀, h₀⟩)]; simp
    rw [← c1, ← nsmul_one, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht := (Finset.mem_erase.1 ht).2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
    have : ((t.filter (· ∉ A)).filter (· ∈ c)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro v hv w hw
      simp only [Finset.mem_filter] at hv hw
      obtain ⟨⟨hvt, vA⟩, -, v', hv', rfl⟩ := hv
      obtain ⟨⟨hwt, wA⟩, -, w', hw', rfl⟩ := hw
      by_contra n
      exact hS hv' hw' (fun e => n (congrArg Subtype.val e)) ⟨⟨vA, wA⟩, fun e => n (congrArg Subtype.val e), C.orth t ht _ hvt _ hwt n⟩
    exact_mod_cast this
  have e2 : ∑ u : Used T, (freeTimes T A u : ℝ) * g u.1 = T.card - 1 := by
    rw [free_sum]
    have : ∀ t ∈ T, ∑ v ∈ t with v ∉ A, g v = 1 - loss x A p t / Real.pi := fun t _ => by
      unfold loss
      rw [sub_div, div_self hpi.ne', sub_sub_cancel, Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ => by simp only [g]; field_simp
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_div, eq, div_self hpi.ne']; simp
  have g0 : ∀ v, 0 ≤ g v := fun v => by
    have := (tilt_mem p (x v)).2
    simp only [g]; rw [sub_nonneg, div_le_iff₀ hpi]; linarith
  have le1 : ∀ u ∈ (Finset.univ : Finset (Used T)), (freeTimes T A u : ℝ) * g u.1 ≤ (ringVisits L u : ℝ) * g u.1 := fun u _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hv u) (g0 _)
  have le2 := Finset.sum_le_sum le1
  have le3 : total (fun u w : Used T => g u.1 / 2 + g w.1 / 2) L ≤ total (turnFrac α) L := total_mono hL low
  have e3 := total_mean (fun u : Used T => g u.1) L
  have e4 : total (turnFrac α) L = ∑ u ∈ S, (freeTimes T A u : ℝ) := e
  refine ⟨L, hL, fun u uA => ?_, fun R hR s hs => ?_⟩
  · have k := (Finset.sum_eq_sum_iff_of_le le1).1 (le_antisymm le2 (by linarith)) u (Finset.mem_univ u)
    have gp : 0 < g u.1 := by
      have := (fl u uA).tilt_lt C.unit
      simp only [g]; rw [sub_pos, div_lt_iff₀ hpi]; linarith
    have : (freeTimes T A u : ℝ) = ringVisits L u := mul_right_cancel₀ gp.ne' k
    have : freeTimes T A u = ringVisits L u := by exact_mod_cast this
    rw [← this]; simp [freeTimes, uA]
  · have k := steps_eq hL low (by linarith) hR hs
    refine (step s.1 s.2 ((hL R hR).2.2 s hs)).2.2 ?_
    change turnFrac α s.1 s.2 = _
    rw [← k]; simp only [g]; field_simp; ring

/-- **The rings of high rays**: at equality every high ray lies on exactly one of them, once, and the sum of length times `f` is `π`. -/
theorem Capped.around (C : Capped x T A p) (hx : Cutting.IsRays x) (X : Axes p a b) (h : ¬CanSwitchOff x T A) (eq : ∑ t ∈ T, loss x A p t = Real.pi)
    (hor : ∀ t ∈ T, ∃ w ∈ t, w ∉ A ∧ ⟪p, x w⟫_ℝ = 0) :
    ∃ L : List (List V × ℝ), (∀ R ∈ L, Around x T A p a b R.1 R.2) ∧ (∀ u, High x T A p u → (L.map fun R => R.1.count u).sum = 1) ∧
      (L.map fun R => (R.1.length : ℝ) * R.2).sum = Real.pi := by
  obtain ⟨L, h1, h2, h3⟩ := C.used_rings X h eq
  have used : ∀ u : Used T, ∃ t ∈ T, u.1 ∈ t := fun u => Finset.mem_biUnion.1 u.2
  have nA : ∀ R ∈ L, ∀ u ∈ R, u.1 ∉ A := fun R hR u hu => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    exact ((h1 R hR).2.2 _ (mem_nexts R i hi)).1.1
  have const : ∀ R ∈ L, ∃ d, ∀ u ∈ R, tilt p (x u.1) = d := fun R hR => by
    have l0 : 0 < R.length := List.length_pos_iff.2 (h1 R hR).1
    refine ⟨tilt p (x (R[0]).1), fun u hu => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    induction i with
    | zero => rfl
    | succ i ih =>
      have k := (h3 R hR _ (mem_nexts R i (by omega))).1
      simp only [Nat.mod_eq_of_lt hi] at k
      rw [← k]; exact ih (by omega) (List.getElem_mem _)
  let D : List (Used T) → ℝ := fun R => if k : ∃ d, ∀ u ∈ R, tilt p (x u.1) = d then k.choose else 0
  have hD : ∀ R ∈ L, ∀ u ∈ R, tilt p (x u.1) = D R := fun R hR => by
    have k := const R hR
    simp only [D, k, dite_true]; exact k.choose_spec
  let M : List (List V × ℝ) := (L.filter fun R => 0 < D R).map fun R => (R.map Subtype.val, D R)
  have D0 : ∀ R ∈ L, 0 ≤ D R := fun R hR => by
    have l0 : 0 < R.length := List.length_pos_iff.2 (h1 R hR).1
    rw [← hD R hR _ (List.getElem_mem l0)]; exact (tilt_mem _ _).1
  refine ⟨M, fun Q hQ => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨hR, dp⟩ := List.mem_filter.1 hR
    have dp : 0 < D R := by simpa using dp
    refine ⟨fun e => (h1 R hR).1 (List.map_eq_nil_iff.1 e), (h1 R hR).2.1.map Subtype.val_injective, dp, fun u hu => ?_, fun i hi => ?_⟩
    · replace hu : u ∈ R.map Subtype.val := hu
      obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hu
      clear hu; have hu := hu'
      obtain ⟨t, ht, hut⟩ := used u
      have e := hD R hR u hu
      exact ⟨⟨⟨t, ht, hut⟩, nA R hR u hu, ((C.isFlat ht hut (nA R hR u hu)).tilt_pos C.unit).1 (e ▸ dp)⟩, e⟩
    · have hi' : i < R.length := by simpa using hi
      have k := h3 R hR _ (mem_nexts R i hi')
      have e := hD R hR _ (List.getElem_mem hi')
      have k2 := k.2 (by rw [e]; exact dp)
      rw [e] at k2
      simpa using k2
  · obtain ⟨⟨t, ht, hut⟩, uA, uz⟩ := hu
    have uU : u ∈ T.biUnion id := by simpa using ⟨t, ht, hut⟩
    have one : times T u = 1 := by
      unfold times; rw [Finset.card_eq_one]
      refine ⟨t, ?_⟩
      ext t'; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun k => C.one_base hx hor uz uA k.1 ht k.2 hut, fun k => k ▸ ⟨ht, hut⟩⟩
    have v1 := h2 ⟨u, uU⟩ uA
    rw [one] at v1
    rw [← v1]
    unfold ringVisits
    have tp : 0 < tilt p (x u) := ((C.isFlat ht hut uA).tilt_pos C.unit).2 uz
    simp only [M, List.map_map]
    have c0 : ∀ R : List (Used T), (R.map Subtype.val).count u = R.count ⟨u, uU⟩ := fun R =>
      List.count_map_of_injective R Subtype.val Subtype.val_injective ⟨u, uU⟩
    have : ∀ L' : List (List (Used T)), (∀ R ∈ L', R ∈ L) → ((L'.filter fun R => 0 < D R).map ((fun R : List V × ℝ => R.1.count u) ∘ fun R => (R.map Subtype.val, D R))).sum =
        (L'.map fun R => R.count ⟨u, uU⟩).sum := by
      intro L' hL'
      induction L' with
      | nil => rfl
      | cons R L' ih =>
        have ih := ih fun R hR => hL' R (List.mem_cons_of_mem _ hR)
        rw [List.map_cons, List.sum_cons, ← ih]
        by_cases k : 0 < D R
        · rw [List.filter_cons_of_pos (by simpa using k), List.map_cons, List.sum_cons]
          exact congrArg (· + _) (c0 R)
        · rw [List.filter_cons_of_neg (by simpa using k), List.count_eq_zero_of_not_mem, zero_add]
          intro m; exact k (by rw [← hD R (hL' R List.mem_cons_self) _ m]; exact tp)
    exact this L fun _ h => h
  · have s1 : ∑ u : Used T, (ringVisits L u : ℝ) * tilt p (x u.1) = Real.pi := by
      rw [← eq, Finset.sum_congr rfl fun t ht => C.loss_eq ht, ← free_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases uA : u.1 ∈ A
      · have : ringVisits L u = 0 := by
          unfold ringVisits
          refine List.sum_eq_zero fun n hn => ?_
          obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hn
          exact List.count_eq_zero_of_not_mem fun m => nA R hR u m uA
        simp [this, freeTimes, uA]
      · rw [h2 u uA]; simp [freeTimes, uA]
    rw [sum_ringVisits (fun u : Used T => tilt p (x u.1))] at s1
    rw [← s1]
    unfold total
    simp only [M, List.map_map]
    have : ∀ L' : List (List (Used T)), (∀ R ∈ L', R ∈ L) → ((L'.filter fun R => 0 < D R).map ((fun R : List V × ℝ => (R.1.length : ℝ) * R.2) ∘ fun R => (R.map Subtype.val, D R))).sum =
        (L'.map (along fun _ w : Used T => tilt p (x w.1))).sum := by
      intro L' hL'
      induction L' with
      | nil => rfl
      | cons R L' ih =>
        have ih := ih fun R hR => hL' R (List.mem_cons_of_mem _ hR)
        have hR := hL' R List.mem_cons_self
        have e : along (fun _ w : Used T => tilt p (x w.1)) R = R.length * D R := by
          rw [along_target, List.map_congr_left (hD R hR)]; simp
        rw [List.map_cons, List.sum_cons, ← ih, e]
        by_cases k : 0 < D R
        · rw [List.filter_cons_of_pos (by simpa using k), List.map_cons, List.sum_cons]; simp
        · rw [List.filter_cons_of_neg (by simpa using k), show D R = 0 from le_antisymm (not_lt.1 k) (D0 R hR)]; simp
    exact this L fun _ h => h

end cover

end AngularCost
