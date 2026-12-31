import UsefulAngles.Statement
import EndPrices.Main
import HigherCounts.Averaging

/-!
# Section 1: the inequality, by counting

READ THIS.  `count`: the inequality for every flat graph without a ring of four.  `charge_le`: the two charges of a pair; `private_le`, `ordinary_le`: the bounds for `L(x)`; `base_sum`: these bounds summed over the rays of one base.
-/

open Classical TriangleRules
open EndPrices hiding PairTheorem
open SharedWinner (basesAt Shared)
open ThreeLoose (numExtra extraGraph)

namespace UsefulAngles

/-! ### The table -/

/-- **The two charges of a pair are at most its weight.**  An ordinary other end costs two in `k`. -/
theorem charge_le (s o : Bool) (k l : ℕ) (hk : (if o then 2 else 1) ≤ k) (hl : (if s then 2 else 1) ≤ l) : charge s o k + charge o s l ≤ weight k l := by
  cases s <;> cases o <;> simp only [charge, weight, Bool.false_eq_true, if_true, if_false] at * <;> (try split_ifs) <;> omega

theorem charge_big (s o : Bool) {k : ℕ} (h : 7 ≤ k) : charge s o k = 2 := by
  cases s <;> cases o <;> simp only [charge] <;> (try split_ifs) <;> omega

/-- `L(x)`: twice `m` minus the charges, at an ordinary ray also minus one if `m = q = 1`. -/
def excess (s : Bool) (z m q : ℕ) : ℤ := 2 * m - (((m : ℤ) - q) * charge s false (z + m + q) + q * charge s true (z + m + q)) - if s = true ∧ m = 1 ∧ q = 1 then 1 else 0

/-- The bounds 6, 4, 3. -/
def top (z : ℕ) : ℤ := if z = 0 then 6 else if z = 1 then 4 else 3

theorem small : ∀ z < 7, ∀ m < 7, ∀ q ≤ m, z + m + q ≤ 6 → (z ≤ 2 → excess false z m q ≤ top z) ∧ excess true z m q ≤ max 0 (2 - (z : ℤ)) := by
  have a : ∀ z m q : Fin 7, z.1 + m.1 + q.1 ≤ 6 → q.1 ≤ m.1 → z.1 ≤ 2 → excess false z m q ≤ top z := by decide +kernel
  have b : ∀ z m q : Fin 7, z.1 + m.1 + q.1 ≤ 6 → q.1 ≤ m.1 → excess true z m q ≤ max 0 (2 - ((z.1 : ℕ) : ℤ)) := by decide +kernel
  exact fun z hz m hm q hq h => ⟨a ⟨z, hz⟩ ⟨m, hm⟩ ⟨q, by omega⟩ h hq, b ⟨z, hz⟩ ⟨m, hm⟩ ⟨q, by omega⟩ h hq⟩

theorem excess_big (s : Bool) {z m q : ℕ} (h : 7 ≤ z + m + q) : excess s z m q ≤ 0 := by
  unfold excess; rw [charge_big s _ h, charge_big s _ h]; split_ifs <;> linarith

/-- **Private rays.** -/
theorem private_le {z m q : ℕ} (hz : z ≤ 2) (hq : q ≤ m) : excess false z m q ≤ top z := by
  by_cases h : 7 ≤ z + m + q
  · refine (excess_big _ h).trans ?_; unfold top; split_ifs <;> norm_num
  · exact (small z (by omega) m (by omega) q hq (by omega)).1 hz

/-- **Ordinary rays.** -/
theorem ordinary_le {z m q : ℕ} (hq : q ≤ m) : excess true z m q ≤ max 0 (2 - (z : ℤ)) := by
  by_cases h : 7 ≤ z + m + q
  · exact (excess_big _ h).trans (le_max_left _ _)
  · exact (small z (by omega) m (by omega) q hq (by omega)).2

/-! ### Counting in a graph -/

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem qq_le (v : V) : qq G v ≤ mm G v := Finset.card_le_card (Finset.filter_subset _ _)

theorem mem_partners {v u : V} : u ∈ partners G v ↔ Partner G v u := by simp [partners]

/-- A sum over the edges is the sum over their two directions. -/
theorem sum_edges (f : V → V → ℤ) : ∑ v, ∑ u ∈ partners G v, f v u = ∑ e ∈ (extraGraph G).edgeFinset, Sym2.lift ⟨fun v u => f v u + f u v, fun _ _ => add_comm _ _⟩ e := by
  have h1 : ∑ v, ∑ u ∈ partners G v, f v u = ∑ d : (extraGraph G).Dart, f d.fst d.snd := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun p hp => ⟨(p.1, p.2), mem_partners.1 (Finset.mem_sigma.1 hp).2⟩) (fun d _ => ⟨d.fst, d.snd⟩) (fun _ _ => Finset.mem_univ _) (fun d _ => Finset.mem_sigma.2 ⟨Finset.mem_univ _, mem_partners.2 d.adj⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (extraGraph G).edgeFinset) (g := fun d => d.edge) fun d _ => SimpleGraph.mem_edgeFinset.2 d.edge_mem]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e with | _ v u =>
  have a : (extraGraph G).Adj v u := SimpleGraph.mem_edgeFinset.1 he
  have := SimpleGraph.Dart.edge_fiber (⟨(v, u), a⟩ : (extraGraph G).Dart)
  rw [show (Finset.univ.filter fun d : (extraGraph G).Dart => d.edge = s(v, u)) = {⟨(v, u), a⟩, (⟨(v, u), a⟩ : (extraGraph G).Dart).symm} from this, Finset.sum_pair (SimpleGraph.Dart.symm_ne _).symm]
  rfl

theorem sum_give (v : V) : ∑ u ∈ partners G v, give G v u = ((mm G v : ℤ) - qq G v) * charge (decide (IsShared G v)) false (kk G v) + qq G v * charge (decide (IsShared G v)) true (kk G v) := by
  rw [← Finset.sum_filter_add_sum_filter_not (partners G v) (IsShared G), add_comm]
  have e : ((partners G v).filter fun u => ¬IsShared G u).card + qq G v = mm G v := by
    unfold qq mm; rw [add_comm]; exact Finset.card_filter_add_card_filter_not _
  congr 1
  · rw [Finset.sum_congr rfl fun u hu => show give G v u = charge (decide (IsShared G v)) false (kk G v) by unfold give; rw [decide_eq_false (Finset.mem_filter.1 hu).2], Finset.sum_const, nsmul_eq_mul]
    congr 1; omega
  · rw [Finset.sum_congr rfl fun u hu => show give G v u = charge (decide (IsShared G v)) true (kk G v) by unfold give; rw [decide_eq_true (Finset.mem_filter.1 hu).2], Finset.sum_const, nsmul_eq_mul]
    rfl

/-- The number of ordinary rays of a base. -/
noncomputable def ord (G : SimpleGraph V) (t : Finset V) : ℕ := (t.filter (IsShared G)).card

/-- `z(v)`: the other ordinary rays in the bases through `v`. -/
theorem zz_sum (hN : NoSquare G) (v : V) : zz G v = ∑ t ∈ basesAt (bases G) v, ((t.erase v).filter (IsShared G)).card := by
  have e : (mates G v).filter (IsShared G) = (basesAt (bases G) v).biUnion fun t => (t.erase v).filter (IsShared G) := by
    ext u
    simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_erase, mem_basesAt]
    constructor
    · rintro ⟨⟨hvu, h⟩, s⟩
      rw [partner_iff] at h; push Not at h
      obtain ⟨t, ht, hv, hu⟩ := h hvu
      exact ⟨t, ⟨ht, hv⟩, ⟨hvu.ne', hu⟩, s⟩
    · rintro ⟨t, ⟨ht, hv⟩, ⟨hne, hu⟩, s⟩
      exact ⟨⟨adj_of ht hv hu hne.symm, fun h => (partner_iff.1 h).2 ⟨t, ht, hv, hu⟩⟩, s⟩
  unfold zz; rw [e, Finset.card_biUnion]
  intro s hs t ht hst
  refine Finset.disjoint_left.2 fun u h1 h2 => ?_
  rw [Finset.mem_coe, mem_basesAt] at hs ht
  rw [Finset.mem_filter, Finset.mem_erase] at h1 h2
  exact hst (base_unique hN hs.1 ht.1 h1.1.1 h1.1.2 hs.2 h2.1.2 ht.2)

theorem erase_ord {t : Finset V} {v : V} (h : v ∈ t) : (((t.erase v).filter (IsShared G)).card : ℤ) = ord G t - if IsShared G v then 1 else 0 := by
  rw [show (t.erase v).filter (IsShared G) = (t.filter (IsShared G)).erase v by ext u; simp only [Finset.mem_filter, Finset.mem_erase, and_assoc]]
  split_ifs with s
  · have := Finset.card_erase_add_one (Finset.mem_filter.2 ⟨h, s⟩ : v ∈ t.filter (IsShared G)); unfold ord; omega
  · rw [Finset.erase_eq_of_notMem fun k => s (Finset.mem_filter.1 k).2]; unfold ord; omega

/-- What `v` contributes in the base `t`. -/
noncomputable def sharePart (G : SimpleGraph V) (t : Finset V) (v : V) : ℤ := if IsShared G v then 2 - (ord G t : ℤ) else top (ord G t)

/-- **The bound for `L(v)`**, shared among the bases through `v`. -/
theorem excess_le (hN : NoSquare G) (hF : Flat G) (v : V) :
    excess (decide (IsShared G v)) (zz G v) (mm G v) (qq G v) ≤ ∑ t ∈ basesAt (bases G) v, sharePart G t v + if IsShared G v then ((zz G v - 2 : ℕ) : ℤ) else 0 := by
  have z := zz_sum hN v
  have n := numBases_eq hF v
  by_cases s : IsShared G v
  · rw [decide_eq_true s]; rw [ite_eq_left s] at n ⊢
    refine (ordinary_le (qq_le v)).trans ?_
    have : ((zz G v : ℕ) : ℤ) = ∑ t ∈ basesAt (bases G) v, ((ord G t : ℤ) - 1) := by
      rw [z]; push_cast
      exact Finset.sum_congr rfl fun t ht => by rw [erase_ord (mem_basesAt.1 ht).2, ite_eq_left s]
    have e : ∑ t ∈ basesAt (bases G) v, sharePart G t v = 2 - (zz G v : ℤ) := by
      rw [this, Finset.sum_congr rfl fun t _ => show sharePart G t v = 1 - ((ord G t : ℤ) - 1) by unfold sharePart; rw [ite_eq_left s]; ring, Finset.sum_sub_distrib, Finset.sum_const, show (basesAt (bases G) v).card = 2 from n]; norm_num
    rw [e]; omega
  · rw [decide_eq_false s]; rw [ite_eq_right s] at n ⊢
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (show (basesAt (bases G) v).card = 1 from n)
    have hv : t ∈ bases G ∧ v ∈ t := mem_basesAt.1 (by rw [ht]; simp)
    rw [ht, Finset.sum_singleton] at z ⊢
    have e := erase_ord (G := G) hv.2; rw [ite_eq_right s] at e
    have zt : zz G v = ord G t := by omega
    have two : zz G v ≤ 2 := by
      rw [z]; refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      rw [Finset.card_erase_of_mem hv.2, (mem_bases.1 hv.1).card_eq]
    unfold sharePart; rw [ite_eq_right s, add_zero, ← zt]
    exact private_le two (qq_le v)

/-- **The bounds over one base**: 18, 9, 3, -3 for 0, 1, 2, 3 ordinary rays, less one for each of these. -/
theorem base_sum {t : Finset V} (ht : t ∈ bases G) : ∑ v ∈ t, sharePart G t v = 15 - 7 * (ord G t : ℤ) + (3 * if ∀ v ∈ t, ¬IsShared G v then 1 else 0) + ord G t := by
  have c := (mem_bases.1 ht).card_eq
  have c1 := Finset.card_filter_add_card_filter_not (s := t) (IsShared G)
  have l : (∀ v ∈ t, ¬IsShared G v) ↔ ord G t = 0 := by unfold ord; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have e : ∑ v ∈ t, sharePart G t v = ord G t * (2 - (ord G t : ℤ)) + (t.filter fun v => ¬IsShared G v).card * top (ord G t) := by
    rw [← Finset.sum_filter_add_sum_filter_not t (IsShared G)]
    congr 1
    · rw [Finset.sum_congr rfl fun v hv => show sharePart G t v = 2 - (ord G t : ℤ) by unfold sharePart; rw [ite_eq_left (Finset.mem_filter.1 hv).2], Finset.sum_const, nsmul_eq_mul]; rfl
    · rw [Finset.sum_congr rfl fun v hv => show sharePart G t v = top (ord G t) by unfold sharePart; rw [ite_eq_right (Finset.mem_filter.1 hv).2], Finset.sum_const, nsmul_eq_mul]
  rw [e]; simp only [l]
  change ord G t + _ = _ at c1; rw [c] at c1
  generalize (t.filter fun v => ¬IsShared G v).card = p at *
  generalize ord G t = o at *
  obtain rfl | rfl | rfl | rfl : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by omega
  all_goals (obtain rfl : p = _ := by first | exact (by omega : p = 3) | exact (by omega : p = 2) | exact (by omega : p = 1) | exact (by omega : p = 0)) <;> norm_num [top]

/-- **The inequality**, for every flat graph without a ring of four. -/
theorem count (hN : NoSquare G) (hF : Flat G) : lower G ≤ totalCharge G := by
  have h1 : totalCharge G = ∑ v, ∑ u ∈ partners G v, give G v u := (sum_edges (give G)).symm
  have h2 : ∑ v, excess (decide (IsShared G v)) (zz G v) (mm G v) (qq G v) = 4 * numExtra G - totalCharge G - corr G := by
    have : ∀ v, excess (decide (IsShared G v)) (zz G v) (mm G v) (qq G v) = 2 * (mm G v : ℤ) - ∑ u ∈ partners G v, give G v u - if IsShared G v ∧ mm G v = 1 ∧ qq G v = 1 then 1 else 0 := fun v => by
      rw [sum_give]; unfold excess; simp only [decide_eq_true_eq]; rfl
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← h1, ← Finset.mul_sum]
    have m := sum_mm (G := G)
    have m' : ∑ v, (mm G v : ℤ) = 2 * numExtra G := by exact_mod_cast m
    rw [m', corr, Finset.card_filter]; push_cast; ring
  have h3 : ∑ v, ∑ t ∈ basesAt (bases G) v, sharePart G t v = ∑ t ∈ bases G, ∑ v ∈ t, sharePart G t v := by
    rw [Finset.sum_comm' (t' := bases G) (s' := fun t => t)]
    intro v t; simp [mem_basesAt, and_comm]
  have h4 : ∑ t ∈ bases G, (ord G t : ℤ) = 2 * numShared G := by
    have a := sum_numBases (G := G) (Finset.univ.filter (IsShared G))
    rw [Finset.sum_congr rfl fun v hv => show numBases G v = 2 by rw [numBases_eq hF, ite_eq_left (Finset.mem_filter.1 hv).2], Finset.sum_const, smul_eq_mul] at a
    have : ∀ t : Finset V, (t.filter fun u => u ∈ Finset.univ.filter (IsShared G)) = t.filter (IsShared G) := fun t => by ext u; simp
    simp only [this] at a
    have a' : ((numShared G * 2 : ℕ) : ℤ) = ∑ t ∈ bases G, (ord G t : ℤ) := by unfold numShared ord; rw [a]; push_cast; rfl
    rw [← a']; push_cast; ring
  have h5 : ∑ t ∈ bases G, ∑ v ∈ t, sharePart G t v = 15 * (bases G).card - 12 * numShared G + 3 * loose G := by
    rw [Finset.sum_congr rfl fun t ht => base_sum ht, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h4, Finset.sum_const, loose, Finset.card_filter]
    push_cast; ring
  have h6 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => excess_le hN hF v
  rw [Finset.sum_add_distrib, h2, h3, h5, ← Finset.sum_filter] at h6
  have h7 : ∑ v with IsShared G v, ((zz G v - 2 : ℕ) : ℤ) = delta G := by unfold delta; push_cast; rfl
  rw [h7] at h6; unfold lower; linarith

/-- An ordinary extra neighbour costs two. -/
theorem kk_ge {v u : V} (h : Partner G v u) : (if decide (IsShared G u) = true then 2 else 1) ≤ kk G v := by
  have m : 1 ≤ mm G v := Finset.card_pos.2 ⟨u, mem_partners.2 h⟩
  unfold kk
  split_ifs with s
  · have : 1 ≤ qq G v := Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨mem_partners.2 h, by simpa using s⟩⟩
    omega
  · omega

theorem give_le {v u : V} (h : Partner G v u) : give G v u + give G u v ≤ weight (kk G v) (kk G u) := charge_le _ _ _ _ (kk_ge h) (kk_ge (partner_symm h))

/-- **Charges and weights.** -/
theorem total_le : totalCharge G ≤ totalWeight G := by
  refine Finset.sum_le_sum fun e he => ?_
  induction e with | _ v u => exact give_le (SimpleGraph.mem_edgeFinset.1 he)

/-! ### The sets behind `k` -/

theorem near_eq (v : V) : touched G v = near G v ∪ basesAt (bases G) v ∧ Disjoint (near G v) (basesAt (bases G) v) := by
  constructor
  · ext t; simp only [touched, near, Finset.mem_union, Finset.mem_filter, mem_basesAt]
    constructor
    · rintro ⟨h, w⟩; by_cases k : v ∈ t
      · exact Or.inr ⟨h, k⟩
      · exact Or.inl ⟨h, k, w⟩
    · rintro (⟨h, _, w⟩ | ⟨h, k⟩)
      · exact ⟨h, w⟩
      · have : 0 < (t.erase v).card := by rw [Finset.card_erase_of_mem k, (mem_bases.1 h).card_eq]; norm_num
        obtain ⟨w, hw⟩ := Finset.card_pos.1 this
        rw [Finset.mem_erase] at hw
        exact ⟨h, w, hw.2, adj_of h k hw.2 hw.1.symm⟩
  · exact Finset.disjoint_left.2 fun t h1 h2 => (Finset.mem_filter.1 h1).2.1 (mem_basesAt.1 h2).2

theorem card_near (hN : NoSquare G) (hF : Flat G) (v : V) : (near G v).card = kk G v := by
  have h := touched_flat hF hN v
  rw [(near_eq v).1, Finset.card_union_of_disjoint (near_eq v).2] at h
  unfold numBases at h; omega

theorem near_disjoint (hN : NoSquare G) {v u : V} (h : Partner G v u) : Disjoint (near G v) (near G u) := by
  refine Finset.disjoint_left.2 fun t h1 h2 => ?_
  have : t ∈ touched G v ∩ touched G u := Finset.mem_inter.2 ⟨by rw [(near_eq v).1]; exact Finset.mem_union_left _ h1, by rw [(near_eq u).1]; exact Finset.mem_union_left _ h2⟩
  rw [touched_inter hN h, Finset.mem_union, mem_basesAt, mem_basesAt] at this
  rcases this with k | k
  · exact (Finset.mem_filter.1 h1).2.1 k.2
  · exact (Finset.mem_filter.1 h2).2.1 k.2

theorem card_avoid (hN : NoSquare G) (hF : Flat G) {v u : V} (h : Partner G v u) : kk G v + kk G u + (avoid G v u).card = (bases G).card := by
  have h1 := touched_union hN h
  rw [touched_flat hF hN, touched_flat hF hN] at h1
  have h2 : (touched G v ∪ touched G u).card + (avoid G v u).card = (bases G).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := bases G) fun t => ∀ w ∈ t, ¬G.Adj v w ∧ ¬G.Adj u w, add_comm]
    congr 2
    ext t; simp only [touched, Finset.mem_union, Finset.mem_filter]; push Not
    constructor
    · rintro (⟨a, w, b, c⟩ | ⟨a, w, b, c⟩)
      · exact ⟨a, w, b, fun k => absurd c k⟩
      · exact ⟨a, w, b, fun _ => c⟩
    · rintro ⟨a, w, b, c⟩
      by_cases k : G.Adj v w
      · exact Or.inl ⟨a, w, b, k⟩
      · exact Or.inr ⟨a, w, b, c k⟩
  omega

theorem avoid_ends {v u : V} {t : Finset V} (h : t ∈ avoid G v u) : v ∉ t ∧ u ∉ t := by
  obtain ⟨ht, a⟩ := Finset.mem_filter.1 h
  have : ∀ y, y ∈ t → ∃ w ∈ t, G.Adj y w := fun y k => by
    have : 0 < (t.erase y).card := by rw [Finset.card_erase_of_mem k, (mem_bases.1 ht).card_eq]; norm_num
    obtain ⟨w, hw⟩ := Finset.card_pos.1 this
    rw [Finset.mem_erase] at hw
    exact ⟨w, hw.2, adj_of ht k hw.2 hw.1.symm⟩
  exact ⟨fun k => by obtain ⟨w, hw, b⟩ := this v k; exact (a w hw).1 b, fun k => by obtain ⟨w, hw, b⟩ := this u k; exact (a w hw).2 b⟩

/-! ### Real rays -/

theorem square_of {x : V → E} (hx : BowTies.IsRays x) : NoSquare (orthGraph x) := noSquare_of (x := x) ⟨hx.ne_zero, hx.not_parallel, fun _ _ h => h.2⟩

theorem inequality : Inequality := fun _ hx hF => ⟨count (square_of hx) hF, total_le⟩

theorem nearSets : NearSets := fun _ hx hF => ⟨card_near (square_of hx) hF, fun _ _ h => ⟨near_disjoint (square_of hx) h, card_avoid (square_of hx) hF h, fun _ => avoid_ends⟩⟩

end UsefulAngles
