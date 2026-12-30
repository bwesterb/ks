import EndpointCaps.Certificate

/-!
# Four shared rays (math-model 031, "Counts")

What the right angles between the four shared rays can be: no ring of four, and a triangle is a base.
-/

namespace EndpointCaps

open Classical TriangleRules
open EndPrices
open SharedWinner (basesAt Shared)
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The shared rays. -/
noncomputable def Sh (G : SimpleGraph V) : Finset V := Finset.univ.filter (IsShared G)

theorem mem_Sh {v : V} : v ∈ Sh G ↔ IsShared G v := by simp [Sh]

theorem sum_zz (hN : NoSquare G) (hf : Flat G) :
    ∑ v ∈ Sh G, zz G v = 2 * numWith G 2 + 6 * numWith G 3 := by
  have h := sum_weights hN hf 0 (-1) (fun _ => 0)
  have h2 := sum_numWith (G := G) (fun d => (d : ℤ) * (d - 1))
  simp only [neg_mul, one_mul, zero_mul, zero_add, mul_zero, sub_neg_eq_add] at h
  rw [h2, ← Finset.sum_filter] at h
  have : ∑ v ∈ Sh G, (zz G v : ℤ) = 2 * numWith G 2 + 6 * numWith G 3 := by
    unfold Sh; rw [h]; push_cast; ring
  exact_mod_cast this

/-- A base with three shared rays is unique if there are only four. -/
theorem three_le (hN : NoSquare G) (h4 : (Sh G).card = 4) : numWith G 3 ≤ 1 := by
  refine Finset.card_le_one.2 fun s hs t ht => ?_
  obtain ⟨hs, s3⟩ := Finset.mem_filter.1 hs
  obtain ⟨ht, t3⟩ := Finset.mem_filter.1 ht
  have hu := Finset.card_union_add_card_inter {u ∈ s | IsShared G u} {u ∈ t | IsShared G u}
  have hl : ({u ∈ s | IsShared G u} ∪ {u ∈ t | IsShared G u}).card ≤ 4 := by
    rw [← h4]; refine Finset.card_le_card fun u hu => mem_Sh.2 ?_
    rcases Finset.mem_union.1 hu with h | h <;> exact (Finset.mem_filter.1 h).2
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1
    (by omega : 1 < ({u ∈ s | IsShared G u} ∩ {u ∈ t | IsShared G u}).card)
  simp only [Finset.mem_inter, Finset.mem_filter] at ha hb
  exact base_unique hN hs ht hab ha.1.1 hb.1.1 ha.2.1 hb.2.1

theorem triangle_three {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj a c) (h3 : G.Adj b c) (ha : IsShared G a)
    (hb : IsShared G b) (hc : IsShared G c) : 1 ≤ numWith G 3 := by
  refine Finset.card_pos.2 ⟨{a, b, c}, Finset.mem_filter.2 ⟨base_of h1 h2 h3, ?_⟩⟩
  rw [Finset.filter_true_of_mem]
  · exact Finset.card_eq_three.2 ⟨a, b, c, h1.ne, h2.ne, h3.ne, rfl⟩
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption

theorem sum4 {a b c d : V} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (f : V → ℕ) : ∑ u ∈ ({a, b, c, d} : Finset V), f u = f a + (f b + (f c + f d)) := by
  rw [Finset.sum_insert (by simp [ab, ac, ad]), Finset.sum_insert (by simp [bc, bd]), Finset.sum_pair cd]

/-- Neighbours among the shared rays. -/
theorem nbrs_Sh (v : V) : zz G v + qq G v = ∑ u ∈ Sh G, if G.Adj v u then 1 else 0 := by
  rw [← sharedNbrs_eq, ← Finset.card_filter]
  unfold sharedNbrs Sh
  congr 1; ext u; simp [and_comm]

/-- **At most three pairs at a right angle among the four shared rays, four if three of them form a base.**
Each pair is counted twice. -/
theorem centre_pairs (hN : NoSquare G) (h4 : (Sh G).card = 4) :
    ∑ v ∈ Sh G, (zz G v + qq G v) ≤ 6 + 2 * numWith G 3 := by
  have h3 := three_le hN h4
  rw [Finset.sum_congr rfl fun v _ => nbrs_Sh v]
  obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, e⟩ := Finset.card_eq_four.1 h4
  have sa : IsShared G a := mem_Sh.1 (by rw [e]; simp)
  have sb : IsShared G b := mem_Sh.1 (by rw [e]; simp)
  have sc : IsShared G c := mem_Sh.1 (by rw [e]; simp)
  have sd : IsShared G d := mem_Sh.1 (by rw [e]; simp)
  have t1 := fun h1 h2 h3 => triangle_three (G := G) (a := a) (b := b) (c := c) h1 h2 h3 sa sb sc
  have t2 := fun h1 h2 h3 => triangle_three (G := G) (a := a) (b := b) (c := d) h1 h2 h3 sa sb sd
  have t3 := fun h1 h2 h3 => triangle_three (G := G) (a := a) (b := c) (c := d) h1 h2 h3 sa sc sd
  have t4 := fun h1 h2 h3 => triangle_three (G := G) (a := b) (b := c) (c := d) h1 h2 h3 sb sc sd
  have q1 := hN a b c d ab cd
  have q2 := hN a c b d ac bd
  have q3 := hN a d b c ad bc
  have s1 := G.adj_comm b a
  have s2 := G.adj_comm c a
  have s3 := G.adj_comm d a
  have s4 := G.adj_comm c b
  have s5 := G.adj_comm d b
  have s6 := G.adj_comm d c
  rw [s4] at q2; rw [s5, s6] at q3
  rw [e]
  simp only [sum4 ab ac ad bc bd cd, s1, s2, s3, s4, s5, s6,
    SimpleGraph.irrefl, if_false]
  generalize numWith G 3 = n at *
  by_cases x1 : G.Adj a b <;> by_cases x2 : G.Adj a c <;> by_cases x3 : G.Adj a d <;>
    by_cases x4 : G.Adj b c <;> by_cases x5 : G.Adj b d <;> by_cases x6 : G.Adj c d <;>
    simp only [x1, x2, x3, x4, x5, x6, true_implies, if_true, if_false] at * <;> omega

theorem numShared_eq : (Sh G).card = numShared G := rfl

theorem zz_le_three (h4 : (Sh G).card = 4) {v : V} (hv : IsShared G v) : zz G v ≤ 3 := by
  have h : {u ∈ mates G v | IsShared G u} ⊆ (Sh G).erase v := fun u hu => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_erase.2 ⟨((Finset.mem_filter.1 h1).2.1).ne', mem_Sh.2 h2⟩
  have := Finset.card_le_card h
  rw [Finset.card_erase_of_mem (mem_Sh.2 hv), h4] at this
  exact this

/-- The numbers of bases: `t₀ + t₁ + t₂ + t₃ = T` and `t₁ + 2 t₂ + 3 t₃ = 2 s`. -/
theorem profile_counts (hf : Flat G) :
    numWith G 0 + numWith G 1 + numWith G 2 + numWith G 3 = (bases G).card ∧
    numWith G 1 + 2 * numWith G 2 + 3 * numWith G 3 = 2 * numShared G := by
  have h1 := sum_numWith (G := G) (fun _ => (1 : ℤ))
  have h2 := sum_numWith (G := G) (fun d => (d : ℤ))
  have h3 : ∑ t ∈ bases G, dd G t = 2 * numShared G := by
    have := sum_numBases (G := G) (Sh G)
    have e : ∀ t : Finset V, {u ∈ t | u ∈ Sh G}.card = dd G t := fun t => by unfold dd; simp only [mem_Sh]
    simp only [e] at this
    rw [← this, Finset.sum_congr rfl fun u hu => by
      rw [numBases_eq hf, if_pos (mem_Sh.1 hu)], Finset.sum_const, smul_eq_mul, numShared_eq, mul_comm]
  have h3' : ∑ t ∈ bases G, (dd G t : ℤ) = 2 * numShared G := by exact_mod_cast h3
  rw [h3'] at h2
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  push_cast at h1 h2
  omega

/-- On line 1 every shared ray has a shared mate. -/
theorem zz_pos (hN : NoSquare G) (hf : Flat G) (h4 : (Sh G).card = 4) (h3 : numWith G 3 = 1)
    (h2 : numWith G 2 = 1) {v : V} (hv : IsShared G v) : zz G v ≠ 0 := by
  intro h0
  obtain ⟨s, hs⟩ := Finset.card_pos.1 (by rw [← numWith, h3]; norm_num :
    0 < {t ∈ bases G | ({u ∈ t | IsShared G u} : Finset V).card = 3}.card)
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (by rw [← numWith, h2]; norm_num :
    0 < {t ∈ bases G | ({u ∈ t | IsShared G u} : Finset V).card = 2}.card)
  obtain ⟨hs, s3⟩ := Finset.mem_filter.1 hs
  obtain ⟨ht, t2⟩ := Finset.mem_filter.1 ht
  have hz := zz_sum hN v
  have hr := numBases_eq hf v
  rw [if_pos hv] at hz hr
  have no : ∀ r ∈ bases G, 2 ≤ dd G r → v ∉ r := by
    intro r hr2 h2 hvr
    have h6 : ∑ t ∈ basesAt (bases G) v, 1 < ∑ t ∈ basesAt (bases G) v, dd G t :=
      Finset.sum_lt_sum (fun t ht => Nat.one_le_iff_ne_zero.2 (dd_shared hv (mem_basesAt.1 ht).2))
        ⟨r, mem_basesAt.2 ⟨hr2, hvr⟩, by omega⟩
    rw [← hz, h0] at h6
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h6
    unfold numBases at h6; omega
  have hu := Finset.card_union_add_card_inter {u ∈ s | IsShared G u} {u ∈ t | IsShared G u}
  have hl : ({u ∈ s | IsShared G u} ∪ {u ∈ t | IsShared G u}).card ≤ 3 := by
    have : ((Sh G).erase v).card = 3 := by rw [Finset.card_erase_of_mem (mem_Sh.2 hv), h4]
    rw [← this]
    refine Finset.card_le_card fun u hu => ?_
    rcases Finset.mem_union.1 hu with h | h <;> obtain ⟨h5, h6⟩ := Finset.mem_filter.1 h
    · exact Finset.mem_erase.2 ⟨fun e => no s hs (by unfold dd; omega) (e ▸ h5), mem_Sh.2 h6⟩
    · exact Finset.mem_erase.2 ⟨fun e => no t ht (by unfold dd; omega) (e ▸ h5), mem_Sh.2 h6⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1
    (by omega : 1 < ({u ∈ s | IsShared G u} ∩ {u ∈ t | IsShared G u}).card)
  simp only [Finset.mem_inter, Finset.mem_filter] at ha hb
  have := base_unique hN hs ht hab ha.1.1 hb.1.1 ha.2.1 hb.2.1
  subst this; omega

/-- Lines 4 and 5 without an extra pair of shared rays: a private ray with a shared mate has at most one shared
extra neighbour. -/
theorem one_centre (hN : NoSquare G) (hf : Flat G) (h4 : (Sh G).card = 4) (h3 : numWith G 3 = 0)
    (h2 : numWith G 2 = 2) (hc : NoCentrePair G) {v : V} (hv : ¬IsShared G v) (hz : zz G v ≠ 0) :
    qq G v ≤ 1 := by
  by_contra hq
  obtain ⟨b, hb, c, hc', hbc⟩ := Finset.one_lt_card.1 (not_le.1 hq)
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hz)
  simp only [mates, partners, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc'
  have ab : a ≠ b := fun e => ha.1.2 (e ▸ hb.1)
  have ac : a ≠ c := fun e => ha.1.2 (e ▸ hc'.1)
  have q0 : ∀ u ∈ Sh G, qq G u = 0 := fun u hu => Finset.card_eq_zero.2
    (Finset.filter_eq_empty_iff.2 fun w hw => hc u w (Finset.mem_filter.1 hw).2 (mem_Sh.1 hu))
  have hs := sum_zz hN hf
  rw [h2, h3, Finset.sum_congr rfl fun u hu => by rw [← Nat.add_zero (zz G u), ← q0 u hu, nbrs_Sh]] at hs
  obtain ⟨d, hd⟩ : ∃ d, Sh G = {a, b, c, d} ∧ d ∉ ({a, b, c} : Finset V) := by
    have hsub : ({a, b, c} : Finset V) ⊆ Sh G := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> rw [mem_Sh]
      exacts [ha.2, hb.2, hc'.2]
    have c3 : ({a, b, c} : Finset V).card = 3 := Finset.card_eq_three.2 ⟨a, b, c, ab, ac, hbc, rfl⟩
    obtain ⟨d, h⟩ := Finset.card_eq_one.1
      (by rw [Finset.card_sdiff_of_subset hsub, h4, c3] : (Sh G \ {a, b, c}).card = 1)
    have hd : d ∈ Sh G \ {a, b, c} := by rw [h]; simp
    refine ⟨d, ?_, (Finset.mem_sdiff.1 hd).2⟩
    rw [← Finset.union_sdiff_of_subset hsub, h]
    ext u; simp
  obtain ⟨e, hd⟩ := hd
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  have hdv : v ≠ d := fun h => hv (h ▸ mem_Sh.1 (by rw [e]; simp))
  have n1 : ¬G.Adj a b := fun h => hb.1.2 ⟨a, ha.1.1, h.symm⟩
  have n2 : ¬G.Adj a c := fun h => hc'.1.2 ⟨a, ha.1.1, h.symm⟩
  have n3 : ¬G.Adj b c := fun h => hb.1.2 ⟨c, hc'.1.1, h⟩
  have q1 := fun h h' => hN v d a b hdv ab ha.1.1 hb.1.1 h h'
  have q2 := fun h h' => hN v d a c hdv ac ha.1.1 hc'.1.1 h h'
  have q3 := fun h h' => hN v d b c hdv hbc hb.1.1 hc'.1.1 h h'
  rw [e] at hs
  simp only [sum4 ab ac (Ne.symm hd.1) hbc (Ne.symm hd.2.1) (Ne.symm hd.2.2), G.adj_comm b a, G.adj_comm c a, G.adj_comm c b, G.adj_comm a d,
    G.adj_comm b d, G.adj_comm c d, SimpleGraph.irrefl, n1, n2, n3, if_false] at hs
  by_cases x1 : G.Adj d a <;> by_cases x2 : G.Adj d b <;> by_cases x3 : G.Adj d c <;>
    simp_all

end EndpointCaps
