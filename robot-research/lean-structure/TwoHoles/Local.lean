import TwoHoles.Angles

/-! # The rays around a pentagon (052d, section 2): the sets `Fᵢ`, the numbers `aᵢ`, `bᵢ`, `κᵢ`, the values `K` -/

open Classical TriangleRules OddHoles StarBases
open scoped InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace TwoHoles
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 5 → V}

/-! ### Counting -/

/-- The neighbours of `c i` outside the ring in a base away from `c i`. -/
noncomputable def near (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : Finset V :=
  {u | u ∉ Finset.univ.image c ∧ G.Adj u (c i) ∧ ∃ t ∈ bases G, u ∈ t ∧ c i ∉ t}

/-- **`Fᵢ`**: those that are joined to no other member of the ring. -/
noncomputable def only (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : Finset V := {u ∈ near G c i | ∀ j ≠ i, ¬G.Adj u (c j)}

/-- The third ray of the base with the edge `c i`, `c (i + 1)`, if there is such a base and this ray is shared.  Its number of members is **`aᵢ`**. -/
noncomputable def thirds (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : Finset V := {u ∈ cn G (c i) (c (i + 1)) | 2 ≤ r G u}

/-- **`bᵢ`** `= (rᵢ₋₁ - eᵢ₋₁) + (rᵢ₊₁ - eᵢ)`: the bases through a neighbour of `c i` on the ring that avoid `c i`. -/
noncomputable def bb (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : ℕ := away G (c (i + 1)) (c i) + away G (c (i + 4)) (c i)

/-- **`κᵢ`** `= bᵢ + aᵢ₋₁ + aᵢ + fᵢ`. -/
noncomputable def kap (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : ℕ :=
  bb G c i + (thirds G c i).card + (thirds G c (i + 4)).card + (only G c i).card

lemma away_pos {u v : V} : 1 ≤ away G u v ↔ ∃ t ∈ bases G, u ∈ t ∧ v ∉ t := by
  unfold away; rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  constructor
  · rintro ⟨t, ht⟩; rw [Finset.mem_filter] at ht; exact ⟨t, ht.1, ht.2⟩
  · rintro ⟨t, h1, h2⟩; exact ⟨t, Finset.mem_filter.2 ⟨h1, h2⟩⟩

lemma mem_near {i : Fin 5} {u : V} : u ∈ near G c i ↔ (∀ j, c j ≠ u) ∧ G.Adj u (c i) ∧ 1 ≤ away G u (c i) := by
  rw [away_pos]; simp [near]

lemma third_near (h4 : NoFourCycle G) (hc : Ring G c) {i j : Fin 5} (hij : j = i + 1 ∨ j = i + 4) {u : V} (h : u ∈ cn G (c i) (c j)) (h2 : 2 ≤ r G u) :
    u ∈ near G c i := by
  rw [mem_cn] at h
  obtain ⟨n1, n2, n3, n4, n12, n13, n14, n23, n24, n34⟩ := ix_ne i
  refine mem_near.2 ⟨?_, h.1, ?_⟩
  · rintro l rfl
    have g1 := (hc.adj_iff h4 _ _).1 h.1.symm
    have g2 := (hc.adj_iff h4 _ _).1 h.2.symm
    have key : ∀ i j l : Fin 5, (j = i + 1 ∨ j = i + 4) → (l = i + 1 ∨ l = i + 4) → (l = j + 1 ∨ l = j + 4) → False := by decide
    exact key i j l hij g1 g2
  · have := r_eq h.1
    have := cn_le h4 h.1.ne
    omega

lemma near_split (h4 : NoFourCycle G) (hc : Ring G c) (i : Fin 5) :
    near G c i = only G c i ∪ (thirds G c i ∪ thirds G c (i + 4)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, e, -⟩ := ix i
  ext u
  simp only [Finset.mem_union]
  constructor
  · intro hu
    by_cases h : ∀ j ≠ i, ¬G.Adj u (c j)
    · exact .inl (Finset.mem_filter.2 ⟨hu, h⟩)
    · push Not at h
      obtain ⟨j, hj, a⟩ := h
      obtain ⟨h0, h1, h2⟩ := mem_near.1 hu
      have ho := hc.outside h4 (u := u) (by simpa using h0) i h1
      have sh : 2 ≤ r G u := by
        have q1 := r_eq h1
        have : 1 ≤ (cn G u (c i)).card := Finset.card_pos.2 ⟨c j, mem_cn.2 ⟨a.symm, ?_⟩⟩
        · omega
        · rcases ix_cases i j with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hj
          · exact (hc.edges i).1.symm
          · exact absurd a ho.1
          · exact absurd a ho.2
          · exact (hc.edges i).2.2.2.2
      right
      rcases ix_cases i j with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hj
      · exact .inl (Finset.mem_filter.2 ⟨mem_cn.2 ⟨h1, a⟩, sh⟩)
      · exact absurd a ho.1
      · exact absurd a ho.2
      · exact .inr (Finset.mem_filter.2 ⟨mem_cn.2 ⟨a, by rw [e]; exact h1⟩, sh⟩)
  · rintro (h | h | h)
    · exact (Finset.mem_filter.1 h).1
    · rw [thirds, Finset.mem_filter] at h; exact third_near h4 hc (.inl rfl) h.1 h.2
    · rw [thirds, Finset.mem_filter, e, cn_comm] at h; exact third_near h4 hc (.inr rfl) h.1 h.2

lemma sum_near (h4 : NoFourCycle G) (hc : Ring G c) (i : Fin 5) {M : Type*} [AddCommMonoid M] (g : V → M) :
    ∑ u ∈ near G c i, g u = ∑ u ∈ only G c i, g u + (∑ u ∈ thirds G c i, g u + ∑ u ∈ thirds G c (i + 4), g u) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, e, -⟩ := ix i
  obtain ⟨n1, n2, n3, n4, n12, n13, n14, n23, n24, n34⟩ := ix_ne i
  have hd : Disjoint (thirds G c i) (thirds G c (i + 4)) := by
    rw [Finset.disjoint_left]
    intro u h h'
    simp only [thirds, Finset.mem_filter, mem_cn, e] at h h'
    have hu := (mem_near.1 (third_near h4 hc (.inl rfl) (mem_cn.2 h.1) h.2)).1
    have := (hc.outside h4 (u := u) (by simpa using hu) (i + 1) h.1.2).2
    rw [(ix i).2.2.1] at this
    exact this h'.1.1
  have hd' : Disjoint (only G c i) (thirds G c i ∪ thirds G c (i + 4)) := by
    rw [Finset.disjoint_left]
    intro u h h'
    simp only [only, thirds, Finset.mem_filter, Finset.mem_union, mem_cn, e] at h h'
    rcases h' with h' | h'
    · exact h.2 _ n1.symm h'.1.2
    · exact h.2 _ n4.symm h'.1.1
  rw [near_split h4 hc, Finset.sum_union hd', Finset.sum_union hd]

/-- **`κᵢ ≤ kᵢ`**, with the improvement used for (10): a member of `Fᵢ` that lies in two bases away from `c i` counts twice in `kᵢ`. -/
theorem kap_le (h4 : NoFourCycle G) (hc : Ring G c) (i : Fin 5) :
    kap G c i + {u ∈ only G c i | 2 ≤ away G u (c i)}.card ≤ k G (c i) := by
  obtain ⟨n1, n2, n3, n4, n12, n13, n14, n23, n24, n34⟩ := ix_ne i
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  rw [← k_away h4]
  have sub : insert (c (i + 1)) (insert (c (i + 4)) (near G c i)) ⊆ ({u | G.Adj (c i) u} : Finset V) := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rcases hu with rfl | rfl | hu
    · exact a1
    · exact a5.symm
    · exact (mem_near.1 hu).2.1.symm
  refine le_trans ?_ (Finset.sum_le_sum_of_subset sub)
  rw [Finset.sum_insert, Finset.sum_insert, sum_near h4 hc]
  · have h1 : (thirds G c i).card ≤ ∑ u ∈ thirds G c i, away G u (c i) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun u hu => by
        rw [thirds, Finset.mem_filter] at hu; exact (mem_near.1 (third_near h4 hc (.inl rfl) hu.1 hu.2)).2.2
    have h2 : (thirds G c (i + 4)).card ≤ ∑ u ∈ thirds G c (i + 4), away G u (c i) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun u hu => by
        rw [thirds, Finset.mem_filter, (ix i).2.2.2.2.2.2.2.2.2.2.2.2.1, cn_comm] at hu; exact (mem_near.1 (third_near h4 hc (.inr rfl) hu.1 hu.2)).2.2
    have h3 : (only G c i).card + {u ∈ only G c i | 2 ≤ away G u (c i)}.card ≤ ∑ u ∈ only G c i, away G u (c i) := by
      rw [Finset.card_eq_sum_ones, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u hu => ?_
      have := (mem_near.1 (Finset.mem_filter.1 hu).1).2.2
      split_ifs <;> omega
    unfold kap bb; omega
  · exact fun h => (mem_near.1 h).1 _ rfl
  · simp only [Finset.mem_insert, not_or]
    exact ⟨fun h => n14 (hc.inj h), fun h => (mem_near.1 h).1 _ rfl⟩

/-! ### The values `K` -/

variable {x : V → E}

/-- `tᵢ = (xᵢ₋₁ · xᵢ₊₁)²`. -/
noncomputable def tt (x : V → E) (c : Fin 5 → V) (i : Fin 5) : ℝ := sq x (c (i + 4)) (c (i + 1))

/-- **`K(xᵢ, xᵢ₋₁)`** of (2): the near edge is the one to `c (i - 1)`. -/
noncomputable def Kp (x : V → E) (c : Fin 5 → V) (i : Fin 5) : ℝ :=
  away (orthGraph x) (c (i + 1)) (c i) * (1 - tt x c i) + ∑ u ∈ near (orthGraph x) c i, (1 - sq x (c (i + 4)) u)

/-- **`K(xᵢ, xᵢ₊₁)`** of (2): the near edge is the one to `c (i + 1)`. -/
noncomputable def Km (x : V → E) (c : Fin 5 → V) (i : Fin 5) : ℝ :=
  away (orthGraph x) (c (i + 4)) (c i) * (1 - tt x c i) + ∑ u ∈ near (orthGraph x) c i, (1 - sq x (c (i + 1)) u)

lemma tt_nonneg (i : Fin 5) : 0 ≤ tt x c i := sq_nonneg' _ _

lemma tt_pos (h : IsKS x) (hc : Ring (orthGraph x) c) (i : Fin 5) : 0 < tt x c i := by
  have hx := ks_rays h
  have e := ix i
  have hch := (hc.chord (noFourCycle hx) (i + 4)).1
  rw [e.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hch
  refine cosSq_pos hx (hx.ne_zero _) fun h0 => hch ⟨fun q => (ix_ne i).2.2.2.2.2.2.1 (hc.inj q).symm, h0⟩

lemma sq_lt_one (hx : BowTies.IsRays x) {u v : V} (h : u ≠ v) : sq x u v < 1 := by
  refine lt_of_le_of_ne (cosSq_le hx (hx.ne_zero u) v) fun e => ?_
  have h1 := norm_ne_zero_iff.2 (hx.ne_zero u)
  have h2 := norm_ne_zero_iff.2 (hx.ne_zero v)
  have : |⟪x u, x v⟫_ℝ / (‖x u‖ * ‖x v‖)| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, div_pow, mul_pow, one_pow]; exact e
  obtain ⟨-, r, -, hr⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff _ _).1 this
  exact hx.not_parallel u v h r hr

lemma tt_lt (h : IsKS x) (hc : Ring (orthGraph x) c) (i : Fin 5) : tt x c i < 1 :=
  sq_lt_one (ks_rays h) fun q => (ix_ne i).2.2.2.2.2.2.1 (hc.inj q).symm

/-- **(4)** `tᵢ = (1 - tᵢ₋₂)(1 - tᵢ₊₂)`. -/
theorem four_eq (h : IsKS x) (hc : Ring (orthGraph x) c) (i : Fin 5) : tt x c i = (1 - tt x c (i + 3)) * (1 - tt x c (i + 2)) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  have e := ix i
  have := cross' (ks_rays h) a3.symm a4.symm a2
  unfold tt
  rw [e.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.1, e.2.2.2.2.1, this, sq_comm (c (i + 4)), sq_comm (c (i + 3))]

/-- **(5)**, upper bounds. -/
theorem Kp_le (h : IsKS x) (hc : Ring (orthGraph x) c) (i : Fin 5) :
    Kp x c i ≤ (only (orthGraph x) c i).card + (thirds (orthGraph x) c (i + 4)).card + (thirds (orthGraph x) c i).card * tt x c i +
      away (orthGraph x) (c (i + 1)) (c i) * (1 - tt x c i) := by
  have hx := ks_rays h
  have h4 := noFourCycle hx
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  rw [Kp, sum_near h4 hc]
  have e := (ix i).2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : ∑ u ∈ only (orthGraph x) c i, (1 - sq x (c (i + 4)) u) ≤ (only (orthGraph x) c i).card := by
    simpa using Finset.sum_le_card_nsmul (only (orthGraph x) c i) (fun u => 1 - sq x (c (i + 4)) u) 1 fun u _ => by
      have := sq_nonneg' (x := x) (c (i + 4)) u; linarith
  have h2 : ∑ u ∈ thirds (orthGraph x) c i, (1 - sq x (c (i + 4)) u) = (thirds (orthGraph x) c i).card * tt x c i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun u hu => ?_
    exact mate_factor hx a5 a1 (Finset.mem_filter.1 hu).1
  have h3 : ∑ u ∈ thirds (orthGraph x) c (i + 4), (1 - sq x (c (i + 4)) u) = (thirds (orthGraph x) c (i + 4)).card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [sq_zero (mem_cn.1 (Finset.mem_filter.1 hu).1).1.symm]; simp
  linarith

theorem Km_le (h : IsKS x) (hc : Ring (orthGraph x) c) (i : Fin 5) :
    Km x c i ≤ (only (orthGraph x) c i).card + (thirds (orthGraph x) c i).card + (thirds (orthGraph x) c (i + 4)).card * tt x c i +
      away (orthGraph x) (c (i + 4)) (c i) * (1 - tt x c i) := by
  have hx := ks_rays h
  have h4 := noFourCycle hx
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  rw [Km, sum_near h4 hc]
  have e := (ix i).2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : ∑ u ∈ only (orthGraph x) c i, (1 - sq x (c (i + 1)) u) ≤ (only (orthGraph x) c i).card := by
    simpa using Finset.sum_le_card_nsmul (only (orthGraph x) c i) (fun u => 1 - sq x (c (i + 1)) u) 1 fun u _ => by
      have := sq_nonneg' (x := x) (c (i + 1)) u; linarith
  have h2 : ∑ u ∈ thirds (orthGraph x) c (i + 4), (1 - sq x (c (i + 1)) u) = (thirds (orthGraph x) c (i + 4)).card * tt x c i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu := (Finset.mem_filter.1 hu).1
    rw [e, cn_comm] at hu
    rw [mate_factor hx a1.symm a5.symm hu, tt, sq_comm]
  have h3 : ∑ u ∈ thirds (orthGraph x) c i, (1 - sq x (c (i + 1)) u) = (thirds (orthGraph x) c i).card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [sq_zero (mem_cn.1 (Finset.mem_filter.1 hu).1).2.symm]; simp
  linarith

/-- **(8)** The two values at one ray. -/
theorem eight (h : IsKS x) (hc : Ring (orthGraph x) c) (i : Fin 5) :
    Kp x c i + Km x c i ≤ (1 + √(tt x c i)) * (kap (orthGraph x) c i - bb (orthGraph x) c i * √(tt x c i)) := by
  have hx := ks_rays h
  have h4 := noFourCycle hx
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  have e := (ix i).2.2.2.2.2.2.2.2.2.2.2.2.1
  have t0 := tt_nonneg (x := x) (c := c) i
  have t1 := (tt_lt h hc i).le
  set s := √(tt x c i) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s ^ 2 = tt x c i := Real.sq_sqrt t0
  have s1 : s ≤ 1 := by rw [hs]; exact Real.sqrt_le_one.2 t1
  have hF : ∑ u ∈ only (orthGraph x) c i, (1 - sq x (c (i + 4)) u) + ∑ u ∈ only (orthGraph x) c i, (1 - sq x (c (i + 1)) u) ≤
      (only (orthGraph x) c i).card * (1 + s) := by
    rw [← Finset.sum_add_distrib, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun u hu => ?_
    exact two_factors hx a5.symm a1.symm (mem_near.1 (Finset.mem_filter.1 hu).1).2.1
  have hP : ∀ u ∈ thirds (orthGraph x) c i, (1 - sq x (c (i + 4)) u) + (1 - sq x (c (i + 1)) u) ≤ 1 + s := fun u hu =>
    two_factors hx a5.symm a1.symm (mem_cn.1 (Finset.mem_filter.1 hu).1).1
  have hQ : ∀ u ∈ thirds (orthGraph x) c (i + 4), (1 - sq x (c (i + 4)) u) + (1 - sq x (c (i + 1)) u) ≤ 1 + s := fun u hu =>
    two_factors hx a5.symm a1.symm (by have := (mem_cn.1 (Finset.mem_filter.1 hu).1).2; rwa [e] at this)
  have hP' := Finset.sum_le_card_nsmul _ _ _ hP
  have hQ' := Finset.sum_le_card_nsmul _ _ _ hQ
  rw [Finset.sum_add_distrib, nsmul_eq_mul] at hP' hQ'
  rw [Kp, Km, sum_near h4 hc, sum_near h4 hc]
  have ek : (kap (orthGraph x) c i : ℝ) = bb (orthGraph x) c i + (thirds (orthGraph x) c i).card + (thirds (orthGraph x) c (i + 4)).card +
    (only (orthGraph x) c i).card := by unfold kap; push_cast; ring
  have eb : (bb (orthGraph x) c i : ℝ) = away (orthGraph x) (c (i + 1)) (c i) + away (orthGraph x) (c (i + 4)) (c i) := by unfold bb; push_cast; ring
  rw [ek, eb, ← ss]
  linarith

end TwoHoles
