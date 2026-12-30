import TurnsHarmonic.Energy
import BowTies.Main

/-!
# Turns against the fourth harmonic: inequality (2)

`con x T v`: the contacts supplied by `v`; `sh x T v`: the pairs of bases through `v`.
-/

open scoped InnerProductSpace
open TriangleRules Classical

namespace TurnsHarmonic

open Turns

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- `F`: `cos² (2θ)`, `θ` the angle between `u` and a mate of `v` in the base `B`.  Both mates give the same number
(`Fend_eq`); written as half the sum over the two. -/
noncomputable def Fend (x : V → E) (B : Finset V) (v u : V) : ℝ := (∑ e ∈ B.erase v, cosTwoSq x u e) / 2

/-- A sum over the contacts supplied by `v`: one term for each base `B` through `v`, each base `C`
without a ray of `B` and each ray `u` of `C` orthogonal to `v` (there is at most one). -/
noncomputable def conG (x : V → E) (T : Finset (Finset V)) (g : Finset V → V → V → ℝ) (v : V) : ℝ :=
  ∑ B ∈ T with v ∈ B, ∑ C ∈ T with Disjoint B C, ∑ u ∈ C with ⟪x v, x u⟫_ℝ = 0, g B v u

/-- The harmonic costs of the contacts supplied by `v`. -/
noncomputable def con (x : V → E) (T : Finset (Finset V)) (v : V) : ℝ :=
  conG x T (fun B v u => jc (Fend x B v u)) v

/-- The harmonic costs of the pairs of bases through `v`. -/
noncomputable def sh (x : V → E) (T : Finset (Finset V)) (v : V) : ℝ :=
  ∑ S ∈ {B ∈ T | v ∈ B}.powersetCard 2, JS x S

theorem Fend_eq (h0 : ∀ v, x v ≠ 0) {B : Finset V} (hB : (orthGraph x).IsNClique 3 B) {v u e : V} (hv : v ∈ B)
    (he : e ∈ B) (hev : e ≠ v) (h : ⟪x v, x u⟫_ℝ = 0) : Fend x B v u = cosTwoSq x u e := by
  obtain ⟨b, hb, b0, b1⟩ := list_other hB hv he hev
  have e1 : B.erase v = {b 1, b 2} := by
    ext w
    rw [Finset.mem_erase, hb.mem, Finset.mem_insert, Finset.mem_singleton, ← b0]
    constructor
    · rintro ⟨h1, i, rfl⟩
      fin_cases i
      · exact absurd rfl h1
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hb.inj.ne (by decide), 1, rfl⟩
      · exact ⟨hb.inj.ne (by decide), 2, rfl⟩
  have hm : ∀ i, b i ∈ B := fun i => (hb.mem _).2 ⟨i, rfl⟩
  have n1 : b 1 ≠ v := by rw [← b0]; exact hb.inj.ne (by decide)
  have n2 : b 2 ≠ v := by rw [← b0]; exact hb.inj.ne (by decide)
  have := coords h0 hB hv (hm 1) (hm 2) n1 n2 (hb.inj.ne (by decide)) (y := u) (z := u)
    (by rw [real_inner_comm]; exact h)
  rw [real_inner_self_eq_norm_sq, nx_norm h0, ← sq, ← sq, nx_sq, nx_sq] at this
  have e2 : cosTwoSq x u (b 2) = cosTwoSq x u (b 1) := by
    unfold cosTwoSq
    linear_combination 4 * (cosSq x u (b 2) - cosSq x u (b 1)) * this
  rw [Fend, e1, Finset.sum_pair (hb.inj.ne (by decide)), e2, b1]; ring

/-- One right angle at most between bases without a common ray. -/
theorem contact_unique (hx : BowTies.IsRays x) {B C : Finset V} (hB : (orthGraph x).IsNClique 3 B)
    (hC : (orthGraph x).IsNClique 3 C) (hd : Disjoint B C) {v v' u u' : V} (hv : v ∈ B) (hv' : v' ∈ B)
    (hu : u ∈ C) (hu' : u' ∈ C) (h : ⟪x v, x u⟫_ℝ = 0) (h' : ⟪x v', x u'⟫_ℝ = 0) : v = v' ∧ u = u' := by
  obtain ⟨b, hb⟩ := exists_list hB
  obtain ⟨d, hd'⟩ := exists_list hC
  obtain ⟨i, rfl⟩ := (hb.mem _).1 hv
  obtain ⟨i', rfl⟩ := (hb.mem _).1 hv'
  obtain ⟨j, rfl⟩ := (hd'.mem _).1 hu
  obtain ⟨j', rfl⟩ := (hd'.mem _).1 hu'
  obtain ⟨rfl, rfl⟩ := BowTies.bases_unique hx (A := b) (B := d) (fun i j hij => hb.orth i j hij)
    (fun i j hij => hd'.orth i j hij)
    (fun i j e => Finset.disjoint_left.1 hd ((hb.mem _).2 ⟨i, rfl⟩) ((hd'.mem _).2 ⟨j, e.symm⟩)) h h'
  exact ⟨rfl, rfl⟩

/-- A sum over the contacts between `B` and `C`. -/
noncomputable def KKG (x : V → E) (g : Finset V → V → V → ℝ) (B C : Finset V) : ℝ :=
  ∑ v ∈ B, ∑ u ∈ C with ⟪x v, x u⟫_ℝ = 0, g B v u

/-- The costs of the ends in `B` of the contacts between `B` and `C`. -/
noncomputable def KK (x : V → E) (B C : Finset V) : ℝ := KKG x (fun B v u => jc (Fend x B v u)) B C

theorem KKG_zero {g : Finset V → V → V → ℝ} {B C : Finset V} (h : ∀ b ∈ B, ∀ c ∈ C, ⟪x b, x c⟫_ℝ ≠ 0) :
    KKG x g B C = 0 :=
  Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun u hu => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact absurd h2 (h v hv u h1)

theorem KK_zero {B C : Finset V} (h : ∀ b ∈ B, ∀ c ∈ C, ⟪x b, x c⟫_ℝ ≠ 0) : KK x B C = 0 := KKG_zero h

theorem KKG_eq (hx : BowTies.IsRays x) {g : Finset V → V → V → ℝ} {B C : Finset V} (hB : (orthGraph x).IsNClique 3 B)
    (hC : (orthGraph x).IsNClique 3 C) (hd : Disjoint B C) {v u : V} (hv : v ∈ B) (hu : u ∈ C)
    (h : ⟪x v, x u⟫_ℝ = 0) : KKG x g B C = g B v u := by
  unfold KKG
  rw [Finset.sum_eq_single v, Finset.sum_eq_single u]
  · intro u' hu' hne
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu'
    exact absurd (contact_unique hx hB hC hd hv hv h1 hu h2 h).2 hne
  · exact fun hn => absurd (Finset.mem_filter.2 ⟨hu, h⟩) hn
  · intro v' hv' hne
    refine Finset.sum_eq_zero fun u' hu' => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu'
    exact absurd (contact_unique hx hB hC hd hv' hv h1 hu h2 h).1 hne
  · exact fun hn => absurd hv hn

theorem KK_eq (hx : BowTies.IsRays x) {B C : Finset V} (hB : (orthGraph x).IsNClique 3 B)
    (hC : (orthGraph x).IsNClique 3 C) (hd : Disjoint B C) {v u : V} (hv : v ∈ B) (hu : u ∈ C)
    (h : ⟪x v, x u⟫_ℝ = 0) : KK x B C = jc (Fend x B v u) := KKG_eq hx hB hC hd hv hu h

/-- A pair of bases without a common ray, with a contact. -/
theorem JS_le (hx : BowTies.IsRays x) {B C : Finset V} (hB : (orthGraph x).IsNClique 3 B)
    (hC : (orthGraph x).IsNClique 3 C) (hd : Disjoint B C) {v u : V} (hv : v ∈ B) (hu : u ∈ C)
    (h : ⟪x v, x u⟫_ℝ = 0) : Jp x B C ≤ KK x B C + KK x C B := by
  have h' : ⟪x u, x v⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  rw [KK_eq hx hB hC hd hv hu h, KK_eq hx hC hB hd.symm hu hv h']
  obtain ⟨e, he, hev⟩ := Finset.exists_mem_ne (by rw [hB.card_eq]; norm_num) v
  obtain ⟨f, hf, hfu⟩ := Finset.exists_mem_ne (by rw [hC.card_eq]; norm_num) u
  rw [Fend_eq hx.ne_zero hB hv he hev h, Fend_eq hx.ne_zero hC hu hf hfu h']
  exact Jp_contact hx.ne_zero hB hC hv hu he hf hev hfu h

/-- The sum over all rays, as a sum over ordered pairs of bases. -/
theorem sum_conG [Fintype V] (g : Finset V → V → V → ℝ) :
    ∑ v, conG x T g v = ∑ p ∈ T.offDiag with Disjoint p.1 p.2, KKG x g p.1 p.2 := by
  have h1 : ∑ v, conG x T g v = ∑ B ∈ T, ∑ C ∈ T with Disjoint B C, KKG x g B C := by
    unfold conG KKG
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    split_ifs
    · rfl
    · exact Finset.sum_const_zero
  rw [h1]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_product', ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
  rw [Finset.sum_diag, Finset.sum_eq_zero, zero_add]
  intro B hB
  split_ifs with h
  · have : B = ∅ := by simpa using h
    subst this
    simp [KKG]
  · rfl

theorem sum_con [Fintype V] : ∑ v, con x T v = ∑ p ∈ T.offDiag with Disjoint p.1 p.2, KK x p.1 p.2 := sum_conG _

/-- Two bases have at most one common ray. -/
theorem inter_le (hx : BowTies.IsRays x) {B C : Finset V} (hB : (orthGraph x).IsNClique 3 B)
    (hC : (orthGraph x).IsNClique 3 C) (hne : B ≠ C) : (B ∩ C).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  by_contra hpq
  obtain ⟨p1, p2⟩ := Finset.mem_inter.1 hp
  obtain ⟨q1, q2⟩ := Finset.mem_inter.1 hq
  refine hne (Finset.eq_of_subset_of_card_le (fun r hr => ?_) (by rw [hB.card_eq, hC.card_eq]))
  by_contra hrC
  obtain ⟨s, hs, hsq⟩ : ∃ s ∈ C, s ≠ p ∧ s ≠ q := by
    by_contra hn
    push Not at hn
    have : C ⊆ {p, q} := fun s hs => by
      by_cases h : s = p
      · simp [h]
      · simp [hn s hs h]
    have := Finset.card_le_card this
    rw [hC.card_eq, Finset.card_pair hpq] at this
    omega
  have rp : r ≠ p := fun e => hrC (e ▸ p2)
  have rq : r ≠ q := fun e => hrC (e ▸ q2)
  have o1 := (hB.1 p1 hr rp.symm).2
  have o2 := (hB.1 q1 hr rq.symm).2
  have o3 := (hC.1 p2 hs hsq.1.symm).2
  have o4 := (hC.1 q2 hs hsq.2.symm).2
  obtain ⟨t, ht⟩ := BowTies.perp_unique (hx.ne_zero p) (hx.ne_zero r) (hx.not_parallel _ _ hpq)
    (by rw [real_inner_comm]; exact o1) (by rw [real_inner_comm]; exact o2)
    (by rw [real_inner_comm]; exact o3) (by rw [real_inner_comm]; exact o4)
  exact hx.not_parallel r s (fun e => hrC (e ▸ hs)) t ht

/-- The sum of `sh` over all rays. -/
theorem sum_sh [Fintype V] (hx : BowTies.IsRays x) (hT : Bases x T) :
    ∑ v, sh x T v = ∑ S ∈ T.powersetCard 2 with ¬ ∀ B ∈ S, ∀ C ∈ S, B ≠ C → Disjoint B C, JS x S := by
  have h1 : ∀ v, sh x T v = ∑ S ∈ T.powersetCard 2, if ∀ B ∈ S, v ∈ B then JS x S else 0 := by
    intro v
    rw [sh, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
    constructor
    · rintro ⟨h2, h3⟩; exact ⟨⟨fun B hB => (h2 hB).1, h3⟩, fun B hB => (h2 hB).2⟩
    · rintro ⟨⟨h2, h3⟩, h4⟩; exact ⟨fun B hB => ⟨h2 hB, h4 B hB⟩, h3⟩
  simp only [h1]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hST, hS2⟩ := Finset.mem_powersetCard.1 hS
  obtain ⟨B, C, hBC, rfl⟩ := Finset.card_eq_two.1 hS2
  have hB := hT B (hST (by simp))
  have hC := hT C (hST (by simp))
  have e : ∀ v, (∀ D ∈ ({B, C} : Finset (Finset V)), v ∈ D) ↔ v ∈ B ∩ C := by intro v; simp
  simp only [e]
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hi := inter_le hx hB hC hBC
  split_ifs with h
  · have : B ∩ C = ∅ := Finset.disjoint_iff_inter_eq_empty.1 (h B (by simp) C (by simp) hBC)
    rw [this]; simp
  · obtain ⟨v, hv1, hv2⟩ : ∃ v, v ∈ B ∧ v ∈ C := by
      by_contra hn
      push Not at hn
      refine h fun D hD F hF hDF => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD hF
      rcases hD with rfl | rfl <;> rcases hF with rfl | rfl
      · exact absurd rfl hDF
      · exact Finset.disjoint_left.2 hn
      · exact Finset.disjoint_right.2 hn
      · exact absurd rfl hDF
    have : 0 < (B ∩ C).card := Finset.card_pos.2 ⟨v, Finset.mem_inter.2 ⟨hv1, hv2⟩⟩
    rw [show (B ∩ C).card = 1 by omega, one_smul]

/-! ### The turns at one pair of bases -/

theorem fibre_joint (hx : BowTies.IsRays x) (hT : Bases x T) {A B : Finset V}
    (hA : A ∈ T) (hB : B ∈ T) (P : Finset (Turn V))
    (hP : ∀ p ∈ P, IsWeakTurn x T p ∧ 0 < p.term (209 / 400) x ∧ p.pair = {A, B})
    (hinj : ∀ p ∈ P, ∀ q ∈ P, p.m = q.m → s(p.y, p.z) = s(q.y, q.z) → p = q) :
    ∑ p ∈ P, max 0 (p.term (209 / 400) x) ≤ 1 / 4 - Jp x A B / 25 := by
  have hcc : (25 / 48 : ℝ) ≤ 209 / 400 := by norm_num
  obtain ⟨a, ha⟩ := exists_list (hT _ hA)
  obtain ⟨b, hb⟩ := exists_list (hT _ hB)
  have ex : ∀ p : Turn V, ∃ ij : Fin 3 × Fin 3, p ∈ P →
      s(a ij.1, b ij.2) = s(p.y, p.z) ∧
        p.term (209 / 400) x = 1 / 3 - L (209 / 400) (Turns.trans x a b) ij.1 ij.2 := by
    intro p
    by_cases hp : p ∈ P
    swap
    · exact ⟨(0, 0), fun h => absurd h hp⟩
    obtain ⟨hw, hpos, he⟩ := hP p hp
    obtain ⟨h, hlt⟩ := strong hx hT hcc hw hpos
    have hne : p.B ≠ p.C := by
      intro e; have hd := h.disjoint hx hT
      rw [← e] at hd; exact Finset.disjoint_left.1 hd h.yB h.yB
    have hBm : p.B = A ∨ p.B = B := by
      have : p.B ∈ p.pair := by simp [Turn.pair]
      simpa [he] using this
    have hCm : p.C = A ∨ p.C = B := by
      have : p.C ∈ p.pair := by simp [Turn.pair]
      simpa [he] using this
    rcases hBm with eB | eB <;> rcases hCm with eC | eC
    · exact absurd (eB.trans eC.symm) hne
    · obtain ⟨i, hi⟩ := (ha.mem _).1 (eB ▸ h.yB)
      obtain ⟨j, hj⟩ := (hb.mem _).1 (eC ▸ h.zC)
      refine ⟨(i, j), fun _ => ⟨by rw [hi, hj], ?_⟩⟩
      exact term_eq hx h hlt (by rwa [eB]) (by rwa [eC]) hi hj
    · obtain ⟨i, hi⟩ := (hb.mem _).1 (eB ▸ h.yB)
      obtain ⟨j, hj⟩ := (ha.mem _).1 (eC ▸ h.zC)
      refine ⟨(j, i), fun _ => ⟨by rw [hi, hj, Sym2.eq_swap], ?_⟩⟩
      rw [term_eq hx h hlt (by rwa [eB]) (by rwa [eC]) hi hj, ← trans_transpose, L_transpose]
    · exact absurd (eB.trans eC.symm) hne
  choose g hg using ex
  have h1 : ∑ p ∈ P, max 0 (p.term (209 / 400) x)
      ≤ ∑ ij : Fin 3 × Fin 3, max 0 (1 / 3 - L (209 / 400) (Turns.trans x a b) ij.1 ij.2) := by
    refine Finset.sum_le_sum_of_injOn g ?_ (Finset.subset_univ _) ?_ fun _ _ _ => le_max_left _ _
    · intro p hp q hq e
      have e1 : s(p.y, p.z) = s(q.y, q.z) := by
        rw [← (hg p hp).1, ← (hg q hq).1, e]
      have h1 := hP p hp; have h2 := hP q hq
      exact hinj p hp q hq (mid_unique hx (strong hx hT hcc h1.1 h1.2.1).1
        (strong hx hT hcc h2.1 h2.2.1).1 e1) e1
    · intro p hp; rw [(hg p hp).2]
  have h2 := joint (trans_orth hx.ne_zero ha hb)
  rw [Fintype.sum_prod_type] at h1
  rw [Jp_trans ha hb]
  linarith

/-- The turns, summed over the pairs of bases without a contact. -/
theorem turns_pairs (hx : BowTies.IsRays x) (hT : Bases x T) (P : Finset (Turn V))
    (hP : ∀ p ∈ P, IsWeakTurn x T p)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, p.m = q.m → s(p.y, p.z) = s(q.y, q.z) → p = q) :
    ∑ p ∈ P, max 0 (p.term (209 / 400) x) ≤ ∑ S ∈ pairsU x T, (1 / 4 - JS x S / 25) := by
  have h1 : ∑ p ∈ P, max 0 (p.term (209 / 400) x) =
      ∑ p ∈ P with 0 < p.term (209 / 400) x, max 0 (p.term (209 / 400) x) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · exact max_eq_left (not_lt.1 h)
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := Turn.pair) (t := pairsU x T)]
  · refine Finset.sum_le_sum fun S hS => ?_
    have hS' := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1
    obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.1 hS'.2
    rw [JS_pair hAB]
    refine fibre_joint hx hT (A := A) (B := B) (hS'.1 (by simp)) (hS'.1 (by simp)) _ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter] at hp
      exact ⟨hP p hp.1.1, hp.1.2, hp.2⟩
    · intro p hp q hq
      simp only [Finset.mem_filter] at hp hq
      exact hinj p hp.1.1 q hq.1.1
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact pair_mem hx hT admissible_c (hP p hp.1) hp.2

theorem mem_pairsU {S : Finset (Finset V)} : S ∈ pairsU x T ↔ S ∈ T.powersetCard 2 ∧ ∀ B ∈ S, ∀ C ∈ S, B ≠ C →
    Disjoint B C ∧ ∀ b ∈ B, ∀ c ∈ C, ⟪x b, x c⟫_ℝ ≠ 0 := by
  unfold pairsU; rw [Finset.mem_filter]

/-- The harmonic sum over the pairs without a contact, from below. -/
theorem harmonic_untouched [Fintype V] (hx : BowTies.IsRays x) (hT : Bases x T) :
    -(21 / 8 * (T.card : ℝ) + ∑ v, (con x T v + sh x T v)) ≤ ∑ S ∈ pairsU x T, JS x S := by
  have h := energy_pairs hx.ne_zero hT
  rw [Finset.sum_add_distrib, sum_sh hx hT, sum_con]
  have e1 := Finset.sum_filter_add_sum_filter_not (T.powersetCard 2)
    (fun S => ∀ B ∈ S, ∀ C ∈ S, B ≠ C → Disjoint B C) (JS x)
  -- the pairs without a common ray
  have e2 : ∑ S ∈ T.powersetCard 2 with ∀ B ∈ S, ∀ C ∈ S, B ≠ C → Disjoint B C, JS x S ≤
      ∑ S ∈ pairsU x T, JS x S + ∑ p ∈ T.offDiag with Disjoint p.1 p.2, KK x p.1 p.2 := by
    have e3 : ∑ p ∈ T.offDiag with Disjoint p.1 p.2, KK x p.1 p.2 =
        ∑ S ∈ T.powersetCard 2 with ∀ B ∈ S, ∀ C ∈ S, B ≠ C → Disjoint B C, ∑ p ∈ S.offDiag, KK x p.1 p.2 := by
      rw [Finset.sum_filter, sum_offDiag, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S hS => ?_
      obtain ⟨B, C, hBC, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hS).2
      rw [offDiag_pair hBC, offDiag_pair hBC]
      have : (∀ D ∈ ({B, C} : Finset (Finset V)), ∀ F ∈ ({B, C} : Finset (Finset V)), D ≠ F → Disjoint D F) ↔
          Disjoint B C := by
        constructor
        · exact fun h => h B (by simp) C (by simp) hBC
        · intro h D hD F hF hDF
          simp only [Finset.mem_insert, Finset.mem_singleton] at hD hF
          rcases hD with rfl | rfl <;> rcases hF with rfl | rfl
          · exact absurd rfl hDF
          · exact h
          · exact h.symm
          · exact absurd rfl hDF
      simp only [this, disjoint_comm (a := C)]
      split_ifs <;> simp
    have e4 : ∑ S ∈ pairsU x T, JS x S =
        ∑ S ∈ T.powersetCard 2 with ∀ B ∈ S, ∀ C ∈ S, B ≠ C → Disjoint B C, if S ∈ pairsU x T then JS x S else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [mem_pairsU, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun B hB C hC hne => (h2 B hB C hC hne).1⟩, h1, h2⟩
      · exact fun h => h.2
    rw [e3, e4, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S hS => ?_
    obtain ⟨hS1, hdis⟩ := Finset.mem_filter.1 hS
    obtain ⟨hST, hS2⟩ := Finset.mem_powersetCard.1 hS1
    obtain ⟨B, C, hBC, rfl⟩ := Finset.card_eq_two.1 hS2
    have hB := hT B (hST (by simp))
    have hC := hT C (hST (by simp))
    have hd := hdis B (by simp) C (by simp) hBC
    rw [offDiag_pair hBC, JS_pair hBC]
    by_cases hc : ∃ b ∈ B, ∃ c ∈ C, ⟪x b, x c⟫_ℝ = 0
    · obtain ⟨b, hb, c, hc, h0⟩ := hc
      have : ({B, C} : Finset (Finset V)) ∉ pairsU x T := by
        intro hm
        rw [mem_pairsU] at hm
        exact (hm.2 B (by simp) C (by simp) hBC).2 b hb c hc h0
      simp only [this, ite_false, zero_add]
      exact JS_le hx hB hC hd hb hc h0
    · push Not at hc
      have : ({B, C} : Finset (Finset V)) ∈ pairsU x T := by
        rw [mem_pairsU]
        refine ⟨hS1, fun D hD F hF hDF => ⟨hdis D hD F hF hDF, ?_⟩⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hD hF
        rcases hD with rfl | rfl <;> rcases hF with rfl | rfl
        · exact absurd rfl hDF
        · exact hc
        · intro b hb c hc'; rw [real_inner_comm]; exact hc c hc' b hb
        · exact absurd rfl hDF
      simp only [this, ite_true]
      · rw [KK_zero hc, KK_zero (fun b hb c hc' => by rw [real_inner_comm]; exact hc c hc' b hb)]
        simp
  linarith

/-- **Inequality (2)**, before the penalties are taken out of the positive parts: one matching at every ray. -/
theorem turns_harmonic [Fintype V] (hx : BowTies.IsRays x) (hT : Bases x T)
    (M : V → Finset (V × V)) (hM : ∀ m, IsMatching x T m (M m)) :
    ∑ m, ∑ p ∈ M m, max 0 (1 / 3 - 2 * cosSq x p.1 p.2 - 209 / 400 * (D x T p.1 m + D x T p.2 m)) ≤
      (untouched x T : ℝ) / 4 + (21 / 8 * (T.card : ℝ) + ∑ v, (con x T v + sh x T v)) / 25 := by
  have ex : ∀ y m : V, ∃ Bu : Finset V × V, Eligible x T m y →
      Bu.1 ∈ T ∧ y ∈ Bu.1 ∧ m ∉ Bu.1 ∧ Bu.2 ∈ Bu.1 ∧ Bu.2 ≠ y ∧ D x T y m = cosTwoSq x m Bu.2 := by
    intro y m
    by_cases h : Eligible x T m y
    · obtain ⟨B, h1, h2, h3, u, h4, h5, h6⟩ := D_attained hT h
      exact ⟨(B, u), fun _ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
    · exact ⟨(∅, y), fun h' => absurd h' h⟩
  choose g hg using ex
  let mk : (_ : V) × (V × V) → Turn V := fun s =>
    ⟨s.2.1, s.1, s.2.2, (g s.2.1 s.1).1, (g s.2.2 s.1).1, (g s.2.1 s.1).2, (g s.2.2 s.1).2⟩
  have hmk : Function.Injective mk := by
    rintro ⟨m, y, z⟩ ⟨m', y', z'⟩ h
    simp only [mk, Turn.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    rfl
  have key := turns_pairs hx hT ((Finset.univ.sigma M).image mk) (by
      intro p hp
      obtain ⟨⟨m, y, z⟩, hs, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨h1, h2, -, h4⟩ := (hM m).1 (y, z) (Finset.mem_sigma.1 hs).2
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hg y m h1
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hg z m h2
      exact ⟨h1.1, h2.1, h4, a1, b1, a2, b2, a4, b4, a5, b5⟩) (by
      intro p hp q hq hpq he
      obtain ⟨⟨m, y, z⟩, hs, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨⟨m', y', z'⟩, hs', rfl⟩ := Finset.mem_image.1 hq
      obtain rfl : m = m' := hpq
      have he' : s(y, z) = s(y', z') := he
      have : (y, z) = (y', z') := by
        by_contra hne
        obtain ⟨k1, k2, -, -⟩ := (hM m).2 _ (Finset.mem_sigma.1 hs).2 _ (Finset.mem_sigma.1 hs').2 hne
        rcases Sym2.eq_iff.1 he' with ⟨e, -⟩ | ⟨e, -⟩
        exacts [k1 e, k2 e]
      rw [this])
  rw [Finset.sum_image fun _ _ _ _ h => hmk h, Finset.sum_sigma] at key
  have h2 := harmonic_untouched hx hT
  have h3 : ∑ S ∈ pairsU x T, (1 / 4 - JS x S / 25) = (untouched x T : ℝ) / 4 - (∑ S ∈ pairsU x T, JS x S) / 25 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, untouched, pairsU]; ring
  rw [h3] at key
  refine le_trans (le_of_eq_of_le (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p hp => ?_) key)
    (by linarith)
  obtain ⟨h1, h2, -, -⟩ := (hM m).1 p hp
  simp only [mk, Turn.term]
  rw [(hg p.1 m h1).2.2.2.2.2, (hg p.2 m h2).2.2.2.2.2,
    add_comm (cosTwoSq x m (g p.1 m).2)]

/-- **Inequality (2) of 040b** (divided by 30000).  At every ray `v` a set `N v` of eligible neighbours that contains
the matching `M v`; `y ∈ N v ↔ v ∈ N y`. -/
theorem inequality_two [Fintype V] (hx : BowTies.IsRays x) (hT : Bases x T)
    (N : V → Finset V) (hN : ∀ v y, y ∈ N v ↔ v ∈ N y)
    (M : V → Finset (V × V)) (hM : ∀ m, IsMatching x T m (M m))
    (hMN : ∀ m, ∀ p ∈ M m, p.1 ∈ N m ∧ p.2 ∈ N m) :
    ∑ v, (∑ p ∈ M v, max 0 (1 / 3 - 2 * cosSq x p.1 p.2) - 209 / 400 * ∑ y ∈ N v, D x T v y
        - (con x T v + sh x T v) / 25) ≤
      (untouched x T : ℝ) / 4 + 21 / 8 * (T.card : ℝ) / 25 := by
  have key := turns_harmonic hx hT M hM
  have sw : ∑ v, ∑ y ∈ N v, D x T v y = ∑ m, ∑ y ∈ N m, D x T y m :=
    Finset.sum_comm' (by intro a b; simp [hN a b])
  have one : ∀ m, ∑ p ∈ M m, max 0 (1 / 3 - 2 * cosSq x p.1 p.2) - 209 / 400 * ∑ y ∈ N m, D x T y m ≤
      ∑ p ∈ M m, max 0 (1 / 3 - 2 * cosSq x p.1 p.2 - 209 / 400 * (D x T p.1 m + D x T p.2 m)) := by
    intro m
    have h1 : ∑ p ∈ M m, (D x T p.1 m + D x T p.2 m) ≤ ∑ y ∈ N m, D x T y m := by
      have h := hM m
      have i1 : Set.InjOn Prod.fst (M m : Set (V × V)) := by
        intro p hp q hq e; by_contra hne; exact (h.2 p hp q hq hne).1 e
      have i2 : Set.InjOn Prod.snd (M m : Set (V × V)) := by
        intro p hp q hq e; by_contra hne; exact (h.2 p hp q hq hne).2.2.2 e
      have hd : Disjoint ((M m).image Prod.fst) ((M m).image Prod.snd) := by
        rw [Finset.disjoint_left]
        intro a h1 h2
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h2
        by_cases hpq : p = q
        · subst hpq; exact (h.1 p hp).2.2.1 e.symm
        · exact (h.2 p hp q hq hpq).2.1 e.symm
      rw [Finset.sum_add_distrib, ← Finset.sum_image (f := fun y => D x T y m) i1,
        ← Finset.sum_image (f := fun y => D x T y m) i2, ← Finset.sum_union hd]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => D_nonneg _ _
      intro a ha
      rcases Finset.mem_union.1 ha with ha | ha <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      · exact (hMN m p hp).1
      · exact (hMN m p hp).2
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 209 / 400)
    refine le_trans (sub_le_sub_left h2 _) ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have h3 : 0 ≤ 209 / 400 * (D x T p.1 m + D x T p.2 m) :=
      mul_nonneg (by norm_num) (add_nonneg (D_nonneg _ _) (D_nonneg _ _))
    rcases le_total 0 (1 / 3 - 2 * cosSq x p.1 p.2) with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_trans (by linarith) (le_max_left _ _)
  have h4 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => one m
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h4
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sw, ← Finset.sum_div]
  linarith

end TurnsHarmonic
