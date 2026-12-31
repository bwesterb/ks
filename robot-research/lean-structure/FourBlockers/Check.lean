import FourBlockers.Link
import SevenApart.Linked

/-!
# 057m, sections 4 and 5: the contradiction

`Four.contradiction`: the structure `Four` on at most 27 rays, the contact limits of 057h and 057k and an upper bound `jointCap e z` for the joint event are
incompatible.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace FourBlockers

open ThreeForced
open EndPrices
open SharedWinner (basesAt)
open EndpointCaps (Sh mem_Sh)
open Turns (untouched pairsU)
open TurnsHarmonic (mem_pairsU)

set_option maxRecDepth 100000 in
theorem edges_len : ∀ k ≤ 7, ∀ G ∈ graphs k, (edges G.1).length = k := by decide +kernel

/-- The property that all colourings have. -/
def Fam {W : Type} (z u : Fin 2 → W) : Set (Set W) := {c | (z 0 ∈ c ∧ z 1 ∈ c) ∧ (u 0 ∈ c ∨ u 1 ∈ c)}

theorem fam_upper {W : Type} (z u : Fin 2 → W) : IsUpperSet (Fam z u) :=
  fun _ _ h k => ⟨⟨h k.1.1, h k.1.2⟩, k.2.imp (fun a => h a) fun a => h a⟩

/-- The number of centres among two rays. -/
noncomputable def cen {W : Type} [Fintype W] (y : W → E) (z : Fin 2 → W) : ℕ := (Finset.univ.filter fun i => z i ∈ Sh (orthGraph y)).card

variable {W : Type} [Fintype W] {y : W → E} {e : Fin 3 → E} {z u : Fin 2 → W}

local notation "𝔾" => orthGraph y

theorem untouched_mono {R T : Finset (Finset W)} (h : R ⊆ T) : untouched y R ≤ untouched y T :=
  Finset.card_le_card fun P hP => by
    obtain ⟨a, b⟩ := mem_pairsU.1 hP
    exact mem_pairsU.2 ⟨Finset.powersetCard_mono h a, b⟩

/-- **(5) of 057m.** -/
theorem Four.lower (D : Four y e z u) (hw : Fintype.card W ≤ 29) :
    (488280 : ℝ) * (Sh 𝔾).card + 73990 * untouched y (bases 𝔾) ≤
      10 ^ 7 * PatternRule.dir.real (WinIn (bases 𝔾) y (Fam z u)) + 98150 + ∑ v ∈ Sh 𝔾, sk y (Sh 𝔾).card v := by
  have h := count_kappa D.bounded (fam_upper z u) D.must privateTable rfl rfl
  have h1 := counts D.bounded.flat
  rw [D.bounded.card] at h1
  have e1 : numShared 𝔾 = (Sh 𝔾).card := rfl
  have h2 : (numPrivate 𝔾 : ℝ) + 2 * (Sh 𝔾).card = 30 := by rw [← e1]; exact_mod_cast h1.2
  have h3 : ((10 : ℕ).choose 2 : ℝ) = 45 := by norm_num [Nat.choose]
  rw [h3] at h
  push_cast at h
  linarith

theorem _root_.Polygon.Frame.expand' {a b c : E} (F : Polygon.Frame a b c) (p : E) : p = ⟪p, a⟫_ℝ • a + ⟪p, b⟫_ℝ • b + ⟪p, c⟫_ℝ • c := by
  have := SevenApart.expand F.na F.nb F.nc F.ab F.ac F.bc p
  simpa [real_inner_comm] using this

/-- A ray at right angles to both `u 0` and `u 1` would be the common normal `e 2`. -/
theorem Four.no_common (D : Four y e z u) {v : W} (h0 : (𝔾).Adj v (u 0)) (h1 : (𝔾).Adj v (u 1)) : False := by
  have F := D.frame
  have ex : ∀ p : E, p = ⟪p, e 0⟫_ℝ • e 0 + ⟪p, e 1⟫_ℝ • e 1 + ⟪p, e 2⟫_ℝ • e 2 := F.expand'
  have i2 : ∀ a b : E, ⟪b, e 2⟫_ℝ = 0 → ⟪a, b⟫_ℝ = ⟪a, e 0⟫_ℝ * ⟪b, e 0⟫_ℝ + ⟪a, e 1⟫_ℝ * ⟪b, e 1⟫_ℝ := fun a b hb => by
    conv_lhs => rw [ex b, hb]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, zero_smul, inner_zero_right]; ring
  have a0 := i2 (y v) _ (D.orthu 0)
  have a1 := i2 (y v) _ (D.orthu 1)
  rw [h0.2] at a0
  rw [h1.2] at a1
  have np := D.bounded.rays.not_parallel (u 0) (u 1) D.uu_ne
  have n0 := D.off (u 0) 2 0 (by decide) (D.orthu 0)
  -- the determinant of the two vectors
  have det : ⟪y (u 0), e 0⟫_ℝ * ⟪y (u 1), e 1⟫_ℝ - ⟪y (u 0), e 1⟫_ℝ * ⟪y (u 1), e 0⟫_ℝ ≠ 0 := by
    intro hd
    have e0 := ex (y (u 0))
    have e1 := ex (y (u 1))
    rw [D.orthu 0, zero_smul, add_zero] at e0
    rw [D.orthu 1, zero_smul, add_zero] at e1
    generalize ⟪y (u 0), e 0⟫_ℝ = a at *
    generalize ⟪y (u 0), e 1⟫_ℝ = b at *
    generalize ⟪y (u 1), e 0⟫_ℝ = c at *
    generalize ⟪y (u 1), e 1⟫_ℝ = d at *
    refine np (c / a) ?_
    rw [e0, e1, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ n0]
    congr 2
    field_simp
    linarith
  exact D.off v 0 1 (by decide) ((mul_eq_zero.1 (by linear_combination -⟪y (u 1), e 1⟫_ℝ * a0 + ⟪y (u 0), e 1⟫_ℝ * a1 :
      ⟪y v, e 0⟫_ℝ * (⟪y (u 0), e 0⟫_ℝ * ⟪y (u 1), e 1⟫_ℝ - ⟪y (u 0), e 1⟫_ℝ * ⟪y (u 1), e 0⟫_ℝ) = 0)).resolve_right det)
    ((mul_eq_zero.1 (by linear_combination ⟪y (u 1), e 0⟫_ℝ * a0 - ⟪y (u 0), e 0⟫_ℝ * a1 :
      ⟪y v, e 1⟫_ℝ * (⟪y (u 0), e 0⟫_ℝ * ⟪y (u 1), e 1⟫_ℝ - ⟪y (u 0), e 1⟫_ℝ * ⟪y (u 1), e 0⟫_ℝ) = 0)).resolve_right det)

theorem Four.uu_adj (D : Four y e z u) : ¬(𝔾).Adj (u 0) (u 1) := fun h => D.uu_orth h.2

/-- No base meets the bases through `u 0` and those through `u 1`, in a ray. -/
theorem Four.disj (D : Four y e z u) {s t : Finset W} (hs : s ∈ bases 𝔾) (ht : t ∈ bases 𝔾) (us : u 0 ∈ s) (ut : u 1 ∈ t) : Disjoint s t := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  by_cases a : v = u 0
  · exact D.uu_adj (adj_of ht (a ▸ h2) ut D.uu_ne)
  by_cases b : v = u 1
  · exact D.uu_adj (adj_of hs us (b ▸ h1) D.uu_ne)
  exact D.no_common (adj_of hs h1 us a) (adj_of ht h2 ut b)

/-- A contact between a base through `u 0` and one through `u 1` joins two arms. -/
theorem Four.arms (D : Four y e z u) {s t : Finset W} (hs : s ∈ bases 𝔾) (ht : t ∈ bases 𝔾) (us : u 0 ∈ s) (ut : u 1 ∈ t) {a b : W} (ha : a ∈ s) (hb : b ∈ t)
    (h : ⟪y a, y b⟫_ℝ = 0) : a ≠ u 0 ∧ b ≠ u 1 := by
  have hab : a ≠ b := fun h' => Finset.disjoint_left.1 (D.disj hs ht us ut) ha (h' ▸ hb)
  have adj : (𝔾).Adj a b := ⟨hab, h⟩
  constructor
  · rintro rfl
    by_cases c : b = u 1
    · exact D.uu_adj (c ▸ adj)
    · exact D.no_common adj.symm (adj_of ht hb ut c)
  · rintro rfl
    by_cases c : a = u 0
    · exact D.uu_adj (c ▸ adj)
    · exact D.no_common (adj_of hs ha us c) adj

theorem bowtie_of {c : W} {s t : Finset W} (S : Bounded y 10) (hs : s ∈ bases 𝔾) (ht : t ∈ bases 𝔾) (hst : s ≠ t) (cs : c ∈ s) (ct : c ∈ t) :
    ∃ B : Fin 5 → W, BowTies.IsBowTie y B ∧ (∀ a ∈ s, a ≠ c → a = B 1 ∨ a = B 2) ∧ (∀ a ∈ t, a ≠ c → a = B 3 ∨ a = B 4) ∧ ∀ i, B i ∈ s ∨ B i ∈ t := by
  obtain ⟨a, b, h1, h2, h3, e1⟩ := tri_mem (mem_bases.1 hs) cs
  obtain ⟨a', b', h1', h2', h3', e2⟩ := tri_mem (mem_bases.1 ht) ct
  have as : a ∈ s := by rw [e1]; simp
  have bs : b ∈ s := by rw [e1]; simp
  have at' : a' ∈ t := by rw [e2]; simp
  have bt : b' ∈ t := by rw [e2]; simp
  have dif : ∀ {p q}, p ∈ s → q ∈ t → p ≠ c → p ≠ q := fun hp hq hn h => hn (one_common S hs ht hst hp (h ▸ hq) cs ct)
  refine ⟨![c, a, b, a', b'], ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have d1 := dif as at' h1.1.symm
    have d2 := dif as bt h1.1.symm
    have d3 := dif bs at' h2.1.symm
    have d4 := dif bs bt h2.1.symm
    have n := h1.1; have n2 := h2.1; have n3 := h3.1; have n4 := h1'.1; have n5 := h2'.1; have n6 := h3'.1
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; revert hij; simp [d1, d2, d3, d4, d1.symm, d2.symm, d3.symm, d4.symm, n, n2, n3, n4, n5, n6, n.symm, n2.symm, n3.symm, n4.symm, n5.symm, n6.symm]; done)
  · intro i j hij
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h1.2, h2.2, h1.symm.2, absurd rfl hij, h3.2, h2.symm.2, h3.symm.2, absurd rfl hij]
  · intro i j hij
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h1'.2, h2'.2, h1'.symm.2, absurd rfl hij, h3'.2, h2'.symm.2, h3'.symm.2, absurd rfl hij]
  · intro q hq hn
    rw [e1] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    exact hq.resolve_left hn
  · intro q hq hn
    rw [e2] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    exact hq.resolve_left hn
  · intro i
    fin_cases i
    exacts [Or.inl cs, Or.inl as, Or.inl bs, Or.inr at', Or.inr bt]

/-- **The slope argument** (last part of section 4; `BowTies`): of the four pairs of a base through `u 0` and a base through `u 1`, one has no contact. -/
theorem Four.missing_cross (D : Four y e z u) {s s' t t' : Finset W} (hs : s ∈ bases 𝔾) (hs' : s' ∈ bases 𝔾) (ht : t ∈ bases 𝔾) (ht' : t' ∈ bases 𝔾)
    (ss : s ≠ s') (tt : t ≠ t') (us : u 0 ∈ s) (us' : u 0 ∈ s') (ut : u 1 ∈ t) (ut' : u 1 ∈ t') :
    ∃ p ∈ ({s, s'} : Finset (Finset W)), ∃ q ∈ ({t, t'} : Finset (Finset W)), Disjoint p q ∧ ∀ a ∈ p, ∀ b ∈ q, ⟪y a, y b⟫_ℝ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨B, hB, b1, b2, b3⟩ := bowtie_of D.bounded hs hs' ss us us'
  obtain ⟨C, hC, c1, c2, c3⟩ := bowtie_of D.bounded ht ht' tt ut ut'
  have ap : BowTies.Apart B C := by
    intro i j h
    rcases b3 i with h1 | h1 <;> rcases c3 j with h2 | h2 <;> rw [h] at h1
    · exact Finset.disjoint_left.1 (D.disj hs ht us ut) h1 h2
    · exact Finset.disjoint_left.1 (D.disj hs ht' us ut') h1 h2
    · exact Finset.disjoint_left.1 (D.disj hs' ht us' ut) h1 h2
    · exact Finset.disjoint_left.1 (D.disj hs' ht' us' ut') h1 h2
  have key : ∀ {p q : Finset W} {i i' j j' : Fin 5}, p ∈ ({s, s'} : Finset (Finset W)) → q ∈ ({t, t'} : Finset (Finset W)) → p ∈ bases 𝔾 → q ∈ bases 𝔾 → u 0 ∈ p → u 1 ∈ q →
      (∀ a ∈ p, a ≠ u 0 → a = B i ∨ a = B i') → (∀ a ∈ q, a ≠ u 1 → a = C j ∨ a = C j') →
      ∃ k l, (k = i ∨ k = i') ∧ (l = j ∨ l = j') ∧ (k, l) ∈ BowTies.pairs y B C := by
    intro p q i i' j j' hp hq bp bq up uq h1 h2
    obtain ⟨a, ha, b, hb, h⟩ := hcon p hp q hq (D.disj bp bq up uq)
    obtain ⟨n1, n2⟩ := D.arms bp bq up uq ha hb h
    rcases h1 a ha n1 with rfl | rfl <;> rcases h2 b hb n2 with rfl | rfl
    · exact ⟨i, j, Or.inl rfl, Or.inl rfl, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    · exact ⟨i, j', Or.inl rfl, Or.inr rfl, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    · exact ⟨i', j, Or.inr rfl, Or.inl rfl, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    · exact ⟨i', j', Or.inr rfl, Or.inr rfl, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨k1, l1, a1, a2, a3⟩ := key (by simp) (by simp) hs ht us ut b1 c1
  obtain ⟨k2, l2, a4, a5, a6⟩ := key (by simp) (by simp) hs ht' us ut' b1 c2
  obtain ⟨k3, l3, a7, a8, a9⟩ := key (by simp) (by simp) hs' ht us' ut b2 c1
  obtain ⟨k4, l4, a10, a11, a12⟩ := key (by simp) (by simp) hs' ht' us' ut' b2 c2
  have h3 := BowTies.bowties_pairs_le_three D.bounded.rays hB hC ap
  have h4 : ({(k1, l1), (k2, l2), (k3, l3), (k4, l4)} : Finset (Fin 5 × Fin 5)) ⊆ BowTies.pairs y B C := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have h5 := (Finset.card_le_card h4).trans h3
  have h6 : ({(k1, l1), (k2, l2), (k3, l3), (k4, l4)} : Finset (Fin 5 × Fin 5)).card = 4 := by
    rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> rcases a4 with rfl | rfl <;> rcases a5 with rfl | rfl <;> rcases a7 with rfl | rfl <;>
      rcases a8 with rfl | rfl <;> rcases a10 with rfl | rfl <;> rcases a11 with rfl | rfl <;> decide
  omega

section named
variable {M : ℕ} {p : Fin 10 → Finset W}

/-- **A certified set of vertices gives missing contacts.** -/
theorem Four.clean (D : Four y e z u) (A : Named y M p) {C : List ℕ} (hC : okClean M C = true) {n : ℕ} (H : Missing C.length n) :
    n ≤ untouched y ((C.toFinset.preimage (Fin.val : Fin 10 → ℕ) Fin.val_injective.injOn).image p) := by
  simp only [okClean, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hC
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hC
  have mem : ∀ {t}, t ∈ (C.toFinset.preimage (Fin.val : Fin 10 → ℕ) Fin.val_injective.injOn).image p ↔ ∃ i : Fin 10, (i : ℕ) ∈ C ∧ p i = t := by
    intro t; simp
  have dj : ∀ {i j : Fin 10}, (i : ℕ) ∈ C → (j : ℕ) ∈ C → i ≠ j → ∀ v, v ∈ p i → v ∈ p j → False := fun hi hj hij v a b => by
    have := h3 _ hi _ hj
    rw [(A.adj_iff _ _).2 ⟨hij, v, a, b⟩] at this
    exact absurd this (by simp)
  refine D.missing H _ (fun t ht => ?_) ?_ (fun s hs t ht hst => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := mem.1 ht
    exact A.mem i
  · rw [Finset.card_image_of_injective _ A.inj, ← List.toFinset_card_of_nodup h1, ← Finset.card_image_of_injective _ Fin.val_injective,
      Finset.image_preimage, Finset.filter_true_of_mem fun x hx => ⟨⟨x, h2 x (List.mem_toFinset.1 hx)⟩, rfl⟩]
  · obtain ⟨i, hi, rfl⟩ := mem.1 hs
    obtain ⟨j, hj, rfl⟩ := mem.1 ht
    exact Finset.disjoint_left.2 fun v => dj hi hj (fun h => hst (by rw [h])) v
  · intro s hs t ht r hr d1 d2 d3 a ha b hb c hc ⟨ab, ac, bc⟩
    obtain ⟨i, hi, rfl⟩ := mem.1 hs
    obtain ⟨j, hj, rfl⟩ := mem.1 ht
    obtain ⟨k, hk, rfl⟩ := mem.1 hr
    have n1 : a ≠ b := fun h => Finset.disjoint_left.1 d1 ha (h ▸ hb)
    have n2 : a ≠ c := fun h => Finset.disjoint_left.1 d2 ha (h ▸ hc)
    have n3 : b ≠ c := fun h => Finset.disjoint_left.1 d3 hb (h ▸ hc)
    have ij : i ≠ j := by rintro rfl; exact Finset.disjoint_left.1 d1 ha ha
    have ik : i ≠ k := by rintro rfl; exact Finset.disjoint_left.1 d2 ha ha
    have jk : j ≠ k := by rintro rfl; exact Finset.disjoint_left.1 d3 hb hb
    have g1 : (𝔾).Adj a b := ⟨n1, ab⟩
    have g2 : (𝔾).Adj a c := ⟨n2, ac⟩
    have g3 : (𝔾).Adj b c := ⟨n3, bc⟩
    have hB := base_of g1 g2 g3
    obtain ⟨v, hv⟩ := A.onto _ hB
    have av : a ∈ p v := by rw [hv]; simp
    have bv : b ∈ p v := by rw [hv]; simp
    have cv : c ∈ p v := by rw [hv]; simp
    have nv : (v : ℕ) ∉ C := fun h => by
      by_cases h' : v = i
      · subst h'; exact dj hi hj ij b bv hb
      · exact dj h hi h' a av ha
    have h5 := (h4 v (mem_r10 v)).resolve_left nv
    have h6 : ({(i : ℕ), (j : ℕ), (k : ℕ)} : Finset ℕ) ⊆ (C.filter fun j => adj M v j).toFinset := by
      have ne : ∀ {i : Fin 10}, (i : ℕ) ∈ C → v ≠ i := fun h h' => nv (h' ▸ h)
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rw [List.mem_toFinset, List.mem_filter]
      rcases hq with rfl | rfl | rfl
      · exact ⟨hi, (A.adj_iff _ _).2 ⟨ne hi, a, av, ha⟩⟩
      · exact ⟨hj, (A.adj_iff _ _).2 ⟨ne hj, b, bv, hb⟩⟩
      · exact ⟨hk, (A.adj_iff _ _).2 ⟨ne hk, c, cv, hc⟩⟩
    have h7 := (Finset.card_le_card h6).trans (List.toFinset_card_le _)
    rw [Finset.card_eq_three.2 ⟨_, _, _, Fin.val_injective.ne ij, Fin.val_injective.ne ik, Fin.val_injective.ne jk, rfl⟩] at h7
    omega

theorem Four.uu (D : Four y e z u) (A : Named y M p) (h7 : Missing 7 2) (h8 : Missing 8 4) {C : List ℕ} (hC : C.isEmpty = true ∨ okClean M C = true) :
    uu C ≤ untouched y (bases 𝔾) := by
  rcases hC with h | h
  · rw [List.isEmpty_iff] at h; subst h; exact Nat.zero_le _
  have sub : (C.toFinset.preimage (Fin.val : Fin 10 → ℕ) Fin.val_injective.injOn).image p ⊆ bases 𝔾 := fun t ht => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; exact A.mem i
  unfold FourBlockers.uu
  split_ifs with a b
  · exact (D.clean A h (by rw [a]; exact h8)).trans (untouched_mono sub)
  · exact (D.clean A h (by rw [b]; exact h7)).trans (untouched_mono sub)
  · exact Nat.zero_le _

/-- **The end of section 5.** -/
theorem Four.fail (D : Four y e z u) (A : Named y M p) {w m : ℕ} (hw : (Sh 𝔾).card = w) (h1 : 1 ≤ w) (h7 : w ≤ 7) (hm : m ≤ untouched y (bases 𝔾))
    (cap : 10 ^ 7 * PatternRule.dir.real (WinIn (bases 𝔾) y (Fam z u)) ≤ jointCap (cen y z) (cen y u)) {Y : List (ℕ × ℕ)} (hY : Y.length = cen y u)
    (hY' : ∀ q ∈ Y, ∃ j, u j ∈ Sh 𝔾 ∧ ends p (u j) = q) (hf : fails w M m Y = true) : False := by
  have S := D.bounded
  have he : cen y z < 3 := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin 2)) fun i => z i ∈ Sh 𝔾
    simp at this; unfold cen; omega
  have h := List.all_eq_true.1 hf (cen y z) (List.mem_range.2 he)
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, hY] at h
  rcases h with h | h
  · -- the forced centres are free edges
    refine absurd h (not_lt.2 ?_)
    unfold free
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (nodup_edges M))]
    unfold cen
    refine Finset.card_le_card_of_injOn (fun i => ends p (z i)) (fun i hi => ?_) fun i hi j hj hij => ?_
    · have hi := (Finset.mem_filter.1 hi).2
      obtain ⟨a, b, h2, h3, h4, h5⟩ := Named.ends_spec A hi
      obtain ⟨c1, c2, -, -, c3, -⟩ := Named.type S A hi h2.ne h3 h4
      rw [D.zz_zero i] at c3
      show ends p (z i) ∈ (List.toFinset _ : Finset _)
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [← List.mem_toFinset, ← Named.image_ends S A]; exact Finset.mem_image_of_mem _ hi
      · have h6 : ends p (z i) ∉ Y := fun h => by
          obtain ⟨j, hj, hj'⟩ := hY' _ h
          exact D.zu_ne i j (Named.ends_inj S A hi hj hj'.symm)
        have e1 : deg M (ends p (z i)).1 = 1 := by rw [h5]; show deg M a = 1; omega
        have e2 : deg M (ends p (z i)).2 = 1 := by rw [h5]; show deg M b = 1; omega
        simp [e1, e2, h6]
    · have h := Named.ends_inj S A (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 hij
      have := D.zz_ne
      fin_cases i <;> fin_cases j
      exacts [rfl, absurd h this, absurd h.symm this, rfl]
  · have h2 := D.lower (by have := D.centres; omega)
    have h3 := Named.sum_cost S A (hw ▸ h1) (hw ▸ h7)
    rw [hw] at h2 h3
    have h4 : (jointCap (cen y z) (cen y u) : ℝ) + 98150 + (total w M : ℕ) < 488280 * w + 73990 * (m : ℕ) := by exact_mod_cast h
    have h5 : (m : ℝ) ≤ untouched y (bases 𝔾) := by exact_mod_cast hm
    linarith

end named

/-- **057m, sections 4 and 5**: with an upper bound `jointCap e z` for the joint event the four blockers are impossible. -/
theorem Four.contradiction (D : Four y e z u) (hn : Fintype.card W ≤ 27) (h23 : TypeCosts.ForcedOneNeeds 23) (h7 : Missing 7 2) (h8 : Missing 8 4)
    (cap : 10 ^ 7 * PatternRule.dir.real (WinIn (bases 𝔾) y (Fam z u)) ≤ jointCap (cen y z) (cen y u)) : False := by
  have S := D.bounded
  have a1 := D.many h23
  have a2 := D.centres
  obtain ⟨k, hk, G, hG, p, A⟩ := exists_named S (by omega)
  have hw : (Sh 𝔾).card = k := by rw [Named.card_eq S A]; exact edges_len k hk G hG
  have h3 : 3 ≤ k := by omega
  have fin := finals h3 hk hG
  simp only [okFinal, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at fin
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := fin
  have hU := D.uu A h7 h8 f1
  have ed : ∀ {v}, v ∈ Sh 𝔾 → ends p v ∈ edges G.1 := fun hv => by
    rw [← List.mem_toFinset, ← Named.image_ends S A]; exact Finset.mem_image_of_mem _ hv
  by_cases c0 : u 0 ∈ Sh 𝔾 <;> by_cases c1 : u 1 ∈ Sh 𝔾
  · have hc : cen y u = 2 := by
      unfold cen; rw [Finset.filter_true_of_mem fun (i : Fin 2) _ => by fin_cases i <;> assumption]; rfl
    have hY : ∀ q ∈ [ends p (u 0), ends p (u 1)], ∃ j, u j ∈ Sh 𝔾 ∧ ends p (u j) = q := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [⟨0, c0, rfl⟩, ⟨1, c1, rfl⟩]
    obtain ⟨i, i', i1, i2, i3, i4⟩ := Named.ends_spec A c0
    obtain ⟨j, j', j1, j2, j3, j4⟩ := Named.ends_spec A c1
    have dis : ∀ {a b : Fin 10}, u 0 ∈ p a → u 1 ∈ p b → a ≠ b := fun ha hb h =>
      D.uu_adj (adj_of (A.mem _) ha (h ▸ hb) D.uu_ne)
    by_cases sp : G.1 = special
    · -- three disjoint edges
      have hsp := finalSpecial
      simp only [okSpecial, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hsp
      have e0 := ed c0
      have e1 := ed c1
      rw [sp] at e0 e1
      have k3 : k = 3 := by
        have := edges_len k hk G hG
        rw [sp] at this
        rw [← this]; decide +kernel
      obtain ⟨g1, g2⟩ := (hsp _ e0 _ e1).resolve_left fun h => D.uu_ne (Named.ends_inj S A c0 c1 h)
      rw [i4, j4] at g2
      -- a pair of bases without contact; the other end of the first edge
      obtain ⟨s, hs, t, ht, st1, st2⟩ := D.missing_cross (A.mem i) (A.mem i') (A.mem j) (A.mem j') (A.inj.ne i1.ne) (A.inj.ne j1.ne) i2 i3 j2 j3
      obtain ⟨a, a', b, ha, ha', hb, haa, rfl, rfl⟩ : ∃ a a' b : Fin 10, (a = i ∨ a = i') ∧ (a' = i ∨ a' = i') ∧ (b = j ∨ b = j') ∧ a ≠ a' ∧ p a = s ∧ p b = t := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
        · exact ⟨i, i', j, by simp [i1.ne]⟩
        · exact ⟨i, i', j', by simp [i1.ne]⟩
        · exact ⟨i', i, j, by simp [i1.ne']⟩
        · exact ⟨i', i, j', by simp [i1.ne']⟩
      have g3 := g2 (a' : ℕ) (by rcases ha' with rfl | rfl <;> simp) (b : ℕ) (by rcases hb with rfl | rfl <;> simp)
      rw [List.any_eq_true] at g3
      obtain ⟨c, hc1, hc2⟩ := g3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
      obtain ⟨hc2, hc3⟩ := hc2
      set C := (r10.filter fun v => decide (FourBlockers.deg special v = 0)) ++ [(a' : ℕ), (b : ℕ), c] with hCC
      rw [← sp] at hc2
      have h2 := D.clean A hc2 (by rw [hc3]; exact h7)
      have haC : (a : ℕ) ∉ C := by
        intro h
        simp only [okClean, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hc2
        have h5 := hc2.1.2 _ h (a' : ℕ) (by rw [hCC]; simp)
        rw [(A.adj_iff a a').2 ⟨haa, u 0, by rcases ha with rfl | rfl <;> assumption, by rcases ha' with rfl | rfl <;> assumption⟩] at h5
        exact absurd h5 (by simp)
      have hU3 : 3 ≤ untouched y (bases 𝔾) := by
        set R := (C.toFinset.preimage (Fin.val : Fin 10 → ℕ) Fin.val_injective.injOn).image p with hR
        have aR : p a ∉ R := by
          intro h
          obtain ⟨x, hx, hx'⟩ := Finset.mem_image.1 h
          rw [A.inj hx', Finset.mem_preimage, List.mem_toFinset] at hx
          exact haC hx
        have sub : R ⊆ bases 𝔾 := fun t ht => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; exact A.mem i
        have nab : p a ≠ p b := fun h => by
          obtain ⟨q, hq⟩ := Finset.card_pos.1 (by rw [(mem_bases.1 (A.mem a)).card_eq]; norm_num : 0 < (p a).card)
          exact Finset.disjoint_left.1 st1 hq (h ▸ hq)
        have new : ({p a, p b} : Finset (Finset W)) ∈ pairsU y (bases 𝔾) := by
          refine mem_pairsU.2 ⟨Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair nab⟩, ?_⟩
          · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> exact A.mem _
          · intro s hs t ht hst
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
            rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
            · exact absurd rfl hst
            · exact ⟨st1, st2⟩
            · exact ⟨st1.symm, fun q hq r hr h => st2 r hr q hq (by rw [real_inner_comm]; exact h)⟩
            · exact absurd rfl hst
        have h5 : insert ({p a, p b} : Finset (Finset W)) (pairsU y R) ⊆ pairsU y (bases 𝔾) := by
          intro P hP
          rcases Finset.mem_insert.1 hP with rfl | hP
          · exact new
          · obtain ⟨h6, h7⟩ := mem_pairsU.1 hP
            exact mem_pairsU.2 ⟨Finset.powersetCard_mono sub h6, h7⟩
        have h6 := Finset.card_le_card h5
        rw [Finset.card_insert_of_notMem fun h => aR ((Finset.mem_powersetCard.1 (mem_pairsU.1 h).1).1 (by simp))] at h6
        have h7 : 2 ≤ (pairsU y R).card := h2
        have h8 : (pairsU y (bases 𝔾)).card = untouched y (bases 𝔾) := rfl
        omega
      subst k3
      rw [← sp] at g1
      exact D.fail A hw (by omega) hk hU3 cap (by rw [hc]; rfl) hY g1
    · refine D.fail A hw (by omega) hk hU cap (by rw [hc]; rfl) hY ((f4.resolve_left sp _ (ed c0) _ (ed c1)).resolve_left ?_)
      have m0 : ∀ {a b : Fin 10}, u 0 ∈ p a → u 1 ∈ p b → ((a : ℕ) == (b : ℕ)) = false := fun ha hb => by
        have := dis ha hb; simpa [Fin.val_inj] using this
      rw [Bool.not_eq_true', Bool.not_eq_false]
      unfold far
      rw [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
      refine ⟨by rw [i4, j4]; simp [meet, m0 i2 j2, m0 i2 j3, m0 i3 j2, m0 i3 j3], fun r hr => ?_⟩
      rw [← List.mem_toFinset, ← Named.image_ends S A] at hr
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨l, l', l1, l2, l3, l4⟩ := Named.ends_spec A hv
      rw [Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true]
      rintro ⟨n1, n2⟩
      have key : ∀ {q : W} {a b : Fin 10}, q ∈ p a → q ∈ p b → meet (↑l, ↑l') (↑a, ↑b) = true → ∃ t ∈ bases 𝔾, v ∈ t ∧ q ∈ t := by
        intro q a b qa qb h
        simp only [meet, Bool.or_eq_true, beq_iff_eq, Fin.val_inj] at h
        rcases h with ((h | h) | h) | h
        · exact ⟨_, A.mem l, l2, h ▸ qa⟩
        · exact ⟨_, A.mem l, l2, h ▸ qb⟩
        · exact ⟨_, A.mem l', l3, h ▸ qa⟩
        · exact ⟨_, A.mem l', l3, h ▸ qb⟩
      rw [l4, i4] at n1
      rw [l4, j4] at n2
      obtain ⟨s, hs, vs, us⟩ := key i2 i3 n1
      obtain ⟨t, ht, vt, ut⟩ := key j2 j3 n2
      exact Finset.disjoint_left.1 (D.disj hs ht us ut) vs vt
  · have hc : cen y u = 1 := by
      unfold cen; rw [show (Finset.univ.filter fun i => u i ∈ Sh 𝔾) = {0} by ext i; fin_cases i <;> simp [c0, c1]]; rfl
    exact D.fail A hw (by omega) hk hU cap (by rw [hc]; rfl) (by rintro q hq; rw [List.mem_singleton] at hq; exact ⟨0, c0, hq.symm⟩) (f3 _ (ed c0))
  · have hc : cen y u = 1 := by
      unfold cen; rw [show (Finset.univ.filter fun i => u i ∈ Sh 𝔾) = {1} by ext i; fin_cases i <;> simp [c0, c1]]; rfl
    exact D.fail A hw (by omega) hk hU cap (by rw [hc]; rfl) (by rintro q hq; rw [List.mem_singleton] at hq; exact ⟨1, c1, hq.symm⟩) (f3 _ (ed c1))
  · have hc : cen y u = 0 := by
      unfold cen; rw [Finset.filter_false_of_mem fun (i : Fin 2) _ => by fin_cases i <;> assumption]; rfl
    exact D.fail A hw (by omega) hk hU cap (by rw [hc]; rfl) (by simp) f2

end FourBlockers
