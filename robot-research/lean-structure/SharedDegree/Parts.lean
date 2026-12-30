import SharedDegree.Reduction

/-!
# The cost of an odd part in rays (math-model 041, section 3)
-/

open Classical
open NoFourfold (NoSquare)

namespace SharedDegree

variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)}

theorem nosq (hN : NoSquare G) {a b u v : V} (hab : a ≠ b) (huv : u ≠ v) (h1 : G.Adj a u) (h2 : G.Adj a v) (h3 : G.Adj b u)
    (h4 : G.Adj b v) : False := by
  rcases hN a u b v h1 h3.symm h4 h2.symm with h | h
  · exact hab h
  · exact huv h

/-- What sections 3 to 5 use: bases of three rays, no ring of four, and the hypothesis `Plain`. -/
structure Setting (G : SimpleGraph V) (T : Finset (Finset V)) : Prop where
  square : NoSquare G
  three : ∀ t ∈ T, t.card = 3
  plain : Plain G T

theorem third {A : Finset V} (h : A.card = 3) {u v : V} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) :
    ∃ w ∈ A, w ≠ u ∧ w ≠ v ∧ ∀ z ∈ A, z = u ∨ z = v ∨ z = w := by
  have h1 : ((A.erase u).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huv.symm, hv⟩), Finset.card_erase_of_mem hu, h]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h1
  have h2 : w ∈ (A.erase u).erase v := by rw [hw]; simp
  simp only [Finset.mem_erase] at h2
  refine ⟨w, h2.2.2, h2.2.1, h2.1, fun z hz => ?_⟩
  by_contra! hcon
  have : z ∈ (A.erase u).erase v := by simp only [Finset.mem_erase]; exact ⟨hcon.2.1, hcon.1, hz⟩
  rw [hw] at this
  exact hcon.2.2 (by simpa using this)

/-- A ray outside a base is orthogonal to at most one ray of the base. -/
theorem hit_le (hG : NoSquare G) {B : Finset V} (h3 : B.card = 3) (hc : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b) {p u v : V}
    (hp : p ∉ B) (hu : u ∈ B) (hv : v ∈ B) (h1 : G.Adj p u) (h2 : G.Adj p v) : u = v := by
  by_contra huv
  obtain ⟨w, hw, hwu, hwv, -⟩ := third h3 hu hv huv
  exact nosq hG (fun e : p = w => hp (e ▸ hw)) huv h1 h2 (hc w hw u hu hwu) (hc w hw v hv hwv)

namespace Setting
variable (h : Setting G T)
include h

theorem share {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (hne : A ≠ B) {u v : V} (h1 : u ∈ A) (h2 : v ∈ A) (h3 : u ∈ B)
    (h4 : v ∈ B) : u = v := by
  by_contra huv
  obtain ⟨w, hw, hwu, hwv, hall⟩ := third (h.three A hA) h1 h2 huv
  by_cases hwB : w ∈ B
  · refine hne (Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [h.three A hA, h.three B hB]))
    rcases hall z hz with rfl | rfl | rfl <;> assumption
  · exact huv (hit_le h.square (h.three B hB) (h.plain.clique B hB) hwB h3 h4 (h.plain.clique A hA _ hw _ h1 hwu)
      (h.plain.clique A hA _ hw _ h2 hwv))

/-- The graph of bases has no triangle. -/
theorem no_triangle {A B C : Finset V} (hA : A ∈ T) (hB : B ∈ T) (hC : C ∈ T) (h1 : (baseGraph V).Adj A B)
    (h2 : (baseGraph V).Adj B C) (h3 : (baseGraph V).Adj C A) : False := by
  obtain ⟨n1, u, uA, uB⟩ := h1
  obtain ⟨n2, v, vB, vC⟩ := h2
  obtain ⟨n3, w, wC, wA⟩ := h3
  have key : ∀ z, z ∈ A → z ∈ B → z ∈ C → False := fun z a b c => by
    rcases h.plain.two A hA B hB C hC z a b c with e | e | e
    · exact n1 e
    · exact n3 e.symm
    · exact n2 e
  have vA : v ∉ A := fun e => key v e vB vC
  have huv : v ≠ u := fun e => vA (e ▸ uA)
  have hvw : v ≠ w := fun e => vA (e ▸ wA)
  have := hit_le h.square (h.three A hA) (h.plain.clique A hA) vA uA wA (h.plain.clique B hB _ vB _ uB huv)
    (h.plain.clique C hC _ vC _ wC hvw)
  exact key u uA uB (this ▸ wC)

/-- The graph of bases has no ring of four. -/
theorem no_ring {A B C D : Finset V} (hA : A ∈ T) (hB : B ∈ T) (hC : C ∈ T) (hD : D ∈ T) (h1 : (baseGraph V).Adj A B)
    (h2 : (baseGraph V).Adj B C) (h3 : (baseGraph V).Adj C D) (h4 : (baseGraph V).Adj D A) (hAC : A ≠ C) (hBD : B ≠ D) :
    False := by
  obtain ⟨n1, p, pA, pB⟩ := h1
  obtain ⟨n2, q, qB, qC⟩ := h2
  obtain ⟨n3, r, rC, rD⟩ := h3
  obtain ⟨n4, s, sD, sA⟩ := h4
  have key : ∀ X ∈ T, ∀ Y ∈ T, ∀ Z ∈ T, X ≠ Y → Y ≠ Z → X ≠ Z → ∀ z, z ∈ X → z ∈ Y → z ∉ Z := fun X hX Y hY Z hZ a b c z x y t => by
    rcases h.plain.two X hX Y hY Z hZ z x y t with e | e | e
    · exact a e
    · exact c e
    · exact b e
  have pC := key A hA B hB C hC n1 n2 hAC p pA pB
  have qD := key B hB C hC D hD n2 n3 hBD q qB qC
  have rA := key C hC D hD A hA n3 n4 hAC.symm r rC rD
  have sB := key D hD A hA B hB n4 n1 hBD.symm s sD sA
  exact nosq h.square (a := p) (b := r) (u := q) (v := s) (fun e => pC (e ▸ rC)) (fun e => qD (e ▸ sD))
    (h.plain.clique B hB _ pB _ qB fun e => pC (e ▸ qC)) (h.plain.clique A hA _ pA _ sA fun e => sB (e ▸ pB))
    (h.plain.clique C hC _ rC _ qC fun e => qD (e ▸ rD)) (h.plain.clique D hD _ rD _ sD fun e => rA (e ▸ sA))

end Setting

/-! ### Counting in one part -/

/-- The neighbours of the base `A` in the part `D`. -/
noncomputable def nb (D : Finset (Finset V)) (A : Finset V) : Finset (Finset V) := D.filter fun B => (baseGraph V).Adj A B

/-- The boundary rays of `D`. -/
noncomputable def bd (D : Finset (Finset V)) : Finset V := (D.biUnion id).filter (IsBoundary D)

theorem mem_bd {D : Finset (Finset V)} {v : V} : v ∈ bd D ↔ IsBoundary D v := by
  simp only [bd, Finset.mem_filter, Finset.mem_biUnion, id]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem mem_nb {D : Finset (Finset V)} {A B : Finset V} : B ∈ nb D A ↔ B ∈ D ∧ (baseGraph V).Adj A B := by simp [nb]

theorem mem_biU {D : Finset (Finset V)} {v : V} : v ∈ D.biUnion id ↔ ∃ A ∈ D, v ∈ A := by simp

namespace Setting
variable (h : Setting G T) {D : Finset (Finset V)} (hD : D ⊆ T)
include h hD

/-- Every ray of a base is a boundary ray or belongs to one neighbour. -/
theorem deg_add {A : Finset V} (hA : A ∈ D) : (nb D A).card + (A.filter (IsBoundary D)).card = 3 := by
  rw [← h.three A (hD hA), ← Finset.card_filter_add_card_filter_not (s := A) (IsBoundary D), add_comm]
  congr 1
  have h1 : ∀ B ∈ nb D A, ∃ v, v ∈ A ∧ v ∈ B := fun B hB => (mem_nb.1 hB).2.2
  refine Finset.card_bij (fun B hB => (h1 B hB).choose) (fun B hB => ?_) (fun B hB C hC e => ?_) fun v hv => ?_
  · have h2 := (h1 B hB).choose_spec
    exact Finset.mem_filter.2 ⟨h2.1, fun h3 => (mem_nb.1 hB).2.1 (h3.2 A hA B (mem_nb.1 hB).1 h2.1 h2.2)⟩
  · have h2 := (h1 B hB).choose_spec
    have h3 := (h1 C hC).choose_spec
    rw [← e] at h3
    rcases h.plain.two A (hD hA) B (hD (mem_nb.1 hB).1) C (hD (mem_nb.1 hC).1) _ h2.1 h2.2 h3.2 with e | e | e
    · exact absurd e (mem_nb.1 hB).2.1
    · exact absurd e (mem_nb.1 hC).2.1
    · exact e
  · obtain ⟨hvA, hv⟩ := Finset.mem_filter.1 hv
    have : ∃ B ∈ D, B ≠ A ∧ v ∈ B := by
      by_contra! hcon
      refine hv ⟨⟨A, hA, hvA⟩, fun X hX Y hY h1 h2 => ?_⟩
      have e1 : X = A := by by_contra h; exact hcon X hX h h1
      have e2 : Y = A := by by_contra h; exact hcon Y hY h h2
      rw [e1, e2]
    obtain ⟨B, hB, hne, hvB⟩ := this
    have hB' : B ∈ nb D A := mem_nb.2 ⟨hB, hne.symm, v, hvA, hvB⟩
    have h2 := (h1 B hB').choose_spec
    exact ⟨B, hB', h.share (hD hA) (hD hB) hne.symm h2.1 hvA h2.2 hvB⟩

omit h hD in
theorem sum_bd : ∑ A ∈ D, (A.filter (IsBoundary D)).card = (bd D).card := by
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := D) (t := bd D) (fun A v => v ∈ A)
  rw [Finset.card_eq_sum_ones (bd D)]
  refine Eq.trans (Finset.sum_congr rfl fun A hA => ?_) (this.trans (Finset.sum_congr rfl fun v hv => ?_))
  · congr 1; ext v
    simp only [Finset.bipartiteAbove, Finset.mem_filter, mem_bd]
    exact and_comm
  · obtain ⟨⟨A, hA, hvA⟩, h1⟩ := mem_bd.1 hv
    refine Finset.card_eq_one.2 ⟨A, ?_⟩
    ext B
    simp only [Finset.bipartiteBelow, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hB => h1 B hB.1 A hA hB.2 hvA, by rintro rfl; exact ⟨hA, hvA⟩⟩

/-- The number of rays of a part: `2 r = 3 d + q`. -/
theorem card_rays : 2 * (D.biUnion id).card = 3 * D.card + (bd D).card := by
  have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := D) (t := D.biUnion id) (fun A v => v ∈ A)
  have h2 : ∑ A ∈ D, ((D.biUnion id).bipartiteAbove (fun A v => v ∈ A) A).card = 3 * D.card := by
    rw [Finset.sum_congr rfl fun A hA => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← h.three A (hD hA)]
    congr 1; ext v
    simp only [Finset.bipartiteAbove, Finset.mem_filter, mem_biU]
    exact ⟨fun h => h.2, fun h => ⟨⟨A, hA, h⟩, h⟩⟩
  have h3 : ∀ v ∈ D.biUnion id, (D.bipartiteBelow (fun A v => v ∈ A) v).card + (if IsBoundary D v then 1 else 0) = 2 := by
    intro v hv
    obtain ⟨A, hA, hvA⟩ := mem_biU.1 hv
    split_ifs with hb
    · have : D.bipartiteBelow (fun A v => v ∈ A) v = {A} := by
        ext B
        simp only [Finset.bipartiteBelow, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hB => hb.2 B hB.1 A hA hB.2 hvA, by rintro rfl; exact ⟨hA, hvA⟩⟩
      rw [this]; rfl
    · have : ∃ X ∈ D, ∃ Y ∈ D, v ∈ X ∧ v ∈ Y ∧ X ≠ Y := by
        by_contra! hcon
        exact hb ⟨⟨A, hA, hvA⟩, fun X hX Y hY => hcon X hX Y hY⟩
      obtain ⟨X, hX, Y, hY, hvX, hvY, hne⟩ := this
      have : D.bipartiteBelow (fun A v => v ∈ A) v = {X, Y} := by
        ext B
        simp only [Finset.bipartiteBelow, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro ⟨hB, hvB⟩
          rcases h.plain.two X (hD hX) Y (hD hY) B (hD hB) v hvX hvY hvB with e | e | e
          · exact absurd e hne
          · exact Or.inl e.symm
          · exact Or.inr e.symm
        · rintro (rfl | rfl)
          · exact ⟨hX, hvX⟩
          · exact ⟨hY, hvY⟩
      rw [this, Finset.card_pair hne]
  have h4 := Finset.sum_congr rfl h3
  rw [Finset.sum_add_distrib, ← h1, h2, ← Finset.card_filter, Finset.sum_const, smul_eq_mul] at h4
  change 3 * D.card + (bd D).card = _ at h4
  omega

/-- The ends of the paths of length one and two from a base are different bases of the part. -/
theorem two_steps {A : Finset V} (hA : A ∈ D) : ∑ B ∈ nb D A, (nb D B).card + 1 ≤ D.card := by
  rw [← Finset.card_sigma]
  have h0 : ((D.erase A).card) + 1 = D.card := Finset.card_erase_add_one hA
  rw [← h0]
  refine Nat.add_le_add_right (Finset.card_le_card_of_injOn (fun p => if p.2 = A then p.1 else p.2) (fun p hp => ?_) ?_) 1
  · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hp
    have h3 := mem_nb.1 h1
    have h4 := mem_nb.1 h2
    simp only
    split_ifs with e
    · exact Finset.mem_erase.2 ⟨h3.2.1.symm, h3.1⟩
    · exact Finset.mem_erase.2 ⟨e, h4.1⟩
  · rintro ⟨B, C⟩ hp ⟨B', C'⟩ hp' e
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
    obtain ⟨h1', h2'⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp')
    have h3 := mem_nb.1 h1
    have h4 := mem_nb.1 h2
    have h3' := mem_nb.1 h1'
    have h4' := mem_nb.1 h2'
    simp only at e h3 h4 h3' h4'
    by_cases c : C = A <;> by_cases c' : C' = A <;> simp only [c, c', ite_true, ite_false] at e
    · rw [c, c', e]
    · exact (h.no_triangle (hD hA) (hD h3'.1) (hD h3.1) h3'.2 (e ▸ h4'.2) h3.2.symm).elim
    · exact (h.no_triangle (hD hA) (hD h3.1) (hD h3'.1) h3.2 (e ▸ h4.2) h3'.2.symm).elim
    · by_cases b : B = B'
      · rw [b, e]
      · exact (h.no_ring (hD hA) (hD h3.1) (hD h4.1) (hD h3'.1) h3.2 h4.2 (e ▸ h4'.2.symm) h3'.2.symm (Ne.symm c) b).elim

theorem sum_squares : ∑ A ∈ D, (nb D A).card * (nb D A).card + D.card ≤ D.card * D.card := by
  have h1 : ∑ A ∈ D, ∑ B ∈ nb D A, (nb D B).card = ∑ B ∈ D, ∑ _A ∈ nb D B, (nb D B).card := by
    refine Finset.sum_comm' fun A B => ?_
    rw [mem_nb, mem_nb]
    exact ⟨fun h => ⟨⟨h.1, h.2.2.symm⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2.symm⟩⟩
  have h2 := Finset.sum_le_sum fun A hA => h.two_steps hD (A := A) hA
  rw [Finset.sum_add_distrib, h1] at h2
  simpa using h2

omit h hD in
/-- In a factor-critical part with more than one base every base has two neighbours. -/
theorem two_le_nb (hc : ∀ B ∈ D, Matchable (baseGraph V) (D.erase B)) (h1 : D.card ≠ 1) {A : Finset V} (hA : A ∈ D) :
    2 ≤ (nb D A).card := by
  have step : ∀ C ∈ D, A ≠ C → ∃ B ∈ nb D A, B ≠ C := fun C hC hne => by
    obtain ⟨m, hm⟩ := hc C hC
    obtain ⟨h2, h3, -⟩ := hm A (Finset.mem_erase.2 ⟨hne, hA⟩)
    exact ⟨m A, mem_nb.2 ⟨(Finset.mem_erase.1 h2).2, h3⟩, (Finset.mem_erase.1 h2).1⟩
  obtain ⟨C, hC, hne⟩ : ∃ C ∈ D, A ≠ C := by
    by_contra! hcon
    exact h1 (Finset.card_eq_one.2 ⟨A, Finset.eq_singleton_iff_unique_mem.2 ⟨hA, fun C hC => (hcon C hC).symm⟩⟩)
  obtain ⟨B, hB, -⟩ := step C hC hne
  obtain ⟨B', hB', hne'⟩ := step B (mem_nb.1 hB).1 (mem_nb.1 hB).2.1
  exact Finset.one_lt_card.2 ⟨B', hB', B, hB, hne'⟩

/-- **The table of section 3**: number of bases `d`, boundary rays `q`, rays `r` of a factor-critical part. -/
theorem table (ho : Odd D.card) (hc : ∀ B ∈ D, Matchable (baseGraph V) (D.erase B)) (h1 : D.card ≠ 1) :
    (D.card = 5 ∧ (bd D).card = 5 ∧ (D.biUnion id).card = 10) ∨ (D.card = 7 ∧ 5 ≤ (bd D).card ∧ 13 ≤ (D.biUnion id).card) ∨
      (D.card = 9 ∧ 3 ≤ (bd D).card ∧ 15 ≤ (D.biUnion id).card) ∨
      (11 ≤ D.card ∧ 1 ≤ (bd D).card ∧ 17 ≤ (D.biUnion id).card) := by
  have e1 := h.card_rays hD
  have e2 := h.sum_squares hD
  have e3 := sum_bd (D := D)
  have hle : ∀ A ∈ D, (A.filter (IsBoundary D)).card ≤ 1 := fun A hA => by
    have := h.deg_add hD hA
    have := two_le_nb hc h1 hA
    omega
  have e4 : (bd D).card ≤ D.card := by
    rw [← e3]; simpa using Finset.sum_le_sum hle
  have e5 : ∑ A ∈ D, (nb D A).card * (nb D A).card + 5 * (bd D).card = 9 * D.card := by
    rw [← e3, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun A hA => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 := h.deg_add hD hA
    have h3 := hle A hA
    have h4 : (nb D A).card = 3 - (A.filter (IsBoundary D)).card := by omega
    rw [h4]
    interval_cases (A.filter (IsBoundary D)).card <;> rfl
  obtain ⟨k, hk⟩ := ho
  have hk5 : k < 5 ∨ 5 ≤ k := lt_or_ge k 5
  rcases hk5 with hk5 | hk5
  · interval_cases k <;> simp only [hk] at * <;> omega
  · omega

/-- A ray outside a part of five bases is orthogonal to at most two of its boundary rays. -/
theorem hits_five (hc : ∀ B ∈ D, Matchable (baseGraph V) (D.erase B)) (h5 : D.card = 5) {z : V}
    (hz : z ∉ D.biUnion id) : ((bd D).filter fun u => G.Adj z u).card ≤ 2 := by
  by_contra hcon
  obtain ⟨u₁, u₂, u₃, h1, h2, h3, n12, n13, n23⟩ := Finset.two_lt_card_iff.1 (not_le.1 hcon)
  have h1' : D.card ≠ 1 := by omega
  have nb2 : ∀ A ∈ D, ∀ u ∈ A, IsBoundary D u → (nb D A).card = 2 := fun A hA u hu hb => by
    have a := h.deg_add hD hA
    have b := two_le_nb hc h1' hA
    have c : 0 < (A.filter (IsBoundary D)).card := Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, hb⟩⟩
    omega
  have one : ∀ A ∈ D, ∀ u ∈ A, ∀ v ∈ A, IsBoundary D u → IsBoundary D v → u = v := fun A hA u hu v hv bu bv => by
    by_contra hne
    have a := h.deg_add hD hA
    have b := two_le_nb hc h1' hA
    have c : 1 < (A.filter (IsBoundary D)).card :=
      Finset.one_lt_card.2 ⟨u, Finset.mem_filter.2 ⟨hu, bu⟩, v, Finset.mem_filter.2 ⟨hv, bv⟩, hne⟩
    omega
  have apart : ∀ A ∈ D, ∀ B ∈ D, ∀ u ∈ A, ∀ v ∈ B, IsBoundary D u → IsBoundary D v → G.Adj z u → G.Adj z v → u ≠ v →
      ¬(baseGraph V).Adj A B := fun A hA B hB u hu v hv bu bv zu zv huv ⟨hne, s, sA, sB⟩ => by
    have su : s ≠ u := fun e => hne (bu.2 A hA B hB hu (e ▸ sB))
    have sv : s ≠ v := fun e => hne (bv.2 A hA B hB (e ▸ sA) hv)
    exact nosq h.square (a := z) (b := s) (fun e => hz (mem_biU.2 ⟨A, hA, e ▸ sA⟩)) huv zu zv
      (h.plain.clique A (hD hA) _ sA _ hu su) (h.plain.clique B (hD hB) _ sB _ hv sv)
  obtain ⟨b1, z1⟩ := Finset.mem_filter.1 h1
  obtain ⟨b2, z2⟩ := Finset.mem_filter.1 h2
  obtain ⟨b3, z3⟩ := Finset.mem_filter.1 h3
  rw [mem_bd] at b1 b2 b3
  obtain ⟨A₁, hA1, m1⟩ := b1.1
  obtain ⟨A₂, hA2, m2⟩ := b2.1
  obtain ⟨A₃, hA3, m3⟩ := b3.1
  have N12 : A₁ ≠ A₂ := fun e => n12 (one A₁ hA1 _ m1 _ (e ▸ m2) b1 b2)
  have N13 : A₁ ≠ A₃ := fun e => n13 (one A₁ hA1 _ m1 _ (e ▸ m3) b1 b3)
  have N23 : A₂ ≠ A₃ := fun e => n23 (one A₂ hA2 _ m2 _ (e ▸ m3) b2 b3)
  set R := D \ {A₁, A₂, A₃} with hR
  have hRc : R.card = 2 := by
    have h6 : ({A₁, A₂, A₃} : Finset (Finset V)).card = 3 := Finset.card_eq_three.2 ⟨_, _, _, N12, N13, N23, rfl⟩
    have h7 : ({A₁, A₂, A₃} : Finset (Finset V)) ⊆ D := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl <;> assumption
    rw [hR, Finset.card_sdiff_of_subset h7, h6, h5]
  have r1 : nb D A₁ = R := Finset.eq_of_subset_of_card_le (fun X hX => by
    have := mem_nb.1 hX
    refine Finset.mem_sdiff.2 ⟨this.1, fun hc => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact this.2.1 rfl
    · exact apart _ hA1 _ hA2 _ m1 _ m2 b1 b2 z1 z2 n12 this.2
    · exact apart _ hA1 _ hA3 _ m1 _ m3 b1 b3 z1 z3 n13 this.2) (by rw [hRc, nb2 A₁ hA1 _ m1 b1])
  have r2 : nb D A₂ = R := Finset.eq_of_subset_of_card_le (fun X hX => by
    have := mem_nb.1 hX
    refine Finset.mem_sdiff.2 ⟨this.1, fun hc => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact apart _ hA2 _ hA1 _ m2 _ m1 b2 b1 z2 z1 n12.symm this.2
    · exact this.2.1 rfl
    · exact apart _ hA2 _ hA3 _ m2 _ m3 b2 b3 z2 z3 n23 this.2) (by rw [hRc, nb2 A₂ hA2 _ m2 b2])
  obtain ⟨X, Y, hXY, hRe⟩ := Finset.card_eq_two.1 hRc
  have x1 := mem_nb.1 (show X ∈ nb D A₁ by rw [r1, hRe]; simp)
  have y1 := mem_nb.1 (show Y ∈ nb D A₁ by rw [r1, hRe]; simp)
  have x2 := mem_nb.1 (show X ∈ nb D A₂ by rw [r2, hRe]; simp)
  have y2 := mem_nb.1 (show Y ∈ nb D A₂ by rw [r2, hRe]; simp)
  exact h.no_ring (hD hA1) (hD x1.1) (hD hA2) (hD y1.1) x1.2 x2.2.symm y2.2 y1.2.symm N12 hXY

end Setting

end SharedDegree
