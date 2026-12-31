import Pentagons.Main

/-! # Controls -/

open Finset OddHoles TriangleRules

namespace Pentagons.Examples

/-- A graph from the rows of its matrix, as binary numbers. -/
def ofRows (n : ℕ) (rows : List ℕ) (h : ∀ i j : Fin n, (rows.getD i 0).testBit j = (rows.getD j 0).testBit i)
    (h' : ∀ i : Fin n, (rows.getD i 0).testBit i = false) : SimpleGraph (Fin n) where
  Adj i j := (rows.getD i 0).testBit j = true
  symm := ⟨fun i j k => (h i j).symm.trans k⟩
  loopless := ⟨fun i k => by rw [h'] at k; exact Bool.noConfusion k⟩

/-- The line graph of the Petersen graph: 15 vertices, every vertex of degree 4 in two triangles. -/
def lineRows : List ℕ := [114, 197, 394, 788, 553, 9233, 18435, 5126, 10252, 20504, 12448, 24896, 18048, 3360, 6720]

def lp : SimpleGraph (Fin 15) := ofRows 15 lineRows (by decide +kernel) (by decide +kernel)

lemma lp_adj {i j : Fin 15} : lp.Adj i j ↔ (lineRows.getD i 0).testBit j = true := Iff.rfl

/-- The twelve pentagons. -/
def twelve : List (Finset (Fin 15)) := [{0, 1, 2, 3, 4}, {0, 1, 5, 7, 10}, {0, 4, 6, 9, 14}, {0, 5, 6, 11, 13}, {1, 2, 6, 8, 11}, {1, 6, 7, 12, 14}, {2, 3, 7, 9, 12}, {2, 7, 8, 10, 13}, {3, 4, 5, 8, 13}, {3, 8, 9, 11, 14}, {4, 5, 9, 10, 12}, {10, 11, 12, 13, 14}]

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma twelve_all : ∀ a b : Fin 15, (lineRows.getD a 0).testBit b = true → ∀ c : Fin 15, (lineRows.getD b 0).testBit c = true → c ≠ a → ∀ d : Fin 15, (lineRows.getD c 0).testBit d = true →
      d ≠ b → ∀ e : Fin 15, (lineRows.getD d 0).testBit e = true → (lineRows.getD e 0).testBit a = true → e ≠ c → d ≠ a → e ≠ b → ({a, b, c, d, e} : Finset (Fin 15)) ∈ twelve := by decide +kernel

open Classical

theorem lp_four : NoFourCycle lp := by
  have h : ∀ a b c d : Fin 15, a ≠ b → (lineRows.getD a 0).testBit c = true → (lineRows.getD b 0).testBit c = true → (lineRows.getD a 0).testBit d = true →
      (lineRows.getD b 0).testBit d = true → c = d := by decide +kernel
  exact fun a b n c d => h a b c d n

theorem lp_pent : (pentagons lp).card ≤ 12 := by
  have : pentagons lp ⊆ twelve.toFinset := fun P hP => by
    obtain ⟨a, b, c, d, e, k, rfl⟩ := pent_iff.1 (mem_pent.1 hP)
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := k.ne
    rw [List.mem_toFinset]
    have := twelve_all a b k.ab c k.bc (Ne.symm n2) d k.cd (Ne.symm n6) e k.de k.ea (Ne.symm n9) (Ne.symm n3) (Ne.symm n7)
    convert this
  exact (card_le_card this).trans ((List.toFinset_card_le _).trans (by decide))

lemma lp_deg (v : Fin 15) : lp.degree v = 4 := by
  have h : ∀ v : Fin 15, ((List.finRange 15).filter fun u : Fin 15 => (lineRows.getD v 0).testBit u).length = 4 := by decide +kernel
  rw [← h v, ← SimpleGraph.card_neighborFinset_eq_degree, ← List.toFinset_card_of_nodup ((List.nodup_finRange 15).filter _)]
  congr 1; ext u; simp [lp_adj]

/-- **The bound (1) is attained**, with both conditions met: the line graph of the Petersen graph has `14·30 + 0·10 - 24·15 = 60 = 5·12`. -/
theorem sharp : NoFourCycle lp ∧ (∀ x, ∃ t ∈ triangles lp, x ∈ t) ∧ (∀ x, 3 ≤ lp.degree x) ∧ (pentagons lp).card = 12 ∧
    14 * (lp.edgeFinset.card : ℤ) + (15 - Fintype.card (Fin 15)) * (triangles lp).card - 24 * Fintype.card (Fin 15) + numEnds lp + 6 * beyond lp =
      5 * (pentagons lp).card := by
  have cov : ∀ x, ∃ t ∈ triangles lp, x ∈ t := fun x => by
    have h : ∀ x : Fin 15, ∃ y z : Fin 15, (lineRows.getD x 0).testBit y = true ∧ (lineRows.getD x 0).testBit z = true ∧ (lineRows.getD y 0).testBit z = true := by
      decide +kernel
    obtain ⟨y, z, h1, h2, h3⟩ := h x
    exact ⟨_, tri_of h1 h2 h3, by simp⟩
  have deg : ∀ x, 3 ≤ lp.degree x := fun x => by rw [lp_deg]; norm_num
  have h := section_two lp_four cov deg
  have hm : lp.edgeFinset.card = 30 := by
    have := lp.sum_degrees_eq_twice_card_edges
    simp only [lp_deg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this; omega
  have hp := lp_pent
  rw [hm] at h ⊢
  simp only [Fintype.card_fin] at h ⊢
  push_cast at h ⊢
  refine ⟨lp_four, cov, deg, ?_, ?_⟩ <;> omega

/-- The complete graph on four vertices. -/
lemma k4_tri (x : Fin 4) : ∃ t ∈ triangles (⊤ : SimpleGraph (Fin 4)), x ∈ t := by
  have h : ∀ x : Fin 4, ∃ y z : Fin 4, x ≠ y ∧ x ≠ z ∧ y ≠ z := by decide
  obtain ⟨y, z, h1, h2, h3⟩ := h x
  exact ⟨_, tri_of (G := ⊤) h1 h2 h3, by simp⟩

lemma k4_deg {G : SimpleGraph (Fin 4)} (h : G = ⊤) (x : Fin 4) : G.degree x = 3 := by
  have : G.neighborFinset x = univ.erase x := by ext u; subst h; simp [eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, this, card_erase_of_mem (mem_univ _)]; rfl

lemma k4_edges {G : SimpleGraph (Fin 4)} (h : G = ⊤) : G.edgeFinset.card = 6 := by
  have := G.sum_degrees_eq_twice_card_edges
  simp only [k4_deg h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this; omega

/-- **"No four-cycle" is needed in (1)**: it fails for the complete graph on four vertices. -/
theorem four_needed : ∃ G : SimpleGraph (Fin 4), (∀ x, ∃ t ∈ triangles G, x ∈ t) ∧ (∀ x, 3 ≤ G.degree x) ∧
    5 * ((pentagons G).card : ℤ) < 14 * (G.edgeFinset.card : ℤ) + (15 - Fintype.card (Fin 4)) * (triangles G).card - 24 * Fintype.card (Fin 4) + numEnds G +
      6 * beyond G := by
  refine ⟨⊤, k4_tri, fun x => (k4_deg rfl x).ge, ?_⟩
  have hp : pentagons (⊤ : SimpleGraph (Fin 4)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro P hP
    obtain ⟨a, b, c, d, e, k, rfl⟩ := pent_iff.1 (mem_pent.1 hP)
    have h1 := List.Nodup.length_le_card k.nd
    simp at h1
  have ht : 2 ≤ (triangles (⊤ : SimpleGraph (Fin 4))).card := by
    have h1 : ({0, 1, 2} : Finset (Fin 4)) ∈ triangles (⊤ : SimpleGraph (Fin 4)) := by convert tri_of (V := Fin 4) (G := ⊤) (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
    have h2 : ({0, 1, 3} : Finset (Fin 4)) ∈ triangles (⊤ : SimpleGraph (Fin 4)) := by convert tri_of (V := Fin 4) (G := ⊤) (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
    exact one_lt_card.2 ⟨_, h1, _, h2, by decide⟩
  rw [hp, k4_edges rfl]; simp only [card_empty, Fintype.card_fin]; push_cast; omega

/-- **Formula (8) is right for an orthonormal basis**: there it gives the known mean `1/3 - 2(1 - 1/√3)/π`. -/
theorem eight_basis {a b c : E} (h : Polygon.Frame a b c) : ∫ p, OddCycleMean.low3 a b c p ∂PatternRule.dir = 1 / 3 - 1 / (3 * Real.pi) * walls 0 0 := by
  rw [OddCycleMean.basis_mean h, OddCycleMean.basisMean]
  have e : walls 0 0 = 6 * (1 - 1 / √3) := by
    have n : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [walls, wall, HH, Finset.sum_pair n]; norm_num; ring
  have := Real.pi_pos
  rw [e]; field_simp; ring

/-- The checker refuses a box that is too large. -/
theorem refuses : Box.okHi 45056 46341 28672 32768 = false := by decide +kernel

end Pentagons.Examples
