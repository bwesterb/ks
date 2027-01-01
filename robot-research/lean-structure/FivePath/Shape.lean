import FivePath.Data
import OrdinaryMatching.Frame

/-!
# From the graph of bases to the list (087, the statement)

READ THIS.  `arranged_of_shape`: 29 rays covered by exactly twelve bases whose graph is a path of five, three separate edges and an isolated vertex: these are the bases of line 33.  No hypothesis about colourings.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate
open OrdinaryInteriors (Arranged line)

namespace FivePath

section
variable {V : Type} [Fintype V]

theorem fill_one {t : Finset V} (h : t.card = 3) {r : V} (hr : r ∈ t) : ∃ a b, t = {r, a, b} := by
  obtain ⟨a, b, -, e⟩ : ∃ a b, a ≠ b ∧ t.erase r = {a, b} := Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem hr, h])
  exact ⟨a, b, by rw [← Finset.insert_erase hr, e]⟩

theorem fill_two {t : Finset V} (h : t.card = 3) {r s : V} (hr : r ∈ t) (hs : s ∈ t) (n : r ≠ s) : ∃ a, t = {r, s, a} := by
  obtain ⟨a, e⟩ : ∃ a, (t.erase r).erase s = {a} := Finset.card_eq_one.1 (by rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨n.symm, hs⟩), Finset.card_erase_of_mem hr, h])
  exact ⟨a, by rw [← Finset.insert_erase hr, ← Finset.insert_erase (Finset.mem_erase.2 ⟨n.symm, hs⟩), e]⟩

theorem image_three (f : Fin 29 → V) (a b c : Fin 29) : ({a, b, c} : Finset (Fin 29)).image f = {f a, f b, f c} := by simp [Finset.image_insert]

/-- **The list of the bases of a system of the text is line 33.** -/
theorem arranged_of_shape {G : SimpleGraph V} (order : Fintype.card V = 29) (cover : ∀ v, ∃ t ∈ bases G, v ∈ t) (φ : FlatFits.baseGraph (bases G) ≃g shape) :
    ∃ e : Fin 29 ↪ V, bases G = list33.toFinset.map (Finset.mapEmbedding e).toEmbedding := by
  let b : Fin 12 → Finset V := fun i => (φ.symm i).1
  have hb : ∀ i, b i ∈ bases G := fun i => (φ.symm i).2
  have h3 : ∀ i, (b i).card = 3 := fun i => (mem_bases.1 (hb i)).2
  have onto : ∀ t ∈ bases G, ∃ i, b i = t := fun t ht => ⟨φ ⟨t, ht⟩, by simp [b]⟩
  have meet : ∀ i j, shape.Adj i j → ∃ v, v ∈ b i ∧ v ∈ b j := fun i j h => (φ.symm.map_rel_iff.2 h).2
  have apart : ∀ i j, i ≠ j → ¬shape.Adj i j → ∀ v, v ∈ b i → v ∈ b j → False := fun i j ij h v h1 h2 =>
    h (φ.symm.map_rel_iff.1 ⟨fun e => ij (φ.symm.injective e), v, h1, h2⟩)
  obtain ⟨p, p0, p1⟩ := meet 0 1 (by simp [shape])
  obtain ⟨q, q1, q2⟩ := meet 1 2 (by simp [shape])
  obtain ⟨r, r2, r3⟩ := meet 2 3 (by simp [shape])
  obtain ⟨s, s3, s4⟩ := meet 3 4 (by simp [shape])
  obtain ⟨c, c5, c6⟩ := meet 5 6 (by simp [shape])
  obtain ⟨d, d7, d8⟩ := meet 7 8 (by simp [shape])
  obtain ⟨g, g9, g10⟩ := meet 9 10 (by simp [shape])
  have pq : q ≠ p := by rintro rfl; exact apart 0 2 (by decide) (by simp [shape]) _ p0 q2
  have qr : q ≠ r := by rintro rfl; exact apart 1 3 (by decide) (by simp [shape]) _ q1 r3
  have rs : r ≠ s := by rintro rfl; exact apart 2 4 (by decide) (by simp [shape]) _ r2 s4
  obtain ⟨a1, a2, e0⟩ := fill_one (h3 0) p0
  obtain ⟨u, e1⟩ := fill_two (h3 1) q1 p1 pq
  obtain ⟨z, e2⟩ := fill_two (h3 2) q2 r2 qr
  obtain ⟨v, e3⟩ := fill_two (h3 3) r3 s3 rs
  obtain ⟨b1, b2, e4⟩ := fill_one (h3 4) s4
  obtain ⟨c1, c2, e5⟩ := fill_one (h3 5) c5
  obtain ⟨c3, c4, e6⟩ := fill_one (h3 6) c6
  obtain ⟨d1, d2, e7⟩ := fill_one (h3 7) d7
  obtain ⟨d3, d4, e8⟩ := fill_one (h3 8) d8
  obtain ⟨g1, g2, e9⟩ := fill_one (h3 9) g9
  obtain ⟨g3, g4, e10⟩ := fill_one (h3 10) g10
  obtain ⟨i1, i2, i3, -, -, -, e11⟩ := Finset.card_eq_three.1 (h3 11)
  let f : Fin 29 → V := ![q, r, z, p, u, s, v, a1, a2, b1, b2, c, c1, c2, c3, c4, d, d1, d2, d3, d4, g, g1, g2, g3, g4, i1, i2, i3]
  have im : ∀ i, ∃ t ∈ list33, t.image f = b i := by
    intro i
    fin_cases i
    · exact ⟨{3, 7, 8}, by simp [list33], (image_three f 3 7 8).trans e0.symm⟩
    · exact ⟨{0, 3, 4}, by simp [list33], (image_three f 0 3 4).trans e1.symm⟩
    · exact ⟨{0, 1, 2}, by simp [list33], (image_three f 0 1 2).trans e2.symm⟩
    · exact ⟨{1, 5, 6}, by simp [list33], (image_three f 1 5 6).trans e3.symm⟩
    · exact ⟨{5, 9, 10}, by simp [list33], (image_three f 5 9 10).trans e4.symm⟩
    · exact ⟨{11, 12, 13}, by simp [list33], (image_three f 11 12 13).trans e5.symm⟩
    · exact ⟨{11, 14, 15}, by simp [list33], (image_three f 11 14 15).trans e6.symm⟩
    · exact ⟨{16, 17, 18}, by simp [list33], (image_three f 16 17 18).trans e7.symm⟩
    · exact ⟨{16, 19, 20}, by simp [list33], (image_three f 16 19 20).trans e8.symm⟩
    · exact ⟨{21, 22, 23}, by simp [list33], (image_three f 21 22 23).trans e9.symm⟩
    · exact ⟨{21, 24, 25}, by simp [list33], (image_three f 21 24 25).trans e10.symm⟩
    · exact ⟨{26, 27, 28}, by simp [list33], (image_three f 26 27 28).trans e11.symm⟩
  have sur : Function.Surjective f := fun w => by
    obtain ⟨t, ht, hw⟩ := cover w
    obtain ⟨i, rfl⟩ := onto t ht
    obtain ⟨t', -, h⟩ := im i
    rw [← h] at hw
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hw
    exact ⟨j, hj⟩
  have bij : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).2 ⟨sur, by simp [order]⟩
  refine ⟨⟨f, bij.1⟩, (Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_)⟩
  · obtain ⟨i, rfl⟩ := onto t ht
    obtain ⟨t', ht', h⟩ := im i
    exact Finset.mem_map.2 ⟨t', List.mem_toFinset.2 ht', by rw [← h]; exact Finset.map_eq_image ⟨f, bij.1⟩ t'⟩
  · rw [Finset.card_map, List.toFinset_card_of_nodup list_nodup, list_length]
    have := Fintype.card_congr φ.toEquiv
    rw [Fintype.card_coe, Fintype.card_fin] at this; exact this.ge

end

end FivePath
