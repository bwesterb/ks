import StarBases.Triangle
import StarBases.Statement

/-!
# The structure of a star with other bases, and the count of areas

"Loose" in the comments of this file: in a base without `z`.  The proofs use only that these bases
are disjoint from the bases through `z` (`StarApart`), not from each other.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal Classical

namespace StarBases

open TenBases

/-- Every base without `z` is disjoint from every base through `z`.  The bases without `z` may
share vectors with each other. -/
def StarApart (S : Finset E) (z : E) : Prop :=
  ∀ b ∈ bases S, z ∉ b → ∀ b' ∈ bases S, z ∈ b' → Disjoint b b'

/-- The vectors in the bases without `z`. -/
noncomputable def LV (S : Finset E) (z : E) : Finset E := (basesOff S z).biUnion id

/-- The loose vectors orthogonal to `x`. -/
noncomputable def Nb (S : Finset E) (z x : E) : Finset E := {a ∈ LV S z | ⟪a, x⟫_ℝ = 0}

/-- The bases with `z`. -/
noncomputable def star (S : Finset E) (z : E) : Finset (Finset E) := {b ∈ bases S | z ∈ b}

/-- The directions in no gap of a base without `z`. -/
def WW (S : Finset E) (z : E) : Set E := {p | ∀ C ∈ basesOff S z, ∃ v ∈ C, Near p v}

/-- The gap of a base given as a set. -/
def gapF (b : Finset E) : Set E := {p | ∀ v ∈ b, ¬Near p v}

/-- The part of the gap of the base `B` in which the loose rays stop the colourings. -/
def RR (S : Finset E) (z : E) (B : Finset E) : Set E :=
  {p | p ∈ gapF B ∧ (∃ f ∈ Nb S z z, Near p f) ∧ ∀ x ∈ B, x ≠ z → ∃ a ∈ Nb S z x, Near p a}

lemma mem_LV {S : Finset E} {z a : E} : a ∈ LV S z ↔ ∃ C ∈ basesOff S z, a ∈ C := by simp [LV]

lemma mem_Nb {S : Finset E} {z x a : E} :
    a ∈ Nb S z x ↔ (∃ C ∈ basesOff S z, a ∈ C) ∧ ⟪a, x⟫_ℝ = 0 := by simp [Nb, mem_LV]

lemma mem_off {S : Finset E} {z : E} {b : Finset E} : b ∈ basesOff S z ↔ b ∈ bases S ∧ z ∉ b := by
  simp [basesOff]

lemma mem_star {S : Finset E} {z : E} {b : Finset E} : b ∈ star S z ↔ b ∈ bases S ∧ z ∈ b := by
  simp [star]

lemma gapF_eq {z x y : E} : gapF {z, x, y} = gap z x y := by
  ext p; simp [gapF, gap]

lemma sh_gapF {S b : Finset E} (h0 : ∀ v ∈ S, v ≠ 0) (hb : b ∈ bases S) : sh (gapF b) = g := by
  obtain ⟨hbS, hb3, hbo⟩ := mem_bases.mp hb
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hb3
  rw [gapF_eq]
  exact sh_gap (h0 _ (hbS (by simp))) (h0 _ (hbS (by simp))) (h0 _ (hbS (by simp)))
    (hbo _ (by simp) _ (by simp) huv) (hbo _ (by simp) _ (by simp) huw)
    (hbo _ (by simp) _ (by simp) hvw)

/-- `W` has share at least `1 - L g`. -/
lemma sh_WW {S : Finset E} (h0 : ∀ v ∈ S, v ≠ 0) (z : E) :
    1 - (basesOff S z).card * g ≤ sh (WW S z) := by
  have h : (univ : Set E) ⊆ WW S z ∪ ⋃ C ∈ basesOff S z, gapF C := by
    intro p _
    by_cases hp : p ∈ WW S z
    · exact Or.inl hp
    · right
      simp only [WW, mem_ofPred_eq, not_forall, not_exists, not_and] at hp
      obtain ⟨C, hC, h⟩ := hp
      exact mem_biUnion (x := C) hC h
  have h1 := sh_mono h
  have h2 := sh_union_le (WW S z) (⋃ C ∈ basesOff S z, gapF C)
  have h3 := sh_biUnion_le (basesOff S z) gapF
  have h4 : ∑ C ∈ basesOff S z, sh (gapF C) = (basesOff S z).card * g := by
    rw [Finset.sum_congr rfl fun C hC => sh_gapF h0 (mem_off.mp hC).1, Finset.sum_const,
      nsmul_eq_mul]
  rw [sh_univ] at h1
  linarith

section Structure

variable {S : Finset E} {z : E} (h0 : ∀ v ∈ S, v ≠ 0) (hR : RaysDistinct S)
  (hL : StarApart S z)

include hL in
lemma off_disjoint_star {B C : Finset E} (hB : B ∈ star S z) (hC : C ∈ basesOff S z) :
    Disjoint B C := by
  obtain ⟨hB, hzB⟩ := mem_star.mp hB
  obtain ⟨hC, hzC⟩ := mem_off.mp hC
  exact (hL C hC hzC B hB hzB).symm

include h0 hR hL in
/-- A loose ray is orthogonal to at most one ray, other than `z`, of the bases through `z`. -/
lemma label_unique {B B' : Finset E} (hB : B ∈ star S z) (hB' : B' ∈ star S z) {x x' a : E}
    (hx : x ∈ B) (hxz : x ≠ z) (hx' : x' ∈ B') (hxz' : x' ≠ z) (ha : a ∈ Nb S z x)
    (ha' : a ∈ Nb S z x') : B = B' ∧ x = x' := by
  obtain ⟨⟨C, hC, haC⟩, hax⟩ := mem_Nb.mp ha
  obtain ⟨-, hax'⟩ := mem_Nb.mp ha'
  obtain ⟨hBb, hzB⟩ := mem_star.mp hB
  obtain ⟨hBb', hzB'⟩ := mem_star.mp hB'
  have haS : a ∈ S := (mem_bases.mp (mem_off.mp hC).1).1 haC
  have hnot : a ∉ B := fun h => Finset.disjoint_left.mp (off_disjoint_star hL hB hC) h haC
  obtain ⟨hBS, hB3, hBo⟩ := mem_bases.mp hBb
  obtain ⟨hBS', hB3', hBo'⟩ := mem_bases.mp hBb'
  have key : x = x' := by
    by_contra hne
    obtain ⟨y, hyz, hyx, hyB, hBeq⟩ := card_three_third hB3 hzB hx hxz.symm
    have hzx : ⟪z, x⟫_ℝ = 0 := hBo z hzB x hx hxz.symm
    have hzy : ⟪z, y⟫_ℝ = 0 := hBo z hzB y hyB hyz.symm
    have hxy : ⟪x, y⟫_ℝ = 0 := hBo x hx y hyB hyx.symm
    have hx'z : ⟪x', z⟫_ℝ = 0 := hBo' x' hx' z hzB' hxz'
    have e := frame_inner z x y (h0 z (hBS hzB)) (h0 x (hBS hx)) (h0 y (hBS hyB)) hzx hzy hxy a x'
    rw [hax', hax, hx'z] at e
    have ny : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (h0 y (hBS hyB)))
    have e' : ⟪a, y⟫_ℝ * ⟪x', y⟫_ℝ = 0 := by
      simp only [mul_zero, zero_mul, zero_div, zero_add] at e
      exact (div_eq_zero_iff.mp e.symm).resolve_right ny
    rcases mul_eq_zero.mp e' with h | h
    · exact hnot (mem_base_of_orth h0 hR hBb hx hyB hyx.symm haS hax h)
    · -- `x'` is orthogonal to `z` and `y`: it is `x`
      have h2 := frame_third z y x (h0 z (hBS hzB)) (h0 y (hBS hyB)) (h0 x (hBS hx)) hzy hzx
        (by rw [real_inner_comm]; exact hxy) x' hx'z h
      exact hne (hR x (hBS hx) x' (hBS' hx') _ h2).symm
  refine ⟨?_, key⟩
  subst key
  exact bases_eq_of_two h0 hR hBb hBb' hzB hx hzB' hx' hxz.symm

include h0 hR hL in
/-- A loose base with a ray orthogonal to `z` has no ray orthogonal to another ray of a base
through `z`. -/
lemma label_or_z {B C : Finset E} (hB : B ∈ star S z) (hC : C ∈ basesOff S z) {x a f : E}
    (hx : x ∈ B) (hxz : x ≠ z) (ha : a ∈ C) (hax : ⟪a, x⟫_ℝ = 0) (hf : f ∈ C)
    (hfz : ⟪f, z⟫_ℝ = 0) : False := by
  have := orth_pair_unique h0 hR (mem_off.mp hC).1 (mem_star.mp hB).1
    (off_disjoint_star hL hB hC).symm ha hf hx (mem_star.mp hB).2 hax hfz
  exact hxz this.2

include h0 hR in
/-- Two rays of a base without `z` are not both orthogonal to `z`. -/
lemma z_label_unique (hz : z ∈ S) {C : Finset E} (hC : C ∈ basesOff S z) {f f' : E}
    (hf : f ∈ C) (hf' : f' ∈ C) (h : ⟪f, z⟫_ℝ = 0) (h' : ⟪f', z⟫_ℝ = 0) : f = f' := by
  by_contra hne
  exact (mem_off.mp hC).2 (mem_base_of_orth h0 hR (mem_off.mp hC).1 hf hf' hne hz
    (by rw [real_inner_comm]; exact h) (by rw [real_inner_comm]; exact h'))

include h0 hR hL in
/-- The count of the labels: `∑ over the rays x ≠ z of the star of |N(x)| ≤ 3 (L - |N(z)|)`. -/
lemma label_count (hz : z ∈ S) :
    ∑ B ∈ star S z, ∑ x ∈ B.erase z, (Nb S z x).card + 3 * (Nb S z z).card
      ≤ 3 * (basesOff S z).card := by
  set F := {C ∈ basesOff S z | ∃ f ∈ C, ⟪f, z⟫_ℝ = 0} with hF
  set F' := {C ∈ basesOff S z | ¬∃ f ∈ C, ⟪f, z⟫_ℝ = 0} with hF'
  have hcard : F.card + F'.card = (basesOff S z).card :=
    Finset.card_filter_add_card_filter_not _
  have h1 : (Nb S z z).card ≤ F.card := by
    have hsub : Nb S z z ⊆ F.biUnion fun C => {f ∈ C | ⟪f, z⟫_ℝ = 0} := by
      intro f hf
      obtain ⟨⟨C, hC, hfC⟩, hfz⟩ := mem_Nb.mp hf
      exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, f, hfC, hfz⟩,
        Finset.mem_filter.mpr ⟨hfC, hfz⟩⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul _ _ 1 ?_).trans
      (by rw [mul_one]))
    intro C hC
    rw [Finset.card_le_one]
    intro f hf f' hf'
    rw [Finset.mem_filter] at hf hf'
    exact z_label_unique h0 hR hz (Finset.mem_filter.mp hC).1 hf.1 hf'.1 hf.2 hf'.2
  have h2 : ∑ B ∈ star S z, ∑ x ∈ B.erase z, (Nb S z x).card ≤ 3 * F'.card := by
    rw [Finset.sum_sigma']
    rw [← Finset.card_biUnion (s := (star S z).sigma fun B => B.erase z) (t := fun i => Nb S z i.2)]
    · have hsub : ((star S z).sigma fun B => B.erase z).biUnion (fun i => Nb S z i.2)
          ⊆ F'.biUnion id := by
        intro a ha
        obtain ⟨⟨B, x⟩, hi, hax⟩ := Finset.mem_biUnion.mp ha
        obtain ⟨hB, hx⟩ := Finset.mem_sigma.mp hi
        obtain ⟨hxz, hx⟩ := Finset.mem_erase.mp hx
        obtain ⟨⟨C, hC, haC⟩, h⟩ := mem_Nb.mp hax
        refine Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, ?_⟩, haC⟩
        rintro ⟨f, hf, hfz⟩
        exact label_or_z h0 hR hL hB hC hx hxz haC h hf hfz
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul _ _ 3 ?_).trans
        (by rw [mul_comm]))
      intro C hC
      exact (mem_bases.mp (mem_off.mp (Finset.mem_filter.mp hC).1).1).2.1.le
    · rintro ⟨B, x⟩ hi ⟨B', x'⟩ hi' hne
      obtain ⟨hB, hx⟩ := Finset.mem_sigma.mp hi
      obtain ⟨hxz, hx⟩ := Finset.mem_erase.mp hx
      obtain ⟨hB', hx'⟩ := Finset.mem_sigma.mp hi'
      obtain ⟨hxz', hx'⟩ := Finset.mem_erase.mp hx'
      refine Finset.disjoint_left.mpr fun a ha ha' => hne ?_
      obtain ⟨rfl, rfl⟩ := label_unique h0 hR hL hB hB' hx hxz hx' hxz' ha ha'
      rfl
  omega

include h0 hR hL in
/-- **The cell lemma for a star.**  In a Kochen-Specker system every direction in no gap of a
loose base lies in `RR B` for some base `B` through `z`. -/
lemma cell (hKS : IsKS S) {p : E} (hp : p ∈ WW S z) : ∃ B ∈ star S z, p ∈ RR S z B := by
  have hLV : ∀ v ∈ LV S z, v ∈ S := fun v hv => by
    obtain ⟨C, hC, h⟩ := mem_LV.mp hv
    exact (mem_bases.mp (mem_off.mp hC).1).1 h
  -- a ray near `p` next to `z`
  have h1 : ∃ f ∈ Nb S z z, Near p f := by
    by_contra hno
    have hno : ∀ f ∈ LV S z, ⟪f, z⟫_ℝ = 0 → ¬Near p f := fun f hf hfz hn =>
      hno ⟨f, Finset.mem_filter.mpr ⟨hf, hfz⟩, hn⟩
    refine hKS.2 ⟨fun v => decide (v = z ∨ (v ∈ LV S z ∧ Near p v)), ?_, ?_⟩
    · intro v hv w hw hvw
      simp only [decide_eq_true_eq]
      rintro ⟨h | ⟨h, hn⟩, h' | ⟨h', hn'⟩⟩
      · subst h; subst h'; exact h0 _ hv (inner_self_eq_zero.mp hvw)
      · subst h; exact hno w h' (by rw [real_inner_comm]; exact hvw) hn'
      · subst h'; exact hno v h hvw hn
      · exact near_not_orth (h0 v hv) (h0 w hw) hn hn' hvw
    · intro b hb
      by_cases hz : z ∈ b
      · exact ⟨z, hz, by simp⟩
      · have hb' := mem_off.mpr ⟨hb, hz⟩
        obtain ⟨v, hv, hn⟩ := hp b hb'
        exact ⟨v, hv, by simpa using Or.inr ⟨mem_LV.mpr ⟨b, hb', hv⟩, hn⟩⟩
  -- a base with rays near `p` next to both other rays
  have h2 : ∃ B ∈ star S z, ∀ x ∈ B, x ≠ z → ∃ a ∈ Nb S z x, Near p a := by
    by_contra hno
    push Not at hno
    choose! w hwB hwz hwn using hno
    refine hKS.2 ⟨fun v => decide ((∃ B ∈ star S z, v = w B) ∨ (v ∈ LV S z ∧ Near p v)), ?_, ?_⟩
    · intro v hv v' hv' hvv
      simp only [decide_eq_true_eq]
      rintro ⟨⟨B, hB, h⟩ | ⟨h, hn⟩, ⟨B', hB', h'⟩ | ⟨h', hn'⟩⟩
      · subst h; subst h'
        obtain ⟨hBb, hzB⟩ := mem_star.mp hB
        obtain ⟨hBb', hzB'⟩ := mem_star.mp hB'
        have hz0 : ⟪w B, z⟫_ℝ = 0 := (mem_bases.mp hBb).2.2 _ (hwB B hB) z hzB (hwz B hB)
        have : w B ∈ B' := mem_base_of_orth h0 hR hBb' hzB' (hwB B' hB') (hwz B' hB').symm hv
          hz0 hvv
        have hBB := bases_eq_of_two h0 hR hBb hBb' hzB (hwB B hB) hzB' this (hwz B hB).symm
        subst hBB
        exact h0 _ hv (inner_self_eq_zero.mp hvv)
      · subst h
        exact hwn B hB v' (Finset.mem_filter.mpr ⟨h', by rw [real_inner_comm]; exact hvv⟩) hn'
      · subst h'
        exact hwn B' hB' v (Finset.mem_filter.mpr ⟨h, hvv⟩) hn
      · exact near_not_orth (h0 v hv) (h0 v' hv') hn hn' hvv
    · intro b hb
      by_cases hz : z ∈ b
      · have hb' := mem_star.mpr ⟨hb, hz⟩
        exact ⟨w b, hwB b hb', by simpa using Or.inl ⟨b, hb', rfl⟩⟩
      · have hb' := mem_off.mpr ⟨hb, hz⟩
        obtain ⟨v, hv, hn⟩ := hp b hb'
        exact ⟨v, hv, by simpa using Or.inr ⟨mem_LV.mpr ⟨b, hb', hv⟩, hn⟩⟩
  obtain ⟨B, hB, hBx⟩ := h2
  refine ⟨B, hB, ?_, h1, hBx⟩
  intro v hv hn
  have hvS := (mem_bases.mp (mem_star.mp hB).1).1 hv
  by_cases hvz : v = z
  · subst hvz
    obtain ⟨f, hf, hnf⟩ := h1
    obtain ⟨hf, hfz⟩ := Finset.mem_filter.mp hf
    exact near_not_orth (h0 f (hLV f hf)) (h0 v hvS) hnf hn hfz
  · obtain ⟨a, ha, hna⟩ := hBx v hv hvz
    obtain ⟨ha, hav⟩ := Finset.mem_filter.mp ha
    exact near_not_orth (h0 a (hLV a ha)) (h0 v hvS) hna hn hav

include h0 in
/-- The three bounds for the share of `RR B`, `B = {z, x, y}`. -/
lemma sh_RR {x y : E} (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y)
    (hB : ({z, x, y} : Finset E) ∈ bases S) :
    sh (RR S z {z, x, y}) ≤ (Nb S z x).card * (Nb S z y).card * (g / 4) ∧
    sh (RR S z {z, x, y}) ≤ (Nb S z z).card * kap ∧ sh (RR S z {z, x, y}) ≤ g := by
  have hNb : ∀ w, ∀ v ∈ Nb S z w, v ≠ 0 := fun w v hv => by
    obtain ⟨⟨C, hC, h⟩, -⟩ := mem_Nb.mp hv
    exact h0 v ((mem_bases.mp (mem_off.mp hC).1).1 h)
  obtain ⟨hBS, -, hBo⟩ := mem_bases.mp hB
  have z0 := h0 z (hBS (by simp))
  have x0 := h0 x (hBS (by simp))
  have y0 := h0 y (hBS (by simp))
  have ozx : ⟪z, x⟫_ℝ = 0 := hBo z (by simp) x (by simp) hzx
  have ozy : ⟪z, y⟫_ℝ = 0 := hBo z (by simp) y (by simp) hzy
  have oxy : ⟪x, y⟫_ℝ = 0 := hBo x (by simp) y (by simp) hxy
  refine ⟨?_, ?_, ?_⟩
  · have hsub : RR S z {z, x, y} ⊆
        ⋃ i ∈ Nb S z x ×ˢ Nb S z y, gap z x y ∩ cap i.1 ∩ cap i.2 := by
      rintro p ⟨h1, -, h3⟩
      obtain ⟨a, ha, hna⟩ := h3 x (by simp) hzx.symm
      obtain ⟨b, hb, hnb⟩ := h3 y (by simp) hzy.symm
      rw [gapF_eq] at h1
      exact mem_biUnion (x := (a, b)) (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha, hb⟩))
        ⟨⟨h1, hna⟩, hnb⟩
    refine (sh_mono hsub).trans ((sh_biUnion_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ (g / 4) ?_).trans ?_
    · rintro ⟨a, b⟩ hi
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hi
      exact sh_two_caps z0 x0 y0 (hNb _ a ha) (hNb _ b hb) ozx ozy oxy (mem_Nb.mp ha).2
        (mem_Nb.mp hb).2
    · rw [Finset.card_product, nsmul_eq_mul]; push_cast; exact le_rfl
  · have hsub : RR S z {z, x, y} ⊆ ⋃ f ∈ Nb S z z, gap z x y ∩ cap f := by
      rintro p ⟨h1, ⟨f, hf, hn⟩, -⟩
      rw [gapF_eq] at h1
      exact mem_biUnion (x := f) hf ⟨h1, hn⟩
    refine (sh_mono hsub).trans ((sh_biUnion_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ kap ?_).trans (by rw [nsmul_eq_mul])
    intro f hf
    exact sh_one_cap z0 x0 y0 (hNb _ f hf) ozx ozy oxy (mem_Nb.mp hf).2
  · rw [← sh_gapF h0 hB]
    exact sh_mono fun p hp => hp.1

end Structure

/-! ### Arithmetic -/

/-- The bound per base, linear in the number of labels.  `s` is the slope. -/
lemma linear_bound {X Y m : ℕ} {r : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (h1 : r ≤ X * Y * (g / 4)) (h2 : r ≤ m * kap) (h3 : r ≤ g) :
    (m = 1 → r ≤ g / 4 + (kap - g / 4) * (X + Y - 2)) ∧
    (m = 2 → r ≤ g / 4 + (kap - g / 8) * (X + Y - 2)) ∧
    r ≤ g / 4 + 3 / 8 * g * (X + Y - 2) := by
  obtain ⟨g1, g2⟩ := g_bounds
  have k0 := kap_eq
  have c1 := c45_gt
  have k1 : 0.05148 ≤ kap := by rw [k0]; linarith
  have hcases : (X = 1 ∧ Y = 1) ∨ (X + Y = 3 ∧ X * Y = 2) ∨ 4 ≤ X + Y := by
    rcases Nat.lt_or_ge (X + Y) 4 with h | h
    · have : X ≤ 2 := by omega
      have : Y ≤ 2 := by omega
      interval_cases X <;> interval_cases Y <;> simp_all
    · exact Or.inr (Or.inr h)
  rcases hcases with ⟨rfl, rfl⟩ | ⟨hs, hp⟩ | hs
  · norm_num at h1 ⊢
    exact ⟨fun _ => h1, fun _ => h1, h1⟩
  · have hs' : (X : ℝ) + Y = 3 := by exact_mod_cast hs
    have hp' : (X : ℝ) * Y = 2 := by exact_mod_cast hp
    rw [hp'] at h1
    rw [hs']
    refine ⟨?_, ?_, by linarith⟩
    · rintro rfl; norm_num at h2 ⊢; linarith
    · rintro rfl; linarith
  · have hs' : (4 : ℝ) ≤ X + Y := by exact_mod_cast hs
    refine ⟨?_, ?_, by nlinarith⟩
    · rintro rfl; norm_num at h2; nlinarith
    · rintro rfl; push_cast at h2; nlinarith

/-- **The count.**  `S` a Kochen-Specker system, rays distinct, the bases through `z` disjoint
from the others, at least four bases through `z`, every ray of these bases other than `z` orthogonal to a ray
of another base.  Then there are at least seven bases without `z`. -/
theorem star_count {S : Finset E} {z : E} (hKS : IsKS S) (hR : RaysDistinct S)
    (hL : StarApart S z) (h4 : 4 ≤ (star S z).card)
    (hN : ∀ B ∈ star S z, ∀ x ∈ B, x ≠ z → (Nb S z x).Nonempty) :
    7 ≤ (basesOff S z).card := by
  by_contra hlt
  have h0 := hKS.1
  have hz : z ∈ S := by
    obtain ⟨B, hB⟩ := Finset.card_pos.mp (by omega : 0 < (star S z).card)
    exact (mem_bases.mp (mem_star.mp hB).1).1 (mem_star.mp hB).2
  have hcount := label_count h0 hR hL hz
  have hW := sh_WW h0 z
  have hcov : sh (WW S z) ≤ ∑ B ∈ star S z, sh (RR S z B) := by
    refine (sh_mono ?_).trans (sh_biUnion_le _ _)
    intro p hp
    obtain ⟨B, hB, h⟩ := cell h0 hR hL hKS hp
    exact mem_biUnion (x := B) hB h
  obtain ⟨g1, g2⟩ := g_bounds
  have k0 := kap_eq
  have c1 := c45_gt
  have c2 := c45_lt
  have hLr : ((basesOff S z).card : ℝ) ≤ 6 := by exact_mod_cast (by omega : (basesOff S z).card ≤ 6)
  have hW' : 1 - 6 * g ≤ sh (WW S z) := by nlinarith
  set e : Finset E → ℕ := fun B => ∑ x ∈ B.erase z, (Nb S z x).card with he
  -- the bound per base
  have per : ∀ B ∈ star S z,
      sh (RR S z B) ≤ (Nb S z z).card * kap ∧
      ((Nb S z z).card = 1 → sh (RR S z B) ≤ g / 4 + (kap - g / 4) * ((e B : ℝ) - 2)) ∧
      ((Nb S z z).card = 2 → sh (RR S z B) ≤ g / 4 + (kap - g / 8) * ((e B : ℝ) - 2)) ∧
      sh (RR S z B) ≤ g / 4 + 3 / 8 * g * ((e B : ℝ) - 2) := by
    intro B hB
    obtain ⟨hBb, hzB⟩ := mem_star.mp hB
    obtain ⟨-, hB3, -⟩ := mem_bases.mp hBb
    obtain ⟨x, hxB, hxz⟩ : ∃ x ∈ B, x ≠ z := by
      by_contra h
      push Not at h
      have : B.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => (h a ha).trans (h b hb).symm
      omega
    obtain ⟨y, hyz, hyx, hyB, rfl⟩ := card_three_third hB3 hzB hxB hxz.symm
    have her : e {z, x, y} = (Nb S z x).card + (Nb S z y).card := by
      have : ({z, x, y} : Finset E).erase z = {x, y} := by
        rw [Finset.erase_insert]; simp [hxz.symm, hyz.symm]
      rw [he]; simp only [this]; rw [Finset.sum_pair hyx.symm]
    obtain ⟨b1, b2, b3⟩ := sh_RR h0 hxz.symm hyz.symm hyx.symm hBb
    have := linear_bound (Finset.card_pos.mpr (hN _ hB x hxB hxz))
      (Finset.card_pos.mpr (hN _ hB y hyB hyz)) b1 b2 b3
    rw [her]; push_cast
    exact ⟨b2, this⟩
  -- summation
  have hsum : ∀ s : ℝ, (∀ B ∈ star S z, sh (RR S z B) ≤ g / 4 + s * ((e B : ℝ) - 2)) →
      1 - 6 * g ≤ (star S z).card * (g / 4 - 2 * s) + s * (∑ B ∈ star S z, e B : ℕ) := by
    intro s hs
    refine hW'.trans (hcov.trans ((Finset.sum_le_sum hs).trans (le_of_eq ?_)))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  have h4' : (4 : ℝ) ≤ (star S z).card := by exact_mod_cast h4
  have hcount' : (∑ B ∈ star S z, e B) + 3 * (Nb S z z).card ≤ 3 * (basesOff S z).card := hcount
  generalize (∑ B ∈ star S z, e B) = N at hsum hcount'
  have hE : (N : ℝ) + 3 * ((Nb S z z).card : ℝ) ≤ 18 := by
    exact_mod_cast (by omega : N + 3 * (Nb S z z).card ≤ 18)
  rcases Nat.lt_or_ge (Nb S z z).card 3 with hm | hm
  · interval_cases hmm : (Nb S z z).card
    · have : ∑ B ∈ star S z, sh (RR S z B) ≤ 0 :=
        Finset.sum_nonpos fun B hB => by simpa using (per B hB).1
      linarith
    · have := hsum _ fun B hB => (per B hB).2.1 rfl
      norm_num at hE
      have k1 : 0 ≤ kap - g / 4 := by linarith
      have k2 : g / 4 - 2 * (kap - g / 4) ≤ 0 := by linarith
      have a1 := mul_le_mul_of_nonpos_right h4' k2
      have a2 := mul_le_mul_of_nonneg_left (by linarith :
        (N : ℝ) ≤ 15) k1
      linarith
    · have := hsum _ fun B hB => (per B hB).2.2.1 rfl
      norm_num at hE
      have k1 : 0 ≤ kap - g / 8 := by linarith
      have k2 : g / 4 - 2 * (kap - g / 8) ≤ 0 := by linarith
      have a1 := mul_le_mul_of_nonpos_right h4' k2
      have a2 := mul_le_mul_of_nonneg_left (by linarith :
        (N : ℝ) ≤ 12) k1
      linarith
  · have := hsum _ fun B hB => (per B hB).2.2.2
    have hm' : (3 : ℝ) ≤ (Nb S z z).card := by exact_mod_cast hm
    have k2 : g / 4 - 2 * (3 / 8 * g) ≤ 0 := by linarith
    have a1 := mul_le_mul_of_nonpos_right h4' k2
    have a2 := mul_le_mul_of_nonneg_left (by linarith :
        (N : ℝ) ≤ 9) (by linarith : 0 ≤ 3 / 8 * g)
    linarith

end StarBases
