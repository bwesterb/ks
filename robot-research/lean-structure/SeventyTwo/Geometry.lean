import SeventyTwo.Core
import SeventyTwo.Vectors

/-!
# The facts of `Arr` for planes in ℝ³ (all but the count of the faces)
-/

open Finset
namespace SeventyTwo
variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The vectors `n i` are pairwise independent and span ℝ³. -/
structure Good (n : L → V3) : Prop where
  np : ∀ i j, i ≠ j → X (n i) (n j) ≠ 0
  span : ∀ x, x ≠ 0 → ∃ i, D (n i) x ≠ 0

open Classical in
/-- The faces: sign vectors without zero. -/
noncomputable def faces (n : L → V3) : Finset (Sg L) :=
  univ.filter fun T => (∃ x, sg n x = T) ∧ ∀ i, T i ≠ 0
open Classical in
/-- The vertices: sign vectors with two zeros, of a vector that is not 0. -/
noncomputable def verts (n : L → V3) : Finset (Sg L) :=
  univ.filter fun v => (∃ x, x ≠ 0 ∧ sg n x = v) ∧ ∃ i j, i ≠ j ∧ v i = 0 ∧ v j = 0

variable {n : L → V3}
theorem mem_faces {T : Sg L} : T ∈ faces n ↔ (∃ x, sg n x = T) ∧ ∀ i, T i ≠ 0 := by simp [faces]
theorem mem_verts {v : Sg L} : v ∈ verts n ↔
    (∃ x, x ≠ 0 ∧ sg n x = v) ∧ ∃ i j, i ≠ j ∧ v i = 0 ∧ v j = 0 := by simp [verts]

theorem X_zero (a : V3) : X a 0 = 0 := by apply ext3 <;> simp [X]
theorem zero_X (a : V3) : X 0 a = 0 := by apply ext3 <;> simp [X]

theorem Good.ne (h : Good n) (i : L) : n i ≠ 0 := by
  intro h0
  obtain ⟨e, he⟩ := exists_indep (p := ![1, 0, 0]) (fun h => by simpa using congrFun h 0)
  obtain ⟨j, hj⟩ := h.span _ he
  have hij : i ≠ j := by rintro rfl; exact hj (by rw [h0]; simp [D])
  exact h.np i j hij (by rw [h0, zero_X])

/-- A point of the side `a` of the face `T`, inside. -/
theorem side_point {T : Sg L} (hT : T ∈ faces n) {a : L} (ha : flip a T ∈ faces n) :
    ∃ p, D (n a) p = 0 ∧ ∀ i, i ≠ a → sg n p i = T i := by
  obtain ⟨⟨x, rfl⟩, h0⟩ := mem_faces.1 hT
  obtain ⟨⟨y, hy⟩, -⟩ := mem_faces.1 ha
  obtain ⟨z, hz, h⟩ := between n (x := x) (y := y) (a := a) (by rw [hy, flip_same]) (h0 a)
  exact ⟨z, hz, fun i hi => h i (by rw [hy, flip_ne hi])⟩

/-- A point with these signs makes `a` a side. -/
theorem side_of_point {T : Sg L} (hT : T ∈ faces n) (hn : Good n) {a : L} {p : V3}
    (hp : D (n a) p = 0) (h : ∀ i, i ≠ a → sg n p i = T i) : flip a T ∈ faces n := by
  obtain ⟨⟨x, rfl⟩, h0⟩ := mem_faces.1 hT
  obtain ⟨z, hz⟩ := compose n p (-x)
  refine mem_faces.2 ⟨⟨z, ?_⟩, fun i => ?_⟩
  · ext i; rw [hz i]
    by_cases hi : i = a
    · subst hi; rw [ite_eq_left (sg_zero.2 hp), flip_same, sg_neg]; rfl
    · rw [ite_eq_right (by rw [h i hi]; exact h0 i), flip_ne hi, h i hi]
  · by_cases hi : i = a
    · subst hi; rw [flip_same]; simpa using h0 i
    · rw [flip_ne hi]; exact h0 i

theorem X_self_cross {m p : V3} (hm : m ≠ 0) (hp : p ≠ 0) (h : D m p = 0) :
    X p (X m p) ≠ 0 := by
  intro h0
  have : D m (X p (X m p)) = D m m * D p p - D m p ^ 2 := by simp [D, X]; ring
  rw [h0, D_zero, h] at this
  have h1 := D_self_pos hm
  have h2 := D_self_pos hp
  nlinarith [mul_pos h1 h2]

theorem ends_two (hn : Good n) {T : Sg L} (hT : T ∈ faces n) {a : L} (ha : flip a T ∈ faces n) :
    ((verts n).filter fun v => Le v T ∧ v a = 0).card = 2 := by
  obtain ⟨p, hpa, hp⟩ := side_point hT ha
  have hT0 := (mem_faces.1 hT).2
  have hfp : ∀ i ∈ univ.erase a, D (n i) p ≠ 0 := by
    intro i hi
    have := hp i (ne_of_mem_erase hi)
    exact fun h => hT0 i (by rw [← this]; exact sg_zero.2 h)
  -- another line
  have hJ : (univ.erase a).Nonempty := by
    obtain ⟨e, he⟩ := exists_indep (hn.ne a)
    obtain ⟨j, hj⟩ := hn.span _ he
    exact ⟨j, mem_erase.2 ⟨by rintro rfl; exact hj (D_X_left _ _), mem_univ _⟩⟩
  have hp0 : p ≠ 0 := by
    obtain ⟨j, hj⟩ := hJ
    rintro rfl; exact hfp j hj (D_zero _)
  set e := X (n a) p with he
  have hea : D (n a) e = 0 := D_X_left _ _
  have hind : X p e ≠ 0 := X_self_cross (hn.ne a) hp0 hpa
  obtain ⟨r, r1, ⟨j, hj, r2⟩, r3⟩ := extreme n _ hJ p e hfp
  obtain ⟨s, s1, ⟨k, hk, s2⟩, s3⟩ := extreme n _ hJ p (-e) hfp
  have ne1 : r • p + e ≠ 0 := fun h => by
    have := (indep hind (a := r) (b := 1) (by rw [one_smul]; exact h)).2; norm_num at this
  have ne2 : s • p + -e ≠ 0 := fun h => by
    have := (indep hind (a := s) (b := -1) (by rw [neg_one_smul]; exact h)).2; norm_num at this
  have mem : ∀ y : V3, y ≠ 0 → D (n a) y = 0 → (∀ j ∈ univ.erase a, 0 ≤ D (n j) p * D (n j) y) →
      (∃ j ∈ univ.erase a, D (n j) y = 0) →
      sg n y ∈ (verts n).filter fun v => Le v T ∧ v a = 0 := by
    rintro y hy ya h1 ⟨j, hj, h2⟩
    refine mem_filter.2 ⟨mem_verts.2 ⟨⟨y, hy, rfl⟩, a, j, (ne_of_mem_erase hj).symm,
      sg_zero.2 ya, sg_zero.2 h2⟩, fun i hi => ?_, sg_zero.2 ya⟩
    have hia : i ≠ a := by rintro rfl; exact hi (sg_zero.2 ya)
    have hi' : i ∈ univ.erase a := mem_erase.2 ⟨hia, mem_univ _⟩
    rw [← hp i hia]; exact sg_of_mul (hfp i hi') (h1 i hi') hi
  rw [card_eq_two]
  refine ⟨sg n (r • p + e), sg n (s • p + -e), fun heq => ?_, ?_⟩
  · have hj' : D (n j) (s • p + -e) = 0 := by
      rw [← sg_zero, ← heq, sg_zero]; exact r2
    have h0 : (r + s) * D (n j) p = 0 := by
      have : (r + s) * D (n j) p = D (n j) (r • p + e) + D (n j) (s • p + -e) := by
        simp only [D_add, D_smul, D_neg]; ring
      rw [this, r2, hj', add_zero]
    have hrs : s = -r := by
      have := (mul_eq_zero.1 h0).resolve_right (hfp j hj); linarith
    have : s • p + -e = -(r • p + e) := by rw [hrs]; module
    rw [this, sg_neg] at heq
    obtain ⟨i, hi⟩ := hn.span _ ne1
    have h1 : sg n (r • p + e) i ≠ 0 := fun h => hi (sg_zero.1 h)
    exact neg_ne h1 (congrFun heq i).symm
  · ext v; simp only [mem_insert, mem_singleton]
    constructor
    · intro hv
      rw [mem_filter] at hv
      obtain ⟨hv, hle, va⟩ := hv
      obtain ⟨⟨x, hx, rfl⟩, i, i', hii, h1, h2⟩ := mem_verts.1 hv
      obtain ⟨k, hk, xk⟩ : ∃ k ∈ univ.erase a, D (n k) x = 0 := by
        by_cases hia : i = a
        · exact ⟨i', mem_erase.2 ⟨fun h => hii (hia.trans h.symm), mem_univ _⟩, sg_zero.1 h2⟩
        · exact ⟨i, mem_erase.2 ⟨hia, mem_univ _⟩, sg_zero.1 h1⟩
      have hw : ∀ j ∈ univ.erase a, 0 ≤ D (n j) p * D (n j) x := fun j hj => mul_of_sg fun h => by
        rw [hle j h, hp j (ne_of_mem_erase hj)]
      obtain ⟨β, γ, hxe⟩ := in_plane (hn.ne a) hpa (sg_zero.1 va) hea hind
      rcases lt_trichotomy γ 0 with hγ | hγ | hγ
      · right
        have hγ' : 0 < -γ := by linarith
        have hx' : x = (-γ) • ((β / -γ) • p + -e) := by
          rw [hxe, smul_add, smul_smul, mul_div_cancel₀ _ hγ'.ne']; module
        have hh := s3 (β / -γ) (fun j hj => by
          have := hw j hj
          rw [hx', D_smul, mul_left_comm] at this
          exact (mul_nonneg_iff_of_pos_left hγ').1 this) ⟨k, hk, by
            rw [hx', D_smul] at xk; exact (mul_eq_zero.1 xk).resolve_left hγ'.ne'⟩
        rw [hx', sg_smul n hγ', hh]
      · exfalso
        rw [hγ, zero_smul, add_zero] at hxe
        rw [hxe, D_smul] at xk
        have := (mul_eq_zero.1 xk).resolve_right (hfp k hk)
        exact hx (by rw [hxe, this, zero_smul])
      · left
        have hx' : x = γ • ((β / γ) • p + e) := by
          rw [hxe, smul_add, smul_smul, mul_div_cancel₀ _ hγ.ne']
        have hh := r3 (β / γ) (fun j hj => by
          have := hw j hj
          rw [hx', D_smul, mul_left_comm] at this
          exact (mul_nonneg_iff_of_pos_left hγ).1 this) ⟨k, hk, by
            rw [hx', D_smul] at xk; exact (mul_eq_zero.1 xk).resolve_left hγ.ne'⟩
        rw [hx', sg_smul n hγ, hh]
    · rintro (rfl | rfl)
      · exact mem _ ne1 (by rw [D_add, D_smul, hpa, hea]; ring) r1 ⟨j, hj, r2⟩
      · exact mem _ ne2 (by rw [D_add, D_smul, D_neg, hpa, hea]; ring) s1 ⟨k, hk, s2⟩

theorem sides_two (hn : Good n) {T : Sg L} (hT : T ∈ faces n) {v : Sg L} (hv : v ∈ verts n)
    (hle : Le v T) : (univ.filter fun a => flip a T ∈ faces n ∧ v a = 0).card = 2 := by
  obtain ⟨⟨p, hp⟩, hT0⟩ := mem_faces.1 hT
  obtain ⟨⟨x, hx, rfl⟩, i1, i2, h12, hi1, hi2⟩ := mem_verts.1 hv
  have hfp : ∀ i, D (n i) p ≠ 0 := fun i h => hT0 i (by rw [← hp]; exact sg_zero.2 h)
  set e := X x p with he
  have hxp : X x p ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := par_of_X hx h
    exact hfp i1 (by rw [hc, D_smul, sg_zero.1 hi1, mul_zero])
  have hep := D_self_pos hxp
  have hex : D e x = 0 := by rw [D_comm]; exact D_X_left _ _
  have hepp : D e p = 0 := by rw [D_comm]; exact D_X_right _ _
  set J := zer (sg n x) with hJ
  have hJn : J.Nonempty := ⟨i1, mem_zer.2 hi1⟩
  obtain ⟨r, r1, ⟨j, hj, r2⟩, r3⟩ := extreme n J hJn p e fun i _ => hfp i
  obtain ⟨s, s1, ⟨k, hk, s2⟩, s3⟩ := extreme n J hJn p (-e) fun i _ => hfp i
  -- a vector with nonzero component along `e` is on at most one of the planes through `x`
  have uni : ∀ y, D e y ≠ 0 → ∀ i ∈ J, ∀ i' ∈ J, D (n i) y = 0 → D (n i') y = 0 → i = i' := by
    intro y hy i hi i' hi' h1 h2
    by_contra hne
    obtain ⟨c, hc⟩ := par_of_two (hn.np i i' hne) hx (sg_zero.1 (mem_zer.1 hi))
      (sg_zero.1 (mem_zer.1 hi')) h1 h2
    exact hy (by rw [hc, D_smul, hex, mul_zero])
  have er : D e (r • p + e) ≠ 0 := by rw [D_add, D_smul, hepp, mul_zero, zero_add]; exact hep.ne'
  have es : D e (s • p + -e) ≠ 0 := by
    rw [D_add, D_smul, D_neg, hepp, mul_zero, zero_add]; exact neg_ne_zero.2 hep.ne'
  have mem : ∀ y, D e y ≠ 0 → ∀ j ∈ J, D (n j) y = 0 → (∀ i ∈ J, 0 ≤ D (n i) p * D (n i) y) →
      flip j T ∈ faces n ∧ sg n x j = 0 := by
    intro y hy j hj h0 h1
    refine ⟨?_, mem_zer.1 hj⟩
    obtain ⟨z, hz⟩ := compose n x y
    refine side_of_point hT hn (p := z) ?_ fun i hi => ?_
    · rw [← sg_zero, hz j, ite_eq_left (mem_zer.1 hj)]; exact sg_zero.2 h0
    · rw [hz i]
      split_ifs with h
      · rw [← hp]
        exact sg_of_mul (hfp i) (h1 i (mem_zer.2 h)) fun h' =>
          hi (uni y hy i (mem_zer.2 h) j hj (sg_zero.1 h') h0)
      · exact hle i h
  rw [card_eq_two]
  refine ⟨j, k, ?_, ?_⟩
  · rintro rfl
    have h0 : (r + s) * D (n j) p = 0 := by
      have : (r + s) * D (n j) p = D (n j) (r • p + e) + D (n j) (s • p + -e) := by
        simp only [D_add, D_smul, D_neg]; ring
      rw [this, r2, s2, add_zero]
    have hrs : s = -r := by
      have := (mul_eq_zero.1 h0).resolve_right (hfp j); linarith
    have hneg : s • p + -e = -(r • p + e) := by rw [hrs]; module
    have hz : ∀ i ∈ J, i = j := by
      intro i hi
      refine uni _ er i hi j hj ?_ r2
      have h1 := r1 i hi
      have h2 := s1 i hi
      rw [hneg, D_neg] at h2
      exact (mul_eq_zero.1 (le_antisymm (by linarith) h1)).resolve_left (hfp i)
    exact h12 ((hz i1 (mem_zer.2 hi1)).trans (hz i2 (mem_zer.2 hi2)).symm)
  · ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hc, hcx⟩
      obtain ⟨z, hza, hz⟩ := side_point hT hc
      have hdet : D p (X x e) ≠ 0 := by
        have : D p (X x e) = -D e e := by rw [he]; simp [D, X]; ring
        rw [this]; exact neg_ne_zero.2 hep.ne'
      have hcr := cramer p x e z
      obtain ⟨β, δ, γ, hzz⟩ : ∃ β δ γ : ℝ, z = β • p + δ • x + γ • e := by
        refine ⟨(D p (X x e))⁻¹ * D z (X x e), (D p (X x e))⁻¹ * D p (X z e),
          (D p (X x e))⁻¹ * D p (X x z), ?_⟩
        have := congrArg (fun y => (D p (X x e))⁻¹ • y) hcr
        simpa only [smul_smul, smul_add, inv_mul_cancel₀ hdet, one_smul] using this
      have hzJ : ∀ i ∈ J, D (n i) z = β * D (n i) p + γ * D (n i) e := by
        intro i hi
        rw [hzz]; simp only [D_add, D_smul, sg_zero.1 (mem_zer.1 hi)]; ring
      have hcJ : c ∈ J := mem_zer.2 hcx
      have hw : ∀ i ∈ J, 0 ≤ D (n i) p * D (n i) z := by
        intro i hi
        by_cases hic : i = c
        · subst hic; rw [hza, mul_zero]
        · exact mul_of_sg fun _ => by rw [hz i hic, hp]
      rcases lt_trichotomy γ 0 with hγ | hγ | hγ
      · right
        have hγ' : 0 < -γ := by linarith
        have hv' : ∀ i ∈ J, D (n i) z = (-γ) * D (n i) ((β / -γ) • p + -e) := by
          intro i hi
          rw [hzJ i hi, D_add, D_smul, D_neg, mul_add, ← mul_assoc, mul_div_cancel₀ _ hγ'.ne']; ring
        have h0 : D (n c) ((β / -γ) • p + -e) = 0 := by
          have := hv' c hcJ; rw [hza] at this
          exact (mul_eq_zero.1 this.symm).resolve_left hγ'.ne'
        have hh := s3 (β / -γ) (fun i hi => by
          have := hw i hi
          rw [hv' i hi, mul_left_comm] at this
          exact (mul_nonneg_iff_of_pos_left hγ').1 this) ⟨c, hcJ, h0⟩
        rw [hh] at h0
        exact uni _ es c hcJ k hk h0 s2
      · exfalso
        have hβ : β = 0 := by
          have := hzJ c hcJ
          rw [hza, hγ, zero_mul, add_zero] at this
          exact (mul_eq_zero.1 this.symm).resolve_right (hfp c)
        have : ∀ i ∈ J, i = c := by
          intro i hi; by_contra hic
          have h1 := hzJ i hi
          rw [hβ, hγ, zero_mul, zero_mul, add_zero] at h1
          exact hT0 i (by rw [← hz i hic]; exact sg_zero.2 h1)
        exact h12 ((this i1 (mem_zer.2 hi1)).trans (this i2 (mem_zer.2 hi2)).symm)
      · left
        have hv' : ∀ i ∈ J, D (n i) z = γ * D (n i) ((β / γ) • p + e) := by
          intro i hi; rw [hzJ i hi, D_add, D_smul]; field_simp
        have h0 : D (n c) ((β / γ) • p + e) = 0 := by
          have := hv' c hcJ; rw [hza] at this
          exact (mul_eq_zero.1 this.symm).resolve_left hγ.ne'
        have hh := r3 (β / γ) (fun i hi => by
          have := hw i hi
          rw [hv' i hi, mul_left_comm] at this
          exact (mul_nonneg_iff_of_pos_left hγ).1 this) ⟨c, hcJ, h0⟩
        rw [hh] at h0
        exact uni _ er c hcJ j hj h0 r2
    · rintro (rfl | rfl)
      · exact mem _ er c hj r2 r1
      · exact mem _ es c hk s2 s1

theorem face_side (hn : Good n) {T : Sg L} (hT : T ∈ faces n) : ∃ a, flip a T ∈ faces n := by
  obtain ⟨⟨p, hp⟩, hT0⟩ := mem_faces.1 hT
  have hfp : ∀ i, D (n i) p ≠ 0 := fun i h => hT0 i (by rw [← hp]; exact sg_zero.2 h)
  obtain ⟨i0, -⟩ := hn.span ![1, 0, 0] fun h => by simpa using congrFun h 0
  have hp0 : p ≠ 0 := by rintro rfl; exact hfp i0 (D_zero _)
  obtain ⟨e, he⟩ := exists_indep hp0
  obtain ⟨r, r1, ⟨j, -, r2⟩, -⟩ := extreme n univ ⟨i0, mem_univ _⟩ p e fun i _ => hfp i
  have ne1 : r • p + e ≠ 0 := fun h => by
    have := (indep he (a := r) (b := 1) (by rw [one_smul]; exact h)).2; norm_num at this
  have hle : Le (sg n (r • p + e)) T := fun i hi => by
    rw [← hp]; exact sg_of_mul (hfp i) (r1 i (mem_univ _)) hi
  by_cases h : ∃ i, i ≠ j ∧ D (n i) (r • p + e) = 0
  · obtain ⟨i, hij, hi⟩ := h
    have hv : sg n (r • p + e) ∈ verts n :=
      mem_verts.2 ⟨⟨_, ne1, rfl⟩, i, j, hij, sg_zero.2 hi, sg_zero.2 r2⟩
    have h2 := sides_two hn hT hv hle
    obtain ⟨a, ha⟩ := card_pos.1 (by rw [h2]; norm_num)
    exact ⟨a, (mem_filter.1 ha).2.1⟩
  · push Not at h
    exact ⟨j, side_of_point hT hn r2 fun i hi => hle i fun h' => h i hi (sg_zero.1 h')⟩

/-- On plane `a`, perpendicular to `x`: no other plane through `x` contains this vector. -/
theorem turn_ne (hn : Good n) {x : V3} (hx : x ≠ 0) {a i : L} (ha : D (n a) x = 0) (hia : i ≠ a)
    (hi : D (n i) x = 0) : D (n i) (X (n a) x) ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := par_of_two (hn.np i a hia) hx hi ha h (D_X_left _ _)
  exact X_self_cross (hn.ne a) hx ha (by rw [hc]; apply ext3 <;> simp [X] <;> ring)

theorem along_four (hn : Good n) {v : Sg L} (hv : v ∈ verts n) {a : L} (va : v a = 0) :
    ((faces n).filter fun T => Le v T ∧ flip a T ∈ faces n).card = 4 := by
  obtain ⟨⟨x, hx, rfl⟩, i1, i2, h12, hi1, hi2⟩ := mem_verts.1 hv
  have hxa := sg_zero.1 va
  set d := X (n a) x with hd
  have hda : D (n a) d = 0 := D_X_left _ _
  obtain ⟨b, hba, hb⟩ : ∃ b, b ≠ a ∧ sg n x b = 0 := by
    by_cases h : i1 = a
    · exact ⟨i2, fun h' => h12 (h.trans h'.symm), hi2⟩
    · exact ⟨i1, h, hi1⟩
  have hdi : ∀ i, i ≠ a → sg n x i = 0 → sg n d i ≠ 0 := fun i hi h h' =>
    turn_ne hn hx hxa hi (sg_zero.1 h) (sg_zero.1 h')
  let G : SignType × SignType → Sg L := fun q i =>
    if i = a then q.2 else if sg n x i = 0 then q.1 * sg n d i else sg n x i
  let S : Finset (SignType × SignType) := ({1, -1} : Finset SignType) ×ˢ ({1, -1} : Finset SignType)
  have hS : S.card = 4 := by decide
  have mS : ∀ q, q ∈ S ↔ q.1 ≠ 0 ∧ q.2 ≠ 0 := by decide
  have face : ∀ q ∈ S, G q ∈ faces n := by
    rintro ⟨s, t⟩ hq
    obtain ⟨h1, h2⟩ := (mS _).1 hq
    simp only at h1 h2
    have real : ∀ s : SignType, s ≠ 0 → ∀ y : V3, ∃ y', ∀ i, sg n y' i = s * sg n y i := by
      intro s hs y
      rcases eq_or_neg hs (show (1 : SignType) ≠ 0 by decide) with rfl | rfl
      · exact ⟨y, fun i => by rw [one_mul]⟩
      · exact ⟨-y, fun i => by rw [sg_neg]; simp⟩
    obtain ⟨d', hd'⟩ := real s h1 d
    obtain ⟨m, hm⟩ := real t h2 (n a)
    obtain ⟨z, hz⟩ := compose n x d'
    obtain ⟨y, hy⟩ := compose n z m
    have hza : sg n z a = 0 := by rw [hz, ite_eq_left va, hd', sg_zero.2 hda, mul_zero]
    have hya : ∀ i, sg n y i = G (s, t) i := by
      intro i; simp only [G]
      by_cases hi : i = a
      · subst hi
        rw [ite_eq_left rfl, hy, ite_eq_left hza, hm,
          show sg n (n i) i = 1 from sign_pos (D_self_pos (hn.ne i)), mul_one]
      · rw [ite_eq_right hi]
        have : sg n z i ≠ 0 := by
          rw [hz]; split_ifs with h
          · rw [hd']; exact mul_ne_zero h1 (hdi i hi h)
          · exact h
        rw [hy, ite_eq_right this, hz, hd']
    refine mem_faces.2 ⟨⟨y, funext hya⟩, fun i => ?_⟩
    simp only [G]; split_ifs with h3 h4
    · exact h2
    · exact mul_ne_zero h1 (hdi i h3 h4)
    · exact h4
  have hfl : ∀ q, flip a (G q) = G (q.1, -q.2) := by
    intro q; ext i
    by_cases hi : i = a
    · subst hi; rw [flip_same]; simp [G]
    · rw [flip_ne hi]; simp [G, hi]
  have hinj : Set.InjOn G S := by
    rintro ⟨s, t⟩ - ⟨s', t'⟩ - h
    have h1 := congrFun h a
    have h2 := congrFun h b
    simp only [G, ite_true, ite_eq_right hba, ite_eq_left hb] at h1 h2
    rw [h1, mul_right_cancel₀ (hdi b hba hb) h2]
  rw [← hS, ← card_image_of_injOn hinj]
  congr 1; ext T; simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hT, hle, hfT⟩
    obtain ⟨z, hza, hz⟩ := side_point hT hfT
    have hT0 := (mem_faces.1 hT).2
    obtain ⟨α, γ, hzz⟩ := in_plane (hn.ne a) hxa hza hda (X_self_cross (hn.ne a) hx hxa)
    have hzi : ∀ i, sg n x i = 0 → sg n z i = SignType.sign γ * sg n d i := by
      intro i hi
      simp only [sg]; rw [hzz, D_add, D_smul, D_smul, sg_zero.1 hi, mul_zero, zero_add, sign_mul]
    have hγ : SignType.sign γ ≠ 0 := fun h => by
      have := hzi b hb
      rw [h, zero_mul, hz b hba] at this; exact hT0 b this
    refine ⟨(SignType.sign γ, T a), (mS _).2 ⟨hγ, hT0 a⟩, ?_⟩
    ext i; simp only [G]; split_ifs with h1 h2
    · rw [h1]
    · rw [← hzi i h2, hz i h1]
    · exact hle i h2
  · rintro ⟨q, hq, rfl⟩
    refine ⟨face q hq, fun i hi => ?_, ?_⟩
    · have : i ≠ a := by rintro rfl; exact hi va
      simp [G, this, hi]
    · rw [hfl]
      refine face _ ((mS _).2 ⟨((mS _).1 hq).1, ?_⟩)
      have := ((mS _).1 hq).2
      simpa using this

theorem vert_unique (hn : Good n) {v w : Sg L} (hv : v ∈ verts n) (hw : w ∈ verts n) {i j : L}
    (hij : i ≠ j) (vi : v i = 0) (vj : v j = 0) (wi : w i = 0) (wj : w j = 0) :
    w = v ∨ w = -v := by
  obtain ⟨⟨x, hx, rfl⟩, -⟩ := mem_verts.1 hv
  obtain ⟨⟨y, hy, rfl⟩, -⟩ := mem_verts.1 hw
  obtain ⟨c, rfl⟩ := par_of_two (hn.np i j hij) hx (sg_zero.1 vi) (sg_zero.1 vj) (sg_zero.1 wi)
    (sg_zero.1 wj)
  rcases lt_trichotomy c 0 with h | h | h
  · right
    rw [← sg_neg, ← sg_smul n (neg_pos.2 h) (-x)]; congr 1; module
  · exact absurd (by rw [h, zero_smul]) hy
  · exact Or.inl (sg_smul n h x)

theorem vert_order (hn : Good n) {u v w : Sg L} (hu : u ∈ verts n) (hv : v ∈ verts n)
    (hw : w ∈ verts n) {b c a d : L} (ub : u b = 0) (vb : v b = 0) (wb : w b = 0) (uc : u c = 0)
    (vwc : v c = w c) (vc : v c ≠ 0) (va : v a = 0) (wd : w d = 0) (ua : u a ≠ 0) (ud : u d ≠ 0)
    (wa : w a = -u a) : v d ≠ -u d := by
  obtain ⟨⟨x, hx, rfl⟩, -⟩ := mem_verts.1 hu
  obtain ⟨⟨y, hy, rfl⟩, -⟩ := mem_verts.1 hv
  obtain ⟨⟨z, hz, rfl⟩, -⟩ := mem_verts.1 hw
  have hind : X x z ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := par_of_X hx h
    exact vc (by rw [vwc, sg_zero, hk, D_smul, sg_zero.1 uc, mul_zero])
  obtain ⟨α, β, h⟩ := in_plane (hn.ne b) (sg_zero.1 ub) (sg_zero.1 vb) (sg_zero.1 wb) hind
  have e1 : sg n y c = SignType.sign β * sg n z c := by
    simp only [sg]; rw [h, D_add, D_smul, D_smul, sg_zero.1 uc, mul_zero, zero_add, sign_mul]
  have hβ : SignType.sign β = 1 := by
    rw [vwc] at e1
    have hz0 : sg n z c ≠ 0 := by rw [← vwc]; exact vc
    exact mul_right_cancel₀ hz0 (by rw [one_mul]; exact e1.symm)
  have e2 : D (n a) x * α = -(β * D (n a) z) := by
    have := sg_zero.1 va
    rw [h, D_add, D_smul, D_smul] at this; linarith
  have hα : SignType.sign α = 1 := by
    have h1 := congrArg SignType.sign e2
    rw [sign_mul, Left.sign_neg, sign_mul, hβ, one_mul] at h1
    change sg n x a * _ = -sg n z a at h1
    rw [wa, neg_neg] at h1
    exact mul_left_cancel₀ ua (by rw [mul_one]; exact h1)
  have e3 : sg n y d = sg n x d := by
    simp only [sg]; rw [h, D_add, D_smul, D_smul, sg_zero.1 wd, mul_zero, add_zero, sign_mul, hα,
      one_mul]
  rw [e3]; exact (neg_ne ud).symm

end SeventyTwo
