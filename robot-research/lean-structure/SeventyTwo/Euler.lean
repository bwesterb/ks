import SeventyTwo.Geometry

/-!
# The number of faces

Only one direction of Euler's formula is needed: at least `2 + Σ (m v - 1)` faces, the sum over
the vertices, `m v` the number of lines through `v`.  Proof by adding the lines one by one: a new
line cuts at least as many faces as it has vertices.
-/

open Finset
namespace SeventyTwo
variable {L : Type*} [Fintype L] [DecidableEq L] {n : L → V3}

/-- Keep the signs at `S`. -/
def cut (S : Finset L) (σ : Sg L) : Sg L := fun i => if i ∈ S then σ i else 0

open Classical in
/-- The faces of the arrangement of the lines in `S`. -/
noncomputable def FS (n : L → V3) (S : Finset L) : Finset (Sg L) :=
  univ.filter fun σ => ∃ x, (∀ i ∈ S, sg n x i ≠ 0) ∧ cut S (sg n x) = σ

theorem mem_FS {S : Finset L} {σ : Sg L} :
    σ ∈ FS n S ↔ ∃ x, (∀ i ∈ S, sg n x i ≠ 0) ∧ cut S (sg n x) = σ := by simp [FS]

/-- The vertices on line `a` that lie on a line of `S`. -/
noncomputable def onl (n : L → V3) (a : L) (S : Finset L) : Finset (Sg L) :=
  (verts n).filter fun v => v a = 0 ∧ ∃ i ∈ S, v i = 0

theorem cut_cut {a : L} {S : Finset L} (σ : Sg L) : cut S (cut (insert a S) σ) = cut S σ := by
  ext i; by_cases h : i ∈ S <;> simp [cut, h]

theorem cut_add (hn : Good n) {a : L} {S : Finset L} (ha : a ∉ S) :
    (FS n S).card + (onl n a S).card ≤ (FS n (insert a S)).card := by
  classical
  set P := (FS n (insert a S)).filter fun σ => σ a = 1 with hP
  set N := (FS n (insert a S)).filter fun σ => ¬σ a = 1 with hN
  have hpn : P.card + N.card = (FS n (insert a S)).card := card_filter_add_card_filter_not _
  have hval : ∀ σ ∈ FS n (insert a S), σ a ≠ 0 := by
    intro σ hσ
    obtain ⟨x, hx, rfl⟩ := mem_FS.1 hσ
    simpa [cut] using hx a (mem_insert_self _ _)
  have hag : ∀ σ ∈ FS n (insert a S), ∀ τ ∈ FS n (insert a S), σ a = τ a → cut S σ = cut S τ →
      σ = τ := by
    intro σ hσ τ hτ h1 h2
    obtain ⟨x, hx, rfl⟩ := mem_FS.1 hσ
    obtain ⟨y, hy, rfl⟩ := mem_FS.1 hτ
    ext i
    by_cases hi : i = a
    · rw [hi]; exact h1
    · by_cases hS : i ∈ S
      · have := congrFun h2 i; simpa [cut, hS] using this
      · simp [cut, hi, hS]
  have iP : Set.InjOn (cut S) P := fun σ hσ τ hτ h => by
    have h1 := mem_filter.1 hσ; have h2 := mem_filter.1 hτ
    exact hag σ h1.1 τ h2.1 (h1.2.trans h2.2.symm) h
  have iN : Set.InjOn (cut S) N := fun σ hσ τ hτ h => by
    have h1 := mem_filter.1 hσ; have h2 := mem_filter.1 hτ
    refine hag σ h1.1 τ h2.1 ?_ h
    have g : ∀ s t : SignType, s ≠ 0 → t ≠ 0 → s ≠ 1 → t ≠ 1 → s = t := by decide
    exact g _ _ (hval σ h1.1) (hval τ h2.1) h1.2 h2.2
  -- from a point that avoids `S`, on both sides of `a` if it lies on `a`
  have both : ∀ z, (∀ i ∈ S, sg n z i ≠ 0) → sg n z a = 0 →
      cut S (sg n z) ∈ P.image (cut S) ∧ cut S (sg n z) ∈ N.image (cut S) := by
    intro z hz hza
    have hpos : sg n (n a) a = 1 := sign_pos (D_self_pos (hn.ne a))
    have aux : ∀ m, sg n m a ≠ 0 → ∃ σ ∈ FS n (insert a S), σ a = sg n m a ∧
        cut S σ = cut S (sg n z) := by
      intro m hm
      obtain ⟨y, hy⟩ := compose n z m
      refine ⟨cut (insert a S) (sg n y), mem_FS.2 ⟨y, fun i hi => ?_, rfl⟩, ?_, ?_⟩
      · rcases mem_insert.1 hi with rfl | hi
        · rw [hy, ite_eq_left hza]; exact hm
        · rw [hy, ite_eq_right (hz i hi)]; exact hz i hi
      · simp [cut, hy, hza]
      · rw [cut_cut]; ext i
        by_cases hi : i ∈ S
        · simp [cut, hi, hy, hz i hi]
        · simp [cut, hi]
    obtain ⟨σ, h1, h2, h3⟩ := aux (n a) (by rw [hpos]; decide)
    obtain ⟨τ, g1, g2, g3⟩ := aux (-n a) (by rw [sg_neg, Pi.neg_apply, hpos]; decide)
    refine ⟨mem_image.2 ⟨σ, mem_filter.2 ⟨h1, h2.trans hpos⟩, h3⟩,
      mem_image.2 ⟨τ, mem_filter.2 ⟨g1, ?_⟩, g3⟩⟩
    rw [g2, sg_neg, Pi.neg_apply, hpos]; decide
  have hU : FS n S ⊆ P.image (cut S) ∪ N.image (cut S) := by
    intro σ hσ
    obtain ⟨x, hx, rfl⟩ := mem_FS.1 hσ
    by_cases h0 : sg n x a = 0
    · exact mem_union_left _ (both x hx h0).1
    · have hm : cut (insert a S) (sg n x) ∈ FS n (insert a S) := mem_FS.2 ⟨x, fun i hi => by
        rcases mem_insert.1 hi with rfl | hi
        · exact h0
        · exact hx i hi, rfl⟩
      by_cases h1 : cut (insert a S) (sg n x) a = 1
      · exact mem_union_left _ (mem_image.2 ⟨_, mem_filter.2 ⟨hm, h1⟩, cut_cut _⟩)
      · exact mem_union_right _ (mem_image.2 ⟨_, mem_filter.2 ⟨hm, h1⟩, cut_cut _⟩)
  have ex : ∀ v ∈ onl n a S, ∃ x, x ≠ 0 ∧ sg n x = v := fun v hv =>
    (mem_verts.1 (mem_filter.1 hv).1).1
  choose! p hp0 hp using ex
  have ex2 : ∀ v : Sg L, ∃ z, ∀ i, sg n z i = if sg n (p v) i = 0 then sg n (X (n a) (p v)) i else
      sg n (p v) i := fun v => compose n (p v) (X (n a) (p v))
  choose g hg using ex2
  have hpa : ∀ v ∈ onl n a S, D (n a) (p v) = 0 := fun v hv => by
    rw [← sg_zero, hp v hv]; exact (mem_filter.1 hv).2.1
  have gnz : ∀ v ∈ onl n a S, ∀ i ∈ S, sg n (g v) i ≠ 0 := by
    intro v hv i hi
    rw [hg]; split_ifs with h
    · rw [Ne, sg_zero]
      exact turn_ne hn (hp0 v hv) (hpa v hv) (by rintro rfl; exact ha hi) (sg_zero.1 h)
    · exact h
  have hI : (onl n a S).image (fun v => cut S (sg n (g v))) ⊆
      P.image (cut S) ∩ N.image (cut S) := by
    intro σ hσ
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hσ
    have h0 : sg n (g v) a = 0 := by
      rw [hg, ite_eq_left (sg_zero.2 (hpa v hv)), sg_zero]; exact D_X_left _ _
    exact mem_inter.2 (both (g v) (gnz v hv) h0)
  have hinj : Set.InjOn (fun v => cut S (sg n (g v))) (onl n a S) := by
    intro v hv w hw h
    have hs : ∀ i ∈ S, sg n (g v) i = sg n (g w) i := fun i hi => by
      have := congrFun h i; simpa [cut, hi] using this
    obtain ⟨-, -, j, hj, vj⟩ := mem_filter.1 hv
    obtain ⟨-, -, i, hi, wi⟩ := mem_filter.1 hw
    have hja : j ≠ a := by rintro rfl; exact ha hj
    have hia : i ≠ a := by rintro rfl; exact ha hi
    have wi' : D (n i) (p w) = 0 := by rw [← sg_zero, hp w hw]; exact wi
    have vj' : D (n j) (p v) = 0 := by rw [← sg_zero, hp v hv]; exact vj
    have hsi := hs i hi
    have hsj := hs j hj
    rw [hg, hg, ite_eq_left (sg_zero.2 wi')] at hsi
    rw [hg, hg, ite_eq_left (sg_zero.2 vj')] at hsj
    have ti := turn_ne hn (hp0 w hw) (hpa w hw) hia wi'
    have tj := turn_ne hn (hp0 v hv) (hpa v hv) hja vj'
    obtain ⟨α, β, he⟩ := in_plane (hn.ne a) (hpa w hw) (hpa v hv) (D_X_left _ _)
      (X_self_cross (hn.ne a) (hp0 w hw) (hpa w hw))
    have hNp := D_self_pos (hn.ne a)
    rcases lt_trichotomy β 0 with hβ | hβ | hβ
    · exfalso
      have h1 : D (n i) (p v) = β * D (n i) (X (n a) (p w)) := by
        rw [he, D_add, D_smul, D_smul, wi', mul_zero, zero_add]
      have h2 : D (n i) (p v) ≠ 0 := by rw [h1]; exact mul_ne_zero hβ.ne ti
      rw [ite_eq_right (fun h => h2 (sg_zero.1 h))] at hsi
      have h3 : sg n (p v) i = -sg n (X (n a) (p w)) i := by
        simp only [sg]; rw [h1, sign_mul, sign_neg hβ, neg_one_mul]
      exact neg_ne (fun h => ti (sg_zero.1 h)) (h3.symm.trans hsi)
    · rw [hβ, zero_smul, add_zero] at he
      rcases lt_trichotomy α 0 with hα | hα | hα
      · exfalso
        have h1 : D (n i) (p v) = 0 := by rw [he, D_smul, wi', mul_zero]
        rw [ite_eq_left (sg_zero.2 h1)] at hsi
        have h2 : X (n a) (p v) = -((-α) • X (n a) (p w)) := by
          rw [he]; apply ext3 <;> simp [X] <;> ring
        rw [h2, sg_neg, sg_smul n (neg_pos.2 hα)] at hsi
        exact neg_ne (fun h => ti (sg_zero.1 h)) hsi
      · exact absurd (by rw [he, hα, zero_smul]) (hp0 v hv)
      · rw [← hp v hv, ← hp w hw, he, sg_smul n hα]
    · exfalso
      have h1 : α * D (n j) (p w) + β * D (n j) (X (n a) (p w)) = 0 := by
        rw [← D_smul, ← D_smul, ← D_add, ← he]; exact vj'
      have h2 : X (n a) (p v) = α • X (n a) (p w) + (-(β * D (n a) (n a))) • p w := by
        have : X (n a) (X (n a) (p w)) = (D (n a) (p w)) • n a + (-D (n a) (n a)) • p w := by
          apply ext3 <;> simp [X, D] <;> ring
        rw [hpa w hw, zero_smul, zero_add] at this
        have h3 : X (n a) (p v) = α • X (n a) (p w) + β • X (n a) (X (n a) (p w)) := by
          rw [he]; apply ext3 <;> simp [X] <;> ring
        rw [h3, this]; module
      have h3 : β * D (n j) (X (n a) (p v)) =
          -((α ^ 2 + β ^ 2 * D (n a) (n a)) * D (n j) (p w)) := by
        rw [h2, D_add, D_smul, D_smul]; linear_combination α * h1
      have hc : 0 < α ^ 2 + β ^ 2 * D (n a) (n a) := by positivity
      have h4 : D (n j) (p w) ≠ 0 := by
        intro h; rw [h, mul_zero, neg_zero] at h3
        exact tj ((mul_eq_zero.1 h3).resolve_left hβ.ne')
      rw [ite_eq_right (fun h => h4 (sg_zero.1 h))] at hsj
      have h5 := congrArg SignType.sign h3
      rw [sign_mul, sign_pos hβ, one_mul, Left.sign_neg, sign_mul, sign_pos hc, one_mul] at h5
      change sg n _ j = -sg n _ j at h5
      rw [h5] at hsj
      exact neg_ne (fun h => h4 (sg_zero.1 h)) hsj
  have c1 := card_le_card hU
  have c2 := card_le_card hI
  rw [card_image_of_injOn hinj] at c2
  have c3 := card_union_add_card_inter (P.image (cut S)) (N.image (cut S))
  rw [card_image_of_injOn iP, card_image_of_injOn iN] at c3
  omega

theorem FS_euler (hn : Good n) {S : Finset L} (hS : S.Nonempty) :
    2 + ∑ v ∈ verts n, ((zer v ∩ S).card - 1) ≤ (FS n S).card := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    have h0 : ∑ v ∈ verts n, ((zer v ∩ {a}).card - 1) = 0 := by
      refine sum_eq_zero fun v _ => ?_
      have := card_le_card (inter_subset_right (s₁ := zer v) (s₂ := {a}))
      rw [card_singleton] at this; omega
    rw [h0]
    have hpos : sg n (n a) a = 1 := sign_pos (D_self_pos (hn.ne a))
    have : ({cut {a} (sg n (n a)), cut {a} (sg n (-n a))} : Finset (Sg L)) ⊆ FS n {a} := by
      intro σ hσ
      rw [mem_insert, mem_singleton] at hσ
      rcases hσ with rfl | rfl
      · exact mem_FS.2 ⟨_, by simp [hpos], rfl⟩
      · exact mem_FS.2 ⟨_, by simp [sg_neg, hpos], rfl⟩
    refine le_trans ?_ (card_le_card this)
    rw [card_pair]
    intro h
    have := congrFun h a
    simp only [cut, mem_singleton, ite_true, sg_neg, Pi.neg_apply, hpos] at this
    exact absurd this (by decide)
  | cons a S ha hS ih =>
    rw [cons_eq_insert]
    have h := cut_add hn ha
    have h1 : ∑ v ∈ verts n, ((zer v ∩ insert a S).card - 1) =
        ∑ v ∈ verts n, ((zer v ∩ S).card - 1) + (onl n a S).card := by
      rw [onl, card_filter, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : v a = 0
      · rw [inter_insert_of_mem (mem_zer.2 hv), card_insert_of_notMem (by simp [ha])]
        by_cases hi : ∃ i ∈ S, v i = 0
        · obtain ⟨i, hi, vi⟩ := id hi
          have : 0 < (zer v ∩ S).card := card_pos.2 ⟨i, mem_inter.2 ⟨mem_zer.2 vi, hi⟩⟩
          rw [ite_eq_left ⟨hv, i, hi, vi⟩]; omega
        · have : (zer v ∩ S).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro i hh; rw [mem_inter, mem_zer] at hh; exact hi ⟨i, hh.2, hh.1⟩
          rw [ite_eq_right (fun h => hi h.2)]; omega
      · rw [inter_insert_of_notMem (by rwa [mem_zer]), ite_eq_right (fun h => hv h.1), add_zero]
    rw [h1]; omega

/-- All facts of `Arr` hold for the planes perpendicular to spanning, pairwise independent
vectors. -/
noncomputable def arr (hn : Good n) : Arr L where
  F := faces n
  V := verts n
  F_ne T hT := (mem_faces.1 hT).2
  F_side T hT := face_side hn hT
  V_neg v hv := by
    obtain ⟨⟨x, hx, rfl⟩, i, j, hij, hi, hj⟩ := mem_verts.1 hv
    exact mem_verts.2 ⟨⟨-x, neg_ne_zero.2 hx, sg_neg n x⟩, i, j, hij, by simp [hi], by simp [hj]⟩
  V_two v hv := by
    obtain ⟨-, i, j, hij, hi, hj⟩ := mem_verts.1 hv
    rw [← card_pair hij]
    refine card_le_card fun k hk => ?_
    rw [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact mem_zer.2 hi
    · exact mem_zer.2 hj
  V_ne v hv := by
    obtain ⟨⟨x, hx, rfl⟩, -⟩ := mem_verts.1 hv
    obtain ⟨i, hi⟩ := hn.span x hx
    exact ⟨i, fun h => hi (sg_zero.1 h)⟩
  V_unique v hv w hw i j hij vi vj wi wj := vert_unique hn hv hw hij vi vj wi wj
  V_exists i j hij := ⟨sg n (X (n i) (n j)), mem_verts.2 ⟨⟨_, hn.np i j hij, rfl⟩, i, j, hij,
    sg_zero.2 (D_X_left _ _), sg_zero.2 (D_X_right _ _)⟩, sg_zero.2 (D_X_left _ _),
    sg_zero.2 (D_X_right _ _)⟩
  sides_at T hT v hv hle := sides_two hn hT hv hle
  ends_of T hT a ha := ends_two hn hT ha
  along v hv a va := along_four hn hv va
  order u hu v hv w hw b c a d := vert_order hn hu hv hw
  euler := by
    obtain ⟨i, -⟩ := hn.span ![1, 0, 0] fun h => by simpa using congrFun h 0
    have h := FS_euler hn ⟨i, mem_univ i⟩
    have e : FS n univ = faces n := by
      ext T; rw [mem_FS, mem_faces]
      have hc : ∀ x, cut univ (sg n x) = sg n x := fun x => by ext i; simp [cut]
      constructor
      · rintro ⟨x, hx, rfl⟩; rw [hc]; exact ⟨⟨x, rfl⟩, fun i => hx i (mem_univ i)⟩
      · rintro ⟨⟨x, rfl⟩, h⟩; exact ⟨x, fun i _ => h i, hc x⟩
    simpa [e] using h

end SeventyTwo
