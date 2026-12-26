import Ring.Main
import Tight.Count
import Tight.Statement

/-! Rule 1': in a graph that is embedded and has no colouring, a vertex in at most two
triangles leaves at least five triangles when its neighbours are removed.
The frame lemma (the octant colouring, with one axis along the vertex) is proved here in
the form that is needed, so nothing is assumed. -/

open Matrix Classical

noncomputable section

namespace Ring

/-! ### Real arithmetic -/

theorem prod_contra {α β α' β' : ℝ} (h : 0 < (α * β) * (α' * β'))
    (h0 : α * α' + β * β' = 0) : False := by
  have : (α * α') * (β * β') = -(β * β') ^ 2 := by linear_combination (β * β') * h0
  nlinarith [sq_nonneg (β * β')]

theorem no_orth_mixed {α β α' β' : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hne : α ≠ 0 ∨ β ≠ 0)
    (h : 0 < α' * β') (h0 : α * α' + β * β' = 0) : False := by
  have e : α * α' ^ 2 + β * (α' * β') = 0 := by linear_combination α' * h0
  have t1 : 0 ≤ α * α' ^ 2 := mul_nonneg ha (sq_nonneg _)
  have t2 : 0 ≤ β * (α' * β') := mul_nonneg hb h.le
  have e1 : α * α' ^ 2 = 0 := by linarith
  have e2 : β * (α' * β') = 0 := by linarith
  have hα' : α' ≠ 0 := fun h' => by rw [h', zero_mul] at h; exact lt_irrefl _ h
  have b0 : β = 0 := by
    rcases mul_eq_zero.mp e2 with h' | h'
    · exact h'
    · exact absurd h' h.ne'
  have a0 : α = 0 := by
    rcases mul_eq_zero.mp e1 with h' | h'
    · exact h'
    · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h') hα'
  rcases hne with h' | h'
  · exact h' a0
  · exact h' b0

theorem two_arrows {α β p q p' q' : ℝ} (h0 : α ≠ 0 ∨ β ≠ 0) (hab : α * β ≤ 0)
    (h1 : p * α + q * β = 0) (h2 : p' * α + q' * β = 0) (h3 : p * p' + q * q' < 0) :
    (0 ≤ p ∧ 0 ≤ q) ∨ (0 ≤ p' ∧ 0 ≤ q') := by
  by_cases ha : α = 0
  · have hb : β ≠ 0 := by tauto
    rw [ha] at h1 h2
    have q0 : q = 0 := by
      rcases mul_eq_zero.mp (by linarith : q * β = 0) with h | h
      · exact h
      · exact absurd h hb
    have q0' : q' = 0 := by
      rcases mul_eq_zero.mp (by linarith : q' * β = 0) with h | h
      · exact h
      · exact absurd h hb
    rw [q0, q0'] at h3 ⊢
    have : p * p' < 0 := by linarith
    rcases mul_neg_iff.mp this with ⟨h, _⟩ | ⟨_, h⟩
    · exact Or.inl ⟨h.le, le_refl _⟩
    · exact Or.inr ⟨h.le, le_refl _⟩
  by_cases hb : β = 0
  · rw [hb] at h1 h2
    have p0 : p = 0 := by
      rcases mul_eq_zero.mp (by linarith : p * α = 0) with h | h
      · exact h
      · exact absurd h ha
    have p0' : p' = 0 := by
      rcases mul_eq_zero.mp (by linarith : p' * α = 0) with h | h
      · exact h
      · exact absurd h ha
    rw [p0, p0'] at h3 ⊢
    have : q * q' < 0 := by linarith
    rcases mul_neg_iff.mp this with ⟨h, _⟩ | ⟨_, h⟩
    · exact Or.inl ⟨le_refl _, h.le⟩
    · exact Or.inr ⟨le_refl _, h.le⟩
  -- both coordinates of the ray in the plane are nonzero, of opposite signs
  have hab' : α * β < 0 := lt_of_le_of_ne hab (mul_ne_zero ha hb)
  have hc : 0 < -β / α := by
    have : -β / α = -(α * β) / (α * α) := by field_simp
    rw [this]; exact div_pos (by linarith) (mul_self_pos.mpr ha)
  have ep : p = (-β / α) * q := by field_simp; linarith
  have ep' : p' = (-β / α) * q' := by field_simp; linarith
  have : ((-β / α) ^ 2 + 1) * (q * q') < 0 := by rw [ep, ep'] at h3; nlinarith
  have hqq : q * q' < 0 := by
    by_contra hc'
    push Not at hc'
    have : 0 ≤ ((-β / α) ^ 2 + 1) * (q * q') := mul_nonneg (by positivity) hc'
    linarith
  rcases mul_neg_iff.mp hqq with ⟨h, _⟩ | ⟨_, h⟩
  · exact Or.inl ⟨by rw [ep]; exact (mul_pos hc h).le, h.le⟩
  · exact Or.inr ⟨by rw [ep']; exact (mul_pos hc h).le, h.le⟩

/-! ### Plane geometry -/

theorem pd_zero_coords {z w d : P2} (h : pd z w = 0) :
    pd z d * pd w d + pd z (J d) * pd w (J d) = 0 := by
  rw [← pd2, h, zero_mul]

theorem three_orth {z y y' : P2} (hz : z ≠ 0) (hy : y ≠ 0) (hy' : y' ≠ 0)
    (h1 : pd z y = 0) (h2 : pd z y' = 0) (h3 : pd y y' = 0) : False := by
  have e := pd_zero_coords (d := z) h3
  rw [pd_comm] at h1 h2
  rw [h1, h2] at e
  simp only [zero_mul, zero_add] at e
  rcases mul_eq_zero.mp e with h | h
  · rcases coords_ne hy hz with h' | h'
    · exact h' h1
    · exact h' h
  · rcases coords_ne hy' hz with h' | h'
    · exact h' h2
    · exact h' h

theorem onCross_symm {z d : P2} (h : OnCross z d) : OnCross d z := onCross_Jq 0 z d h

theorem onCross_of_orth {z w d : P2} (hz : z ≠ 0) (hd : d ≠ 0) (h0 : pd z w = 0)
    (h : OnCross z d) : OnCross w d := by
  have e := pd_zero_coords (d := d) h0
  rcases h with h | h
  · rw [h, zero_mul, zero_add] at e
    rcases mul_eq_zero.mp e with h' | h'
    · rcases coords_ne hz hd with g | g
      · exact absurd h g
      · exact absurd h' g
    · exact Or.inr h'
  · rw [h, zero_mul, add_zero] at e
    rcases mul_eq_zero.mp e with h' | h'
    · rcases coords_ne hz hd with g | g
      · exact absurd h' g
      · exact absurd h g
    · exact Or.inl h'

/-! ### The colouring of a quarter -/

/-- The vertices of a triple. -/
def vtx (t : ℕ × ℕ × ℕ) (i : Fin 3) : ℕ := ![t.1, t.2.1, t.2.2] i

section
variable {F : Frame} {x : ℕ → V} {G : Graph} {r : ℕ}

theorem mem_triangles {t : ℕ × ℕ × ℕ} (h : t ∈ G.triangles) :
    t.1 < G.n ∧ t.2.1 < G.n ∧ t.2.2 < G.n ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2 := by
  simp only [Graph.triangles, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
  tauto

theorem vtx_lt {t : ℕ × ℕ × ℕ} (h : t ∈ G.triangles) (i : Fin 3) : vtx t i < G.n := by
  obtain ⟨a, b, c, _⟩ := mem_triangles h
  fin_cases i
  · exact a
  · exact b
  · exact c

theorem tri_orth (hx : IsEmbedding G x) {t : ℕ × ℕ × ℕ} (h : t ∈ G.triangles) (i j : Fin 3)
    (hij : i ≠ j) : x (vtx t i) ⬝ᵥ x (vtx t j) = 0 := by
  obtain ⟨_, _, _, _, _, a, b, c⟩ := mem_triangles h
  have a' := orth_of_adj hx a
  have b' := orth_of_adj hx b
  have c' := orth_of_adj hx c
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact a' | exact b' | exact c'
    | exact (dotProduct_comm _ _).trans a'
    | exact (dotProduct_comm _ _).trans b'
    | exact (dotProduct_comm _ _).trans c'

theorem tri_ne {t : ℕ × ℕ × ℕ} (h : t ∈ G.triangles) (i j : Fin 3) (hij : i ≠ j) :
    vtx t i ≠ vtx t j := by
  obtain ⟨_, _, _, a, b, _⟩ := mem_triangles h
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (show t.1 ≠ t.2.1; omega) | (show t.1 ≠ t.2.2; omega) | (show t.2.1 ≠ t.1; omega)
    | (show t.2.1 ≠ t.2.2; omega) | (show t.2.2 ≠ t.1; omega) | (show t.2.2 ≠ t.2.1; omega)

theorem arrow_pd (F : Frame) (x : ℕ → V) {u v : ℕ} (ho : x u ⬝ᵥ x v = 0) :
    pd (arrow F x u) (arrow F x v) = -((x u ⬝ᵥ F.r) * (x v ⬝ᵥ F.r)) ^ 2 := by
  unfold arrow
  rw [F.pd_c]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ho]; ring

theorem arrow_pd_neg (F : Frame) (x : ℕ → V) {u v : ℕ} (ho : x u ⬝ᵥ x v = 0)
    (h1 : x u ⬝ᵥ F.r ≠ 0) (h2 : x v ⬝ᵥ F.r ≠ 0) : pd (arrow F x u) (arrow F x v) < 0 := by
  rw [arrow_pd F x ho]
  have : 0 < ((x u ⬝ᵥ F.r) * (x v ⬝ᵥ F.r)) ^ 2 := by positivity
  linarith

theorem arrow_pd_c (F : Frame) (x : ℕ → V) {u v : ℕ} (ho : x u ⬝ᵥ x v = 0)
    (h2 : x v ⬝ᵥ F.r = 0) : pd (arrow F x u) (F.c (x v)) = 0 := by
  unfold arrow
  rw [F.pd_c]
  simp only [smul_dotProduct, smul_eq_mul, ho, h2]; ring

theorem c_pd_c (F : Frame) (x : ℕ → V) {u v : ℕ} (ho : x u ⬝ᵥ x v = 0)
    (h2 : x v ⬝ᵥ F.r = 0) : pd (F.c (x u)) (F.c (x v)) = 0 := by
  rw [F.pd_c, ho, h2]; ring

/-- The colour: a ray in the plane has colour 1 if it lies strictly inside the quarter of `d`
or the opposite one; a ray off the plane, if its arrow lies in the closed quarter of `d`.
(This is the closed octant without the three axes.) -/
def col (F : Frame) (x : ℕ → V) (d : P2) (v : ℕ) : Prop :=
  if x v ⬝ᵥ F.r = 0 then 0 < pd (F.c (x v)) d * pd (F.c (x v)) (J d)
  else arrow F x v ≠ 0 ∧ InQ d (arrow F x v)

theorem col_planar {d : P2} {v : ℕ} (h : x v ⬝ᵥ F.r = 0) :
    col F x d v ↔ 0 < pd (F.c (x v)) d * pd (F.c (x v)) (J d) := by
  unfold col; rw [if_pos h]

theorem col_off {d : P2} {v : ℕ} (h : x v ⬝ᵥ F.r ≠ 0) :
    col F x d v ↔ (arrow F x v ≠ 0 ∧ InQ d (arrow F x v)) := by
  unfold col; rw [if_neg h]

/-- Two orthogonal rays do not both have colour 1. -/
theorem col_not_orth {d : P2} (hd : d ≠ 0) {u v : ℕ} (ho : x u ⬝ᵥ x v = 0)
    (hu : col F x d u) (hv : col F x d v) : False := by
  have ho' : x v ⬝ᵥ x u = 0 := by rw [dotProduct_comm]; exact ho
  by_cases p1 : x u ⬝ᵥ F.r = 0 <;> by_cases p2 : x v ⬝ᵥ F.r = 0
  · rw [col_planar p1] at hu; rw [col_planar p2] at hv
    exact prod_contra (mul_pos hu hv) (pd_zero_coords (c_pd_c F x ho p2))
  · rw [col_planar p1] at hu; rw [col_off p2] at hv
    exact no_orth_mixed hv.2.1 hv.2.2 (coords_ne hv.1 hd) hu
      (pd_zero_coords (arrow_pd_c F x ho' p1))
  · rw [col_off p1] at hu; rw [col_planar p2] at hv
    exact no_orth_mixed hu.2.1 hu.2.2 (coords_ne hu.1 hd) hv
      (pd_zero_coords (arrow_pd_c F x ho p2))
  · rw [col_off p1] at hu; rw [col_off p2] at hv
    have := inQ_nonneg hd hu.2 hv.2
    have := arrow_pd_neg F x ho p1 p2
    linarith

/-- A triangle through the centre whose other rays are not on the cross of `d`: one of the
two has colour 1. -/
theorem col_centre (S : Setup F x G r) {d : P2} {a a' : ℕ} (ha : a < G.n)
    (ha' : a' < G.n) (p : x a ⬝ᵥ F.r = 0) (p' : x a' ⬝ᵥ F.r = 0) (ho : x a ⬝ᵥ x a' = 0)
    (hc : ¬ OnCross (F.c (x a)) d) (hc' : ¬ OnCross (F.c (x a')) d) :
    col F x d a ∨ col F x d a' := by
  rw [col_planar p, col_planar p']
  unfold OnCross at hc hc'
  push Not at hc hc'
  by_contra hn
  push Not at hn
  have n1 : pd (F.c (x a)) d * pd (F.c (x a)) (J d) < 0 :=
    lt_of_le_of_ne hn.1 (mul_ne_zero hc.1 hc.2)
  have n2 : pd (F.c (x a')) d * pd (F.c (x a')) (J d) < 0 :=
    lt_of_le_of_ne hn.2 (mul_ne_zero hc'.1 hc'.2)
  exact prod_contra (mul_pos_of_neg_of_neg n1 n2) (pd_zero_coords (c_pd_c F x ho p'))

/-- A triangle away from the centre with a ray `a` in the plane: one ray has colour 1. -/
theorem col_one_planar (S : Setup F x G r) {d : P2} (hd : d ≠ 0) {a b b' : ℕ}
    (ha : a < G.n) (hb : b < G.n) (hb' : b' < G.n) (hbr : b ≠ r) (hbr' : b' ≠ r)
    (p : x a ⬝ᵥ F.r = 0) (h1 : x b ⬝ᵥ x a = 0) (h2 : x b' ⬝ᵥ x a = 0)
    (h3 : x b ⬝ᵥ x b' = 0) : col F x d a ∨ col F x d b ∨ col F x d b' := by
  have hz := F.c_ne_zero_of_planar (S.emb.ne_zero a ha) p
  have h1' : x a ⬝ᵥ x b = 0 := by rw [dotProduct_comm]; exact h1
  have h2' : x a ⬝ᵥ x b' = 0 := by rw [dotProduct_comm]; exact h2
  have h3' : x b' ⬝ᵥ x b = 0 := by rw [dotProduct_comm]; exact h3
  by_cases q : x b ⬝ᵥ F.r = 0
  · -- two rays in the plane: the third would be the centre
    exfalso
    have hy := F.c_ne_zero_of_planar (S.emb.ne_zero b hb) q
    by_cases q' : x b' ⬝ᵥ F.r = 0
    · exact three_orth hz hy (F.c_ne_zero_of_planar (S.emb.ne_zero b' hb') q')
        (c_pd_c F x h1' q) (c_pd_c F x h2' q') (c_pd_c F x h3 q')
    · have e1 := arrow_pd_c F x h2 p
      have e2 := arrow_pd_c F x h3' q
      rw [pd_comm] at e1 e2
      exact three_orth hz hy (arrow_ne_zero S hb' hbr' q') (c_pd_c F x h1' q) e1 e2
  · by_cases q' : x b' ⬝ᵥ F.r = 0
    · exfalso
      have hy' := F.c_ne_zero_of_planar (S.emb.ne_zero b' hb') q'
      have e1 := arrow_pd_c F x h1 p
      have e2 := arrow_pd_c F x h3 q'
      rw [pd_comm] at e1
      exact three_orth hz (arrow_ne_zero S hb hbr q) hy' e1 (c_pd_c F x h2' q') e2
    · by_cases hca : col F x d a
      · exact Or.inl hca
      · right
        rw [col_planar p] at hca
        push Not at hca
        have t := two_arrows (coords_ne hz hd) hca
          (pd_zero_coords (d := d) (arrow_pd_c F x h1 p))
          (pd_zero_coords (d := d) (arrow_pd_c F x h2 p))
          (by
            have := pd2 (arrow F x b) (arrow F x b') d
            have := arrow_pd_neg F x h3 q q'
            have := pd_self_pos hd
            nlinarith)
        rcases t with t | t
        · exact Or.inl ((col_off q).mpr ⟨arrow_ne_zero S hb hbr q, t⟩)
        · exact Or.inr ((col_off q').mpr ⟨arrow_ne_zero S hb' hbr' q', t⟩)

/-- The triangles all of whose rays are off the plane of the centre. -/
def offTriangles (F : Frame) (x : ℕ → V) (G : Graph) (r : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  G.triangles.filter fun t => ∀ i, x (vtx t i) ⬝ᵥ F.r ≠ 0 ∧ vtx t i ≠ r

/-- The quarter of `d` starts on the cross of a triangle through the centre. -/
def BadDir (F : Frame) (x : ℕ → V) (G : Graph) (r : ℕ) (d : P2) : Prop :=
  ∃ t ∈ G.trianglesAt r, ∃ i, vtx t i ≠ r ∧ OnCross (F.c (x (vtx t i))) d

theorem planar_of_at (S : Setup F x G r) {t : ℕ × ℕ × ℕ} (h : t ∈ G.trianglesAt r)
    (i : Fin 3) (hi : vtx t i ≠ r) : x (vtx t i) ⬝ᵥ F.r = 0 := by
  simp only [Graph.trianglesAt, Finset.mem_filter] at h
  obtain ⟨j, hj⟩ : ∃ j, vtx t j = r := by
    rcases h.2 with e | e | e
    · exact ⟨0, e⟩
    · exact ⟨1, e⟩
    · exact ⟨2, e⟩
  have hij : j ≠ i := fun e => hi (e ▸ hj)
  have := tri_orth S.emb h.1 j i hij
  rw [hj] at this
  exact S.planar_of_orth this

/-- **The frame lemma**, with one axis along the centre: if `G` has no colouring and the
quarter of `d` does not start on the cross of a triangle through the centre, some triangle
off the plane has no arrow in the closed quarter of `d`. -/
theorem frame_plane (S : Setup F x G r) (hno : ¬ Colourable G) {d : P2} (hd : d ≠ 0)
    (hnb : ¬ BadDir F x G r d) :
    ∃ t ∈ offTriangles F x G r, ∀ i, ¬ InQ d (arrow F x (vtx t i)) := by
  by_contra H
  push Not at H
  apply hno
  refine ⟨fun v => decide (col F x d v), ?_, ?_⟩
  · intro e he ⟨h1, h2⟩
    simp only [decide_eq_true_eq] at h1 h2
    exact col_not_orth hd (S.emb.orth e he) h1 h2
  · intro t ht
    have o01 := tri_orth S.emb ht 0 1 (by decide)
    have o02 := tri_orth S.emb ht 0 2 (by decide)
    have o12 := tri_orth S.emb ht 1 2 (by decide)
    have o10 := tri_orth S.emb ht 1 0 (by decide)
    have o20 := tri_orth S.emb ht 2 0 (by decide)
    have o21 := tri_orth S.emb ht 2 1 (by decide)
    have n01 : ¬ (col F x d (vtx t 0) ∧ col F x d (vtx t 1)) :=
      fun h => col_not_orth hd o01 h.1 h.2
    have n02 : ¬ (col F x d (vtx t 0) ∧ col F x d (vtx t 2)) :=
      fun h => col_not_orth hd o02 h.1 h.2
    have n12 : ¬ (col F x d (vtx t 1) ∧ col F x d (vtx t 2)) :=
      fun h => col_not_orth hd o12 h.1 h.2
    have atleast : col F x d (vtx t 0) ∨ col F x d (vtx t 1) ∨ col F x d (vtx t 2) := by
      by_cases hr : ∃ j, vtx t j = r
      · -- a triangle through the centre
        obtain ⟨j, hj⟩ := hr
        have hat : t ∈ G.trianglesAt r := by
          simp only [Graph.trianglesAt, Finset.mem_filter]
          refine ⟨ht, ?_⟩
          fin_cases j
          · exact Or.inl hj
          · exact Or.inr (Or.inl hj)
          · exact Or.inr (Or.inr hj)
        have other : ∀ i, i ≠ j → x (vtx t i) ⬝ᵥ F.r = 0 ∧
            ¬ OnCross (F.c (x (vtx t i))) d := by
          intro i hij
          have hne : vtx t i ≠ r := fun e => tri_ne ht i j hij (e.trans hj.symm)
          exact ⟨planar_of_at S hat i hne, fun hc => hnb ⟨t, hat, i, hne, hc⟩⟩
        fin_cases j
        · have a := other 1 (by decide); have b := other 2 (by decide)
          exact Or.inr (col_centre S (vtx_lt ht 1) (vtx_lt ht 2) a.1 b.1 o12 a.2 b.2)
        · have a := other 0 (by decide); have b := other 2 (by decide)
          rcases col_centre S (vtx_lt ht 0) (vtx_lt ht 2) a.1 b.1 o02 a.2 b.2 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · have a := other 0 (by decide); have b := other 1 (by decide)
          rcases col_centre S (vtx_lt ht 0) (vtx_lt ht 1) a.1 b.1 o01 a.2 b.2 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      · push Not at hr
        by_cases p0 : x (vtx t 0) ⬝ᵥ F.r = 0
        · exact col_one_planar S hd (vtx_lt ht 0) (vtx_lt ht 1) (vtx_lt ht 2) (hr 1) (hr 2)
            p0 o10 o20 o12
        by_cases p1 : x (vtx t 1) ⬝ᵥ F.r = 0
        · rcases col_one_planar S hd (vtx_lt ht 1) (vtx_lt ht 0) (vtx_lt ht 2) (hr 0) (hr 2)
            p1 o01 o21 o02 with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        by_cases p2 : x (vtx t 2) ⬝ᵥ F.r = 0
        · rcases col_one_planar S hd (vtx_lt ht 2) (vtx_lt ht 0) (vtx_lt ht 1) (hr 0) (hr 1)
            p2 o02 o12 o01 with h | h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        -- all three off the plane
        have hoff : t ∈ offTriangles F x G r := by
          simp only [offTriangles, Finset.mem_filter]
          refine ⟨ht, fun i => ⟨?_, hr i⟩⟩
          fin_cases i
          · exact p0
          · exact p1
          · exact p2
        obtain ⟨i, hi⟩ := H t hoff
        have pi : x (vtx t i) ⬝ᵥ F.r ≠ 0 := by
          fin_cases i
          · exact p0
          · exact p1
          · exact p2
        have hci : col F x d (vtx t i) :=
          (col_off pi).mpr ⟨arrow_ne_zero S (vtx_lt ht i) (hr i) pi, hi⟩
        fin_cases i
        · exact Or.inl hci
        · exact Or.inr (Or.inl hci)
        · exact Or.inr (Or.inr hci)
    show (decide (col F x d (vtx t 0)) = true ∧ decide (col F x d (vtx t 1)) = false ∧
        decide (col F x d (vtx t 2)) = false) ∨
      (decide (col F x d (vtx t 0)) = false ∧ decide (col F x d (vtx t 1)) = true ∧
        decide (col F x d (vtx t 2)) = false) ∨
      (decide (col F x d (vtx t 0)) = false ∧ decide (col F x d (vtx t 1)) = false ∧
        decide (col F x d (vtx t 2)) = true)
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    tauto

end

/-! ### Rule 1' -/

theorem exists_orth {r : V} (hr : r ≠ 0) : ∃ a : V, a ≠ 0 ∧ r ⬝ᵥ a = 0 := by
  by_cases h : r 0 = 0 ∧ r 1 = 0
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · intro h0; have := congrFun h0 0; simp at this
    · simp [dotProduct, Fin.sum_univ_three, h.1]
  · refine ⟨![-r 1, r 0, 0], ?_, ?_⟩
    · intro h0
      have e0 := congrFun h0 0
      have e1 := congrFun h0 1
      simp at e0 e1
      exact h ⟨e1, e0⟩
    · simp [dotProduct, Fin.sum_univ_three]; ring

/-- **Rule 1', in the geometric form.**  `x` embeds `G`, `G` has no colouring, and the
vertex `r` lies in at most two triangles of `G`.  Then at least five triangles of `G` have
no ray orthogonal to `x r`. -/
theorem rule_one_prime' {G : Graph} {x : ℕ → V} (hx : IsEmbedding G x)
    (hno : ¬ Colourable G) {r : ℕ} (hr : r < G.n) (ht : (G.trianglesAt r).card ≤ 2) :
    5 ≤ (G.triangles.filter fun t => ∀ i, x r ⬝ᵥ x (vtx t i) ≠ 0).card := by
  obtain ⟨a, ha, hra⟩ := exists_orth (hx.ne_zero r hr)
  obtain ⟨F, s, _, hs, _, hFr, _⟩ := exists_frame (hx.ne_zero r hr) ha hra
  have S : Setup F x G r := ⟨hx, hr, s, hs.ne', hFr⟩
  -- one ray, not the centre, of each triangle through the centre
  let pick : ℕ × ℕ × ℕ → Fin 3 := fun t => if t.1 = r then 1 else 0
  have hpick : ∀ t ∈ G.trianglesAt r, vtx t (pick t) ≠ r := by
    intro t ht'
    simp only [Graph.trianglesAt, Finset.mem_filter] at ht'
    obtain ⟨_, _, _, lt1, _, _⟩ := mem_triangles ht'.1
    by_cases h : t.1 = r
    · have : pick t = 1 := if_pos h
      rw [this]; show t.2.1 ≠ r; omega
    · have : pick t = 0 := if_neg h
      rw [this]; exact h
  let B : Finset P2 := (G.trianglesAt r).image fun t => F.c (x (vtx t (pick t)))
  have hsub : offTriangles F x G r ⊆
      G.triangles.filter fun t => ∀ i, x r ⬝ᵥ x (vtx t i) ≠ 0 := by
    intro t h
    simp only [offTriangles, Finset.mem_filter] at h ⊢
    exact ⟨h.1, fun i h0 => (h.2 i).1 (S.planar_of_orth h0)⟩
  refine le_trans ?_ (Finset.card_le_card hsub)
  refine five_of_cover (offTriangles F x G r) (fun t i => arrow F x (vtx t i)) ?_
    (BadDir F x G r) B (le_trans Finset.card_image_le ht) ?_ ?_ ?_
  · intro t h i j hij
    simp only [offTriangles, Finset.mem_filter] at h
    exact arrow_pd_neg F x (tri_orth S.emb h.1 i j hij) (h.2 i).1 (h.2 j).1
  · intro b hb
    simp only [B, Finset.mem_image] at hb
    obtain ⟨t, ht', rfl⟩ := hb
    have hin : t ∈ G.triangles := (Finset.mem_filter.mp ht').1
    exact F.c_ne_zero_of_planar (hx.ne_zero _ (vtx_lt hin _))
      (planar_of_at S ht' _ (hpick t ht'))
  · intro d hd ⟨t, ht', i, hi, hc⟩
    have hin : t ∈ G.triangles := (Finset.mem_filter.mp ht').1
    refine ⟨F.c (x (vtx t (pick t))), Finset.mem_image.mpr ⟨t, ht', rfl⟩, ?_⟩
    by_cases e : i = pick t
    · rw [← e]; exact onCross_symm hc
    · have pi := planar_of_at S ht' i hi
      have pp := planar_of_at S ht' _ (hpick t ht')
      exact onCross_symm (onCross_of_orth (F.c_ne_zero_of_planar (hx.ne_zero _ (vtx_lt hin i)) pi)
        hd (c_pd_c F x (tri_orth S.emb hin i _ e) pp) hc)
  · intro d hd hnb
    exact frame_plane S hno hd hnb

/-- **Rule 1'.**  Let `G` be embeddable and without colouring, and let the vertex `r` lie in
at most two triangles of `G`.  Remove the neighbours of `r`: at least five triangles are
left. -/
theorem rule_one_prime {G : Graph} (hG : Embeddable G) (hno : ¬ Colourable G) {r : ℕ}
    (hr : r < G.n) (ht : (G.trianglesAt r).card ≤ 2) : 5 ≤ (G.trianglesAway r).card := by
  obtain ⟨x, hx⟩ := hG
  refine le_trans (rule_one_prime' hx hno hr ht) (Finset.card_le_card ?_)
  intro t h
  simp only [Finset.mem_filter, Graph.trianglesAway] at h ⊢
  have key : ∀ i, ¬ G.Near r (vtx t i) := by
    intro i hn
    rcases hn with e | e
    · -- the centre is in the triangle: another vertex is orthogonal to it
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, i ≠ j := ⟨i + 1, by fin_cases i <;> decide⟩
      exact h.2 j (by rw [← e]; exact tri_orth hx h.1 i j hj)
    · exact h.2 i (orth_of_adj hx e)
  exact ⟨h.1, key 0, key 1, key 2⟩

end Ring
