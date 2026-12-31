import SixUntouched.Family

/-! # Every reduced system can be normalised -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches
open ProjectedSigns (br)
open Classical

namespace SixUntouched

open TwoThreefold (bases mul load free NoSquare)

/-- `X` cannot be zero, for a graph. -/
def NoZero {W : Type} [Fintype W] (G : SimpleGraph W) (X : W) : Prop :=
  ∀ s : Set W, (∀ u ∈ s, ∀ w ∈ s, ¬G.Adj u w) → X ∉ s → ∃ t ∈ bases G, ∀ u ∈ t, u ∉ s

/-- `Kept` for a graph. -/
structure KeptG {W : Type} [Fintype W] (G : SimpleGraph W) (X : W) : Prop where
  lone : ∀ u, Act G X u → (∀ h, G.Adj X h → ¬G.Adj h u) → occ G X u ≠ 0
  single : ∀ h, Single G X h → ∃ z, G.Adj h z ∧ occ G X z ≠ 0

variable {V : Type} [Fintype V] {x z : V → E} {X : V} {a b : E}

theorem noZero_iff (_ : IsRays x) : NoZero (orthGraph x) X ↔ CannotBeZero x X := by
  constructor
  · intro h s hs hX
    exact h s (fun u hu w hw o => hs u hu w hw o.1 o.2) hX
  · intro h s hs hX
    exact h s (fun u hu w hw n o => hs u hu w hw ⟨n, o⟩) hX

theorem ctx_of (hz : IsRays z) (h0 : NoZero (orthGraph z) X) (h5 : (free (orthGraph z) X).card = 5) (K : KeptG (orthGraph z) X)
    (A : Axes (z X) a b) : Ctx z (allBases z) (z X) a b := by
  refine ⟨hz, allBases_bases z, hz.ne_zero X, ((noZero_iff hz).1 h0).blocks, by rw [← free_eq hz]; exact h5, A, ⟨fun u hu n => ?_, fun h hh n => ?_⟩⟩
  · rw [← occ_eq hz]
    exact K.lone u ((act_iff hz).2 hu) fun h hh o => n h ((hor_iff hz).1 hh) ((adj_iff hz).1 o)
  · obtain ⟨y, h1, h2⟩ := K.single h ⟨(hor_iff hz).2 hh, fun h' hh' o => n h' ((hor_iff hz).1 hh') ((adj_iff hz).1 o)⟩
    exact ⟨y, (adj_iff hz).1 h1, by rwa [← occ_eq hz]⟩

omit [Fintype V] in
/-- Other vectors on the same lines. -/
theorem rescale {r : V → ℝ} (hx : IsRays x) (hr : ∀ u, r u ≠ 0) : IsRays (fun u => r u • x u) ∧ orthGraph (fun u => r u • x u) = orthGraph x := by
  refine ⟨⟨fun u => smul_ne_zero (hr u) (hx.ne_zero u), fun u w n s e => hx.not_parallel u w n ((r w)⁻¹ * (s * r u)) ?_⟩, ?_⟩
  · rw [mul_smul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ (hr w), one_smul]
  · ext u w
    simp only [orthGraph_adj, real_inner_smul_left, real_inner_smul_right, mul_eq_zero, hr u, hr w, false_or]

omit [Fintype V] in
theorem neg_quad {X Y : ℝ} (n : ¬(X = 0 ∧ Y = 0)) : quad (-X) (-Y) = quad X Y + 2 ∧ residue (-X) (-Y) = residue X Y := by
  obtain ⟨h1, h2⟩ := quarter n
  obtain ⟨h3, h4⟩ := quarter (X := -Y) (Y := X) (by rintro ⟨k1, k2⟩; exact n ⟨k2, by linarith⟩)
  exact ⟨by rw [h3, h1, add_assoc, show (1 : ZMod 4) + 1 = 2 from rfl], by rw [h4, h2]⟩

omit [Fintype V] in
/-- The opposite vector on a horizontal: two quarters further, the same angle. -/
theorem neg_horizontal {p : E} (hp : p ≠ 0) (A : Axes p a b) {y : E} (hy : ⟪p, y⟫_ℝ = 0) (n : ∀ r : ℝ, y ≠ r • p) :
    quadrant p a b (-y) = quadrant p a b y + 2 ∧ angle p a b (-y) = angle p a b y := by
  have s1 : side p y = 1 := ite_eq_right (by rw [hy]; exact lt_irrefl _)
  have s2 : side p (-y) = 1 := ite_eq_right (by rw [inner_neg_right, hy, neg_zero]; exact lt_irrefl _)
  unfold quadrant angle
  rw [s1, s2]
  simp only [one_mul, inner_neg_left]
  exact neg_quad (A.plane hp n)

/-- The weight of the group of a paired horizontal does not depend on the axes. -/
theorem sz_around {T : Finset (Finset V)} {p : E} (C : Ctx x T p a b) {k k' : V} (hk : Horizontal x p k) (hk' : Horizontal x p k') (o : Orth x k k') :
    sz x T p a b (angle p a b (x k)) = ∑ w with w ∈ around x p k, mult x T p w := by
  unfold sz
  symm
  refine Finset.sum_subset_zero_on_sdiff (fun w hw => ?_) (fun w hw => ?_) fun _ _ => rfl
  · obtain ⟨h1, h, ⟨h2, h3, h4⟩, h5⟩ := (Finset.mem_filter.1 hw).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [← (geo_right C.rays C.pole C.axes h3 (Or.inr h1) h5).2]
    rcases h4 with rfl | h4
    · rfl
    · exact (geo_right C.rays C.pole C.axes h2 (Or.inl h3) h4).2.symm
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hw
    refine mult_active' C.rays C.bases fun h => h2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, ?_⟩)
    rcases foot_pair C.rays C.pole C.axes hk hk' o h.2 (Finset.mem_filter.1 h1).2 with h | h
    · exact ⟨k, Mates.refl hk, h⟩
    · exact ⟨k', ⟨hk, hk', Or.inr o⟩, h⟩

omit [Fintype V] in
theorem angle_nonneg {p : E} (hp : p ≠ 0) (A : Axes p a b) {y : E} (n : ∀ r : ℝ, y ≠ r • p) : 0 ≤ angle p a b y := by
  obtain ⟨P, R, h1, h2, h3, -⟩ := quad_form (A.plane' hp n)
  unfold QuadrantSwitches.angle; rw [h3]; positivity

/-- **Normal form.**  If the pole lies in a base, there are unit vectors on the rays and axes as in `Good`. -/
theorem exists_good (hx : IsRays x) (h0 : NoZero (orthGraph x) X) (h5 : (free (orthGraph x) X).card = 5) (K : KeptG (orthGraph x) X)
    (hq : ∃ h h', (orthGraph x).Adj X h ∧ (orthGraph x).Adj X h' ∧ (orthGraph x).Adj h h') :
    ∃ z a b, Good z X a b ∧ orthGraph z = orthGraph x := by
  -- unit vectors, turned towards the pole
  obtain ⟨y, hy, gy, uy, sy⟩ : ∃ y : V → E, IsRays y ∧ orthGraph y = orthGraph x ∧ (∀ u, ‖y u‖ = 1) ∧ ∀ u, 0 ≤ ⟪y X, y u⟫_ℝ := by
    have r0 : ∀ u, side (x X) (x u) * ‖x u‖⁻¹ ≠ 0 := fun u => mul_ne_zero (side_ne _ _) (inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero u)))
    refine ⟨_, (rescale hx r0).1, (rescale hx r0).2, fun u => ?_, fun u => ?_⟩
    · have : ‖side (x X) (x u)‖ = 1 := by rcases side_cases (x X) (x u) with h | h <;> rw [h] <;> simp
      rw [norm_smul, norm_mul, this, one_mul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hx.ne_zero u))]
    · have s1 : side (x X) (x X) = 1 := ite_eq_right (not_lt.2 real_inner_self_nonneg)
      have s2 : 0 ≤ side (x X) (x u) * ⟪x X, x u⟫_ℝ := by
        by_cases h : ⟪x X, x u⟫_ℝ = 0
        · rw [h, mul_zero]
        · exact (side_pos h).le
      rw [real_inner_smul_left, real_inner_smul_right, s1, one_mul]
      have := mul_nonneg (inv_nonneg.2 (norm_nonneg (x X))) (mul_nonneg (inv_nonneg.2 (norm_nonneg (x u))) s2)
      calc (0 : ℝ) ≤ _ := this
        _ = _ := by ring
  rw [← gy] at h0 h5 K hq ⊢
  clear gy hx
  have hp := hy.ne_zero X
  -- a pair of least weight
  obtain ⟨h, hh, least⟩ := Finset.exists_min_image (Finset.univ.filter fun h => ∃ h', Horizontal y (y X) h ∧ Horizontal y (y X) h' ∧ Orth y h h')
    (fun k => ∑ w with w ∈ around y (y X) k, mult y (allBases y) (y X) w) (by
      obtain ⟨h, h', k1, k2, k3⟩ := hq
      exact ⟨h, Finset.mem_filter.2 ⟨Finset.mem_univ _, h', (hor_iff hy).1 k1, (hor_iff hy).1 k2, (adj_iff hy).1 k3⟩⟩)
  obtain ⟨-, h', hh, hh', o⟩ := Finset.mem_filter.1 hh
  -- the axes
  obtain ⟨a, b, A, right, za⟩ : ∃ a b, Axes (y X) a b ∧ 0 < br (y X) a b ∧ angle (y X) a b (y h) = 0 := by
    obtain ⟨b, b1, b2, b3⟩ := third_unit (uy X) (uy h) hh
    have A : Axes (y X) (y h) b := ⟨uy h, b1, b3, hh, b2⟩
    have A' : Axes (y X) (y h) (-b) := ⟨uy h, by rw [norm_neg, b1], by rw [inner_neg_right, b3, neg_zero], hh, by rw [inner_neg_right, b2, neg_zero]⟩
    have b0 : b ≠ 0 := by rintro rfl; rw [norm_zero] at b1; exact zero_ne_one b1
    have n : br (y X) (y h) b ≠ 0 := ProjectedSigns.neighbours_ne (i := y X) (by rw [real_inner_self_eq_norm_sq, uy]; norm_num) (hy.ne_zero h) (fun r e => b0 (by
      rw [e, real_inner_smul_right, real_inner_self_eq_norm_sq, uy] at b3
      rw [e, show r = 0 by linarith, zero_smul])) hh b2
    have ang : ∀ b, ⟪y h, b⟫_ℝ = 0 → angle (y X) (y h) b (y h) = 0 := fun b hb => by
      unfold QuadrantSwitches.angle
      rw [hb, mul_zero]
      unfold residue
      split_ifs with k
      · rw [zero_div]
      · refine absurd (Or.inl ?_) k
        have s1 : side (y X) (y h) = 1 := ite_eq_right (by rw [show ⟪y X, y h⟫_ℝ = 0 from hh]; exact lt_irrefl _)
        unfold quad
        rw [s1, one_mul, real_inner_self_eq_norm_sq, uy]
        simp
    rcases n.lt_or_gt with n | n
    · refine ⟨_, _, A', ?_, ang _ (by rw [inner_neg_right, b3, neg_zero])⟩
      have := ProjectedSigns.br_smul_right (y X) (y h) b (-1)
      rw [neg_one_smul] at this
      rw [this]; linarith
    · exact ⟨_, _, A, n, ang _ b3⟩
  have C := ctx_of hy h0 h5 K A
  obtain ⟨a', b', A', N, same, cs⟩ := exists_normal hy C.bases hp C.blocks C.five A
  have right' : 0 < br (y X) a' b' := by
    have e : ∀ u v, br (y X) v (-u) = br (y X) u v := fun u v => by
      have := ProjectedSigns.br_smul_right (y X) v u (-1)
      rw [neg_one_smul] at this
      rw [this, ProjectedSigns.br_anti (y X) u v]; ring
    have e' : ∀ u v, br (y X) (-u) v = br (y X) v u := fun u v => by
      rw [ProjectedSigns.br_anti, e u v]; exact (ProjectedSigns.br_anti (y X) u v).symm
    rcases cs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact right
    · rw [e]; exact right
    · rw [e, e]; exact right
    · rw [e']; exact right
  have zh : angle (y X) a' b' (y h) = 0 := by rw [same _ (Horizontal.off hy hp hh)]; exact za
  clear same cs za right
  have C := ctx_of hy h0 h5 K A'
  -- the vectors on the horizontals
  let P : V → Prop := fun k => quadrant (y X) a' b' (y k) = (st y (allBases y) (y X) a' b' (angle (y X) a' b' (y k)) : ℕ) ∨
    quadrant (y X) a' b' (y k) = (st y (allBases y) (y X) a' b' (angle (y X) a' b' (y k)) + 1 : ℕ)
  let r : V → ℝ := fun k => if Horizontal y (y X) k ∧ ¬P k then -1 else 1
  have r0 : ∀ u, r u ≠ 0 := fun u => by simp only [r]; split_ifs <;> norm_num
  obtain ⟨hz, gz⟩ := rescale hy r0
  let z : V → E := fun u => r u • y u
  change IsRays z at hz
  change orthGraph z = orthGraph y at gz
  have hX : ¬Horizontal y (y X) X := fun h => hp (inner_self_eq_zero.1 h)
  have keep : ∀ u, ¬Horizontal y (y X) u → z u = y u := fun u hu => by
    simp only [z, r]; rw [ite_eq_right fun h => hu h.1, one_smul]
  have zX : z X = y X := keep X hX
  have flip : ∀ k, Horizontal y (y X) k → (P k ∧ z k = y k) ∨ (¬P k ∧ z k = -y k) := fun k hk => by
    by_cases c : P k
    · left; refine ⟨c, ?_⟩; simp only [z, r]; rw [ite_eq_right fun h => h.2 c, one_smul]
    · right; refine ⟨c, ?_⟩; simp only [z, r]; rw [ite_eq_left ⟨hk, c⟩, neg_one_smul]
  have ang : ∀ u, angle (y X) a' b' (z u) = angle (y X) a' b' (y u) := fun u => by
    by_cases hu : Horizontal y (y X) u
    · rcases flip u hu with h | h
      · rw [h.2]
      · rw [h.2]; exact (neg_horizontal hp A' hu (Horizontal.off hy hp hu)).2
    · rw [keep u hu]
  have mz : ∀ u, mult z (allBases z) (z X) u = mult y (allBases y) (y X) u := fun u => by rw [← occ_eq hz, ← occ_eq hy, gz]
  have sz' : ∀ ρ, sz z (allBases z) (z X) a' b' ρ = sz y (allBases y) (y X) a' b' ρ := fun ρ => by
    unfold sz; simp only [mz]; simp only [zX, ang]
  have st' : ∀ ρ, st z (allBases z) (z X) a' b' ρ = st y (allBases y) (y X) a' b' ρ := fun ρ => by
    unfold st; simp only [mz]; simp only [zX, ang]
  have hor : ∀ {k}, Horizontal z (z X) k ↔ Horizontal y (y X) k := fun {k} => by rw [← hor_iff hz, ← hor_iff hy, gz]
  have ort : ∀ {k u}, Orth z k u ↔ Orth y k u := fun {k u} => by rw [← adj_iff hz, ← adj_iff hy, gz]
  refine ⟨z, a', b', ⟨ctx_of hz (by rw [gz]; exact h0) (by rw [gz]; exact h5) (by rw [gz]; exact K) (by rw [zX]; exact A'), fun j => ?_, fun u => ?_, fun u => ?_, ?_,
    fun k hk => ?_, h, h', hor.2 hh, hor.2 hh', ort.2 o, fun u hu => ?_, fun k k' hk hk' ok => ?_⟩, gz⟩
  · rw [← N j]
    unfold misses
    rw [← free_eq hz, ← free_eq hy, gz]
    congr 1
    refine Finset.filter_congr fun t ht => forall_congr' fun u => forall_congr' fun hu => not_congr ?_
    rw [free_eq hy] at ht
    simp only [zX, keep u ((mem_untouched.1 ht).2 u hu)]
  · by_cases hu : Horizontal y (y X) u
    · rcases flip u hu with h | h
      · rw [h.2, uy]
      · rw [h.2, norm_neg, uy]
    · rw [keep u hu, uy]
  · rw [zX]
    by_cases hu : Horizontal y (y X) u
    · refine le_of_eq (Eq.symm ?_)
      rcases flip u hu with h | h
      · rw [h.2]; exact hu
      · rw [h.2, inner_neg_right, show ⟪y X, y u⟫_ℝ = 0 from hu, neg_zero]
    · rw [keep u hu]; exact sy u
  · rw [zX]; exact right'
  · rw [hor] at hk
    rw [st', zX, ang]
    rcases flip k hk with h | h
    · rw [h.2]; exact h.1
    · rw [h.2, (neg_horizontal hp A' hk (Horizontal.off hy hp hk)).1]
      have q : ∀ i s : ZMod 4, ¬(i = s ∨ i = s + 1) → i + 2 = s ∨ i + 2 = s + 1 := by decide
      have := h.1
      simp only [P, Nat.cast_add, Nat.cast_one] at this ⊢
      exact q _ _ this
  · rw [zX, ang, ang, zh]; exact angle_nonneg hp A' (off_pole hy hu)
  · rw [hor] at hk hk'; rw [ort] at ok
    rw [sz', sz', zX, ang, ang, sz_around C hh hh' o, sz_around C hk hk' ok]
    exact least k (Finset.mem_filter.2 ⟨Finset.mem_univ _, k', hk, hk', ok⟩)

end SixUntouched
