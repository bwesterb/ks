import FrameForest.Statement

/-!
# Reconstruction, the counts, and peeling (math-model 033)

All statements are about a graph without a ring of four; no space.
-/

open Classical TriangleRules

namespace FrameForest

variable {V : Type} {G : SimpleGraph V} {b : Fin 3 → V}

lemma third_index : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l = i ∨ l = j ∨ l = k := by decide

lemma IsFrame.inj (hb : IsFrame G b) : Function.Injective b := by
  intro i j h; by_contra hij
  exact G.loopless.irrefl _ (h ▸ hb i j hij)

/-- A ray at a right angle to two axes is the third axis. -/
lemma IsFrame.axis (hb : IsFrame G b) (hS : NoSquare G) {i j : Fin 3} (hij : i ≠ j) {v : V}
    (h1 : G.Adj (b i) v) (h2 : G.Adj (b j) v) : ∃ k, v = b k ∧ k ≠ i ∧ k ≠ j := by
  obtain ⟨k, ki, kj, -⟩ := third_index i j hij
  refine ⟨k, ?_, ki, kj⟩
  by_contra h
  exact hS _ _ _ _ (hb.inj.ne hij) h h1 (hb i k ki.symm) h2 (hb j k kj.symm)

/-- **The rays in the coordinate planes**: not an axis and not interior: in exactly one plane. -/
lemma plane_of_not_inner (hb : IsFrame G b) (hS : NoSquare G) {v : V} (h : ¬Inner G b v)
    (ha : ∀ i, v ≠ b i) : ∃ i, G.Adj (b i) v ∧ ∀ j, G.Adj (b j) v → j = i := by
  simp only [Inner, not_forall, not_and_or, not_not] at h
  obtain ⟨i, h | h⟩ := h
  · exact absurd h (ha i)
  · refine ⟨i, h, fun j hj => ?_⟩
    by_contra hij
    obtain ⟨k, hk, -⟩ := hb.axis hS hij hj h
    exact ha k hk

/-- Two rays in coordinate planes, no axes, at a right angle: they are in one plane. -/
lemma same_plane (hb : IsFrame G b) (hS : NoSquare G) {v w : V} {i j : Fin 3}
    (hv : ∀ i, v ≠ b i) (hw : ∀ i, w ≠ b i) (h1 : G.Adj (b i) v) (h2 : G.Adj (b j) w)
    (h : G.Adj v w) : i = j := by
  by_contra hij
  exact hS v (b j) w (b i) (hv j) (hw i) h h1.symm h2 (hb j i (Ne.symm hij))

variable [Fintype V]

lemma mem_bases {t : Finset V} : t ∈ bases G ↔ G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff

lemma tri_mem_bases {u v w : V} (h1 : G.Adj u v) (h2 : G.Adj u w) (h3 : G.Adj v w) :
    ({u, v, w} : Finset V) ∈ bases G := tri_of_adj h1 h2 h3

/-- Two bases with two common rays are equal. -/
lemma base_eq (hS : NoSquare G) {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) {u v : V}
    (huv : u ≠ v) (us : u ∈ s) (vs : v ∈ s) (ut : u ∈ t) (vt : v ∈ t) : s = t := by
  have key : ∀ {t : Finset V}, t ∈ bases G → u ∈ t → v ∈ t → ∃ w, G.Adj u w ∧ G.Adj v w ∧ t = {u, v, w} := by
    intro t ht ut vt
    obtain ⟨a, c, h1, h2, h3, rfl⟩ := tri_mem (mem_bases.1 ht) ut
    simp only [Finset.mem_insert, Finset.mem_singleton] at vt
    rcases vt with e | e | e
    · exact absurd e.symm huv
    · subst e; exact ⟨c, h2, h3, rfl⟩
    · subst e; exact ⟨a, h1, h3.symm, by rw [Finset.pair_comm]⟩
  obtain ⟨w, w1, w2, rfl⟩ := key hs us vs
  obtain ⟨z, z1, z2, rfl⟩ := key ht ut vt
  have : w = z := by by_contra h; exact hS u v w z huv h w1 z1 w2 z2
  rw [this]

/-- The frame as a base. -/
lemma IsFrame.base (hb : IsFrame G b) : Finset.univ.image b ∈ bases G := by
  have : Finset.univ.image b = {b 0, b 1, b 2} := by
    ext v; simp [Fin.exists_fin_succ, eq_comm]
  rw [this]
  exact tri_mem_bases (hb _ _ (by decide)) (hb _ _ (by decide)) (hb _ _ (by decide))

/-- Every base is a frame. -/
lemma exists_frame {t : Finset V} (ht : t ∈ bases G) : ∃ b : Fin 3 → V, IsFrame G b ∧ Finset.univ.image b = t := by
  obtain ⟨a, c, d, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_bases.1 ht)
  refine ⟨![a, c, d], ?_, by ext v; simp [Fin.exists_fin_succ, eq_comm]⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.adj_comm]

/-- **degree = 2k + m.** -/
theorem degree_eq (hS : NoSquare G) (v : V) : G.degree v = 2 * k G v + m G v := by
  have h1 : ∀ u ∈ G.neighborFinset v, 1 = {t ∈ {t ∈ bases G | v ∈ t} | u ∈ t}.card +
      if ∀ w, ¬(G.Adj v w ∧ G.Adj u w) then 1 else 0 := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    split_ifs with h
    · rw [eq_comm, Nat.add_eq_right, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht hut
      obtain ⟨ht, hvt⟩ := Finset.mem_filter.1 ht
      obtain ⟨a, c, h1, h2, h3, rfl⟩ := tri_mem (mem_bases.1 ht) hvt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hut
      rcases hut with rfl | rfl | rfl
      · exact G.loopless.irrefl _ hu
      · exact h c ⟨h2, h3⟩
      · exact h a ⟨h1, h3.symm⟩
    · push Not at h
      obtain ⟨w, h1, h2⟩ := h
      rw [add_zero, eq_comm, Finset.card_eq_one]
      refine ⟨{v, u, w}, ?_⟩
      ext t
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h3, h4⟩, h5⟩
        exact base_eq hS h3 (tri_mem_bases hu h1 h2) hu.ne h4 h5 (by simp) (by simp)
      · rintro rfl; exact ⟨⟨tri_mem_bases hu h1 h2, by simp⟩, by simp⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Finset.sum_congr rfl h1,
    Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.card_filter]
    rw [Finset.sum_comm, k, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨ht, hvt⟩ := Finset.mem_filter.1 ht
    rw [← Finset.card_filter]
    have : {u ∈ G.neighborFinset v | u ∈ t} = t.erase v := by
      ext u
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.ne', h.2⟩, fun h => ⟨(mem_bases.1 ht).isClique hvt h.2 h.1.symm, h.2⟩⟩
    rw [this, Finset.card_erase_of_mem hvt, (mem_bases.1 ht).card_eq]
  · rw [← Finset.card_filter, m, extra]
    congr 1; ext u; simp

/-- **The number of interior rays**: `r + ∑ degree = n + 3`, for any set of rays. -/
theorem card_inner (hb : IsFrame G b) (hS : NoSquare G) :
    (inner G b).card + ∑ i, G.degree (b i) = Fintype.card V + 3 := by
  have h1 : ∀ v : V, (if Inner G b v then 1 else 0) + ∑ i, (if G.Adj (b i) v then 1 else 0) =
      1 + if v ∈ Finset.univ.image b then 1 else 0 := by
    intro v
    by_cases ha : ∃ i, v = b i
    · obtain ⟨i, rfl⟩ := ha
      have n : ¬Inner G b (b i) := fun h => (h i).1 rfl
      rw [ite_eq_right n, ite_eq_left (by simp), ← Finset.card_filter]
      have : ({j | G.Adj (b j) (b i)} : Finset (Fin 3)) = Finset.univ.erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ⟨fun h e => G.loopless.irrefl _ (e ▸ h), hb j i⟩
      rw [this]; simp
    · push Not at ha
      rw [ite_eq_right (show v ∉ Finset.univ.image b by simpa [eq_comm] using ha)]
      by_cases h : Inner G b v
      · rw [ite_eq_left h, Finset.sum_eq_zero fun i _ => ite_eq_right (h i).2, add_zero]
      · obtain ⟨i, h2, h3⟩ := plane_of_not_inner hb hS h ha
        rw [ite_eq_right h, zero_add, Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun q => hj (h3 j q))
          (by simp), ite_eq_left h2]
  have h2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ => h1 v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm] at h2
  simp only [← Finset.card_filter, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_image_of_injective _ hb.inj, Fintype.card_fin] at h2
  rw [← h2, inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext v; simp

/-- **The number of bases without an axis**: `b + ∑ k = T + 2`. -/
theorem card_residual (hb : IsFrame G b) (hS : NoSquare G) :
    (residual G b).card + ∑ i, k G (b i) = (bases G).card + 2 := by
  have h1 : ∀ t ∈ bases G, (if ∀ i, b i ∉ t then 1 else 0) + ∑ i, (if b i ∈ t then 1 else 0) =
      1 + if t = Finset.univ.image b then 2 else 0 := by
    intro t ht
    by_cases hB : t = Finset.univ.image b
    · rw [ite_eq_left hB, ite_eq_right (by rw [hB]; simp), Finset.sum_congr rfl fun i _ => ite_eq_left (by rw [hB]; simp)]
      simp
    · rw [ite_eq_right hB, add_zero]
      by_cases h : ∀ i, b i ∉ t
      · rw [ite_eq_left h, Finset.sum_eq_zero fun i _ => ite_eq_right (h i), add_zero]
      · rw [ite_eq_right h, zero_add]; push Not at h
        obtain ⟨i, hi⟩ := h
        rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun q => hB ?_) (by simp), ite_eq_left hi]
        exact base_eq hS ht hb.base (hb.inj.ne hj) q hi (by simp) (by simp)
  have h2 := Finset.sum_congr rfl h1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_ite_eq' (bases G),
    ite_eq_left hb.base] at h2
  simp only [← Finset.card_filter, Finset.sum_const, smul_eq_mul, mul_one] at h2
  exact h2

lemma one_le_k {t : Finset V} (ht : t ∈ bases G) {v : V} (hv : v ∈ t) : 1 ≤ k G v :=
  Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hv⟩⟩

/-- `D` of a frame, without subtraction. -/
lemma D_frame (hb : IsFrame G b) :
    D G (Finset.univ.image b) + 3 = ∑ i, m G (b i) + ∑ i, k G (b i) := by
  rw [D, Finset.sum_image fun i _ j _ h => hb.inj h, ← Finset.sum_add_distrib]
  have : ∀ i, 1 ≤ k G (b i) := fun i => one_le_k hb.base (by simp)
  simp only [Fin.sum_univ_three]
  have h0 := this 0; have h1 := this 1; have h2 := this 2; omega

/-- **The identity `r - b = n - 2 - T - D(B)`** without subtraction. -/
theorem peel_identity (hb : IsFrame G b) (hS : NoSquare G) :
    (inner G b).card + 2 + (bases G).card + D G (Finset.univ.image b) =
      Fintype.card V + (residual G b).card := by
  have h1 := card_inner hb hS
  have h2 := card_residual hb hS
  have h3 := D_frame hb
  simp only [degree_eq hS, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  omega

/-- **Which bases miss the frame**: three interior rays, or two interior rays and one ray in exactly
one coordinate plane. -/
theorem residual_shape (hb : IsFrame G b) (hS : NoSquare G) {t : Finset V} (ht : t ∈ residual G b) :
    ∀ v ∈ t, ¬Inner G b v → (∃ i, G.Adj (b i) v) ∧ ∀ w ∈ t, w ≠ v → Inner G b w := by
  intro v hv hin
  obtain ⟨ht, hB⟩ := Finset.mem_filter.1 ht
  have ax : ∀ w ∈ t, ∀ i, w ≠ b i := fun w hw i e => hB i (e ▸ hw)
  obtain ⟨i, h1, -⟩ := plane_of_not_inner hb hS hin (ax v hv)
  refine ⟨⟨i, h1⟩, fun w hw hwv => ?_⟩
  by_contra h
  obtain ⟨j, h2, -⟩ := plane_of_not_inner hb hS h (ax w hw)
  have vw : G.Adj v w := (mem_bases.1 ht).isClique hv hw hwv.symm
  obtain rfl := same_plane hb hS (ax v hv) (ax w hw) h1 h2 vw
  have := base_eq hS ht (tri_mem_bases h1 h2 vw) hwv.symm hv hw (by simp) (by simp)
  exact hB i (this ▸ by simp)

/-- **Every other ray is a common perpendicular**: a ray in a coordinate plane is at a right angle to
exactly one axis and to an interior ray.  Used of the system: every ray has three neighbours. -/
theorem reconstruct (hb : IsFrame G b) (hS : NoSquare G) (hd : ∀ v, 3 ≤ G.degree v) {h : V}
    (hin : ¬Inner G b h) (ha : ∀ i, h ≠ b i) :
    ∃ i, ∃ v, Inner G b v ∧ G.Adj h (b i) ∧ G.Adj h v ∧ b i ≠ v ∧
      ∀ g, G.Adj g (b i) → G.Adj g v → g = h := by
  obtain ⟨i, h1, -⟩ := plane_of_not_inner hb hS hin ha
  by_contra hc
  have no : ∀ v, G.Adj h v → ¬Inner G b v := by
    intro v hv hi
    refine hc ⟨i, v, hi, h1.symm, hv, (hi i).1.symm, fun g g1 g2 => ?_⟩
    by_contra gh
    exact hS g h (b i) v gh (hi i).1.symm g1 g2 h1.symm hv
  have h2 : ((G.neighborFinset h).erase (b i)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu w hw
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu hw
    have key : ∀ u, u ≠ b i → G.Adj h u → G.Adj (b i) u := by
      intro u hu hhu
      by_cases ax : ∃ j, u = b j
      · obtain ⟨j, rfl⟩ := ax; exact hb _ _ fun e => hu (e ▸ rfl)
      · push Not at ax
        obtain ⟨j, h3, -⟩ := plane_of_not_inner hb hS (no u hhu) ax
        obtain rfl := same_plane hb hS ha ax h1 h3 hhu
        exact h3
    by_contra huw
    exact hS h (b i) u w (ha i) huw hu.2 hw.2 (key u hu.1 hu.2) (key w hw.1 hw.2)
  have h3 := hd h
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h3
  rw [Finset.card_erase_of_mem (by simpa using h1.symm)] at h2
  omega

omit [Fintype V] in
lemma Gen.mono {S S' : Set V} (h : S ⊆ S') {v : V} (hv : Gen G S v) : Gen G S' v := by
  induction hv with
  | start h1 => exact .start (h h1)
  | perp _ _ h1 h2 h3 i1 i2 => exact .perp i1 i2 h1 h2 h3

omit [Fintype V] in
lemma Gen.trans {S S' : Set V} (h : ∀ v ∈ S, Gen G S' v) {v : V} (hv : Gen G S v) : Gen G S' v := by
  induction hv with
  | start h1 => exact h _ h1
  | perp _ _ h1 h2 h3 i1 i2 => exact .perp i1 i2 h1 h2 h3

/-- The axes and the interior rays determine everything. -/
theorem gen_inner (hb : IsFrame G b) (hS : NoSquare G) (hd : ∀ v, 3 ≤ G.degree v) (v : V) :
    Gen G (Set.range b ∪ {v | Inner G b v}) v := by
  by_cases h1 : Inner G b v
  · exact .start (Or.inr h1)
  by_cases h2 : ∃ i, v = b i
  · obtain ⟨i, rfl⟩ := h2; exact .start (Or.inl ⟨i, rfl⟩)
  push Not at h2
  obtain ⟨i, w, h3, h4, h5, h6, -⟩ := reconstruct hb hS hd h1 h2
  exact .perp (.start (Or.inl ⟨i, rfl⟩)) (.start (Or.inr h3)) h6 h4 h5

/-- **Peeling.**  A set `R` of interior rays, and a set `C` of bases without an axis whose interior rays
are all in `R`; no nonempty part of `C` is stuck.  Then `|R| - |C|` of the rays `R` give all of `R`. -/
theorem peel (hb : IsFrame G b) (hS : NoSquare G) :
    ∀ (C : Finset (Finset V)) (R : Finset V), C ⊆ residual G b → (∀ v ∈ R, Inner G b v) →
      (∀ t ∈ C, ∀ v ∈ t, Inner G b v → v ∈ R) → (∀ C' ⊆ C, ¬Stuck G b C') →
      ∃ S ⊆ R, S.card + C.card = R.card ∧ ∀ v ∈ R, Gen G (Set.range b ∪ S) v := by
  intro C
  induction C using Finset.strongInduction with
  | H C ih =>
    intro R hC hR hCR hs
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨R, subset_rfl, by simp, fun v hv => .start (Or.inr hv)⟩
    have : ∃ t ∈ C, ∃ y ∈ t, Inner G b y ∧ ∀ s ∈ C, s ≠ t → y ∉ s := by
      by_contra hc
      push Not at hc
      exact hs C subset_rfl ⟨hC, hne, hc⟩
    obtain ⟨t, htC, y, hyt, hy, hun⟩ := this
    obtain ⟨S, hSR, hc, hg⟩ := ih (C.erase t) (Finset.erase_ssubset htC) (R.erase y)
      ((Finset.erase_subset _ _).trans hC) (fun v hv => hR v (Finset.mem_of_mem_erase hv))
      (fun s hs' v hv hi => Finset.mem_erase.2 ⟨fun e => hun s (Finset.mem_of_mem_erase hs')
        (Finset.ne_of_mem_erase hs') (e ▸ hv), hCR s (Finset.mem_of_mem_erase hs') v hv hi⟩)
      fun C' hC' => hs C' (hC'.trans (Finset.erase_subset _ _))
    have hyR := hCR t htC y hyt hy
    have c1 := Finset.card_erase_add_one hyR
    have c2 := Finset.card_erase_add_one htC
    refine ⟨S, hSR.trans (Finset.erase_subset _ _), by omega, fun v hv => ?_⟩
    by_cases hvy : v = y
    swap
    · exact hg v (Finset.mem_erase.2 ⟨hvy, hv⟩)
    subst hvy
    obtain ⟨a, c, h1, h2, h3, e⟩ := tri_mem (mem_bases.1 (Finset.mem_filter.1 (hC htC)).1) hyt
    have at' : a ∈ t := by rw [e]; simp
    have ct : c ∈ t := by rw [e]; simp
    have gi : ∀ u ∈ t, u ≠ v → Inner G b u → Gen G (Set.range b ∪ S) u := fun u hu huv hi =>
      hg u (Finset.mem_erase.2 ⟨huv, hCR t htC u hu hi⟩)
    -- if `u` is not interior, it is the perpendicular of its axis and the other end `w`
    have gn : ∀ u w, u ∈ t → w ∈ t → w ≠ v → u ≠ w → G.Adj u w → ¬Inner G b u →
        Gen G (Set.range b ∪ S) u ∧ Gen G (Set.range b ∪ S) w := by
      intro u w hu hw hwv huw uw hi
      obtain ⟨⟨i, h4⟩, h5⟩ := residual_shape hb hS (hC htC) u hu hi
      have hwi := h5 w hw huw.symm
      have g := gi w hw hwv hwi
      exact ⟨.perp (.start (Or.inl ⟨i, rfl⟩)) g (hwi i).1.symm h4.symm uw, g⟩
    by_cases ia : Inner G b a
    · by_cases ic : Inner G b c
      · exact .perp (gi a at' h1.ne' ia) (gi c ct h2.ne' ic) h3.ne h1 h2
      · obtain ⟨g1, g2⟩ := gn c a ct at' h1.ne' h3.ne' h3.symm ic
        exact .perp g2 g1 h3.ne h1 h2
    · obtain ⟨g1, g2⟩ := gn a c at' ct h2.ne' h3.ne h3 ia
      exact .perp g1 g2 h3.ne h1 h2

/-- **The number of starting rays.**  If ignoring the bases in `H` lets peeling finish, then
`n - 2 - T - D(B) + |H|` interior rays and the axes give everything. -/
theorem starting_rays (hb : IsFrame G b) (hS : NoSquare G) (hd : ∀ v, 3 ≤ G.degree v)
    (I : Finset (Finset V)) (hI : I ⊆ residual G b) (hs : ∀ C ⊆ residual G b \ I, ¬Stuck G b C) :
    ∃ S : Finset V, (∀ v ∈ S, Inner G b v) ∧
      S.card + 2 + (bases G).card + D G (Finset.univ.image b) = Fintype.card V + I.card ∧
      ∀ v, Gen G (Set.range b ∪ S) v := by
  obtain ⟨S, h1, h2, h3⟩ := peel hb hS (residual G b \ I) (inner G b) Finset.sdiff_subset
    (fun v hv => (Finset.mem_filter.1 hv).2) (fun t _ v _ hi => by simpa [inner] using hi) hs
  have h4 := peel_identity hb hS
  have h5 := Finset.card_sdiff_add_card_eq_card hI
  refine ⟨S, fun v hv => (Finset.mem_filter.1 (h1 hv)).2, by omega, fun v => ?_⟩
  refine (gen_inner hb hS hd v).trans ?_
  rintro u (hu | hu)
  · exact .start (Or.inl hu)
  · exact h3 u (by simpa [inner] using hu)

end FrameForest
