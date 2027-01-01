import StarFilling.Statement

/-! # Tools: other representatives, filling two stars, changing one centre, inserting an axis -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart SharedRays

namespace StarFilling

variable {V : Type} {x y : V → E} {F : Finset (Finset V)}

theorem self_pos (hx : IsRays x) (v : V) : 0 < ⟪x v, x v⟫_ℝ := real_inner_self_pos.2 (hx.ne_zero v)

theorem cs_eq {a b : E} (ha : a ≠ 0) (h : ⟪a, b⟫_ℝ ^ 2 = ⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ) : ∃ r : ℝ, b = r • a := by
  refine ⟨⟪a, b⟫_ℝ / ⟪a, a⟫_ℝ, ?_⟩
  have hp : 0 < ⟪a, a⟫_ℝ := real_inner_self_pos.2 ha
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm a b]
  field_simp
  nlinarith

/-- Different rays: strict Cauchy-Schwarz. -/
theorem cs_lt (hx : IsRays x) {v w : V} (n : v ≠ w) : ⟪x v, x w⟫_ℝ ^ 2 < ⟪x v, x v⟫_ℝ * ⟪x w, x w⟫_ℝ := by
  refine lt_of_le_of_ne ?_ fun h => ?_
  · have := real_inner_mul_inner_self_le (x v) (x w); nlinarith
  · obtain ⟨r, hr⟩ := cs_eq (hx.ne_zero v) h
    exact hx.not_parallel v w n r hr

/-! ### Other representatives -/

theorem Same.zero {l : V → ℝ} (h : Same x y l) (v w : V) : ⟪y v, y w⟫_ℝ = 0 ↔ ⟪x v, x w⟫_ℝ = 0 := by
  rw [h.inner, mul_eq_zero, mul_eq_zero]
  exact ⟨fun h' => (h'.resolve_left (by simp [h.ne])), Or.inr⟩

theorem Same.rays {l : V → ℝ} (h : Same x y l) (hx : IsRays x) : IsRays y where
  ne_zero v e := by
    have := h.inner v v
    rw [e, inner_zero_left] at this
    exact (mul_ne_zero (mul_ne_zero (h.ne v) (h.ne v)) (self_pos hx v).ne') this.symm
  not_parallel v w n r e := by
    have h1 := cs_lt hx n
    have h2 := h.inner v w; have h3 := h.inner v v; have h4 := h.inner w w
    have h5 : ⟪y v, y w⟫_ℝ ^ 2 = ⟪y v, y v⟫_ℝ * ⟪y w, y w⟫_ℝ := by
      rw [e]; simp only [real_inner_smul_left, real_inner_smul_right]; ring
    rw [h2, h3, h4] at h5
    have h6 : (l v * l w) ^ 2 * (⟪x v, x w⟫_ℝ ^ 2 - ⟪x v, x v⟫_ℝ * ⟪x w, x w⟫_ℝ) = 0 := by linear_combination h5
    rcases mul_eq_zero.1 h6 with h7 | h7
    · exact (pow_ne_zero 2 (mul_ne_zero (h.ne v) (h.ne w))) h7
    · linarith

theorem Same.noRight {l : V → ℝ} (h : Same x y l) {c : Set V} : NoRightAngle y c ↔ NoRightAngle x c := by
  unfold NoRightAngle; simp only [ne_eq, h.zero]

theorem Same.base {l : V → ℝ} (h : Same x y l) {t : Finset V} : IsBase y t ↔ IsBase x t := by
  have : orthGraph y = orthGraph x := by
    ext v w; rw [orthGraph_adj, orthGraph_adj, h.zero]
  unfold IsBase; rw [this]

theorem Same.system {l : V → ℝ} (h : Same x y l) (hs : System x F) : System y F :=
  ⟨h.rays hs.rays, fun t ht => h.base.2 (hs.base t ht), fun c hc => hs.uncol c (h.noRight.1 hc)⟩

theorem Same.R {l : V → ℝ} (h : Same x y l) {a b c : V} : R y a b c ↔ R x a b c := by
  unfold StarFilling.R
  rw [h.inner, h.inner, h.inner, h.inner]
  have : l a * l a * (l b * l c) ≠ 0 := mul_ne_zero (mul_ne_zero (h.ne a) (h.ne a)) (mul_ne_zero (h.ne b) (h.ne c))
  constructor
  · intro e; apply mul_left_cancel₀ this; linear_combination e
  · intro e; linear_combination (l a * l a * (l b * l c)) * e

/-- Coordinates in a frame, with any factors. -/
theorem same_of_frame {a b c : E} (f : IsFrame a b c) (x : V → E) {l : V → ℝ} (hl : ∀ v, l v ≠ 0) :
    Same x (fun v => !₂[l v * ⟪x v, a⟫_ℝ, l v * ⟪x v, b⟫_ℝ, l v * ⟪x v, c⟫_ℝ]) l where
  ne := hl
  inner v w := by
    rw [inner_eq, f.inner (x v) (x w)]
    simp; ring

/-! ### The right angle after projection -/

theorem R.symm {a b c : V} (h : R x a b c) : R x a c b := by
  unfold R at *; rw [real_inner_comm (x b) (x c)]; linarith

/-- On three different rays, pairwise not at right angles, `R` holds at one of them at most. -/
theorem R.unique (hx : IsRays x) {a b c : V} (ab : a ≠ b) (o2 : ⟪x a, x c⟫_ℝ ≠ 0) (o3 : ⟪x b, x c⟫_ℝ ≠ 0)
    (h1 : R x a b c) (h2 : R x b a c) : False := by
  have h3 := cs_lt hx ab
  unfold R at h1 h2
  rw [real_inner_comm (x a) (x b)] at h2
  have : (⟪x a, x a⟫_ℝ * ⟪x b, x b⟫_ℝ - ⟪x a, x b⟫_ℝ ^ 2) * (⟪x a, x c⟫_ℝ * ⟪x b, x c⟫_ℝ) = 0 := by
    linear_combination (⟪x b, x b⟫_ℝ * ⟪x a, x c⟫_ℝ) * h1 + (⟪x a, x b⟫_ℝ * ⟪x a, x c⟫_ℝ) * h2
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact mul_ne_zero o2 o3 h

/-- The squared cosine on the opposite pair is strictly smaller. -/
theorem R.smaller (hx : IsRays x) {a b c : V} (ac : a ≠ c) (o : ⟪x a, x b⟫_ℝ ≠ 0) (h : R x a b c) :
    ⟪x b, x c⟫_ℝ ^ 2 * ⟪x a, x a⟫_ℝ < ⟪x a, x b⟫_ℝ ^ 2 * ⟪x c, x c⟫_ℝ := by
  have h1 := self_pos hx a
  have h2 := cs_lt hx ac
  unfold R at h
  have h3 : 0 < ⟪x a, x b⟫_ℝ ^ 2 := by positivity
  have : ⟪x a, x a⟫_ℝ * (⟪x b, x c⟫_ℝ ^ 2 * ⟪x a, x a⟫_ℝ) < ⟪x a, x a⟫_ℝ * (⟪x a, x b⟫_ℝ ^ 2 * ⟪x c, x c⟫_ℝ) := by
    calc _ = (⟪x a, x a⟫_ℝ * ⟪x b, x c⟫_ℝ) ^ 2 := by ring
      _ = ⟪x a, x b⟫_ℝ ^ 2 * ⟪x a, x c⟫_ℝ ^ 2 := by rw [h]; ring
      _ < ⟪x a, x b⟫_ℝ ^ 2 * (⟪x a, x a⟫_ℝ * ⟪x c, x c⟫_ℝ) := mul_lt_mul_of_pos_left h2 h3
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left this h1.le

theorem frame_of (hx : IsRays x) {a b c : V} (ab : ⟪x a, x b⟫_ℝ = 0) (ac : ⟪x a, x c⟫_ℝ = 0) (bc : ⟪x b, x c⟫_ℝ = 0) :
    IsFrame (nn (x a)) (nn (x b)) (nn (x c)) :=
  ⟨nn_norm (hx.ne_zero a), nn_norm (hx.ne_zero b), nn_norm (hx.ne_zero c), nn_orth ab, nn_orth ac, nn_orth bc⟩

/-- Inner products in an orthogonal frame of rays. -/
theorem parseval (hx : IsRays x) {a b c : V} (ab : ⟪x a, x b⟫_ℝ = 0) (ac : ⟪x a, x c⟫_ℝ = 0) (bc : ⟪x b, x c⟫_ℝ = 0) (u w : E) :
    ⟪u, w⟫_ℝ = ⟪u, x a⟫_ℝ * ⟪w, x a⟫_ℝ / ⟪x a, x a⟫_ℝ + ⟪u, x b⟫_ℝ * ⟪w, x b⟫_ℝ / ⟪x b, x b⟫_ℝ +
      ⟪u, x c⟫_ℝ * ⟪w, x c⟫_ℝ / ⟪x c, x c⟫_ℝ := by
  rw [(frame_of hx ab ac bc).inner u w]
  have key : ∀ v, ⟪u, nn (x v)⟫_ℝ * ⟪w, nn (x v)⟫_ℝ = ⟪u, x v⟫_ℝ * ⟪w, x v⟫_ℝ / ⟪x v, x v⟫_ℝ := by
    intro v
    unfold nn
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have := norm_ne_zero_iff.2 (hx.ne_zero v)
    field_simp
  rw [key, key, key]

/-- If `p` is perpendicular to `y`, `q` to `z`, and `a, y, z` are pairwise perpendicular, then `R(a,p,q)`. -/
theorem R_of_blocked (hx : IsRays x) {a b c p q : V} (ab : ⟪x a, x b⟫_ℝ = 0) (ac : ⟪x a, x c⟫_ℝ = 0) (bc : ⟪x b, x c⟫_ℝ = 0)
    (pb : ⟪x p, x b⟫_ℝ = 0) (qc : ⟪x q, x c⟫_ℝ = 0) : R x a p q := by
  have h := parseval hx ab ac bc (x p) (x q)
  rw [pb, qc] at h
  have := (self_pos hx a).ne'
  unfold R
  rw [h, real_inner_comm (x a) (x p), real_inner_comm (x a) (x q)]
  field_simp; ring

/-- Two different rays have at most one common perpendicular. -/
theorem one_perp (hx : IsRays x) {a b u v : V} (n : a ≠ b) (ua : ⟪x u, x a⟫_ℝ = 0) (ub : ⟪x u, x b⟫_ℝ = 0)
    (va : ⟪x v, x a⟫_ℝ = 0) (vb : ⟪x v, x b⟫_ℝ = 0) : u = v := by
  by_contra h
  have ne : ∀ p q, ⟪x p, x q⟫_ℝ = 0 → p ≠ q := fun p q h1 h2 => (self_pos hx q).ne' (h2 ▸ h1)
  exact noSquare hx u a v b h n ⟨ne _ _ ua, ua⟩ ⟨(ne _ _ va).symm, by rw [real_inner_comm]; exact va⟩ ⟨ne _ _ vb, vb⟩
    ⟨(ne _ _ ub).symm, by rw [real_inner_comm]; exact ub⟩

/-- A base with one of its rays named. -/
theorem base_split {t : Finset V} (ht : IsBase x t) {a : V} (ha : a ∈ t) :
    ∃ b ∈ t, ∃ c ∈ t, ⟪x a, x b⟫_ℝ = 0 ∧ ⟪x a, x c⟫_ℝ = 0 ∧ ⟪x b, x c⟫_ℝ = 0 ∧ ∀ v ∈ t, v = a ∨ v = b ∨ v = c := by
  classical
  obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  have e := pq.2; have e1 := pr.2; have e2 := qr.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨q, by simp, r, by simp, e, e1, e2, by simp⟩
  · exact ⟨p, by simp, r, by simp, by rw [real_inner_comm]; exact e, e2, e1, by intro v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · exact ⟨p, by simp, q, by simp, by rw [real_inner_comm]; exact e1, by rw [real_inner_comm]; exact e2, e, by intro v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩

/-- In a base the third ray is the common perpendicular of two. -/
theorem third_mem (hx : IsRays x) {t : Finset V} (ht : IsBase x t) {a b f : V} (ha : a ∈ t) (hb : b ∈ t) (n : a ≠ b)
    (fa : ⟪x f, x a⟫_ℝ = 0) (fb : ⟪x f, x b⟫_ℝ = 0) : f ∈ t := by
  by_contra h
  exact n (separate hx ht h ha hb fa fb)

/-! ### Changing one centre (064m, section 1) -/

/-- **Changing one centre.**  `K` is a selection (the kept rays), `G` a set of added rays perpendicular to `a`, no right
angle in `K ∪ G`, and every base that misses `a` is hit.  Then the two slots of some base through `a` are blocked by
two different members of `K`: `R(a,p,q)`. -/
theorem one_change (h : System x F) {a : V} {K G : Set V} (hK : NoRightAngle x (K ∪ G)) (hG : ∀ g ∈ G, ⟪x a, x g⟫_ℝ = 0)
    (hit : ∀ t ∈ F, a ∉ t → Hits (K ∪ G) t) (hKa : ∀ k ∈ K, k ≠ a) : ∃ p ∈ K, ∃ q ∈ K, p ≠ q ∧ R x a p q := by
  by_contra hc
  push Not at hc
  have hx := h.rays
  have sym : ∀ {p q : V}, ⟪x p, x q⟫_ℝ = 0 → ⟪x q, x p⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  -- the free slots
  let L : Set V := {b | ⟪x a, x b⟫_ℝ = 0 ∧ (∀ k ∈ K, ⟪x b, x k⟫_ℝ ≠ 0) ∧ ∃ t ∈ F, a ∈ t ∧ b ∈ t ∧ ¬Hits (K ∪ G) t}
  have LG : ∀ b ∈ L, ∀ g ∈ G, ⟪x b, x g⟫_ℝ ≠ 0 := by
    rintro b ⟨ab, -, t, ht, at', bt, nh⟩ g hg e
    have ab' : a ≠ b := by rintro rfl; exact (self_pos hx a).ne' ab
    exact nh ⟨g, third_mem hx (h.base t ht) at' bt ab' (sym (hG g hg)) (sym e), Or.inr hg⟩
  -- each base through `a` that is not hit has a free slot; choose one in every base
  have slot : ∀ t ∈ F, a ∈ t → ¬Hits (K ∪ G) t → ∃ b ∈ t, b ∈ L := by
    intro t ht at' nh
    obtain ⟨b, hb, c, hc', ab, ac, bc, -⟩ := base_split (h.base t ht) at'
    by_cases h1 : ∀ k ∈ K, ⟪x b, x k⟫_ℝ ≠ 0
    · exact ⟨b, hb, ab, h1, t, ht, at', hb, nh⟩
    · by_cases h2 : ∀ k ∈ K, ⟪x c, x k⟫_ℝ ≠ 0
      · exact ⟨c, hc', ac, h2, t, ht, at', hc', nh⟩
      · exfalso
        push Not at h1 h2
        obtain ⟨p, hp, pb⟩ := h1
        obtain ⟨q, hq, qc⟩ := h2
        refine hc p hp q hq ?_ (R_of_blocked hx ab ac bc (sym pb) (sym qc))
        rintro rfl
        have bc' : b ≠ c := by rintro rfl; exact (self_pos hx b).ne' bc
        exact hKa p hp (one_perp hx bc' (sym pb) (sym qc) ab ac)
  classical
  let f : Finset V → V := fun t => if h : ∃ b ∈ t, b ∈ L then h.choose else a
  have hf : ∀ t ∈ F, a ∈ t → ¬Hits (K ∪ G) t → f t ∈ t ∧ f t ∈ L := by
    intro t ht at' nh
    have := slot t ht at' nh
    simp only [f, dite_eq_left this]; exact this.choose_spec
  let C : Set V := {b | ∃ t ∈ F, a ∈ t ∧ ¬Hits (K ∪ G) t ∧ b = f t}
  have CL : ∀ b ∈ C, b ∈ L := by rintro b ⟨t, ht, at', nh, rfl⟩; exact (hf t ht at' nh).2
  obtain ⟨t, ht, hm⟩ := h.uncol ((K ∪ G) ∪ C) (by
    have KC : ∀ k ∈ K ∪ G, ∀ b ∈ C, ⟪x b, x k⟫_ℝ ≠ 0 := by
      rintro k (hk | hk) b hb
      · exact (CL b hb).2.1 k hk
      · exact LG b (CL b hb) k hk
    rintro p (hp | hp) q (hq | hq) n
    · exact hK p hp q hq n
    · exact fun e => KC p hp q hq (sym e)
    · exact KC q hq p hp
    · intro e
      obtain ⟨t, ht, at', nh, rfl⟩ := hp
      obtain ⟨t', ht', at'', nh', rfl⟩ := hq
      obtain ⟨m1, m2⟩ := hf t ht at' nh
      obtain ⟨m1', m2'⟩ := hf t' ht' at'' nh'
      have n1 : a ≠ f t := by intro e'; have := m2.1; rw [← e'] at this; exact (self_pos hx a).ne' this
      have n2 : a ≠ f t' := by intro e'; have := m2'.1; rw [← e'] at this; exact (self_pos hx a).ne' this
      have i1 := third_mem hx (h.base t ht) at' m1 n1 (sym m2'.1) (sym e)
      -- the two bases coincide
      have tt : t = t' := by
        have i2 := third_mem hx (h.base t' ht') at'' m1' n2 (sym m2.1) e
        apply Finset.eq_of_subset_of_card_le
        · intro v hv
          by_contra hv'
          have va : v ≠ a := by rintro rfl; exact hv' at''
          have v1 : v ≠ f t := by rintro e'; exact hv' (e' ▸ i2)
          exact n (separate hx (h.base t' ht') hv' i2 m1' (base_orth (h.base t ht) hv m1 v1)
            (by
              by_cases v2 : v = f t'
              · exact absurd (v2 ▸ m1') hv'
              · exact base_orth (h.base t ht) hv i1 v2))
        · rw [(h.base t ht).card_eq, (h.base t' ht').card_eq]
      exact n (by rw [tt]))
  by_cases at' : a ∈ t
  · by_cases nh : Hits (K ∪ G) t
    · obtain ⟨b, hb, hb'⟩ := nh; exact hm b hb (Or.inl hb')
    · exact hm _ (hf t ht at' nh).1 (Or.inr ⟨t, ht, at', nh, rfl⟩)
  · obtain ⟨b, hb, hb'⟩ := hit t ht at'; exact hm b hb (Or.inl hb')

/-! ### Inserting an axis (064zj, section 1) -/

/-- **The axes are free when only their blockers are dropped** (064zj).  `c` has no right angle and hits every base of `F`
except possibly `t₀`; it contains the prescribed rays `P` and none of the dropped centres `Z`; every base other than `t₀` is hit
by `P` or contains a centre; every centre is perpendicular to an axis of `t₀` and no centre lies in `t₀`.  If the axis `f` of `t₀` is not
perpendicular to a prescribed ray, then `t₀` can be hit as well, keeping `P`. -/
theorem insert_axis (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {t₀ : Finset V} (h0 : IsBase x t₀) {c P Z : Set V} (hc : NoRightAngle x c)
    (Pc : P ⊆ c) (Zc : ∀ z ∈ Z, z ∉ c) (hits : ∀ t ∈ F, t ≠ t₀ → Hits c t) (need : ∀ t ∈ F, t ≠ t₀ → Hits P t ∨ ∃ z ∈ Z, z ∈ t)
    (Z0 : ∀ z ∈ Z, z ∉ t₀) (one : ∀ z ∈ Z, ∃ g ∈ t₀, ⟪x z, x g⟫_ℝ = 0) {f : V} (hf : f ∈ t₀) (fP : ∀ p ∈ P, ⟪x f, x p⟫_ℝ ≠ 0) :
    ∃ c' : Set V, P ⊆ c' ∧ NoRightAngle x c' ∧ (∀ z ∈ Z, z ∉ c') ∧ Hits c' t₀ ∧ ∀ t ∈ F, t ≠ t₀ → Hits c' t := by
  have sym : ∀ {p q : V}, ⟪x p, x q⟫_ℝ = 0 → ⟪x q, x p⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  by_cases h1 : Hits c t₀
  · exact ⟨c, Pc, hc, Zc, h1, hits⟩
  refine ⟨{v | v = f ∨ v ∈ c ∧ ⟪x f, x v⟫_ℝ ≠ 0}, fun p hp => Or.inr ⟨Pc hp, fP p hp⟩, ?_, ?_, ⟨f, hf, Or.inl rfl⟩, ?_⟩
  · rintro a (rfl | ⟨ha, ha'⟩) b (rfl | ⟨hb, hb'⟩) n
    · exact absurd rfl n
    · exact hb'
    · exact fun e => ha' (sym e)
    · exact hc a ha b hb n
  · rintro z hz (rfl | ⟨h, -⟩)
    · exact Z0 z hz hf
    · exact Zc z hz h
  · intro t ht n
    rcases need t ht n with ⟨p, pt, hp⟩ | ⟨z, hz, zt⟩
    · exact ⟨p, pt, Or.inr ⟨Pc hp, fP p hp⟩⟩
    · obtain ⟨y, yt, yc⟩ := hits t ht n
      by_cases fy : ⟪x f, x y⟫_ℝ = 0
      · have yz : z ≠ y := by rintro rfl; exact Zc z hz yc
        have zy := base_orth (hF t ht) zt yt yz
        obtain ⟨g, hg, zg⟩ := one z hz
        by_cases gf : g = f
        · subst gf
          exact ⟨g, third_mem hx (hF t ht) zt yt yz (sym zg) fy, Or.inl rfl⟩
        · exfalso
          have zf : z ≠ f := by rintro rfl; exact Z0 z hz hf
          have := one_perp hx zf (sym zy) (sym fy) (sym zg) (base_orth h0 hg hf gf)
          exact h1 ⟨y, this ▸ hg, yc⟩
      · exact ⟨y, yt, Or.inr ⟨yc, fy⟩⟩

end StarFilling
