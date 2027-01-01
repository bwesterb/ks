import MissedAngles.Bridge

/-! # Three missed bases (088c) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles

namespace MissedAngles

variable {S : Set E} {F : Fin 3 → Fin 3 → E}

theorem Avail.neg {v : E} (h : Avail S v) : Avail S (-v) := fun s hs z => h s hs (by rwa [inner_neg_right, neg_eq_zero] at z)

theorem avail_pm {v w : E} (h : Avail S v) (e : v = w ∨ v = -w) : Avail S w := by
  rcases e with rfl | rfl
  · exact h
  · have := h.neg; rwa [neg_neg] at this

theorem pm_ne {v w : E} (nv : ‖v‖ = 1) (e : v = w ∨ v = -w) : ⟪v, w⟫_ℝ ≠ 0 := by
  have : ⟪v, v⟫_ℝ ≠ 0 := by rw [inner_self_one nv]; exact one_ne_zero
  rcases e with rfl | rfl
  · exact this
  · rw [inner_neg_right, neg_ne_zero] at this; exact this

/-- A choice in three bases, in any order. -/
theorem extends_of (hF : ∀ k, Orthonormal ℝ (F k)) {k l m : Fin 3} (kl : k ≠ l) (km : k ≠ m) (lm : l ≠ m) {i j r : Fin 3} (a1 : Avail S (F k i)) (a2 : Avail S (F l j))
    (a3 : Avail S (F m r)) (o1 : ⟪F k i, F l j⟫_ℝ ≠ 0) (o2 : ⟪F k i, F m r⟫_ℝ ≠ 0) (o3 : ⟪F l j, F m r⟫_ℝ ≠ 0) : Extends S F := by
  have all : ∀ n : Fin 3, n = k ∨ n = l ∨ n = m := (by decide : ∀ k l m : Fin 3, k ≠ l → k ≠ m → l ≠ m → ∀ n, n = k ∨ n = l ∨ n = m) k l m kl km lm
  have self : ∀ n i, ⟪F n i, F n i⟫_ℝ ≠ 0 := fun n i => by rw [inner_self_one ((hF n).1 i)]; exact one_ne_zero
  have sym : ∀ {a b : E}, ⟪a, b⟫_ℝ ≠ 0 → ⟪b, a⟫_ℝ ≠ 0 := fun h => by rwa [real_inner_comm]
  refine ⟨fun n => if n = k then i else if n = l then j else r, fun n => ?_, fun n n' => ?_⟩
  · rcases all n with rfl | rfl | rfl
    · simpa using a1
    · simpa [kl.symm] using a2
    · simpa [km.symm, lm.symm] using a3
  · rcases all n with rfl | rfl | rfl <;> rcases all n' with rfl | rfl | rfl <;> simp only [kl.symm, km.symm, lm.symm, if_true, if_false, ite_true, ite_false]
    exacts [self _ _, o1, o2, sym o1, self _ _, o3, sym o2, sym o3, self _ _]

theorem third_index : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide

/-- **088b, section 2**: if each of the three bases has two available slots, there is a compatible choice. -/
theorem two_each (hF : ∀ k, Orthonormal ℝ (F k)) (h : ∀ k, ∃ i j, i ≠ j ∧ Avail S (F k i) ∧ Avail S (F k j)) : Extends S F := by
  by_cases sh : ∃ k l i j, k ≠ l ∧ Avail S (F k i) ∧ (F k i = F l j ∨ F k i = -F l j)
  · -- an available ray in two of the bases
    obtain ⟨k, l, i, j, kl, a, e⟩ := sh
    obtain ⟨m, km, lm⟩ := third_index k l kl
    have al := avail_pm a e
    have kl0 := pm_ne ((hF k).1 i) e
    have both : ∀ r, ⟪F k i, F m r⟫_ℝ ≠ 0 → ⟪F l j, F m r⟫_ℝ ≠ 0 := by
      intro r h0 z
      rcases e with e | e <;> rw [e] at h0
      · exact h0 z
      · exact h0 (by rw [inner_neg_left, z, neg_zero])
    suffices ∃ r, Avail S (F m r) ∧ ⟪F k i, F m r⟫_ℝ ≠ 0 by
      obtain ⟨r, ar, o⟩ := this
      exact extends_of hF kl km lm a al ar kl0 o (both r o)
    obtain ⟨r, s, rs, ar, as⟩ := h m
    by_cases o1 : ⟪F k i, F m r⟫_ℝ = 0
    · by_cases o2 : ⟪F k i, F m s⟫_ℝ = 0
      · obtain ⟨t, rt, st⟩ := third_index r s rs
        have e' := third_axis (hF m) ((hF k).1 i) rs rt st o1 o2
        exact ⟨t, avail_pm a e', pm_ne ((hF k).1 i) e'⟩
      · exact ⟨s, as, o2⟩
    · exact ⟨r, ar, o1⟩
  push Not at sh
  have sh' : ∀ k l i j, k ≠ l → Avail S (F k i) → (F k i = F l j ∨ F k i = -F l j) → False := fun k l i j kl a e => by
    obtain ⟨h1, h2⟩ := sh k l i j kl a; rcases e with e | e; exacts [h1 e, h2 e]
  -- a ray is at a right angle to at most one of two available slots
  have G1 : ∀ k l i r s, k ≠ l → Avail S (F k i) → r ≠ s → ⟪F k i, F l r⟫_ℝ = 0 → ⟪F k i, F l s⟫_ℝ = 0 → False := by
    intro k l i r s kl a rs o1 o2
    obtain ⟨t, rt, st⟩ := third_index r s rs
    exact sh' k l i t kl a (third_axis (hF l) ((hF k).1 i) rs rt st o1 o2)
  -- two separate contacts are impossible
  have G2 : ∀ k l i i' r r', k ≠ l → Avail S (F k i) → Avail S (F k i') → i ≠ i' → r ≠ r' → ⟪F k i, F l r⟫_ℝ = 0 → ⟪F k i', F l r'⟫_ℝ = 0 → False := by
    intro k l i i' r r' kl a a' ii rr o1 o2
    obtain ⟨t, rt, rt'⟩ := third_index r r' rr
    -- in the frame of `F l`: `a = (0,a₁,a₂)`, `a' = (b₀,0,b₂)`, `a·a' = a₂ b₂ = 0`
    have L : IsFrame (F l r) (F l r') (F l t) := ⟨(hF l).1 r, (hF l).1 r', (hF l).1 t, (hF l).2 rr, (hF l).2 rt, (hF l).2 rt'⟩
    have z := L.inner (F k i) (F k i')
    rw [(hF k).2 ii, o1, o2] at z
    have z' : ⟪F k i, F l t⟫_ℝ * ⟪F k i', F l t⟫_ℝ = 0 := by linarith
    rcases mul_eq_zero.1 z' with z' | z'
    · exact sh' k l i r' kl a (third_axis (hF l) ((hF k).1 i) rt rr rt'.symm o1 z')
    · exact sh' k l i' r kl a' (third_axis (hF l) ((hF k).1 i') rt' rr.symm rt.symm o2 z')
  obtain ⟨i, i', ii, a, a'⟩ := h 0; obtain ⟨j, j', jj, b, b'⟩ := h 1; obtain ⟨r, r', rr, c, c'⟩ := h 2
  have n01 : (0 : Fin 3) ≠ 1 := by decide
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  have swap : ∀ {a b : E}, ⟪a, b⟫_ℝ = 0 → ⟪b, a⟫_ℝ = 0 := fun h => by rwa [real_inner_comm]
  -- an available slot of the first base compatible with both slots of the second
  obtain ⟨p, ap, p1, p2⟩ : ∃ p, Avail S (F 0 p) ∧ ⟪F 0 p, F 1 j⟫_ℝ ≠ 0 ∧ ⟪F 0 p, F 1 j'⟫_ℝ ≠ 0 := by
    by_cases z1 : ⟪F 0 i, F 1 j⟫_ℝ = 0
    · exact ⟨i', a', fun z => G1 1 0 j i i' n01.symm b ii (swap z1) (swap z), fun z => G2 0 1 i i' j j' n01 a a' ii jj z1 z⟩
    · by_cases z2 : ⟪F 0 i, F 1 j'⟫_ℝ = 0
      · exact ⟨i', a', fun z => G2 0 1 i i' j' j n01 a a' ii jj.symm z2 z, fun z => G1 1 0 j' i i' n01.symm b' ii (swap z2) (swap z)⟩
      · exact ⟨i, a, z1, z2⟩
  obtain ⟨q, aq, q1⟩ : ∃ q, Avail S (F 2 q) ∧ ⟪F 0 p, F 2 q⟫_ℝ ≠ 0 := by
    by_cases z : ⟪F 0 p, F 2 r⟫_ℝ = 0
    · exact ⟨r', c', fun z' => G1 0 2 p r r' n02 ap rr z z'⟩
    · exact ⟨r, c, z⟩
  by_cases z : ⟪F 2 q, F 1 j⟫_ℝ = 0
  · exact extends_of hF n01 n02 n12 ap b' aq p2 q1 fun z' => G1 2 1 q j j' n12.symm aq jj z (swap z')
  · exact extends_of hF n01 n02 n12 ap b aq p1 q1 fun z' => z (swap z')

/-! ### Costs -/

/-- A unit vector at a right angle to `p` has height at most `1 - c(p)`. -/
theorem height_le {p u h : E} (np : ‖p‖ = 1) (nu : ‖u‖ = 1) (nh : ‖h‖ = 1) (o : ⟪p, u⟫_ℝ = 0) : ⟪h, u⟫_ℝ ^ 2 ≤ 1 - ⟪h, p⟫_ℝ ^ 2 := by
  have := unit_sq (frame_cr np nu o) nh
  nlinarith [sq_nonneg ⟪h, cr p u⟫_ℝ]

/-- The only available slot `x = e 0` costs at most as much as the two blockers of the others. -/
theorem cost_forced {e : Fin 3 → E} (he : Orthonormal ℝ e) {p q h : E} (np : ‖p‖ = 1) (nq : ‖q‖ = 1) (nh : ‖h‖ = 1) (hp : ⟪p, e 1⟫_ℝ = 0) (hq : ⟪q, e 2⟫_ℝ = 0) :
    1 - ⟪h, e 0⟫_ℝ ^ 2 ≤ (1 - ⟪h, p⟫_ℝ ^ 2) + (1 - ⟪h, q⟫_ℝ ^ 2) := by
  have := unit_sq (frame_of he) nh
  have := height_le np (he.1 1) nh hp; have := height_le nq (he.1 2) nh hq
  linarith

/-- Five members of `S` with all overlaps at least `m`: a pole with total cost below one. -/
theorem no_five {μ : ℝ} (hμ : IsMu μ) (hS : Units S) (sep : ∀ a ∈ S, ∀ b ∈ S, bound3 ≤ |⟪a, b⟫_ℝ|) {a b c d e : E} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (he : e ∈ S) : ∃ h : E, ‖h‖ = 1 ∧ (1 - ⟪h, a⟫_ℝ ^ 2) + (1 - ⟪h, b⟫_ℝ ^ 2) + (1 - ⟪h, c⟫_ℝ ^ 2) + (1 - ⟪h, d⟫_ℝ ^ 2) + (1 - ⟪h, e⟫_ℝ ^ 2) < 1 := by
  have mem : ∀ i, (![a, b, c, d, e] : Fin 5 → E) i ∈ S := by intro i; fin_cases i; exacts [ha, hb, hc, hd, he]
  obtain ⟨h, nh, k⟩ := five hμ ![a, b, c, d, e] (fun i => hS _ (mem i)) fun i j => sep _ (mem i) _ (mem j)
  refine ⟨h, nh, ?_⟩
  unfold cost at k
  rw [Fin.sum_univ_five] at k
  exact k

/-- **The forced ray blocks a slot in each of the two others** (088c, section 2, end). -/
theorem used_twice {μ : ℝ} (hμ : IsMu μ) (hS : Units S) (sep : ∀ a ∈ S, ∀ b ∈ S, bound3 ≤ |⟪a, b⟫_ℝ|) {e f g : Fin 3 → E} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (hg : Orthonormal ℝ g) {p q s t : E} (hp : p ∈ S) (hq : q ∈ S) (hs : s ∈ S) (ht : t ∈ S) (p1 : ⟪p, e 1⟫_ℝ = 0) (q2 : ⟪q, e 2⟫_ℝ = 0)
    (B : TwoBases (e 0) s (e 0) t f g) : False := by
  have mem : ∀ i, (![p, q, s, t] : Fin 4 → E) i ∈ S := by intro i; fin_cases i; exacts [hp, hq, hs, ht]
  obtain ⟨h, nh, le, k⟩ := four hμ ![p, q, s, t] (fun i => hS _ (mem i)) fun i j => sep _ (mem i) _ (mem j)
  have c1 := cost_forced he (hS p hp) (hS q hq) nh p1 q2
  have c2 := height_le (hS s hs) (hf.1 2) nh B.qv
  have c3 := height_le (hS t ht) (hg.1 2) nh B.tz
  have b3 := bridge_sum hf hg B.xy (he.1 0) nh B.pu B.sw
  unfold cost at le k
  rw [Fin.sum_univ_four] at le k
  change (1 - ⟪h, p⟫_ℝ ^ 2) + (1 - ⟪h, q⟫_ℝ ^ 2) + (1 - ⟪h, s⟫_ℝ ^ 2) + (1 - ⟪h, t⟫_ℝ ^ 2) ≤ _ at le
  rcases k with k | k
  · change (1 - ⟪h, p⟫_ℝ ^ 2) + (1 - ⟪h, q⟫_ℝ ^ 2) + (1 - ⟪h, s⟫_ℝ ^ 2) + (1 - ⟪h, t⟫_ℝ ^ 2) < _ at k
    linarith
  · have w1 := bridge_linear hf hg B.xy (he.1 0) nh B.pu B.sw (by norm_num) (by norm_num) weights_one
    have w2 := bridge_linear hf hg B.xy (he.1 0) nh B.pu B.sw (by norm_num) (by norm_num) weights_two
    have k0 : 1 - ⟪h, p⟫_ℝ ^ 2 = _ ∨ 1 - ⟪h, p⟫_ℝ ^ 2 = _ := k 0
    have k1 : 1 - ⟪h, q⟫_ℝ ^ 2 = _ ∨ 1 - ⟪h, q⟫_ℝ ^ 2 = _ := k 1
    have k2 : 1 - ⟪h, s⟫_ℝ ^ 2 = _ ∨ 1 - ⟪h, s⟫_ℝ ^ 2 = _ := k 2
    have k3 : 1 - ⟪h, t⟫_ℝ ^ 2 = _ ∨ 1 - ⟪h, t⟫_ℝ ^ 2 = _ := k 3
    obtain ⟨f1, f2⟩ := s5_bounds
    unfold L at k0 k1 k2 k3
    generalize ⟪h, e 0⟫_ℝ ^ 2 = X at *
    generalize ⟪h, f 2⟫_ℝ ^ 2 = Y at *; generalize ⟪h, g 2⟫_ℝ ^ 2 = Z at *
    clear k b3 B mem
    norm_num at w1 w2
    rcases k0 with k0 | k0 <;> rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> rcases k3 with k3 | k3 <;> rw [k0, k1, k2, k3] at le <;>
      rw [k0, k1] at c1 <;> rw [k2] at c2 <;> rw [k3] at c3 <;> linarith

/-- Two bases blocked by `S` and one forced ray `x = e 0`: a compatible choice exists after all. -/
theorem forced_step {μ : ℝ} (hμ : IsMu μ) (hS : Units S) (sep : ∀ a ∈ S, ∀ b ∈ S, bound3 ≤ |⟪a, b⟫_ℝ|) {e f g : Fin 3 → E} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (hg : Orthonormal ℝ g) (ax : Avail S (e 0)) {p q : E} (hp : p ∈ S) (hq : q ∈ S) (p1 : ⟪p, e 1⟫_ℝ = 0) (q2 : ⟪q, e 2⟫_ℝ = 0) :
    ∃ i j, Avail (insert (e 0) S) (f i) ∧ Avail (insert (e 0) S) (g j) ∧ ⟪f i, g j⟫_ℝ ≠ 0 := by
  by_contra hn
  push Not at hn
  have nx := he.1 0
  have hS' : Units (insert (e 0) S) := by rintro s (rfl | hs); exacts [nx, hS s hs]
  -- no base is blocked now
  have full : ∀ f : Fin 3 → E, Orthonormal ℝ f → ∃ i, Avail (insert (e 0) S) (f i) := by
    intro f hf
    by_contra h
    push Not at h
    simp only [Avail] at h; push Not at h
    choose b hb hb0 using h
    -- the forced ray blocks at most one slot
    have once : ∀ i j, i ≠ j → b i = e 0 → b j ∈ S := by
      intro i j ij h1
      rcases hb j with h2 | h2
      · exfalso
        obtain ⟨k, ik, jk⟩ := third_index i j ij
        have a1 := hb0 i; have a2 := hb0 j; have a3 := hb0 k
        rw [h1] at a1; rw [h2] at a2
        have e1 := third_axis hf nx ij ik jk a1 a2
        rcases hb k with h3 | h3
        · rw [h3] at a3; exact pm_ne nx e1 a3
        · rcases e1 with e1 | e1
          · exact ax _ h3 (by rw [e1]; exact a3)
          · exact ax _ h3 (by rw [e1, inner_neg_right, a3, neg_zero])
      · exact h2
    have total : ∀ h : E, ‖h‖ = 1 → 1 ≤ (1 - ⟪h, b 0⟫_ℝ ^ 2) + (1 - ⟪h, b 1⟫_ℝ ^ 2) + (1 - ⟪h, b 2⟫_ℝ ^ 2) := by
      intro h nh
      have := unit_sq (frame_of hf) nh
      have := height_le (hS' _ (hb 0)) (hf.1 0) nh (hb0 0); have := height_le (hS' _ (hb 1)) (hf.1 1) nh (hb0 1); have := height_le (hS' _ (hb 2)) (hf.1 2) nh (hb0 2)
      linarith
    have nn : ∀ {h a : E}, ‖h‖ = 1 → ‖a‖ = 1 → 0 ≤ 1 - ⟪h, a⟫_ℝ ^ 2 := by
      intro h a nh na
      have := abs_real_inner_le_norm h a
      rw [nh, na, one_mul] at this
      linarith [(sq_le_one_iff_abs_le_one _).2 this]
    rcases hb 0 with h0 | h0
    · have m1 := once 0 1 (by decide) h0; have m2 := once 0 2 (by decide) h0
      obtain ⟨h, nh, k⟩ := no_five hμ hS sep hp hq m1 m2 m1
      have := total h nh; have := cost_forced he (hS p hp) (hS q hq) nh p1 q2; have := nn nh (hS _ m1)
      rw [h0] at *; linarith
    rcases hb 1 with h1 | h1
    · have m2 := once 1 2 (by decide) h1
      obtain ⟨h, nh, k⟩ := no_five hμ hS sep hp hq h0 m2 h0
      have := total h nh; have := cost_forced he (hS p hp) (hS q hq) nh p1 q2; have := nn nh (hS _ h0)
      rw [h1] at *; linarith
    rcases hb 2 with h2 | h2
    · obtain ⟨h, nh, k⟩ := no_five hμ hS sep hp hq h0 h1 h0
      have := total h nh; have := cost_forced he (hS p hp) (hS q hq) nh p1 q2; have := nn nh (hS _ h0)
      rw [h2] at *; linarith
    · obtain ⟨h, nh, k⟩ := no_five hμ hS sep h0 h1 h2 h0 h0
      have := total h nh; have := nn nh (hS _ h0)
      linarith
  obtain ⟨σ, τ, ay, az, b1, h1, b2, h2, b3, h3, b4, h4, B⟩ := contacts hf hg (full f hf) (full g hg) hn
  have hf' := perm hf σ; have hg' := perm hg τ
  have ay' : Avail (insert (e 0) S) ((f ∘ σ) 0) := ay
  have az' : Avail (insert (e 0) S) ((g ∘ τ) 0) := az
  clear ay az full hn
  generalize f ∘ σ = f' at *; generalize g ∘ τ = g' at *
  have yz : ⟪f' 0, g' 0⟫_ℝ = 0 := B.xy
  have zy : ⟪g' 0, f' 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact yz
  have mx : e 0 ∈ insert (e 0) S := Set.mem_insert _ _
  have one : ∀ {f' g' : Fin 3 → E}, Orthonormal ℝ f' → ⟪f' 0, g' 0⟫_ℝ = 0 → Avail (insert (e 0) S) (g' 0) → ⟪e 0, f' 1⟫_ℝ = 0 → ⟪e 0, f' 2⟫_ℝ = 0 → False := by
    intro f' g' hf' yz az z1 z2
    refine az _ mx ?_
    rcases third_axis hf' nx (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) z1 z2 with r | r <;> rw [r]
    · exact yz
    · rw [inner_neg_left, yz, neg_zero]
  have total : ∀ h : E, ‖h‖ = 1 → 1 ≤ (1 - ⟪h, b1⟫_ℝ ^ 2) + (1 - ⟪h, b2⟫_ℝ ^ 2) + (1 - ⟪h, b3⟫_ℝ ^ 2) + (1 - ⟪h, b4⟫_ℝ ^ 2) := by
    intro h nh
    have := unit_sq (frame_of hf') nh; have := unit_sq (frame_of hg') nh
    have := height_le (hf'.1 0) (hg'.1 0) nh yz
    have := height_le (hS' _ h1) (hf'.1 1) nh B.pu; have := height_le (hS' _ h2) (hf'.1 2) nh B.qv
    have := height_le (hS' _ h3) (hg'.1 1) nh B.sw; have := height_le (hS' _ h4) (hg'.1 2) nh B.tz
    linarith
  have nn : ∀ {h a : E}, ‖h‖ = 1 → ‖a‖ = 1 → 0 ≤ 1 - ⟪h, a⟫_ℝ ^ 2 := by
    intro h a nh na
    have := abs_real_inner_le_norm h a
    rw [nh, na, one_mul] at this
    linarith [(sq_le_one_iff_abs_le_one _).2 this]
  have five3 : ∀ {a b c : E}, a ∈ S → b ∈ S → c ∈ S → (∀ h : E, ‖h‖ = 1 → 1 ≤ (1 - ⟪h, e 0⟫_ℝ ^ 2) + (1 - ⟪h, a⟫_ℝ ^ 2) + (1 - ⟪h, b⟫_ℝ ^ 2) + (1 - ⟪h, c⟫_ℝ ^ 2)) → False := by
    intro a b c ha hb hc t
    obtain ⟨h, nh, k⟩ := no_five hμ hS sep hp hq ha hb hc
    have := t h nh; have := cost_forced he (hS p hp) (hS q hq) nh p1 q2
    linarith
  have twice := fun {f g : Fin 3 → E} {s t : E} (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g) (hs : s ∈ S) (ht : t ∈ S) (B : TwoBases (e 0) s (e 0) t f g) =>
    used_twice hμ hS sep he hf hg hp hq hs ht p1 q2 B
  have sw : ∀ {f : Fin 3 → E}, Orthonormal ℝ f → Orthonormal ℝ (f ∘ Equiv.swap 1 2) := fun h => perm h _
  rcases h1 with e1 | h1
  · rcases h2 with e2 | h2
    · exact one hf' yz az' (e1 ▸ B.pu) (e2 ▸ B.qv)
    rcases h3 with e3 | h3
    · rcases h4 with e4 | h4
      · exact one hg' zy ay' (e3 ▸ B.sw) (e4 ▸ B.tz)
      · rw [e1, e3] at B; exact twice hf' hg' h2 h4 B
    · rcases h4 with e4 | h4
      · rw [e1, e4] at B; exact twice hf' (sw hg') h2 h3 (swapG B)
      · exact five3 h2 h3 h4 fun h nh => by have := total h nh; rw [e1] at this; exact this
  rcases h2 with e2 | h2
  · rcases h3 with e3 | h3
    · rcases h4 with e4 | h4
      · exact one hg' zy ay' (e3 ▸ B.sw) (e4 ▸ B.tz)
      · rw [e2, e3] at B; exact twice (sw hf') hg' h1 h4 (swapF B)
    · rcases h4 with e4 | h4
      · rw [e2, e4] at B; exact twice (sw hf') (sw hg') h1 h3 (swapF (swapG B))
      · exact five3 h1 h3 h4 fun h nh => by have := total h nh; rw [e2] at this; linarith
  rcases h3 with e3 | h3
  · rcases h4 with e4 | h4
    · exact one hg' zy ay' (e3 ▸ B.sw) (e4 ▸ B.tz)
    · exact five3 h1 h2 h4 fun h nh => by have := total h nh; rw [e3] at this; linarith
  rcases h4 with e4 | h4
  · exact five3 h1 h2 h3 fun h nh => by have := total h nh; rw [e4] at this; linarith
  · obtain ⟨h, nh, k⟩ := no_five hμ hS sep h1 h2 h3 h4 h1
    have := total h nh; have := nn nh (hS _ h1)
    linarith

/-- **Three missed bases** (the theorem of 088c): if the selection `S` cannot be extended to three bases, two members have overlap below `(5 - √5)/4`. -/
theorem three_bases (hS : Units S) (hF : ∀ k, Orthonormal ℝ (F k)) (h : ¬Extends S F) : ∃ a ∈ S, ∃ b ∈ S, |⟪a, b⟫_ℝ| < bound3 := by
  obtain ⟨μ, hμ, -⟩ := exists_mu.1
  by_contra sep
  push Not at sep
  apply h
  obtain ⟨m1, m2⟩ := bound3_bounds
  have one : ∀ k, ∃ i, Avail S (F k i) := by
    intro k
    by_contra hn
    push Not at hn
    obtain ⟨a, ha, b, hb, le⟩ := one_base hS (hF k) hn
    linarith [sep a ha b hb]
  by_cases two : ∀ k, ∃ i j, i ≠ j ∧ Avail S (F k i) ∧ Avail S (F k j)
  · exact two_each hF two
  push Not at two
  obtain ⟨k, hk⟩ := two
  obtain ⟨i, ai⟩ := one k
  have b1 := hk i (Equiv.swap 0 i 1) ((by decide : ∀ i : Fin 3, i ≠ Equiv.swap 0 i 1) i) ai
  have b2 := hk i (Equiv.swap 0 i 2) ((by decide : ∀ i : Fin 3, i ≠ Equiv.swap 0 i 2) i) ai
  simp only [Avail] at b1 b2; push Not at b1 b2
  obtain ⟨p, hp, p0⟩ := b1; obtain ⟨q, hq, q0⟩ := b2
  obtain ⟨l, kl, -⟩ := third_index k (k + 1) ((by decide : ∀ k : Fin 3, k ≠ k + 1) k)
  obtain ⟨m, km, lm⟩ := third_index k l kl
  have z : (F k ∘ Equiv.swap 0 i) 0 = F k i := by simp
  obtain ⟨j, r, a2, a3, o⟩ := forced_step hμ hS sep (perm (hF k) (Equiv.swap 0 i)) (hF l) (hF m) (by rw [z]; exact ai) hp hq p0 q0
  rw [z] at a2 a3
  exact extends_of hF kl km lm ai (fun s hs => a2 s (Set.mem_insert_of_mem _ hs)) (fun s hs => a3 s (Set.mem_insert_of_mem _ hs)) (a2 _ (Set.mem_insert _ _))
    (a3 _ (Set.mem_insert _ _)) o

end MissedAngles
