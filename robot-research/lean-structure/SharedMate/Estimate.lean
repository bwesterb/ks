import SharedMate.Gaps
import SharedMate.Graph

/-!
# The angular estimate (math-model 024, "The centre and its six leaves")

`Az φ t`: the horizontal rays of the base `t` have azimuths `φ` and `φ + π/2`.  `three_gaps`: the centre with the saving of
the three gaps.  `leaf`: one private ray.  `named`: the estimate for three bases in cyclic order.  `wingEstimate`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace SharedMate

open Classical TriangleRules
open NoFourfold (Extra Shared through mem_through Covered)
open TakeOver (share)
open StarBases Polygon Mates PatternRule BowtieWings
open SharedWinner (azimuth azimuth_two Won Loss z1 z2 F_z2 z2_sq z2_pos)

/-- **The three gaps**: the saving `w` of each gap in its leaves, together with the centre. -/
theorem three_gaps {a b c : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ac : a ≤ c) (bc : b ≤ c) (s : a + b + c = Real.pi / 2) :
    ∃ wa wb wc : ℝ, Half a wa ∧ Half b wb ∧ Half c wc ∧ ∀ {A B D : E} {κ : Type} [Fintype κ] {φ : ℝ} {Φ : Fin 3 → ℝ} {Θ : κ → ℝ},
      Frame A B D → (∀ η z, (∃ i, z ∈ Won η (Φ i)) → z ∈ Three η φ a b) → Fintype.card κ ≤ 2 →
      dir.real (Loss A B D Φ Θ) - 8 * (wa + wb + wc) ≤ 0.0561595 - 0.0055 := by
  have hπ := Real.pi_pos
  obtain ⟨wa, q1, k1, l1, m1⟩ := gap_small a0 (by linarith)
  obtain ⟨wb, q2, k2, l2, m2⟩ := gap_small b0 (by linarith)
  obtain ⟨wc, q3, k3, l3, m3⟩ := gap_large (a := c) (by linarith) (by linarith)
  refine ⟨wa, wb, wc, k1, k2, k3, @fun A B D κ _ φ Φ Θ h hΦ hκ => ?_⟩
  have key := centre_le_affine (Θ := Θ) h a0 b0 ac bc s hΦ hκ l1 l2 l3
  have p1 := Real.pi_gt_d20; have p2 := Real.pi_lt_d20
  have e : Lam z2 = Real.pi / 2 * z2 - Real.pi / 3 := by unfold Lam; rw [F_z2]; ring
  have zz : 0.70710678 ≤ z2 := by
    have := z2_sq; have := z2_pos; by_contra hc; nlinarith [not_le.1 hc]
  have := mul_le_mul_of_nonneg_left zz (show 0 ≤ Real.pi / 2 by linarith)
  rw [← mul_le_mul_iff_right₀ hπ]
  rw [e] at key
  norm_num at p1 p2 this m1 m2 m3 ⊢
  nlinarith

section Rays
variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)}

/-- The base `t` through `c`; its other rays have azimuths `φ` and `φ + π/2` in the plane of `P, Q`. -/
def Az (x : V → E) (c : V) (P Q : E) (φ : ℝ) (t : Finset V) : Prop :=
  ∃ m m' : V, t = {c, m, m'} ∧ m ≠ c ∧ m' ≠ c ∧ m ≠ m' ∧ (∀ p, share p (x m) = ⟪p, Mates.at' P Q φ⟫_ℝ ^ 2) ∧
    ∀ p, share p (x m') = ⟪p, Mates.at' P Q (φ + Real.pi / 2)⟫_ℝ ^ 2

lemma at_pi (P Q : E) (φ : ℝ) (p : E) : ⟪p, Mates.at' P Q (φ + Real.pi)⟫_ℝ = -⟪p, Mates.at' P Q φ⟫_ℝ := by
  rw [inner_at, inner_at, Real.cos_add_pi, Real.sin_add_pi]; ring

omit [Fintype V] in
lemma Az.up {c : V} {P Q : E} {φ : ℝ} {t : Finset V} (h : Az x c P Q φ t) : Az x c P Q (φ + Real.pi / 2) t := by
  obtain ⟨m, m', e, h1, h2, h3, h4, h5⟩ := h
  refine ⟨m', m, by rw [e, Finset.pair_comm], h2, h1, h3.symm, h5, fun p => ?_⟩
  rw [show φ + Real.pi / 2 + Real.pi / 2 = φ + Real.pi by ring, at_pi, neg_sq]; exact h4 p

omit [Fintype V] in
lemma Az.down {c : V} {P Q : E} {φ : ℝ} {t : Finset V} (h : Az x c P Q φ t) : Az x c P Q (φ - Real.pi / 2) t := by
  obtain ⟨m, m', e, h1, h2, h3, h4, h5⟩ := h.up
  refine ⟨m, m', e, h1, h2, h3, fun p => ?_, fun p => ?_⟩
  · rw [h4, show φ + Real.pi / 2 = φ - Real.pi / 2 + Real.pi by ring, at_pi, neg_sq]
  · rw [h5, show φ + Real.pi / 2 + Real.pi / 2 = φ - Real.pi / 2 + Real.pi / 2 + Real.pi by ring, at_pi, neg_sq]

omit [Fintype V] in
lemma Az.reduce {c : V} {P Q : E} {φ : ℝ} {t : Finset V} (h : Az x c P Q φ t) :
    ∃ ψ, 0 ≤ ψ ∧ ψ < Real.pi / 2 ∧ Az x c P Q ψ t := by
  have all : ∀ n : ℤ, Az x c P Q (φ + n * (Real.pi / 2)) t := fun n => by
    induction n using Int.induction_on with
    | zero => simpa using h
    | succ n ih => have := ih.up; push_cast at this ⊢; rwa [add_assoc, ← add_one_mul] at this
    | pred n ih => have := ih.down; push_cast at this ⊢; rwa [add_sub_assoc, ← sub_one_mul] at this
  obtain ⟨n, ⟨h1, h2⟩, -⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < Real.pi / 2 by linarith [Real.pi_pos]) φ 0
  rw [zsmul_eq_mul] at h1 h2
  refine ⟨φ - n * (Real.pi / 2), h1, by linarith, ?_⟩
  have := all (-n); push_cast at this; rwa [neg_mul, ← sub_eq_add_neg] at this

omit [Fintype V] in
/-- The centre wins the base `t` where both horizontal rays are farther. -/
lemma Az.wins {c : V} {P Q : E} {φ : ℝ} {t : Finset V} (h : Az x c P Q φ t) (ht : t ∈ T) {p : E}
    (h1 : ⟪p, Mates.at' P Q φ⟫_ℝ ^ 2 < share p (x c)) (h2 : ⟪p, Mates.at' P Q (φ + Real.pi / 2)⟫_ℝ ^ 2 < share p (x c)) : WinsAt x T p c := by
  obtain ⟨m, m', e, -, -, -, h4, h5⟩ := h
  refine ⟨t, ht, by rw [e]; simp, fun u hu huc => ?_⟩
  rw [e] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  exacts [absurd rfl huc, by beta_reduce; rw [h4]; exact h1, by beta_reduce; rw [h5]; exact h2]

/-- **A leaf** `m` of the base `t = {c, m, m'}`, with the next bases at the gaps `τ` and `σ`. -/
theorem leaf (hx : TakeOver.Position (orthGraph x) x) {c m m' : V} {t t₁ t₂ : Finset V} (ht : t ∈ T) (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (e : t = {c, m, m'}) (mc : m ≠ c) (mm : m ≠ m') (hm : ¬Shared T m) (hc : Shared T c) {P Q : E} (h : Frame (un (x c)) P Q) {φ τ σ w₁ w₂ : ℝ}
    (h4 : ∀ p, share p (x m) = ⟪p, Mates.at' P Q φ⟫_ℝ ^ 2) (h5 : ∀ p, share p (x m') = ⟪p, Mates.at' P Q (φ + Real.pi / 2)⟫_ℝ ^ 2)
    (a1 : Az x c P Q (φ - τ) t₁) (a2 : Az x c P Q (φ + σ) t₂) (H1 : Half τ w₁) (H2 : Half σ w₂) :
    dir.real (Kept x T m) ≤ allow3 (deg x T m) - 2 * (w₁ + w₂) := by
  have fr := h.turn φ
  have hf : Frame (Mates.at' P Q φ) (un (x c)) (Mates.at' P Q (φ + Real.pi / 2)) := ⟨fr.nb, fr.na, fr.nc, by rw [real_inner_comm]; exact fr.ab,
    fr.bc, fr.ac⟩
  have sc : ∀ p, share p (x c) = ⟪p, un (x c)⟫_ℝ ^ 2 := fun p => SharedWinner.share_un p (hx.ne_zero c)
  set N := (T.biUnion id).filter (Extra (orthGraph x) T m) with hN
  have az : ∀ u : V, ∃ θ : ℝ, u ∈ N → (0 ≤ θ ∧ θ ≤ Real.pi) ∧
      ∀ p, share p (x u) = ⟪p, Mates.at' (un (x c)) (Mates.at' P Q (φ + Real.pi / 2)) θ⟫_ℝ ^ 2 := by
    intro u
    by_cases hu : u ∈ N
    · have hvu := (Finset.mem_filter.1 hu).2.1
      have o : ⟪Mates.at' P Q φ, x u⟫_ℝ = 0 := by
        have h1 := h4 (x u)
        rw [share, real_inner_comm, hx.orth _ _ hvu] at h1
        have : ⟪x u, Mates.at' P Q φ⟫_ℝ ^ 2 = 0 := by rw [← h1]; simp
        rw [real_inner_comm]; exact pow_eq_zero_iff two_ne_zero |>.1 this
      obtain ⟨θ, h1, h2⟩ := azimuth_mem hf (hx.ne_zero u) o
      exact ⟨θ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose θ hθ using az
  have hJ : ∀ t ∈ N.image θ, 0 ≤ t ∧ t ≤ Real.pi := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
    exact (hθ u hu).1
  have ct : c ∈ t := by rw [e]; simp
  have mt : m ∈ t := by rw [e]; simp
  have mt' : m' ∈ t := by rw [e]; simp
  have sub : Kept x T m ⊆ StayU (fun p => WinsAt x T p c) (Mates.at' P Q φ) (un (x c)) (Mates.at' P Q (φ + Real.pi / 2)) (N.image θ) := by
    rintro p ⟨⟨⟨r, hr, mr, hw⟩, u, ⟨hmu, hcu, hex⟩, hlt⟩, hno⟩
    obtain rfl : r = t := NoFourfold.not_shared hm hr ht mr mt
    have hex' : ∀ t ∈ T, m ∈ t → u ∉ t := hex.resolve_right fun h => hm h.1
    have hun : u ∈ N := by
      refine Finset.mem_filter.2 ⟨?_, hmu, hex'⟩
      obtain ⟨t', ht', hut⟩ := hcu
      exact Finset.mem_biUnion.2 ⟨t', ht', hut⟩
    refine ⟨⟨?_, ?_⟩, ⟨θ u, Finset.mem_image_of_mem _ hun, ?_⟩, hno.resolve_left hm _ ht mt c ct hc⟩
    · rw [← sc, ← h4]; exact hw c ct mc.symm
    · rw [← h5, ← h4]; exact hw m' mt' mm.symm
    · rw [← (hθ u hun).2, ← h4]; exact hlt
  rw [dir_real]
  refine (sh_mono sub).trans (leaf_le hf (Or.inl rfl) H1 H2 (fun p hp => ?_) (fun p hp => ?_) hJ Finset.card_image_le)
  · refine a1.wins ht₁ ?_ ?_
    · rw [sc]; refine lt_of_eq_of_lt ?_ hp.1
      simp only [inner_at, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; simp only [Real.cos_sub, Real.sin_sub]; ring
    · rw [sc]; refine lt_of_eq_of_lt ?_ hp.2
      simp only [inner_at, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; simp only [Real.cos_sub, Real.sin_sub]; ring
  · refine a2.wins ht₂ ?_ ?_
    · rw [sc]; refine lt_of_eq_of_lt ?_ hp.1
      simp only [inner_at, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; simp only [Real.cos_add, Real.sin_add]; ring
    · rw [sc]; refine lt_of_eq_of_lt ?_ hp.2
      simp only [inner_at, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; simp only [Real.cos_add, Real.sin_add]; ring

/-- Both leaves of a base. -/
lemma base_le (hx : TakeOver.Position (orthGraph x) x) {c : V} {t t₁ t₂ : Finset V} (ht : t ∈ T) (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (hm : ∀ m ∈ t, m ≠ c → ¬Shared T m) (hc : Shared T c) {P Q : E} (h : Frame (un (x c)) P Q) {φ τ σ w₁ w₂ : ℝ}
    (a : Az x c P Q φ t) (a1 : Az x c P Q (φ - τ) t₁) (a2 : Az x c P Q (φ + σ) t₂) (H1 : Half τ w₁) (H2 : Half σ w₂) :
    ∑ m ∈ t.erase c, dir.real (Kept x T m) ≤ ∑ m ∈ t.erase c, allow3 (deg x T m) - 4 * (w₁ + w₂) := by
  obtain ⟨m, m', e, mc, mc', mm, h4, h5⟩ := a
  have er : t.erase c = {m, m'} := by
    rw [e, Finset.erase_insert]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨mc.symm, mc'.symm⟩
  rw [er, Finset.sum_pair mm, Finset.sum_pair mm]
  have k1 := leaf hx ht ht₁ ht₂ e mc mm (hm m (by rw [e]; simp) mc) hc h h4 h5 a1 a2 H1 H2
  have k2 := leaf hx ht ht₁ ht₂ (m := m') (m' := m) (by rw [e, Finset.pair_comm]) mc' mm.symm (hm m' (by rw [e]; simp) mc') hc h h5
    (fun p => by rw [show φ + Real.pi / 2 + Real.pi / 2 = φ + Real.pi by ring, at_pi, neg_sq]; exact h4 p)
    (by have := a1.up; rwa [show φ - τ + Real.pi / 2 = φ + Real.pi / 2 - τ by ring] at this)
    (by have := a2.up; rwa [show φ + σ + Real.pi / 2 = φ + Real.pi / 2 + σ by ring] at this) H1 H2
  linarith

/-- **Three bases in cyclic order**, the last gap the largest. -/
theorem named (hx : TakeOver.Position (orthGraph x) x) {c : V} (hd : deg x T c ≤ 2)
    (hm : ∀ t ∈ T, c ∈ t → ∀ m ∈ t, m ≠ c → ¬Shared T m)
    {P Q : E} (h : Frame (un (x c)) P Q) {t₁ t₂ t₃ : Finset V} (ht : through T c = {t₁, t₂, t₃}) (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    {φ a b g : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ag : a ≤ g) (bg : b ≤ g) (s : a + b + g = Real.pi / 2)
    (A1 : Az x c P Q φ t₁) (A2 : Az x c P Q (φ + a) t₂) (A3 : Az x c P Q (φ + a + b) t₃) :
    dir.real (Kept x T c) + ∑ u ∈ ((through T c).biUnion id).erase c, dir.real (Kept x T u) ≤
      0.0561595 - 0.0055 + ∑ u ∈ ((through T c).biUnion id).erase c, allow3 (deg x T u) := by
  have m1 := mem_through.1 (ht ▸ (by simp) : t₁ ∈ through T c)
  have m2 := mem_through.1 (ht ▸ (by simp) : t₂ ∈ through T c)
  have m3 := mem_through.1 (ht ▸ (by simp) : t₃ ∈ through T c)
  have hc : Shared T c := ⟨t₁, m1.1, t₂, m2.1, h12, m1.2, m2.2⟩
  obtain ⟨wa, wb, wc, Ha, Hb, Hc, HC⟩ := three_gaps a0 b0 ag bg s
  have B1 := base_le hx m1.1 m3.1 m2.1 (hm _ m1.1 m1.2) hc h A1 (τ := g) (by
    have := A3.down; rwa [show φ + a + b - Real.pi / 2 = φ - g by linarith] at this) A2 Hc Ha
  have B2 := base_le hx m2.1 m1.1 m3.1 (hm _ m2.1 m2.2) hc h A2 (τ := a) (by rwa [add_sub_cancel_right]) A3 Ha Hb
  have B3 := base_le hx m3.1 m2.1 m1.1 (hm _ m3.1 m3.2) hc h A3 (τ := b) (σ := g) (by rwa [add_sub_cancel_right])
    (by have := A1.up; rwa [show φ + Real.pi / 2 = φ + a + b + g by linarith] at this) Hb Hc
  -- the six mates
  have dis : ∀ s ∈ T, ∀ t ∈ T, c ∈ s → c ∈ t → s ≠ t → Disjoint (s.erase c) (t.erase c) := fun s hs t ht' cs ct st =>
    Finset.disjoint_left.2 fun u hu hu' => hm s hs cs u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
      ⟨s, hs, t, ht', st, Finset.mem_of_mem_erase hu, Finset.mem_of_mem_erase hu'⟩
  have six : ∀ f : V → ℝ, ∑ u ∈ ((through T c).biUnion id).erase c, f u = ∑ u ∈ t₁.erase c, f u + ∑ u ∈ t₂.erase c, f u +
      ∑ u ∈ t₃.erase c, f u := fun f => by
    rw [← Finset.sum_union (dis _ m1.1 _ m2.1 m1.2 m2.2 h12), ← Finset.sum_union (Finset.disjoint_union_left.2
      ⟨dis _ m1.1 _ m3.1 m1.2 m3.2 h13, dis _ m2.1 _ m3.1 m2.2 m3.2 h23⟩)]
    congr 1
    rw [ht]; ext u; simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id, Finset.mem_union]
    constructor
    · rintro ⟨h1, t, rfl | rfl | rfl, h2⟩ <;> tauto
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      exacts [⟨h1, _, Or.inl rfl, h2⟩, ⟨h1, _, Or.inr (Or.inl rfl), h2⟩, ⟨h1, _, Or.inr (Or.inr rfl), h2⟩]
  rw [six, six]
  -- the centre
  have sc : ∀ p, share p (x c) = ⟪p, un (x c)⟫_ℝ ^ 2 := fun p => SharedWinner.share_un p (hx.ne_zero c)
  set N := (T.biUnion id).filter (Extra (orthGraph x) T c) with hN
  have az : ∀ u : {u // u ∈ N}, ∃ θ : ℝ, ∀ p, share p (x u.1) = ⟪p, Mates.at' P Q θ⟫_ℝ ^ 2 :=
    fun u => azimuth h (hx.ne_zero _) (by
      rw [un, real_inner_smul_left, hx.orth _ _ (Finset.mem_filter.1 u.2).2.1, mul_zero])
  choose Θ hΘ using az
  have C := HC (φ := φ) (Φ := ![φ, φ + a, φ + a + b]) (Θ := Θ) h (by
    rintro η z ⟨i, hi⟩
    fin_cases i
    exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]) (by rw [Fintype.card_coe]; exact hd)
  have sub : Kept x T c ⊆ Loss (un (x c)) P Q ![φ, φ + a, φ + a + b] Θ := by
    rintro p ⟨⟨⟨r, hr, cr, hw⟩, u, ⟨hcu, hu, hex⟩, hlt⟩, -⟩
    have hex' : ∀ t ∈ T, c ∈ t → u ∉ t := fun t ht' ct ut => by
      rcases hex with h | h
      · exact h t ht' ct ut
      · exact hm t ht' ct u ut hcu.ne' h.2
    have hun : u ∈ N := by
      obtain ⟨t', ht', hut⟩ := hu
      exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t', ht', hut⟩, hcu, hex'⟩
    refine ⟨?_, ⟨u, hun⟩, by rw [← hΘ, ← sc]; exact hlt⟩
    have one : ∀ {ψ : ℝ}, Az x c P Q ψ r → ⟪p, Mates.at' P Q ψ⟫_ℝ ^ 2 < ⟪p, un (x c)⟫_ℝ ^ 2 ∧
        ⟪p, Mates.at' P Q (ψ + Real.pi / 2)⟫_ℝ ^ 2 < ⟪p, un (x c)⟫_ℝ ^ 2 := by
      rintro ψ ⟨m, m', e, mc, mc', -, h4, h5⟩
      exact ⟨by rw [← h4, ← sc]; exact hw m (by rw [e]; simp) mc, by rw [← h5, ← sc]; exact hw m' (by rw [e]; simp) mc'⟩
    have : r ∈ through T c := mem_through.2 ⟨hr, cr⟩
    rw [ht] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    exacts [⟨0, one A1⟩, ⟨1, one A2⟩, ⟨2, one A3⟩]
  have C' : dir.real (Kept x T c) ≤ dir.real (Loss (un (x c)) P Q ![φ, φ + a, φ + a + b] Θ) := measureReal_mono sub
  linarith

/-- Three bases with azimuths in order: turn until the last gap is the largest. -/
theorem sorted (hx : TakeOver.Position (orthGraph x) x) {c : V} (hd : deg x T c ≤ 2)
    (hm : ∀ t ∈ T, c ∈ t → ∀ m ∈ t, m ≠ c → ¬Shared T m)
    {P Q : E} (h : Frame (un (x c)) P Q) {t₁ t₂ t₃ : Finset V} (ht : through T c = {t₁, t₂, t₃}) (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    {φ₁ φ₂ φ₃ : ℝ} (o1 : φ₁ ≤ φ₂) (o2 : φ₂ ≤ φ₃) (o3 : φ₃ ≤ φ₁ + Real.pi / 2)
    (A1 : Az x c P Q φ₁ t₁) (A2 : Az x c P Q φ₂ t₂) (A3 : Az x c P Q φ₃ t₃) :
    dir.real (Kept x T c) + ∑ u ∈ ((through T c).biUnion id).erase c, dir.real (Kept x T u) ≤
      0.0561595 - 0.0055 + ∑ u ∈ ((through T c).biUnion id).erase c, allow3 (deg x T u) := by
  have r1 : through T c = {t₂, t₃, t₁} := by rw [ht]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have r2 : through T c = {t₃, t₁, t₂} := by rw [ht]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have go1 : φ₂ - φ₁ ≤ φ₁ + Real.pi / 2 - φ₃ → φ₃ - φ₂ ≤ φ₁ + Real.pi / 2 - φ₃ → _ := fun g1 g2 =>
    named hx hd hm h ht h12 h13 h23 (φ := φ₁) (a := φ₂ - φ₁) (b := φ₃ - φ₂) (g := φ₁ + Real.pi / 2 - φ₃) (by linarith) (by linarith) g1 g2 (by ring)
      A1 (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel, add_sub_cancel])
  have go2 : φ₃ - φ₂ ≤ φ₂ - φ₁ → φ₁ + Real.pi / 2 - φ₃ ≤ φ₂ - φ₁ → _ := fun g1 g2 =>
    named hx hd hm h r1 h23 h12.symm h13.symm (φ := φ₂) (a := φ₃ - φ₂) (b := φ₁ + Real.pi / 2 - φ₃) (g := φ₂ - φ₁) (by linarith) (by linarith) g1 g2 (by ring)
      A2 (by rwa [add_sub_cancel]) (by rw [add_sub_cancel, add_sub_cancel]; exact A1.up)
  have go3 : φ₁ + Real.pi / 2 - φ₃ ≤ φ₃ - φ₂ → φ₂ - φ₁ ≤ φ₃ - φ₂ → _ := fun g1 g2 =>
    named hx hd hm h r2 h13.symm h23.symm h12 (φ := φ₃) (a := φ₁ + Real.pi / 2 - φ₃) (b := φ₂ - φ₁) (g := φ₃ - φ₂) (by linarith) (by linarith) g1 g2 (by ring)
      A3 (by rw [add_sub_cancel]; exact A1.up) (by rw [add_sub_cancel, show φ₁ + Real.pi / 2 + (φ₂ - φ₁) = φ₂ + Real.pi / 2 by ring]; exact A2.up)
  rcases le_total (φ₂ - φ₁) (φ₃ - φ₂) with k1 | k1 <;> rcases le_total (φ₃ - φ₂) (φ₁ + Real.pi / 2 - φ₃) with k2 | k2 <;>
    rcases le_total (φ₂ - φ₁) (φ₁ + Real.pi / 2 - φ₃) with k3 | k3 <;>
    first
      | exact go1 (by linarith) (by linarith)
      | exact go2 (by linarith) (by linarith)
      | exact go3 (by linarith) (by linarith)

/-- **The angular estimate** for any ray in exactly three bases whose mates lie in one base each. -/
theorem estimate (hx : TakeOver.Position (orthGraph x) x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) {c : V}
    (h3 : (through T c).card = 3) (hd : deg x T c ≤ 2) (hm : ∀ t ∈ T, c ∈ t → ∀ m ∈ t, m ≠ c → ¬Shared T m) :
    dir.real (Kept x T c) + ∑ u ∈ ((through T c).biUnion id).erase c, dir.real (Kept x T u) ≤
      0.0561595 - 0.0055 + ∑ u ∈ ((through T c).biUnion id).erase c, allow3 (deg x T u) := by
  have hπ := Real.pi_pos
  have n := hx.ne_zero
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, ht⟩ := Finset.card_eq_three.1 h3
  have m1 := mem_through.1 (ht ▸ (by simp) : t₁ ∈ through T c)
  have m2 := mem_through.1 (ht ▸ (by simp) : t₂ ∈ through T c)
  have m3 := mem_through.1 (ht ▸ (by simp) : t₃ ∈ through T c)
  obtain ⟨a, a', g1, g2, g3, -⟩ := TakeOver.others (hT _ m1.1) m1.2
  have fs : Frame (un (x c)) (un (x a)) (un (x a')) := ⟨norm_un (n _), norm_un (n _), norm_un (n _),
    inner_un (hx.orth _ _ g1), inner_un (hx.orth _ _ g2), inner_un (hx.orth _ _ g3)⟩
  have ob : ∀ {u}, (orthGraph x).Adj c u → ⟪un (x c), x u⟫_ℝ = 0 := fun hu => by
    rw [un, real_inner_smul_left, hx.orth _ _ hu, mul_zero]
  have all : ∀ t ∈ T, c ∈ t → ∃ ψ, 0 ≤ ψ ∧ ψ < Real.pi / 2 ∧ Az x c (un (x a)) (un (x a')) ψ t := fun t ht' ct => by
    obtain ⟨b, b', k1, k2, k3, et⟩ := TakeOver.others (hT _ ht') ct
    obtain ⟨φ, l1, l2⟩ := azimuth_two fs (n b) (n b') (ob k1) (ob k2) (hx.orth _ _ k3)
    exact Az.reduce ⟨b, b', et, k1.ne', k2.ne', k3.ne, l1, l2⟩
  obtain ⟨φ₁, p1, q1, A1⟩ := all _ m1.1 m1.2
  obtain ⟨φ₂, p2, q2, A2⟩ := all _ m2.1 m2.2
  obtain ⟨φ₃, p3, q3, A3⟩ := all _ m3.1 m3.2
  have re : ∀ {S : Finset (Finset V)}, S = {t₁, t₂, t₃} → through T c = S := fun h => by rw [h, ht]
  rcases le_total φ₁ φ₂ with o1 | o1 <;> rcases le_total φ₂ φ₃ with o2 | o2
  · exact sorted hx hd hm fs ht h12 h13 h23 o1 o2 (by linarith) A1 A2 A3
  · rcases le_total φ₁ φ₃ with o3 | o3
    · exact sorted hx hd hm fs (t₁ := t₁) (t₂ := t₃) (t₃ := t₂) (by rw [ht, Finset.pair_comm]) h13 h12 h23.symm o3 o2 (by linarith) A1 A3 A2
    · exact sorted hx hd hm fs (t₁ := t₃) (t₂ := t₁) (t₃ := t₂) (re (by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
        h13.symm h23.symm h12 o3 o1 (by linarith) A3 A1 A2
  · rcases le_total φ₁ φ₃ with o3 | o3
    · exact sorted hx hd hm fs (t₁ := t₂) (t₂ := t₁) (t₃ := t₃) (re (by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
        h12.symm h23 h13 o1 o3 (by linarith) A2 A1 A3
    · exact sorted hx hd hm fs (t₁ := t₂) (t₂ := t₃) (t₃ := t₁) (re (by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
        h23 h12.symm h13.symm o2 o3 (by linarith) A2 A3 A1
  · exact sorted hx hd hm fs (t₁ := t₃) (t₂ := t₂) (t₃ := t₁) (re (by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
      h23.symm h13.symm h12.symm o2 o1 (by linarith) A3 A2 A1

end Rays

/-- **The angular estimate of the text** (024), with the saving `0.0055`. -/
theorem wingEstimate : WingEstimate := by
  intro V _ x T z H _ hd
  refine estimate (rays_position H.rays) (fun t ht => (H.full t).1 ht) H.r0 hd.le fun t ht ct m hm mc hs => ?_
  have h1 : m ≠ z 1 := fun h => H.apart1 t ht ct (h ▸ hm)
  have h2 : m ≠ z 2 := fun h => H.apart2 t ht ct (h ▸ hm)
  obtain ⟨s, hs, r, hr, sr, ms, mr⟩ := hs
  exact absurd (H.one m mc h1 h2) (not_le.2 (Finset.one_lt_card.2 ⟨s, mem_through.2 ⟨hs, ms⟩, r, mem_through.2 ⟨hr, mr⟩, sr⟩))

end SharedMate
