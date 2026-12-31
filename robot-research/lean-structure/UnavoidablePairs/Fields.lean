import UnavoidablePairs.Extend
import BowTies.Space
import TriangleRules.FrameGraph

/-! # Coordinates: a cross product costs nothing, a triangle with three labels at most one quadratic extension -/

open Classical TriangleRules EightOutsiders
open scoped InnerProductSpace

namespace UnavoidablePairs

lemma over_iff {K : Subfield ℝ} {p : E} : Over K p ↔ p ≠ 0 ∧ ∃ r : ℝ, r ≠ 0 ∧ ∀ i, r * p i ∈ K := by
  unfold Over LinearRelations.IsKRay
  simp

lemma Over.mono {K L : Subfield ℝ} (h : K ≤ L) {p : E} (hp : Over K p) : Over L p := by
  rw [over_iff] at hp ⊢
  obtain ⟨h0, r, hr, hi⟩ := hp
  exact ⟨h0, r, hr, fun i => h (hi i)⟩

/-- A nonzero multiple of a vector with coordinates in `K`. -/
lemma over_of_smul {K : Subfield ℝ} {p q : E} {r : ℝ} (hp : p ≠ 0) (h : p = r • q) (hq : ∀ i, q i ∈ K) : Over K p := by
  have hr : r ≠ 0 := by rintro rfl; exact hp (by rw [h, zero_smul])
  rw [over_iff]
  refine ⟨hp, r⁻¹, inv_ne_zero hr, fun i => ?_⟩
  have : r⁻¹ * p i = q i := by rw [h]; simp [hr]
  rw [this]; exact hq i

lemma Over.rep {K : Subfield ℝ} {p : E} (hp : Over K p) : ∃ r : ℝ, r ≠ 0 ∧ ∀ i, (r • p) i ∈ K := by
  rw [over_iff] at hp
  obtain ⟨_, r, hr, h⟩ := hp
  exact ⟨r, hr, fun i => by simpa using h i⟩

lemma cross_mem {K : Subfield ℝ} {p q : E} (hp : ∀ i, p i ∈ K) (hq : ∀ i, q i ∈ K) : ∀ i, cross p q i ∈ K := by
  intro i
  fin_cases i
  · exact K.sub_mem (K.mul_mem (hp 1) (hq 2)) (K.mul_mem (hp 2) (hq 1))
  · exact K.sub_mem (K.mul_mem (hp 2) (hq 0)) (K.mul_mem (hp 0) (hq 2))
  · exact K.sub_mem (K.mul_mem (hp 0) (hq 1)) (K.mul_mem (hp 1) (hq 0))

lemma inner_mem {K : Subfield ℝ} {p q : E} (hp : ∀ i, p i ∈ K) (hq : ∀ i, q i ∈ K) : ⟪p, q⟫_ℝ ∈ K := by
  rw [BowTies.inner_coord]
  exact K.add_mem (K.add_mem (K.mul_mem (hp 0) (hq 0)) (K.mul_mem (hp 1) (hq 1))) (K.mul_mem (hp 2) (hq 2))

lemma cross_smul (r s : ℝ) (p q : E) : cross (r • p) (s • q) = (r * s) • cross p q := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

lemma QuadStep.le {K L : Subfield ℝ} (h : QuadStep K L) : K ≤ L := by
  obtain ⟨u, _, rfl⟩ := h
  exact fun x hx => Subfield.subset_closure (.inl hx)

lemma QuadStep.refl (K : Subfield ℝ) : QuadStep K K :=
  ⟨0, ⟨0, K.zero_mem, 0, K.zero_mem, by ring⟩, by
    rw [Set.union_eq_left.2 (by rintro _ rfl; exact K.zero_mem), Subfield.closure_eq]⟩

/-- The third ray at right angles to two different rays. -/
lemma cross_over {K : Subfield ℝ} {x p q : E} (hx : x ≠ 0) (hp : Over K p) (hq : Over K q) (hpq : cross p q ≠ 0) (xp : ⟪x, p⟫_ℝ = 0) (xq : ⟪x, q⟫_ℝ = 0) :
    Over K x := by
  obtain ⟨r, hr, h1⟩ := hp.rep
  obtain ⟨s, hs, h2⟩ := hq.rep
  obtain ⟨c, hc⟩ := along_cross (BowTies.sym0 xp) (BowTies.sym0 xq) hpq
  refine over_of_smul (r := c * (r * s)⁻¹) (q := cross (r • p) (s • q)) hx ?_ (cross_mem h1 h2)
  rw [cross_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hr hs), mul_one]; exact hc

/-- **One triangle step**, for labels with coordinates in `K`. -/
lemma triangle_core {K : Subfield ℝ} {x y z p q r : E} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (xy : ⟪x, y⟫_ℝ = 0) (xz : ⟪x, z⟫_ℝ = 0) (yz : ⟪y, z⟫_ℝ = 0)
    (hp : ∀ i, p i ∈ K) (hq : ∀ i, q i ∈ K) (hr : ∀ i, r i ∈ K) (p0 : p ≠ 0) (xp : ⟪x, p⟫_ℝ = 0) (yq : ⟪y, q⟫_ℝ = 0) (zr : ⟪z, r⟫_ℝ = 0) (hpq : cross p q ≠ 0)
    (qr : ⟪q, r⟫_ℝ ≠ 0) (xq : cross x q ≠ 0) (xr : cross x r ≠ 0) : ∃ K₁, QuadStep K K₁ ∧ Over K₁ x ∧ Over K₁ y ∧ Over K₁ z := by
  set a := cross p q with ha
  set b := cross p a with hb
  have pa : ⟪p, a⟫_ℝ = 0 := inner_cross_left p q
  have pb : ⟪p, b⟫_ℝ = 0 := inner_cross_left p a
  have ab : ⟪a, b⟫_ℝ = 0 := inner_cross_right p a
  have b0 : b ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := parallel_of_cross p0 h
    rw [hc, real_inner_smul_right] at pa
    rcases mul_eq_zero.1 pa with h | h
    · exact hpq (by rw [hc, h, zero_smul])
    · exact (BowTies.inner_self_pos p0).ne' h
  obtain ⟨s, t, hst⟩ := BowTies.expand p0 hpq b0 pa pb ab xp
  obtain ⟨c, hc⟩ := along_cross xy (BowTies.sym0 yq) xq
  obtain ⟨d, hd⟩ := along_cross xz (BowTies.sym0 zr) xr
  have c0 : c ≠ 0 := by rintro rfl; exact hy (by rw [hc, zero_smul])
  have d0 : d ≠ 0 := by rintro rfl; exact hz (by rw [hd, zero_smul])
  have h1 : ⟪cross x q, cross x r⟫_ℝ = 0 := by
    rw [hc, hd, real_inner_smul_left, real_inner_smul_right] at yz
    simpa [c0, d0] using yz
  have h2 : ⟪a, a⟫_ℝ * (s ^ 2 * ⟪q, r⟫_ℝ + s * t * ⟪a, r⟫_ℝ + t ^ 2 * (⟪p, q⟫_ℝ * ⟪p, r⟫_ℝ)) = ⟪cross x q, cross x r⟫_ℝ := by
    rw [hst]
    simp only [hb, ha, BowTies.inner_coord, cross0, cross1, cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h1] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_left (BowTies.inner_self_pos hpq).ne'
  have t0 : t ≠ 0 := by
    rintro rfl
    have : s ^ 2 * ⟪q, r⟫_ℝ = 0 := by linarith
    have hs : s = 0 := by simpa [qr] using this
    exact hx (by rw [hst, hs, zero_smul, zero_smul, add_zero])
  have aK := cross_mem hp hq
  have bK := cross_mem hp aK
  let u := s / t
  let K₁ := Subfield.closure ((K : Set ℝ) ∪ {u})
  have hK : QuadStep K K₁ := by
    refine ⟨u, ⟨⟪a, r⟫_ℝ / ⟪q, r⟫_ℝ, K.div_mem (inner_mem aK hr) (inner_mem hq hr), ⟪p, q⟫_ℝ * ⟪p, r⟫_ℝ / ⟪q, r⟫_ℝ,
      K.div_mem (K.mul_mem (inner_mem hp hq) (inner_mem hp hr)) (inner_mem hq hr), ?_⟩, rfl⟩
    simp only [u]
    field_simp
    linarith
  have uK : u ∈ K₁ := Subfield.subset_closure (.inr rfl)
  have le := hK.le
  have xK : ∀ i, (u • a + b) i ∈ K₁ := fun i => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact K₁.add_mem (K₁.mul_mem uK (le (aK i))) (le (bK i))
  have hx' : x = t • (u • a + b) := by
    rw [hst, smul_add, smul_smul, mul_div_cancel₀ _ t0]
  refine ⟨K₁, hK, over_of_smul hx hx' xK, ?_, ?_⟩
  · refine over_of_smul (r := c * t) hy ?_ (cross_mem xK fun i => le (hq i))
    have := cross_smul t 1 (u • a + b) q
    rw [one_smul, mul_one, ← hx'] at this
    rw [hc, this, smul_smul]
  · refine over_of_smul (r := d * t) hz ?_ (cross_mem xK fun i => le (hr i))
    have := cross_smul t 1 (u • a + b) r
    rw [one_smul, mul_one, ← hx'] at this
    rw [hd, this, smul_smul]

section
variable {V : Type} {x : V → E}

lemma cross_ne (hx : BowTies.IsRays x) {v w : V} (h : v ≠ w) : cross (x v) (x w) ≠ 0 := by
  intro h0
  obtain ⟨r, hr⟩ := parallel_of_cross (hx.1 v) h0
  exact hx.2 v w h r hr

/-- The triangle step for vertices with labels outside the triangle. -/
theorem triangle_over (hx : BowTies.IsRays x) {K : Subfield ℝ} {u v w p q r : V} (uv : (orthGraph x).Adj u v) (uw : (orthGraph x).Adj u w)
    (vw : (orthGraph x).Adj v w) (up : (orthGraph x).Adj u p) (vq : (orthGraph x).Adj v q) (wr : (orthGraph x).Adj w r) (pw : p ≠ w) (qu : q ≠ u) (qw : q ≠ w)
    (ru : r ≠ u) (rv : r ≠ v) (hp : Over K (x p)) (hq : Over K (x q)) (hr : Over K (x r)) :
    ∃ K₁, QuadStep K K₁ ∧ Over K₁ (x u) ∧ Over K₁ (x v) ∧ Over K₁ (x w) := by
  have h4 := noFourCycle_rays hx
  have pq : p ≠ q := by
    rintro rfl
    exact h4 u p v w uv.ne pw up vq.symm vw uw.symm
  have qr : ⟪x q, x r⟫_ℝ ≠ 0 := by
    intro h0
    by_cases e : q = r
    · subst e; exact hx.1 q (inner_self_eq_zero.1 h0)
    · exact h4 v q r w rv.symm qw vq ⟨e, h0⟩ wr.symm vw.symm
  obtain ⟨a, a0, ha⟩ := hp.rep
  obtain ⟨b, b0, hb⟩ := hq.rep
  obtain ⟨c, c0, hc⟩ := hr.rep
  have one : ∀ s t : V, s ≠ t → ∀ b : ℝ, b ≠ 0 → cross (x s) (b • x t) ≠ 0 := by
    intro s t hst b hb h
    have := cross_smul 1 b (x s) (x t)
    rw [one_smul, h, one_mul] at this
    exact (smul_ne_zero hb (cross_ne hx hst)) this.symm
  refine triangle_core (hx.1 u) (hx.1 v) (hx.1 w) uv.2 uw.2 vw.2 ha hb hc (smul_ne_zero a0 (hx.1 p)) ?_ ?_ ?_ ?_ ?_ (one u q qu.symm b b0) (one u r ru.symm c c0)
  · rw [real_inner_smul_right, up.2, mul_zero]
  · rw [real_inner_smul_right, vq.2, mul_zero]
  · rw [real_inner_smul_right, wr.2, mul_zero]
  · rw [cross_smul]; exact smul_ne_zero (mul_ne_zero a0 b0) (cross_ne hx pq)
  · rw [real_inner_smul_right, real_inner_smul_left]; exact mul_ne_zero c0 (mul_ne_zero b0 qr)

theorem vertex_over (hx : BowTies.IsRays x) {K : Subfield ℝ} {u p q : V} (up : (orthGraph x).Adj u p) (uq : (orthGraph x).Adj u q) (pq : p ≠ q)
    (hp : Over K (x p)) (hq : Over K (x q)) : Over K (x u) := cross_over (hx.1 u) hp hq (cross_ne hx pq) up.2 uq.2

/-- `n` quadratic extensions one after another. -/
def Tower : ℕ → Subfield ℝ → Subfield ℝ → Prop
  | 0, K, L => L = K
  | n + 1, K, L => ∃ K₁, QuadStep K K₁ ∧ Tower n K₁ L

lemma Tower.refl : ∀ (n : ℕ) (K : Subfield ℝ), Tower n K K
  | 0, _ => rfl
  | n + 1, K => ⟨K, .refl K, Tower.refl n K⟩

lemma Tower.le : ∀ {n : ℕ} {K L : Subfield ℝ}, Tower n K L → K ≤ L
  | 0, _, _, h => by cases h; exact le_rfl
  | _ + 1, _, _, ⟨_, h, h'⟩ => h.le.trans (Tower.le h')

theorem placed_over (hx : BowTies.IsRays x) {Q : Set V} {e : ↥Qᶜ → ℕ} (he : Function.Injective e) {h : ℕ} (hlt : ∀ u, e u < h) {un : ℕ → Prop}
    (hun : ∀ u : ↥Qᶜ, ¬un (e u) → ∃ q ∈ Q, (orthGraph x).Adj u q) {n : ℕ} {S : Set ℕ} (hP : Placed h (push e (oadj (orthGraph x) Q)) un n S) :
    ∀ K : Subfield ℝ, (∀ q ∈ Q, Over K (x q)) → (∀ u, e u ∈ S → Over K (x u)) → ∃ L, Tower n K L ∧ ∀ u : ↥Qᶜ, Over L (x u) := by
  induction hP with
  | done n S hS => exact fun K _ h2 => ⟨K, .refl n K, fun u => h2 u (hS _ (hlt u))⟩
  | cross n S i j hij hj hl _ ih =>
    intro K h1 h2
    refine ih K h1 fun u hu => ?_
    rcases hu with rfl | hu
    · obtain ⟨u', w, hu', rfl, uw⟩ := hij
      obtain rfl := he hu'
      rcases hl with hl | ⟨_, hkj, ⟨u'', k, hu'', rfl, uk⟩, hk⟩
      · obtain ⟨q, hq, uq⟩ := hun u' hl
        exact vertex_over hx uw uq (fun h => w.2 (h ▸ hq)) (h2 w hj) (h1 q hq)
      · obtain rfl := he hu''
        exact vertex_over hx uw uk (fun h => hkj (congrArg e (Subtype.ext h)).symm) (h2 w hj) (h2 k hk)
    · exact h2 u hu
  | triangle n S a b c ab ac bc na nb nc la lb lc _ ih =>
    intro K h1 h2
    obtain ⟨a, b, rfl, rfl, ab⟩ := ab
    obtain ⟨a', c, ha, rfl, ac⟩ := ac
    obtain rfl := he ha
    obtain ⟨b', c', hb, hc, bc⟩ := bc
    obtain rfl := he hb
    obtain rfl := he hc
    have label : ∀ u : ↥Qᶜ, (¬un (e u) ∨ ∃ k, push e (oadj (orthGraph x) Q) (e u) k ∧ k ∈ S) →
        ∃ p, (orthGraph x).Adj u p ∧ Over K (x p) ∧ ∀ w : ↥Qᶜ, e w ∉ S → p ≠ w := by
      rintro u (h | ⟨_, ⟨u', k, hu, rfl, uk⟩, hk⟩)
      · obtain ⟨q, hq, uq⟩ := hun u h
        exact ⟨q, uq, h1 q hq, fun w _ h => w.2 (h ▸ hq)⟩
      · obtain rfl := he hu
        exact ⟨k, uk, h2 k hk, fun w hw h => hw (by rw [← show k = w from Subtype.ext h]; exact hk)⟩
    obtain ⟨p, p1, p2, p3⟩ := label a' la
    obtain ⟨q, q1, q2, q3⟩ := label b' lb
    obtain ⟨r, r1, r2, r3⟩ := label c' lc
    obtain ⟨K₁, hK, o1, o2, o3⟩ := triangle_over hx ab ac bc p1 q1 r1 (p3 c' nc) (q3 a' na) (q3 c' nc) (r3 a' na) (r3 b' nb) p2 q2 r2
    obtain ⟨L, hL, h3⟩ := ih K₁ (fun q hq => (h1 q hq).mono hK.le) fun u hu => by
      rcases hu with h | h | h | h
      · rw [he h]; exact o1
      · rw [he h]; exact o2
      · rw [he h]; exact o3
      · exact (h2 u h).mono hK.le
    exact ⟨L, ⟨K₁, hK, hL⟩, h3⟩

end

end UnavoidablePairs
