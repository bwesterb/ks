import AnyDeletion.Many

/-!
# Two blockers: the projection equation (064k section 2)

`a`, `b` are the only two rays of `S` at a right angle to `v`.  Select `v` and drop `a`, `b`.  A leaf of a base at `a` or `b` is `Forced` if its partner is at a right angle to a retained ray
(`start`) or to a forced leaf of the other star (`step`).  If no base has two forced leaves there is a colouring: take the forced leaves, and in the other bases the leaf with the larger overlap
with `v` (`overlap`).  So some base has two forced leaves.  Every step multiplies the slope by `-a·b`, and the slopes of the two leaves of one base have a fixed product: this is equation (1).
Paths and cycles of contacts are not needed.
-/

open scoped InnerProductSpace
open TriangleRules CosineField OneFailure SignField

namespace AnyDeletion

variable {V : Type} {x : V → E} {S : Set V} {v a b : V}

/-- The two centres. -/
def cen (a b : V) (s : Bool) : V := cond s a b

/-- A base at the centre `s` that does not contain `v`. -/
def Star (x : V → E) (v a b : V) (s : Bool) (y z : V) : Prop := Base (orthGraph x) (cen a b s) y z ∧ y ≠ v ∧ z ≠ v

theorem Star.swap {s : Bool} {y z : V} (h : Star x v a b s y z) : Star x v a b s z y := ⟨Base.swap h.1, h.2.2, h.2.1⟩

/-- `Forced s y`: the leaf `y` at the centre `s` has to be selected. -/
inductive Forced (x : V → E) (S : Set V) (v a b : V) : Bool → V → Prop
  | start (s : Bool) (y z c : V) (h : Star x v a b s y z) (hc : c ∈ S) (nc : ¬(orthGraph x).Adj v c) (zc : (orthGraph x).Adj z c) : Forced x S v a b s y
  | step (s : Bool) (y y' z' : V) (f : Forced x S v a b s y) (h : Star x v a b (!s) y' z') (yz : (orthGraph x).Adj y z') : Forced x S v a b (!s) y'

theorem Forced.star {s : Bool} {y : V} (f : Forced x S v a b s y) : ∃ z, Star x v a b s y z := by
  cases f with
  | start s y z c h => exact ⟨z, h⟩
  | step s y y' z' f h => exact ⟨z', h⟩

section
variable (hx : IsKS x) (d : DeletionColouring (orthGraph x) S v) (hB : ∀ s, s ∈ blockers (orthGraph x) S v ↔ s = a ∨ s = b)
include hx d hB

omit hx d in
theorem cen_adj (s : Bool) : cen a b s ∈ S ∧ (orthGraph x).Adj v (cen a b s) := (hB _).2 (by cases s; exacts [Or.inr rfl, Or.inl rfl])

omit d in
/-- A leaf is not at a right angle to `v`. -/
theorem leaf_free {s : Bool} {y z : V} (h : Star x v a b s y z) : ¬(orthGraph x).Adj y v := fun k =>
  h.2.2 (apex (square_of_ks hx) h.1.1 h.1.2.1.symm h.1.2.2.symm (cen_adj hB s).2 k.symm)

/-- **Some base has two forced leaves.** -/
theorem conflict : ∃ s y z, Star x v a b s y z ∧ Forced x S v a b s y ∧ Forced x S v a b s z := by
  by_contra k
  have no : ∀ {s y z}, Star x v a b s y z → Forced x S v a b s y → ¬Forced x S v a b s z := fun {s y z} h f f' => k ⟨s, y, z, h, f, f'⟩
  have sq := square_of_ks hx
  obtain ⟨M, m1, m2, -⟩ := overlap (x := x) ⟨hx.ne_zero, hx.not_parallel⟩ (hx.ne_zero v) (U := fun n y z => ∃ s, n = cen a b s ∧ Star x v a b s y z)
    (by rintro n y z ⟨s, rfl, h⟩; exact ⟨h.1, by rw [real_inner_comm]; exact (cen_adj hB s).2.2⟩)
  let R : Set V := {c | c ∈ S ∧ ¬(orthGraph x).Adj v c}
  let P : Set V := {y | ∃ s, Forced x S v a b s y}
  let Q : Set V := {m | m ∈ M ∧ ∃ s z, Star x v a b s m z ∧ ¬Forced x S v a b s m ∧ ¬Forced x S v a b s z}
  have two : ∀ s s' : Bool, s' = s ∨ s' = !s := by decide
  -- leaves of one star at a right angle are partners
  have part : ∀ {s y z y' z'}, Star x v a b s y z → Star x v a b s y' z' → (orthGraph x).Adj y y' → z = y' := fun {s y z y' z'} h h' e =>
    apex sq h.1.1 h.1.2.1.symm h.1.2.2.symm h'.1.1.symm e.symm
  have PP : ∀ y ∈ P, ∀ y' ∈ P, ¬(orthGraph x).Adj y y' := by
    rintro y ⟨s, f⟩ y' ⟨s', f'⟩ e
    obtain ⟨z, h⟩ := f.star; obtain ⟨z', h'⟩ := f'.star
    rcases two s s' with rfl | rfl
    · exact no h f (part h h' e ▸ f')
    · exact no h' f' (.step s y z' y' f h'.swap e)
  have PQ : ∀ y ∈ P, ∀ m ∈ Q, ¬(orthGraph x).Adj y m := by
    rintro y ⟨s, f⟩ m ⟨-, s', z', h', n1, n2⟩ e
    obtain ⟨z, h⟩ := f.star
    rcases two s s' with rfl | rfl
    · exact n2 (part h' h e.symm ▸ f)
    · exact n2 (.step s y z' m f h'.swap e)
  have PR : ∀ y ∈ P, ∀ c ∈ R, ¬(orthGraph x).Adj y c := by
    rintro y ⟨s, f⟩ c ⟨hc, nc⟩ e
    obtain ⟨z, h⟩ := f.star
    exact no h f (.start s z y c h.swap hc nc e)
  have QR : ∀ m ∈ Q, ∀ c ∈ R, ¬(orthGraph x).Adj m c := by
    rintro m ⟨-, s, z, h, n1, n2⟩ c ⟨hc, nc⟩ e
    exact n2 (.start s z m c h.swap hc nc e)
  have Pv : ∀ y ∈ P, ¬(orthGraph x).Adj y v := by rintro y ⟨s, f⟩; obtain ⟨z, h⟩ := f.star; exact leaf_free hx hB h
  have Qv : ∀ m ∈ Q, ¬(orthGraph x).Adj m v := by rintro m ⟨-, s, z, h, -⟩; exact leaf_free hx hB h
  obtain ⟨p, q, r, hb, hp, hq, hr⟩ := noColouring_of_ks hx ({v} ∪ R ∪ P ∪ Q) (by
    rintro i (((rfl | hi) | hi) | hi) j (((rfl | hj) | hj) | hj) e
    exacts [e.ne rfl, hj.2 e, Pv _ hj e.symm, Qv _ hj e.symm, hi.2 e.symm, d.indep _ hi.1 _ hj.1 e, PR _ hj _ hi e.symm, QR _ hj _ hi e.symm,
      Pv _ hi e, PR _ hi _ hj e, PP _ hi _ hj e, PQ _ hi _ hj e, Qv _ hi e, QR _ hi _ hj e, PQ _ hj _ hi e.symm, m2 _ hi.1 _ hj.1 e])
  have nv : ∀ {w}, w ∉ ({v} ∪ R ∪ P ∪ Q : Set V) → w ≠ v := fun hw e => hw (Or.inl (Or.inl (Or.inl e)))
  have key : ∀ {t y z}, Base (orthGraph x) t y z → t ∉ ({v} ∪ R ∪ P ∪ Q : Set V) → y ∉ ({v} ∪ R ∪ P ∪ Q : Set V) → z ∉ ({v} ∪ R ∪ P ∪ Q : Set V) → t ∉ S := fun {t y z} hb ht hy hz tS => by
    have vt : (orthGraph x).Adj v t := by by_contra n; exact ht (Or.inl (Or.inl (Or.inr ⟨tS, n⟩)))
    obtain ⟨s, rfl⟩ : ∃ s, t = cen a b s := by
      rcases (hB t).1 ⟨tS, vt⟩ with e | e
      exacts [⟨true, e⟩, ⟨false, e⟩]
    have h : Star x v a b s y z := ⟨hb, nv hy, nv hz⟩
    have fy : ¬Forced x S v a b s y := fun f => hy (Or.inl (Or.inr ⟨s, f⟩))
    have fz : ¬Forced x S v a b s z := fun f => hz (Or.inl (Or.inr ⟨s, f⟩))
    rcases m1 _ y z ⟨s, rfl, h⟩ with m | m
    · exact hy (Or.inr ⟨m, s, z, h, fy, fz⟩)
    · exact hz (Or.inr ⟨m, s, y, h.swap, fz, fy⟩)
  rcases d.met p q r hb (nv hp) (nv hq) (nv hr) with m | m | m
  · exact key hb hp hq hr m
  · exact key (Base.rot hb) hq hp hr m
  · exact key (⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩ : Base (orthGraph x) r p q) hr hp hq m

end

/-! ### Slopes -/

/-- The unit vector of a ray. -/
noncomputable def U (x : V → E) (w : V) : E := ‖x w‖⁻¹ • x w

/-- The component along `v`, and the component along `b - (a·b) a` (for the centre `a`) or `a - (a·b) b` (for the centre `b`). -/
noncomputable def ht (x : V → E) (v w : V) : ℝ := g x v w
noncomputable def tr (x : V → E) (a b : V) (s : Bool) (w : V) : ℝ := g x (cen a b (!s)) w - g x a b * g x (cen a b s) w

section
variable (hx : IsKS x)
include hx

theorem g_self' (w : V) : g x w w = 1 := by
  have := norm_ne_zero_iff.2 (hx.ne_zero w)
  rw [g, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp

omit hx in
theorem g_zero {y z : V} (h : ⟪x y, x z⟫_ℝ = 0) : g x y z = 0 := by rw [g, real_inner_smul_left, real_inner_smul_right, h, mul_zero, mul_zero]

theorem g_eq_zero {y z : V} : g x y z = 0 ↔ ⟪x y, x z⟫_ℝ = 0 := by
  refine ⟨fun h => ?_, g_zero⟩
  rw [g, real_inner_smul_left, real_inner_smul_right] at h
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero y))))).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero z)))

variable (va : g x v a = 0) (vb : g x v b = 0) (ab : g x a b ^ 2 < 1)
include va vb ab

/-- Inner products in the frame of `a`, `v` and the third direction. -/
theorem frame (y z : V) : (1 - g x a b ^ 2) * g x y z = (1 - g x a b ^ 2) * (g x a y * g x a z + ht x v y * ht x v z) + (g x b y - g x a b * g x a y) * (g x b z - g x a b * g x a z) := by
  have aa : ⟪U x a, U x a⟫_ℝ = 1 := g_self' hx a
  have bb : ⟪U x b, U x b⟫_ℝ = 1 := g_self' hx b
  have vv : ⟪U x v, U x v⟫_ℝ = 1 := g_self' hx v
  have av : ⟪U x a, U x v⟫_ℝ = 0 := by rw [real_inner_comm]; exact va
  have vb' : ⟪U x v, U x b⟫_ℝ = 0 := vb
  have hab : ⟪U x a, U x b⟫_ℝ = g x a b := rfl
  have hba : ⟪U x b, U x a⟫_ℝ = g x a b := by rw [real_inner_comm]; rfl
  let N : E := U x b - g x a b • U x a
  have dot : ∀ w, ⟪N, U x w⟫_ℝ = g x b w - g x a b * g x a w := fun w => by simp only [N, inner_sub_left, real_inner_smul_left]; rfl
  have aN : ⟪U x a, N⟫_ℝ = 0 := by simp only [N, inner_sub_right, real_inner_smul_right, hab, aa]; ring
  have vN : ⟪U x v, N⟫_ℝ = 0 := by
    simp only [N, inner_sub_right, real_inner_smul_right, vb']; rw [real_inner_comm, av]; ring
  have NN : ⟪N, N⟫_ℝ = 1 - g x a b ^ 2 := by
    simp only [N, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left, hab, hba, aa, bb]; ring
  have D0 : (0 : ℝ) < 1 - g x a b ^ 2 := by linarith
  have a0 : U x a ≠ 0 := fun e => by rw [e, inner_zero_left] at aa; norm_num at aa
  have v0 : U x v ≠ 0 := fun e => by rw [e, inner_zero_left] at vv; norm_num at vv
  have N0 : N ≠ 0 := fun e => by rw [e, inner_zero_left] at NN; linarith
  have p := parseval a0 v0 N0 av aN vN (U x y) (U x z)
  rw [aa, vv, NN, real_inner_comm N (U x y), dot, dot, real_inner_comm (U x a) (U x y), real_inner_comm (U x v) (U x y)] at p
  change g x y z = g x a y * g x a z / 1 + ht x v y * ht x v z / 1 + (g x b y - g x a b * g x a y) * (g x b z - g x a b * g x a z) / (1 - g x a b ^ 2) at p
  rw [p]; field_simp

/-- The same at either centre, for a ray `y` at a right angle to the centre. -/
theorem plane (s : Bool) {y : V} (hy : g x (cen a b s) y = 0) (z : V) : (1 - g x a b ^ 2) * g x y z = (1 - g x a b ^ 2) * (ht x v y * ht x v z) + tr x a b s y * tr x a b s z := by
  cases s
  · have ab' : g x b a ^ 2 < 1 := by rw [g_comm]; exact ab
    have f := frame hx vb va ab' y z
    rw [g_comm b a] at f
    change g x b y = 0 at hy
    rw [hy] at f
    change _ = _ + (g x a y - g x a b * g x b y) * (g x a z - g x a b * g x b z)
    rw [hy]; linear_combination f
  · have f := frame hx va vb ab y z
    change g x a y = 0 at hy
    rw [hy] at f
    change _ = _ + (g x b y - g x a b * g x a y) * (g x b z - g x a b * g x a z)
    rw [hy]; linear_combination f

omit hx va vb ab in
/-- The third direction of the other centre. -/
theorem tr_other (s : Bool) {z : V} (hz : g x (cen a b (!s)) z = 0) : tr x a b s z = -g x a b * tr x a b (!s) z := by
  rw [tr, tr, hz, Bool.not_not]; ring

variable (hB : ∀ s, s ∈ blockers (orthGraph x) S v ↔ s = a ∨ s = b)
include hB

omit va vb ab in
theorem leaf_ht {s : Bool} {y z : V} (h : Star x v a b s y z) : ht x v y ≠ 0 := fun k =>
  leaf_free hx hB h ⟨h.2.1, by rw [real_inner_comm]; exact (g_eq_zero hx).1 k⟩

/-- The two leaves of one base. -/
theorem partners {s : Bool} {y z : V} (h : Star x v a b s y z) : (1 - g x a b ^ 2) * (ht x v y * ht x v z) + tr x a b s y * tr x a b s z = 0 := by
  rw [← plane hx va vb ab s (g_zero h.1.1.2) z, g_zero h.1.2.2.2, mul_zero]

/-- **The slope of a forced leaf**: that of a retained ray, at the same centre after an even number of steps and at the other one after an odd number, times `(-a·b)^i`. -/
theorem Forced.slope {s : Bool} {y : V} (f : Forced x S v a b s y) : ∃ c ∈ S, ¬(orthGraph x).Adj v c ∧ ht x v c ≠ 0 ∧ ∃ m : ℕ,
    (tr x a b s y * ht x v c = (g x a b ^ 2) ^ m * tr x a b s c * ht x v y) ∨ (tr x a b s y * ht x v c = -g x a b * (g x a b ^ 2) ^ m * tr x a b (!s) c * ht x v y) := by
  have D0 : (1 : ℝ) - g x a b ^ 2 ≠ 0 := by linarith
  induction f with
  | start s y z c h hc nc zc =>
    have hy := leaf_ht hx hB h; have hz := leaf_ht hx hB h.swap
    have p := partners hx va vb ab hB h
    have q := plane hx va vb ab s (g_zero h.1.2.1.2) c
    rw [g_zero zc.2, mul_zero] at q
    have cv : c ≠ v := fun e => by
      subst e
      exact leaf_free hx hB h.swap zc
    have h0 : ht x v c ≠ 0 := fun k => nc ⟨cv.symm, (g_eq_zero hx).1 k⟩
    have tz : tr x a b s z ≠ 0 := fun k => by
      rw [k, zero_mul, add_zero] at q
      exact mul_ne_zero D0 (mul_ne_zero hz h0) q.symm
    refine ⟨c, hc, nc, h0, 0, Or.inl ?_⟩
    refine mul_right_cancel₀ tz ?_
    linear_combination (ht x v c) * p + (ht x v y) * q
  | step s y y' z' f h yz ih =>
    obtain ⟨c, hc, nc, h0, m, e⟩ := ih
    obtain ⟨z, hs⟩ := f.star
    have hy := leaf_ht hx hB hs; have hy' := leaf_ht hx hB h; have hz' := leaf_ht hx hB h.swap
    have p := partners hx va vb ab hB h
    have q := plane hx va vb ab s (g_zero hs.1.1.2) z'
    rw [g_zero yz.2, mul_zero, tr_other s (g_zero h.1.2.1.2)] at q
    have tz : tr x a b (!s) z' ≠ 0 := fun k => by
      rw [k, mul_zero, mul_zero, add_zero] at q
      exact mul_ne_zero D0 (mul_ne_zero hy hz') q.symm
    -- one step
    have st : tr x a b (!s) y' * ht x v y = -g x a b * tr x a b s y * ht x v y' := by
      refine mul_right_cancel₀ tz ?_
      linear_combination (ht x v y) * p + (ht x v y') * q
    rcases e with e | e
    · refine ⟨c, hc, nc, h0, m, Or.inr ?_⟩
      rw [Bool.not_not]
      refine mul_right_cancel₀ hy ?_
      linear_combination (ht x v c) * st - g x a b * ht x v y' * e
    · refine ⟨c, hc, nc, h0, m + 1, Or.inl ?_⟩
      refine mul_right_cancel₀ hy ?_
      rw [pow_succ]
      linear_combination (ht x v c) * st - g x a b * ht x v y' * e

end

/-- **Equation (1)** for the four rays `a, b, c, d`, with `q = (a·b)^(2m)`: the even or the odd case. -/
def Projection (x : V → E) (a b c d : V) : Prop :=
  ∃ m : ℕ, let p := g x a b; let q := (p ^ 2) ^ m; let u := g x a c; let w := g x b c; let s := g x a d; let r := g x b d; let z := g x c d
    ((1 - p ^ 2) * z - (1 - p ^ 2 * q) * (u * s) - (1 - q) * (w * r) + p * ((1 - q) * (u * r) + (1 - q) * (w * s)) = 0) ∨
    ((1 - p ^ 2) * z - (1 - p ^ 2 * q) * (u * s) - (1 - p ^ 2 * q) * (w * r) + p * ((1 - p ^ 2 * q) * (u * r) + (1 - q) * (w * s)) = 0)

/-- **Section 2**: with exactly two blockers `a`, `b` there are retained rays `c`, `d` with equation (1), or with (1) after the exchange of `a` and `b`. -/
theorem projection (hx : IsKS x) (d : DeletionColouring (orthGraph x) S v) (ne : a ≠ b) (hB : ∀ s, s ∈ blockers (orthGraph x) S v ↔ s = a ∨ s = b) :
    ∃ c ∈ S, ∃ e ∈ S, ¬(orthGraph x).Adj v c ∧ ¬(orthGraph x).Adj v e ∧ ht x v c ≠ 0 ∧ ht x v e ≠ 0 ∧ (Projection x a b c e ∨ Projection x b a c e) := by
  have va : g x v a = 0 := g_zero ((hB a).2 (Or.inl rfl)).2.2
  have vb : g x v b = 0 := g_zero ((hB b).2 (Or.inr rfl)).2.2
  have ab : g x a b ^ 2 < 1 := (selection_of_indep hx d.indep).g_lt ((hB a).2 (Or.inl rfl)).1 ((hB b).2 (Or.inr rfl)).1 ne
  obtain ⟨s, y, z, h, f, f'⟩ := conflict hx d hB
  obtain ⟨c, hc, nc, c0, m, e⟩ := f.slope hx va vb ab hB
  obtain ⟨c', hc', nc', c0', m', e'⟩ := f'.slope hx va vb ab hB
  have p := partners hx va vb ab hB h
  have hy := leaf_ht hx hB h; have hz := leaf_ht hx hB h.swap
  have F := frame hx va vb ab c c'
  have yz := mul_ne_zero hy hz
  have pw : ∀ i j : ℕ, (g x a b ^ 2) ^ (i + j) = (g x a b ^ 2) ^ i * (g x a b ^ 2) ^ j := fun i j => pow_add _ _ _
  -- the product of the two slopes
  have even : ∀ s₀ k, tr x a b s y * ht x v c * (tr x a b s z * ht x v c') = (g x a b ^ 2) ^ k * (tr x a b s₀ c * tr x a b s₀ c') * (ht x v y * ht x v z) →
      (1 - g x a b ^ 2) * (ht x v c * ht x v c') + (g x a b ^ 2) ^ k * (tr x a b s₀ c * tr x a b s₀ c') = 0 := fun s₀ k e => by
    refine mul_right_cancel₀ yz ?_
    linear_combination (ht x v c * ht x v c') * p - e
  have odd : ∀ s₀ k, tr x a b s y * ht x v c * (tr x a b s z * ht x v c') = -g x a b * (g x a b ^ 2) ^ k * (tr x a b s₀ c * tr x a b (!s₀) c') * (ht x v y * ht x v z) →
      (1 - g x a b ^ 2) * (ht x v c * ht x v c') - g x a b * (g x a b ^ 2) ^ k * (tr x a b s₀ c * tr x a b (!s₀) c') = 0 := fun s₀ k e => by
    refine mul_right_cancel₀ yz ?_
    linear_combination (ht x v c * ht x v c') * p - e
  have Ev : ∀ s₀ k, (1 - g x a b ^ 2) * (ht x v c * ht x v c') + (g x a b ^ 2) ^ k * (tr x a b s₀ c * tr x a b s₀ c') = 0 → Projection x a b c c' ∨ Projection x b a c c' := fun s₀ k e => by
    cases s₀
    · refine Or.inr ⟨k, Or.inl ?_⟩
      change (1 - g x a b ^ 2) * (ht x v c * ht x v c') + (g x a b ^ 2) ^ k * ((g x a c - g x a b * g x b c) * (g x a c' - g x a b * g x b c')) = 0 at e
      simp only [g_comm b a]
      linear_combination e + F
    · refine Or.inl ⟨k, Or.inl ?_⟩
      change (1 - g x a b ^ 2) * (ht x v c * ht x v c') + (g x a b ^ 2) ^ k * ((g x b c - g x a b * g x a c) * (g x b c' - g x a b * g x a c')) = 0 at e
      linear_combination e + F
  have Od : ∀ s₀ k, (1 - g x a b ^ 2) * (ht x v c * ht x v c') - g x a b * (g x a b ^ 2) ^ k * (tr x a b s₀ c * tr x a b (!s₀) c') = 0 → Projection x a b c c' ∨ Projection x b a c c' := fun s₀ k e => by
    cases s₀
    · refine Or.inr ⟨k, Or.inr ?_⟩
      change (1 - g x a b ^ 2) * (ht x v c * ht x v c') - g x a b * (g x a b ^ 2) ^ k * ((g x a c - g x a b * g x b c) * (g x b c' - g x a b * g x a c')) = 0 at e
      simp only [g_comm b a]
      linear_combination e + F
    · refine Or.inl ⟨k, Or.inr ?_⟩
      change (1 - g x a b ^ 2) * (ht x v c * ht x v c') - g x a b * (g x a b ^ 2) ^ k * ((g x b c - g x a b * g x a c) * (g x a c' - g x a b * g x b c')) = 0 at e
      linear_combination e + F
  refine ⟨c, hc, c', hc', nc, nc', c0, c0', ?_⟩
  rcases e with e | e <;> rcases e' with e' | e'
  · exact Ev s (m + m') (even s _ (by rw [e, e', pw]; ring))
  · exact Od s (m + m') (odd s _ (by rw [e, e', pw]; ring))
  · refine Od (!s) (m + m') (odd (!s) _ ?_)
    rw [e, e', pw, Bool.not_not]; ring
  · exact Ev (!s) (m + m' + 1) (even (!s) _ (by rw [e, e', pw (m + m') 1, pw]; ring))

end AnyDeletion
