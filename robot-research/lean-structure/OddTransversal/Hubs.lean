import OddTransversal.Roots

/-! # Section 3: when the root is needed, the right angles inside `S` form a very small pattern -/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField SignField

namespace OddTransversal

/-! ### The pattern, for graphs -/

section Graph
variable {V : Type} {G : SimpleGraph V} {S A : Set V}

/-- The pattern with the set `A` of axes: axes are joined; two different neighbours in `S` of a member of `S` that is not an axis are joined; a member of `S` joined to two axes is one. -/
structure Hubs (G : SimpleGraph V) (S A : Set V) : Prop where
  sub : A ⊆ S
  adj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b
  nbrs : ∀ v ∈ S, v ∉ A → ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj v a → G.Adj v b → G.Adj a b
  third : ∀ v ∈ S, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj v a → G.Adj v b → v ∈ A

theorem Hubs.fork (h : Hubs G S A) {v : V} (hv : v ∈ S) (f : Fork G S v) : v ∈ A := by
  obtain ⟨a, ha, b, hb, ab, n, va, vb⟩ := f
  by_contra k
  exact n (h.nbrs v hv k a ha b hb ab va vb)

theorem Hubs.no_twoForks (h : Hubs G S A) : ¬TwoForks G S := fun ⟨v, hv, w, hw, vw, n, fv, fw⟩ => n (h.adj v (h.fork hv fv) w (h.fork hw fw) vw)

theorem Hubs.no_threeDegrees (h : Hubs G S A) : ¬ThreeDegrees G S := fun ⟨tf, a, ha, b, hb, c, hc, ab, ac, bc, da, db, dc⟩ => by
  have m : ∀ v ∈ S, DegreeTwo G S v → v ∈ A := fun v hv ⟨p, hp, q, hq, pq, vp, vq⟩ => h.fork hv ⟨p, hp, q, hq, pq, tf p hp v hv q hq vp.symm vq |> fun k => k, vp, vq⟩
  have a' := m a ha da; have b' := m b hb db; have c' := m c hc dc
  exact tf a ha b hb c hc (h.adj a a' b b' ab) (h.adj b b' c c' bc) (h.adj a a' c c' ac)

theorem Hubs.no_longCycle (h : Hubs G S A) (k4 : ∀ a b c d, G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d → ¬G.Adj c d) : ¬LongCycle G S := by
  rintro ⟨k, k3, c, inj, cS, ca⟩
  have dv : ∀ m : ℕ, 0 < m → m < 4 → (m : ZMod k) ≠ 0 := fun m h1 h2 e => by
    have := Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff m k).1 e); omega
  have d1 : (1 : ZMod k) ≠ 0 := by simpa using dv 1 (by norm_num) (by norm_num)
  have d2 : (2 : ZMod k) ≠ 0 := by simpa using dv 2 (by norm_num) (by norm_num)
  have d3 : (3 : ZMod k) ≠ 0 := by simpa using dv 3 (by norm_num) (by norm_num)
  have ne : ∀ i j, i - j ≠ 0 → c i ≠ c j := fun i j n e => n (sub_eq_zero.2 (inj e))
  -- of two consecutive rays one is an axis
  have two : ∀ i, c (i + 1) ∈ A ∨ c (i + 1 + 1) ∈ A := fun i => by
    by_contra q
    push Not at q
    have a := ca i; have b := ca (i + 1); have e := ca (i + 1 + 1)
    have n1 : c i ≠ c (i + 1 + 1) := ne _ _ (by ring_nf; exact neg_ne_zero.2 d2)
    have n2 : c (i + 1) ≠ c (i + 1 + 1 + 1) := ne _ _ (by ring_nf; exact neg_ne_zero.2 d2)
    have n3 : c i ≠ c (i + 1 + 1 + 1) := ne _ _ (by ring_nf; exact neg_ne_zero.2 d3)
    have p := h.nbrs _ (cS _) q.1 _ (cS i) _ (cS (i + 1 + 1)) n1 a.symm b
    have r := h.nbrs _ (cS _) q.2 _ (cS (i + 1)) _ (cS (i + 1 + 1 + 1)) n2 b.symm e
    have s := h.nbrs _ (cS _) q.1 _ (cS i) _ (cS (i + 1 + 1 + 1)) n3 a.symm r
    exact k4 _ _ _ _ a p s b r e
  -- so all are
  have all : ∀ i, c (i + 1) ∈ A := fun i => by
    by_contra q
    have a := (two i).resolve_left q
    have b : c i ∈ A := by
      have := two (i - 1)
      rw [sub_add_cancel] at this
      exact this.resolve_right q
    exact q (h.third _ (cS _) _ b _ a (ne _ _ (by ring_nf; exact neg_ne_zero.2 d2)) (ca i).symm (ca (i + 1)))
  have nz : ∀ y z : ZMod k, y = -z → z ≠ 0 → y ≠ 0 := fun y z e n => e ▸ neg_ne_zero.2 n
  have j := fun i j (n : i - j ≠ 0) => h.adj _ (all i) _ (all j) (ne (i + 1) (j + 1) (by rwa [add_sub_add_right_eq_sub]))
  exact k4 _ _ _ _ (j 0 1 (nz _ _ (by ring) d1)) (j 0 2 (nz _ _ (by ring) d2)) (j 0 3 (nz _ _ (by ring) d3)) (j 1 2 (nz _ _ (by ring) d1)) (j 1 3 (nz _ _ (by ring) d2))
    (j 2 3 (nz _ _ (by ring) d1))

end Graph

/-! ### Rays in three mutually perpendicular planes -/

variable {V : Type} {x : V → E} {S : Set V} {L K : Subfield ℝ} {f : Fin 3 → E}

theorem perp_iff (hf : Orthonormal ℝ f) {v w : V} (hv : x v ≠ 0) (hw : x w ≠ 0) : ⟪x v, x w⟫_ℝ = 0 ↔ ∑ i, cd f x v i * cd f x w i = 0 := by
  rw [cd_dot hf, div_eq_zero_iff, or_iff_left (mul_ne_zero (norm_ne_zero_iff.2 hv) (norm_ne_zero_iff.2 hw))]

/-- Proportional coordinates: one line. -/
theorem line_of (hf : Orthonormal ℝ f) {v w : V} (hv : x v ≠ 0) (hw : x w ≠ 0) (e : ∀ i j, cd f x v i * cd f x w j = cd f x v j * cd f x w i) : ∃ r : ℝ, x w = r • x v := by
  obtain ⟨m, hm⟩ := cd_exists hf hv
  have nv := norm_ne_zero_iff.2 hv
  refine ⟨‖x w‖ * (cd f x w m / cd f x v m) * ‖x v‖⁻¹, ?_⟩
  refine (cd_sum hf hw).trans (Eq.trans ?_ (congrArg (fun z => (‖x w‖ * (cd f x w m / cd f x v m) * ‖x v‖⁻¹) • z) (cd_sum hf hv)).symm)
  show _ = (‖x w‖ * (cd f x w m / cd f x v m) * ‖x v‖⁻¹) • ∑ i, (‖x v‖ * cd f x v i) • f i
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  congr 1
  have := e m i
  rw [show ‖x w‖ * (cd f x w m / cd f x v m) * ‖x v‖⁻¹ * (‖x v‖ * cd f x v i) = ‖x w‖ * (cd f x v i * cd f x w m / cd f x v m) by field_simp, ← this, mul_div_cancel_left₀ _ hm]

/-- The rays of `S` on the axes of `f`. -/
def axes (f : Fin 3 → E) (x : V → E) (S : Set V) : Set V := {v | v ∈ S ∧ ∃ i, cd f x v (i + 1) = 0 ∧ cd f x v (i + 2) = 0}

theorem axis_at (hf : Orthonormal ℝ f) {v : V} (hv : x v ≠ 0) {i : Fin 3} (h : cd f x v (i + 1) = 0 ∧ cd f x v (i + 2) = 0) : cd f x v i ≠ 0 := by
  obtain ⟨j, hj⟩ := cd_exists hf hv
  rcases cases3 i j with rfl | rfl | rfl
  exacts [hj, absurd h.1 hj, absurd h.2 hj]

section
variable (hf : Orthonormal ℝ f) (h0 : ∀ v ∈ S, x v ≠ 0) (h1 : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
include hf h0 h1

theorem same_axis {v w : V} (hv : v ∈ S) (hw : w ∈ S) {i : Fin 3} (a : cd f x v (i + 1) = 0 ∧ cd f x v (i + 2) = 0) (b : cd f x w (i + 1) = 0 ∧ cd f x w (i + 2) = 0) : v = w := by
  by_contra n
  obtain ⟨r, hr⟩ := line_of hf (h0 v hv) (h0 w hw) fun j k => by
    rcases cases3 i j with e | e | e <;> rcases cases3 i k with e' | e' | e' <;> simp only [e, e', a.1, a.2, b.1, b.2, mul_zero, zero_mul]
  exact h1 v hv w hw n r hr

theorem axes_adj : ∀ a ∈ axes f x S, ∀ b ∈ axes f x S, a ≠ b → (orthGraph x).Adj a b := by
  rintro a ⟨ha, i, hi⟩ b ⟨hb, j, hj⟩ ab
  refine ⟨ab, (perp_iff hf (h0 a ha) (h0 b hb)).2 ?_⟩
  have ij : j ≠ i := by rintro rfl; exact ab (same_axis hf h0 h1 ha hb hi hj)
  refine (sum3 _ i).trans ?_
  have z : cd f x b i = 0 := by
    rcases cases3 j i with e | e | e
    exacts [absurd e.symm ij, e ▸ hj.1, e ▸ hj.2]
  rw [z, hi.1, hi.2]; ring

theorem axes_third : ∀ v ∈ S, ∀ a ∈ axes f x S, ∀ b ∈ axes f x S, a ≠ b → (orthGraph x).Adj v a → (orthGraph x).Adj v b → v ∈ axes f x S := by
  rintro v hv a ⟨ha, i, hi⟩ b ⟨hb, j, hj⟩ ab va vb
  have ij : i ≠ j := by rintro rfl; exact ab (same_axis hf h0 h1 ha hb hi hj)
  have zero : ∀ {a i}, a ∈ S → cd f x a (i + 1) = 0 ∧ cd f x a (i + 2) = 0 → (orthGraph x).Adj v a → cd f x v i = 0 := fun {a i} ha hi va => by
    have := (perp_iff hf (h0 v hv) (h0 a ha)).1 va.2
    rw [sum3 _ i, hi.1, hi.2, mul_zero, mul_zero, add_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (axis_at hf (h0 a ha) hi)
  have zi := zero ha hi va; have zj := zero hb hj vb
  have : ∀ i j : Fin 3, i ≠ j → ∃ m : Fin 3, (i = m + 1 ∧ j = m + 2) ∨ (i = m + 2 ∧ j = m + 1) := by decide
  obtain ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := this i j ij
  · exact ⟨hv, m, zi, zj⟩
  · exact ⟨hv, m, zj, zi⟩

/-- **All rays in the three coordinate planes of a frame.** -/
theorem hubs_of_planes (hp : ∀ v ∈ S, ∃ i, cd f x v i = 0) : Hubs (orthGraph x) S (axes f x S) := by
  refine ⟨fun v h => h.1, axes_adj hf h0 h1, fun v hv nv a ha b hb ab va vb => ?_, axes_third hf h0 h1⟩
  obtain ⟨i, vi⟩ := hp v hv
  have v1 : cd f x v (i + 1) ≠ 0 := fun e => nv ⟨hv, i + 2, by rw [i21, i22]; exact ⟨vi, e⟩⟩
  have v2 : cd f x v (i + 2) ≠ 0 := fun e => nv ⟨hv, i + 1, by rw [i11, i12]; exact ⟨e, vi⟩⟩
  have pp : ∀ {a}, a ∈ S → (orthGraph x).Adj v a → cd f x v (i + 1) * cd f x a (i + 1) + cd f x v (i + 2) * cd f x a (i + 2) = 0 := fun {a} ha va => by
    have := (perp_iff hf (h0 v hv) (h0 a ha)).1 va.2
    rwa [sum3 _ i, vi, zero_mul, zero_add] at this
  -- a neighbour is the axis `i` or lies in the plane `i`
  have or' : ∀ {a}, a ∈ S → (orthGraph x).Adj v a → cd f x a i = 0 ∨ (cd f x a (i + 1) = 0 ∧ cd f x a (i + 2) = 0) := fun {a} ha va => by
    have p := pp ha va
    obtain ⟨j, hj⟩ := hp a ha
    rcases cases3 i j with rfl | rfl | rfl
    · exact Or.inl hj
    · rw [hj, mul_zero, zero_add] at p; exact Or.inr ⟨hj, (mul_eq_zero.1 p).resolve_left v2⟩
    · rw [hj, mul_zero, add_zero] at p; exact Or.inr ⟨(mul_eq_zero.1 p).resolve_left v1, hj⟩
  have pa := pp ha va; have pb := pp hb vb
  refine ⟨ab, (perp_iff hf (h0 a ha) (h0 b hb)).2 ?_⟩
  rw [sum3 _ i]
  rcases or' ha va with za | za <;> rcases or' hb vb with zb | zb
  · exfalso
    have q : cd f x a (i + 1) * cd f x b (i + 2) = cd f x a (i + 2) * cd f x b (i + 1) := by
      have : cd f x v (i + 1) * (cd f x a (i + 1) * cd f x b (i + 2) - cd f x a (i + 2) * cd f x b (i + 1)) = 0 := by linear_combination cd f x b (i + 2) * pa - cd f x a (i + 2) * pb
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left v1)
    obtain ⟨r, hr⟩ := line_of hf (h0 a ha) (h0 b hb) fun j k => by
      rcases cases3 i j with e | e | e <;> rcases cases3 i k with e' | e' | e' <;> rw [e, e'] <;> first | rfl | (simp only [za, zb]; ring) | linarith
    exact h1 a ha b hb ab r hr
  · rw [za, zb.1, zb.2]; ring
  · rw [zb, za.1, za.2]; ring
  · exact absurd (same_axis hf h0 h1 ha hb za zb) ab

/-- **All right angles between axes.** -/
theorem hubs_of_axes (ho : ∀ v ∈ S, ∀ w ∈ S, (orthGraph x).Adj v w → v ∈ axes f x S) : Hubs (orthGraph x) S (axes f x S) :=
  ⟨fun v h => h.1, axes_adj hf h0 h1, fun v hv nv a ha _ _ _ va _ => absurd (ho v hv a ha va) nv, axes_third hf h0 h1⟩

end

/-- Rays in the planes of a frame that is not normalised. -/
theorem planes_of_axes {b : Fin 3 → E} (hb : IsAxes b) (h : ∀ v ∈ S, ∃ i, ⟪b i, x v⟫_ℝ = 0) : ∃ f : Fin 3 → E, Orthonormal ℝ f ∧ ∀ v ∈ S, ∃ i, cd f x v i = 0 :=
  ⟨_, hb.orthonormal, fun v hv => by obtain ⟨i, hi⟩ := h v hv; exact ⟨i, by simp only [cd]; rw [real_inner_smul_left, hi]; simp⟩⟩

/-- **The dichotomy.**  `S` different rays with a perpendicular pair: they have coordinates over their own field, or the right angles between them follow the pattern `Hubs`. -/
theorem over_or_hubs (h0 : ∀ v ∈ S, x v ≠ 0) (h1 : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) {p q : V} (hp : p ∈ S) (hq : q ∈ S) (pq : ⟪x p, x q⟫_ℝ = 0) :
    Over (partField x S) x S ∨ ∃ A, Hubs (orthGraph x) S A := by
  obtain ⟨f, hf, k⟩ := exists_known h0 hp hq pq
  by_cases ex : ∃ u ∈ S, Inner (cd f x) u
  swap
  · push Not at ex
    refine Or.inr ⟨_, hubs_of_planes hf h0 h1 fun v hv => ?_⟩
    have := ex v hv
    unfold Inner at this
    push Not at this
    exact this
  by_cases all : ∃ u ∈ S, Inner (cd f x) u ∧ ∀ v ∈ S, ∀ i, T (cd f x) v u i ∈ partField x S
  · obtain ⟨s, l, -, hl, hK, e⟩ := k.scales
    exact Or.inl (over_of_scales hf h0 k le_rfl hl (hK _ le_rfl (e all ▸ Subfield.one_mem _)))
  right
  obtain ⟨u, hu, iu⟩ := ex
  have : ¬∀ v ∈ S, ∀ i, T (cd f x) v u i ∈ partField x S := fun k => all ⟨u, hu, iu, k⟩
  push Not at this
  obtain ⟨v, hv, j, hj⟩ := this
  obtain ⟨a, ha, na, -⟩ := (k.types hv hu).resolve_left fun k => hj (k j)
  have iv := k.inner_of na
  have ka : At (partField x S) (cd f x) v u a := fun m => ⟨fun q => by by_contra t; exact na m t q, fun q => q ▸ ha⟩
  by_cases two : ∀ w ∈ S, T (cd f x) w u a ∈ partField x S
  · -- two classes: turn the frame
    have cls := k.two_classes hu hv iu iv ka two
    have o : ∀ i j, ⟪f i, f j⟫_ℝ = if i = j then 1 else 0 := orthonormal_iff_ite.1 hf
    have d1 := n1 a; have d2 := n2 a
    have d3 : a + 1 ≠ a + 2 := by clear * -; revert a; decide
    let U1 := cd f x u (a + 1); let U2 := cd f x u (a + 2)
    have q : ∀ s t : ℝ, s ≠ 0 → s • f (a + 1) + t • f (a + 2) ≠ 0 := fun s t hs e => hs (by
      have := congrArg (fun z => ⟪f (a + 1), z⟫_ℝ) e
      simpa only [inner_add_right, real_inner_smul_right, o, if_true, if_neg d3, mul_one, mul_zero, add_zero, inner_zero_right] using this)
    have ax : IsAxes ![f a, U1 • f (a + 1) + U2 • f (a + 2), (-U2) • f (a + 1) + U1 • f (a + 2)] := by
      have o1 : ⟪f a, U1 • f (a + 1) + U2 • f (a + 2)⟫_ℝ = 0 := by simp [inner_add_right, real_inner_smul_right, o, d1.symm, d2.symm]
      have o2 : ⟪f a, (-U2) • f (a + 1) + U1 • f (a + 2)⟫_ℝ = 0 := by simp [inner_add_right, real_inner_smul_right, o, d1.symm, d2.symm]
      have o3 : ⟪U1 • f (a + 1) + U2 • f (a + 2), (-U2) • f (a + 1) + U1 • f (a + 2)⟫_ℝ = 0 := by
        simp only [inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left, o, d3, d3.symm, if_true, if_false]; ring
      refine ⟨fun i => ?_, fun i j ij => ?_⟩
      · fin_cases i
        exacts [hf.ne_zero a, q _ _ (iu _), q _ _ (neg_ne_zero.2 (iu _))]
      · fin_cases i <;> fin_cases j
        exacts [absurd rfl ij, o1, o2, by rw [real_inner_comm]; exact o1, absurd rfl ij, o3, by rw [real_inner_comm]; exact o2, by rw [real_inner_comm]; exact o3, absurd rfl ij]
    obtain ⟨g, hg, pl⟩ := planes_of_axes (x := x) (S := S) ax fun w hw => by
      have nw := norm_ne_zero_iff.2 (h0 w hw)
      have back : ∀ i, ⟪f i, x w⟫_ℝ = ‖x w‖ * cd f x w i := fun i => by unfold cd; field_simp
      rcases cls w hw with e | e | e
      · exact ⟨0, by show ⟪f a, x w⟫_ℝ = 0; rw [back, e, mul_zero]⟩
      · exact ⟨1, by show ⟪U1 • f (a + 1) + U2 • f (a + 2), x w⟫_ℝ = 0
                     rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, back, back]; linear_combination ‖x w‖ * e⟩
      · exact ⟨2, by show ⟪(-U2) • f (a + 1) + U1 • f (a + 2), x w⟫_ℝ = 0
                     rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, back, back]; linear_combination ‖x w‖ * e⟩
    exact ⟨_, hubs_of_planes hg h0 h1 pl⟩
  · -- three classes or more
    push Not at two
    obtain ⟨w, hw, nw⟩ := two
    obtain ⟨b, hb, nb, -⟩ := (k.types hw hu).resolve_left fun k => nw (k a)
    have iw := k.inner_of nb
    have kb : At (partField x S) (cd f x) w u b := fun m => ⟨fun q => by by_contra t; exact nb m t q, fun q => q ▸ hb⟩
    obtain ⟨h2, h3⟩ := k.three_classes hu hv hw iu iv iw (fun e => nw (by rw [e]; exact hb)) ka kb
    have on : ∀ y ∈ S, ¬Inner (cd f x) y → y ∈ axes f x S := fun y hy ny => by
      refine ⟨hy, ?_⟩
      have e0 := h3 y hy ny 0; have e1 := h3 y hy ny 1; have e2 := h3 y hy ny 2
      change cd f x y 1 * cd f x y 2 = 0 at e0
      change cd f x y 2 * cd f x y 0 = 0 at e1
      change cd f x y 0 * cd f x y 1 = 0 at e2
      by_cases z : cd f x y 0 = 0
      · rcases mul_eq_zero.1 e0 with z' | z'
        · exact ⟨2, z, z'⟩
        · exact ⟨1, z', z⟩
      · exact ⟨0, (mul_eq_zero.1 e2).resolve_left z, (mul_eq_zero.1 e1).resolve_right z⟩
    refine ⟨_, hubs_of_axes hf h0 h1 fun y hy z hz yz => on y hy fun iy => ?_⟩
    have s := (perp_iff hf (h0 y hy) (h0 z hz)).1 yz.2
    by_cases iz : Inner (cd f x) z
    · exact h2 y hy z hz iy iz s
    · obtain ⟨-, i, hi⟩ := on z hz iz
      rw [sum3 _ i, hi.1, hi.2, mul_zero, mul_zero, add_zero, add_zero] at s
      exact mul_ne_zero (iy i) (axis_at hf (h0 z hz) hi) s

/-- No four rays are pairwise at a right angle. -/
theorem no_four (h0 : ∀ v, x v ≠ 0) (a b c d : V) (ab : (orthGraph x).Adj a b) (ac : (orthGraph x).Adj a c) (ad : (orthGraph x).Adj a d) (bc : (orthGraph x).Adj b c)
    (bd : (orthGraph x).Adj b d) : ¬(orthGraph x).Adj c d := fun cd => by
  have li : LinearIndependent ℝ ![x a, x b, x c, x d] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => by fin_cases i <;> exact h0 _) fun i j ij => ?_
    fin_cases i <;> fin_cases j
    exacts [absurd rfl ij, ab.2, ac.2, ad.2, ab.symm.2, absurd rfl ij, bc.2, bd.2, ac.symm.2, bc.symm.2, absurd rfl ij, cd.2, ad.symm.2, bd.symm.2, cd.symm.2, absurd rfl ij]
  have := li.fintype_card_le_finrank
  simp at this

/-- **`F = L`** for every generating set with a perpendicular pair that passes one of the three tests. -/
theorem field_eq_of_test (hx : IsKS x) (hr : SevenPairs.reached x S = Set.univ) {p q : V} (hp : p ∈ S) (hq : q ∈ S) (pq : ⟪x p, x q⟫_ℝ = 0)
    (t : LongCycle (orthGraph x) S ∨ TwoForks (orthGraph x) S ∨ ThreeDegrees (orthGraph x) S) : cosField x = partField x S := by
  rcases over_or_hubs (fun v _ => hx.ne_zero v) (fun v _ w _ n => hx.not_parallel v w n) hp hq pq with o | ⟨A, h⟩
  · exact le_antisymm (cosField_le_of_over hx o hr) IslandField.partField_le_cosField
  · rcases t with t | t | t
    exacts [absurd t (h.no_longCycle (no_four hx.ne_zero)), absurd t h.no_twoForks, absurd t h.no_threeDegrees]

end OddTransversal
