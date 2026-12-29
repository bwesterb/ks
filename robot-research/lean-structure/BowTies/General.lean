import BowTies.Main

/-!
# General forms

`𝕜` is ℝ or ℂ, `H` an inner product space over `𝕜`.

* Fans: `k` bases through one ray, in dimension 3 (real or complex).  Between two fans with `k` and
  `l` bases there are at most `k + l - 1` right angles, and at most `2k + 1`.
  Base = fan with 1 base, bow-tie = fan with 2.
* Colourings: any dimension, any family of sets of rays in place of the bases.
-/

open scoped InnerProductSpace ComplexConjugate
open Classical

namespace BowTies.General

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {V : Type*}

/-! ## Definitions -/

variable (𝕜) in
/-- The vectors `x v` stand for different rays: nonzero, no one a multiple of another. -/
structure Rays (x : V → H) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  not_parallel : ∀ v w, v ≠ w → ∀ r : 𝕜, x w ≠ r • x v

variable (𝕜) in
/-- Right angle. -/
def Perp (x : V → H) (v w : V) : Prop := inner 𝕜 (x v) (x w) = 0

/-- The other arm of the same base. -/
def flip {ι : Type*} (s : ι × Bool) : ι × Bool := (s.1, !s.2)

variable (𝕜) in
/-- A fan: bases `{c, a (i, false), a (i, true)}`, `i : ι`, through the ray `c`; all rays different. -/
structure Fan (x : V → H) {ι : Type*} (c : V) (a : ι × Bool → V) : Prop where
  centre : ∀ s, Perp 𝕜 x c (a s)
  partner : ∀ s, Perp 𝕜 x (a s) (a (flip s))
  different : Function.Injective a

/-- All rays of a fan: `none` is the centre. -/
def rays {ι : Type*} (c : V) (a : ι × Bool → V) : Option (ι × Bool) → V := fun o => o.elim c a

variable (𝕜) in
/-- The right angles between two families of rays. -/
noncomputable def perps (x : V → H) {α β : Type*} [Fintype α] [Fintype β] (P : α → V) (Q : β → V) :
    Finset (α × β) := {st | Perp 𝕜 x (P st.1) (Q st.2)}

variable (𝕜) in
/-- `cos²` of the angle of two rays. -/
noncomputable def cs (u v : H) : ℝ :=
  ‖inner 𝕜 ((‖u‖⁻¹ : 𝕜) • u) ((‖v‖⁻¹ : 𝕜) • v)‖ ^ 2

variable (𝕜) in
/-- Less than 45 degrees apart: `cos² > 1/2`, without denominators. -/
def Close (p v : H) : Prop := ‖p‖ ^ 2 * ‖v‖ ^ 2 < 2 * ‖inner 𝕜 p v‖ ^ 2

variable (𝕜) in
/-- `c` is a colouring of `S` for the family `𝓑` of sets of rays ("bases", of any size). -/
structure Colouring (x : V → H) (𝓑 : Set (Set V)) (S c : Set V) : Prop where
  subset : c ⊆ S
  not_perp : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → ¬Perp 𝕜 x v w
  meets : ∀ b ∈ 𝓑, b ⊆ S → ∃ v ∈ b, v ∈ c

/-! ## Geometry -/

theorem Perp.symm {x : V → H} {v w : V} (h : Perp 𝕜 x v w) : Perp 𝕜 x w v :=
  inner_eq_zero_symm.1 h

theorem Rays.ne {x : V → H} (hx : Rays 𝕜 x) {v w : V} (h : Perp 𝕜 x v w) : v ≠ w := by
  rintro rfl
  exact hx.ne_zero v (inner_self_eq_zero.1 h)

theorem no_four (hd : Module.finrank 𝕜 H = 3) {a b c u : H} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hu : u ≠ 0) (ab : inner 𝕜 a b = 0) (ac : inner 𝕜 a c = 0) (bc : inner 𝕜 b c = 0)
    (au : inner 𝕜 a u = 0) (bu : inner 𝕜 b u = 0) (cu : inner 𝕜 c u = 0) : False := by
  have : FiniteDimensional 𝕜 H := FiniteDimensional.of_finrank_pos (by omega)
  have h : LinearIndependent 𝕜 ![a, b, c, u] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i; fin_cases i <;> simpa
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        first | assumption | (apply inner_eq_zero_symm.1; assumption)
  have := h.fintype_card_le_finrank
  simp [hd] at this

/-- **No ring of four right angles**, real or complex, dimension 3. -/
theorem no_ring (hd : Module.finrank 𝕜 H = 3) {x : V → H} (hx : Rays 𝕜 x) {a b c d : V}
    (ac : a ≠ c) (bd : b ≠ d) (hab : Perp 𝕜 x a b) (hbc : Perp 𝕜 x b c) (hcd : Perp 𝕜 x c d)
    (hda : Perp 𝕜 x d a) : False := by
  have key : ∀ u v w : H, u ≠ 0 → inner 𝕜 w u = 0 → inner 𝕜 w v = 0 →
      inner 𝕜 w (v - (inner 𝕜 u v / inner 𝕜 u u) • u) = 0 ∧
      inner 𝕜 u (v - (inner 𝕜 u v / inner 𝕜 u u) • u) = 0 := by
    intro u v w hu h1 h2
    have : inner 𝕜 u u ≠ 0 := fun h => hu (inner_self_eq_zero.1 h)
    constructor
    · rw [inner_sub_right, inner_smul_right, h1, h2]; ring
    · rw [inner_sub_right, inner_smul_right]; field_simp; ring
  set b' := x d - (inner 𝕜 (x b) (x d) / inner 𝕜 (x b) (x b)) • x b with hb'
  set c' := x c - (inner 𝕜 (x a) (x c) / inner 𝕜 (x a) (x a)) • x a with hc'
  have h1 := key (x b) (x d) (x a) (hx.ne_zero b) hab hda.symm
  have h2 := key (x b) (x d) (x c) (hx.ne_zero b) hbc.symm hcd
  have h3 := key (x a) (x c) (x b) (hx.ne_zero a) hab.symm hbc
  have h4 := key (x a) (x c) b' (hx.ne_zero a) (inner_eq_zero_symm.1 h1.1) (inner_eq_zero_symm.1 h2.1)
  exact no_four hd (hx.ne_zero a) (hx.ne_zero b) (sub_ne_zero.2 (hx.not_parallel b d bd _))
    (sub_ne_zero.2 (hx.not_parallel a c ac _)) hab h1.1 h1.2 h4.2 h3.1 h4.1

theorem cs_comm (u v : H) : cs 𝕜 u v = cs 𝕜 v u := by
  unfold cs; rw [norm_inner_symm]

theorem cs_nonneg (u v : H) : 0 ≤ cs 𝕜 u v := sq_nonneg _

theorem cs_eq_zero {u v : H} (hu : u ≠ 0) (hv : v ≠ 0) : cs 𝕜 u v = 0 ↔ inner 𝕜 u v = 0 := by
  simp [cs, inner_smul_left, inner_smul_right, hu, hv]

theorem unit {u : H} (hu : u ≠ 0) : ‖(‖u‖⁻¹ : 𝕜) • u‖ = 1 := norm_smul_inv_norm hu

/-- An orthonormal basis through two orthogonal rays. -/
theorem exists_basis (hd : Module.finrank 𝕜 H = 3) {r s : H} (hr : r ≠ 0) (hs : s ≠ 0)
    (rs : inner 𝕜 r s = 0) : ∃ b : OrthonormalBasis (Fin 3) 𝕜 H,
      b 0 = (‖r‖⁻¹ : 𝕜) • r ∧ b 1 = (‖s‖⁻¹ : 𝕜) • s := by
  have : FiniteDimensional 𝕜 H := FiniteDimensional.of_finrank_pos (by omega)
  have sr := inner_eq_zero_symm.1 rs
  have ho : Orthonormal 𝕜 (({0, 1} : Set (Fin 3)).domRestrict
      ![(‖r‖⁻¹ : 𝕜) • r, (‖s‖⁻¹ : 𝕜) • s, 0]) := by
    constructor
    · rintro ⟨i, hi⟩
      rcases hi with rfl | rfl
      · exact unit hr
      · exact unit hs
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · change inner 𝕜 ((‖r‖⁻¹ : 𝕜) • r) ((‖s‖⁻¹ : 𝕜) • s) = 0
        simp [inner_smul_left, inner_smul_right, rs]
      · change inner 𝕜 ((‖s‖⁻¹ : 𝕜) • s) ((‖r‖⁻¹ : 𝕜) • r) = 0
        simp [inner_smul_left, inner_smul_right, sr]
      · exact absurd rfl hij
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp [hd])
  exact ⟨b, hb 0 (by simp), hb 1 (by simp)⟩

/-- **Path formula.**  A path of three right angles `c ⊥ r ⊥ s ⊥ f` in dimension 3 (real or complex):
`cos²(c,f) = (1 - cos²(r,f)) (1 - cos²(s,c))`. -/
theorem path_formula (hd : Module.finrank 𝕜 H = 3) {c r s f : H} (hc : c ≠ 0) (hr : r ≠ 0)
    (hs : s ≠ 0) (hf : f ≠ 0) (cr : inner 𝕜 c r = 0) (rs : inner 𝕜 r s = 0)
    (sf : inner 𝕜 s f = 0) : cs 𝕜 c f = (1 - cs 𝕜 r f) * (1 - cs 𝕜 s c) := by
  obtain ⟨b, b0, b1⟩ := exists_basis hd hr hs rs
  have nc := b.sum_sq_norm_inner_right ((‖c‖⁻¹ : 𝕜) • c)
  have nf := b.sum_sq_norm_inner_right ((‖f‖⁻¹ : 𝕜) • f)
  have ncf := b.sum_inner_mul_inner ((‖c‖⁻¹ : 𝕜) • c) ((‖f‖⁻¹ : 𝕜) • f)
  rw [Fin.sum_univ_three, unit hc] at nc
  rw [Fin.sum_univ_three, unit hf] at nf
  rw [Fin.sum_univ_three] at ncf
  have z1 : inner 𝕜 ((‖c‖⁻¹ : 𝕜) • c) (b 0) = 0 := by
    rw [b0]; simp [inner_smul_left, inner_smul_right, cr]
  have z2 : inner 𝕜 (b 1) ((‖f‖⁻¹ : 𝕜) • f) = 0 := by
    rw [b1]; simp [inner_smul_left, inner_smul_right, sf]
  have z1' := inner_eq_zero_symm.1 z1
  rw [z1, z2, zero_mul, mul_zero, zero_add, zero_add] at ncf
  rw [z1', norm_zero, b1] at nc
  rw [z2, norm_zero, b0] at nf
  have e1 : cs 𝕜 c f = ‖inner 𝕜 (b 2) ((‖c‖⁻¹ : 𝕜) • c)‖ ^ 2 *
      ‖inner 𝕜 (b 2) ((‖f‖⁻¹ : 𝕜) • f)‖ ^ 2 := by
    unfold cs
    rw [← ncf, norm_mul, mul_pow, norm_inner_symm]
  rw [e1]
  unfold cs
  have e2 := eq_sub_of_add_eq' nc
  have e3 := eq_sub_of_add_eq' nf
  rw [e2, e3]; ring

/-- `cos²` with the rays of a base: the sum is 1. -/
theorem base_sum (hd : Module.finrank 𝕜 H = 3) {a b c v : H} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hv : v ≠ 0) (ab : inner 𝕜 a b = 0) (ac : inner 𝕜 a c = 0) (bc : inner 𝕜 b c = 0) :
    cs 𝕜 a v + cs 𝕜 b v + cs 𝕜 c v = 1 := by
  obtain ⟨e, e0, e1⟩ := exists_basis hd ha hb ab
  have nc := e.sum_sq_norm_inner_right ((‖c‖⁻¹ : 𝕜) • c)
  have nv := e.sum_sq_norm_inner_right ((‖v‖⁻¹ : 𝕜) • v)
  have ncv := e.sum_inner_mul_inner ((‖c‖⁻¹ : 𝕜) • c) ((‖v‖⁻¹ : 𝕜) • v)
  rw [Fin.sum_univ_three, unit hc] at nc
  rw [Fin.sum_univ_three, unit hv] at nv
  rw [Fin.sum_univ_three] at ncv
  have z0 : inner 𝕜 (e 0) ((‖c‖⁻¹ : 𝕜) • c) = 0 := by
    rw [e0]; simp [inner_smul_left, inner_smul_right, ac]
  have z1 : inner 𝕜 (e 1) ((‖c‖⁻¹ : 𝕜) • c) = 0 := by
    rw [e1]; simp [inner_smul_left, inner_smul_right, bc]
  rw [inner_eq_zero_symm.1 z0, inner_eq_zero_symm.1 z1, zero_mul, zero_mul, zero_add, zero_add] at ncv
  rw [z0, z1, norm_zero] at nc
  have h2 : cs 𝕜 c v = ‖inner 𝕜 (e 2) ((‖v‖⁻¹ : 𝕜) • v)‖ ^ 2 := by
    unfold cs
    rw [← ncv, norm_mul, mul_pow, norm_inner_symm]
    have : ‖inner 𝕜 (e 2) ((‖c‖⁻¹ : 𝕜) • c)‖ ^ 2 = 1 := by linarith
    rw [this, one_mul]
  rw [h2]
  rw [e0, e1] at nv
  unfold cs
  linarith

/-! ## Fans -/

@[simp] theorem flip_flip {ι : Type*} (s : ι × Bool) : flip (flip s) = s := by simp [flip]

theorem flip_ne {ι : Type*} (s : ι × Bool) : flip s ≠ s := by
  intro h; have := congrArg Prod.snd h; simp [flip] at this

/-- `flip` as a permutation. -/
def flipEquiv (ι : Type*) : (ι × Bool) ≃ (ι × Bool) := ⟨flip, flip, flip_flip, flip_flip⟩

section Fans

variable {ι κ : Type*} {x : V → H} {c f : V} {a : ι × Bool → V} {d : κ × Bool → V}

/-- **A ray outside a fan is at a right angle to at most one ray of the fan.** -/
theorem ray_fan_unique (hd : Module.finrank 𝕜 H = 3) (hx : Rays 𝕜 x) (hU : Fan 𝕜 x f d) {r : V}
    (hr : ∀ o, r ≠ rays f d o) {o o' : Option (κ × Bool)} (h : Perp 𝕜 x r (rays f d o))
    (h' : Perp 𝕜 x r (rays f d o')) : o = o' := by
  have hf : r ≠ f := hr none
  have ha : ∀ t, r ≠ d t := fun t => hr (some t)
  have key : ∀ t, Perp 𝕜 x r f → ¬Perp 𝕜 x r (d t) := fun t h1 h2 =>
    no_ring hd hx (ha (flip t)) (hx.ne (hU.centre t)) h1 (hU.centre (flip t)) (hU.partner t).symm
      h2.symm
  rcases o with _ | t <;> rcases o' with _ | t'
  · rfl
  · exact absurd h' (key t' h)
  · exact absurd h (key t h')
  · by_contra hne
    have h1 : Perp 𝕜 x r (d t) := h
    have h2 : Perp 𝕜 x r (d t') := h'
    exact no_ring hd hx hf (fun e => hne (by rw [hU.different e])) h1 (hU.centre t).symm
      (hU.centre t') h2.symm

/-- **Two fans with equally many bases: the arms cannot all be matched by right angles.** -/
theorem no_matching [Fintype ι] [Fintype κ] [Nonempty ι] (hd : Module.finrank 𝕜 H = 3)
    (hx : Rays 𝕜 x) (hW : Fan 𝕜 x c a) (hU : Fan 𝕜 x f d)
    (hWU : ∀ o o', rays c a o ≠ rays f d o') (σ : (ι × Bool) ≃ (κ × Bool))
    (hσ : ∀ s, Perp 𝕜 x (a s) (d (σ s))) : False := by
  let A s := cs 𝕜 (x (a s)) (x f)
  let B t := cs 𝕜 (x (d t)) (x c)
  let G := cs 𝕜 (x c) (x f)
  have A0 : ∀ s, A s ≠ 0 := by
    intro s h
    have h1 : Perp 𝕜 x (a s) f := (cs_eq_zero (hx.ne_zero _) (hx.ne_zero _)).1 h
    exact absurd (ray_fan_unique hd hx hU (r := a s) (hWU (some s)) (o := none) (o' := some (σ s))
      h1 (hσ s)) (by simp)
  have B0 : ∀ t, B t ≠ 0 := by
    intro t h
    have h1 : Perp 𝕜 x (d t) c := (cs_eq_zero (hx.ne_zero _) (hx.ne_zero _)).1 h
    have h2 := (hσ (σ.symm t)).symm
    rw [σ.apply_symm_apply] at h2
    exact absurd (ray_fan_unique hd hx hW (r := d t) (fun o => (hWU o (some t)).symm) (o := none)
      (o' := some (σ.symm t)) h1 h2) (by simp)
  have path : ∀ s, G = (1 - A s) * (1 - B (σ s)) := fun s =>
    path_formula hd (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) (hW.centre s) (hσ s)
      (hU.centre (σ s)).symm
  have sA : ∀ s, G + A s + A (flip s) = 1 := fun s =>
    base_sum hd (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) (hW.centre s)
      (hW.centre _) (hW.partner s)
  have sB : ∀ t, G + B t + B (flip t) = 1 := by
    intro t
    have := base_sum hd (hx.ne_zero f) (hx.ne_zero (d t)) (hx.ne_zero (d (flip t))) (hx.ne_zero c)
      (hU.centre t) (hU.centre _) (hU.partner t)
    rwa [cs_comm (x f) (x c)] at this
  have step : ∀ s, A (flip s) * B (flip (σ s)) = A s * B (σ s) * G := by
    intro s
    have e1 : A (flip s) = (1 - A s) * B (σ s) := by linear_combination sA s - path s
    have e2 : B (flip (σ s)) = (1 - B (σ s)) * A s := by linear_combination sB (σ s) - path s
    rw [e1, e2, path s]; ring
  have prod : (∏ s, A (flip s) * B (flip (σ s))) = ∏ s, A s * B (σ s) * G :=
    Finset.prod_congr rfl (fun s _ => step s)
  have pA : ∏ s, A (flip s) = ∏ s, A s := (flipEquiv ι).prod_comp A
  have pB : ∏ s, B (flip (σ s)) = ∏ s, B (σ s) := by
    rw [σ.prod_comp (fun t => B (flip t)), σ.prod_comp B]
    exact (flipEquiv κ).prod_comp B
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, pA, pB,
    Finset.prod_const] at prod
  have hne : (∏ s, A s) * ∏ s, B (σ s) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => A0 s) (Finset.prod_ne_zero_iff.2 fun s _ => B0 _)
  have hG : G ^ (Finset.univ : Finset (ι × Bool)).card = 1 := by
    apply mul_left_cancel₀ hne
    rw [mul_one]; exact prod.symm
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hG1 : G < 1 := by
    have h1 : 0 < A (i, false) := lt_of_le_of_ne (cs_nonneg _ _) (A0 _).symm
    have h2 : 0 ≤ A (flip (i, false)) := cs_nonneg _ _
    have := sA (i, false)
    linarith
  have : G ^ (Finset.univ : Finset (ι × Bool)).card < 1 :=
    pow_lt_one₀ (cs_nonneg _ _) hG1 (Finset.card_ne_zero.2 ⟨(i, false), Finset.mem_univ _⟩)
  linarith

/-- Right angles between arms: at most two for each base of the first fan. -/
theorem arms_le [Fintype ι] [Fintype κ] (hd : Module.finrank 𝕜 H = 3)
    (hx : Rays 𝕜 x) (hU : Fan 𝕜 x f d) (hWU : ∀ o o', rays c a o ≠ rays f d o') :
    (perps 𝕜 x a d).card ≤ 2 * Fintype.card ι := by
  have hinj : Set.InjOn Prod.fst (perps 𝕜 x a d : Set ((ι × Bool) × (κ × Bool))) := by
    rintro ⟨s, t⟩ h ⟨s', t'⟩ h' (rfl : s = s')
    simp only [perps, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h h'
    have := ray_fan_unique hd hx hU (r := a s) (hWU (some s)) (o := some t) (o' := some t') h h'
    rw [Option.some.inj this]
  have := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (ι × Bool))) _
    (fun _ _ => Finset.mem_univ _) hinj
  simpa [mul_comm] using this

theorem perps_swap {α β : Type*} [Fintype α] [Fintype β] (P : α → V) (Q : β → V) :
    (perps 𝕜 x P Q).card = (perps 𝕜 x Q P).card := by
  apply Finset.card_bij (fun st _ => (st.2, st.1))
  · intro st h
    simp only [perps, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact h.symm
  · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  · rintro ⟨t, s⟩ h
    refine ⟨(s, t), ?_, rfl⟩
    simp only [perps, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact h.symm

/-- **Right angles between the arms of two fans** with `k ≥ 1` and `l ≥ 1` bases: at most
`k + l - 1`. -/
theorem arms_lt [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] (hd : Module.finrank 𝕜 H = 3)
    (hx : Rays 𝕜 x) (hW : Fan 𝕜 x c a) (hU : Fan 𝕜 x f d)
    (hWU : ∀ o o', rays c a o ≠ rays f d o') :
    (perps 𝕜 x a d).card < Fintype.card ι + Fintype.card κ := by
  have hUW : ∀ o o', rays f d o ≠ rays c a o' := fun o o' => (hWU o' o).symm
  have h1 := arms_le hd hx hU hWU
  have h2 := arms_le hd hx hW hUW
  rw [← perps_swap a d] at h2
  by_contra hn
  have hk : Fintype.card ι = Fintype.card κ := by omega
  have hP : (perps 𝕜 x a d).card = Fintype.card (ι × Bool) := by
    rw [Fintype.card_prod, Fintype.card_bool]; omega
  have hex : ∀ s, ∃ t, Perp 𝕜 x (a s) (d t) := by
    have himg : (perps 𝕜 x a d).image Prod.fst = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn, hP]
      rintro ⟨s, t⟩ h ⟨s', t'⟩ h' (rfl : s = s')
      simp only [perps, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h h'
      have := ray_fan_unique hd hx hU (r := a s) (hWU (some s)) (o := some t) (o' := some t') h h'
      rw [Option.some.inj this]
    intro s
    have hs : s ∈ (perps 𝕜 x a d).image Prod.fst := by rw [himg]; exact Finset.mem_univ _
    obtain ⟨⟨s', t⟩, h, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨t, by simpa [perps] using h⟩
  choose g hg using hex
  have ginj : Function.Injective g := by
    intro s s' e
    have h1 := (hg s).symm
    have h2 := (hg s').symm
    rw [← e] at h2
    exact Option.some.inj (ray_fan_unique hd hx hW (r := d (g s)) (hUW (some (g s)))
      (o := some s) (o' := some s') h1 h2)
  have gbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2 ⟨ginj, by simp [Fintype.card_prod, hk]⟩
  exact no_matching hd hx hW hU hWU (Equiv.ofBijective g gbij) hg

/-- All right angles, first count: every ray of the first fan has at most one. -/
theorem fans_le [Fintype ι] [Fintype κ] (hd : Module.finrank 𝕜 H = 3)
    (hx : Rays 𝕜 x) (hU : Fan 𝕜 x f d) (hWU : ∀ o o', rays c a o ≠ rays f d o') :
    (perps 𝕜 x (rays c a) (rays f d)).card ≤ 2 * Fintype.card ι + 1 := by
  have hinj : Set.InjOn Prod.fst (perps 𝕜 x (rays c a) (rays f d) :
      Set (Option (ι × Bool) × Option (κ × Bool))) := by
    rintro ⟨s, t⟩ h ⟨s', t'⟩ h' (rfl : s = s')
    simp only [perps, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h h'
    rw [ray_fan_unique hd hx hU (hWU s) h h']
  have := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Option (ι × Bool)))) _
    (fun _ _ => Finset.mem_univ _) hinj
  simpa [mul_comm] using this

/-- The case of a right angle between the first centre and an arm. -/
theorem fans_lt_centre [Fintype ι] [Fintype κ] [Nonempty ι] (hd : Module.finrank 𝕜 H = 3)
    (hx : Rays 𝕜 x) (hW : Fan 𝕜 x c a) (hU : Fan 𝕜 x f d)
    (hWU : ∀ o o', rays c a o ≠ rays f d o') {t : κ × Bool} (ht : Perp 𝕜 x c (d t)) :
    (perps 𝕜 x (rays c a) (rays f d)).card < Fintype.card ι + Fintype.card κ := by
  let κ' := {j : κ // j ≠ t.1}
  let d' : κ' × Bool → V := fun u => d (u.1.1, u.2)
  have hU' : Fan 𝕜 x f d' := by
    refine ⟨fun u => hU.centre _, fun u => hU.partner _, ?_⟩
    rintro ⟨⟨j, hj⟩, b⟩ ⟨⟨j', hj'⟩, b'⟩ h
    have := hU.different h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  have hWU' : ∀ o o', rays c a o ≠ rays f d' o' := by
    rintro o (_ | u)
    · exact hWU o none
    · exact hWU o (some (u.1.1, u.2))
  let g : (ι × Bool) × (κ' × Bool) → Option (ι × Bool) × Option (κ × Bool) :=
    fun st => (some st.1, some (st.2.1.1, st.2.2))
  have hsub : perps 𝕜 x (rays c a) (rays f d) ⊆
      insert (none, some t) ((perps 𝕜 x a d').image g) := by
    rintro ⟨o, o'⟩ h
    replace h : Perp 𝕜 x (rays c a o) (rays f d o') := by simpa [perps] using h
    rcases o with _ | s
    · rw [ray_fan_unique hd hx hU (hWU none) (o' := some t) h ht]
      exact Finset.mem_insert_self _ _
    rcases o' with _ | u
    · exact (no_ring hd hx (hWU none none) (hWU (some s) (some t)).symm ht (hU.centre t).symm
        (Perp.symm h) (hW.centre s).symm).elim
    have h' : Perp 𝕜 x (a s) (d u) := h
    have hu : u.1 ≠ t.1 := by
      intro e
      by_cases hut : u = t
      · subst hut
        exact absurd (ray_fan_unique hd hx hW (r := d u) (fun o => (hWU o (some u)).symm)
          (o := none) (o' := some s) ht.symm h'.symm) (by simp)
      · have hf : u = flip t := by
          rcases u with ⟨j, b⟩
          rcases t with ⟨j', b'⟩
          simp only at e
          subst e
          simp only [Prod.mk.injEq, true_and] at hut
          simp only [flip, Prod.mk.injEq, true_and]
          cases b <;> cases b' <;> simp_all
        subst hf
        exact no_ring hd hx (hWU none (some (flip t))) (hWU (some s) (some t)).symm ht
          (hU.partner t) h'.symm (hW.centre s).symm
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(s, (⟨u.1, hu⟩, u.2)), ?_, rfl⟩)
    simpa [perps] using h'
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h2 : ((perps 𝕜 x a d').image g).card ≤ (perps 𝕜 x a d').card := Finset.card_image_le
  have h3 : Fintype.card κ' = Fintype.card κ - 1 := by
    simp [κ', Fintype.card_subtype_compl]
  have h4 : 0 < Fintype.card κ := Fintype.card_pos_iff.2 ⟨t.1⟩
  have h5 : 0 < Fintype.card ι := Fintype.card_pos
  by_cases hne : Nonempty κ'
  · have := arms_lt hd hx hW hU' hWU'
    omega
  · rw [not_nonempty_iff] at hne
    have : (perps 𝕜 x a d').card = 0 := by
      rw [Finset.card_eq_zero]
      exact Finset.eq_empty_of_isEmpty _
    omega

/-- **Right angles between two fans** with `k ≥ 1` and `l ≥ 1` bases on different rays, arms and
centres counted: at most `k + l - 1`.  (`k = l = 1`: two bases, 1.  Base and bow-tie: 2.  Two
bow-ties: 3.)  Together with `fans_le`: at most `min (k + l - 1) (2k + 1) (2l + 1)`. -/
theorem fans_lt [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] (hd : Module.finrank 𝕜 H = 3)
    (hx : Rays 𝕜 x) (hW : Fan 𝕜 x c a) (hU : Fan 𝕜 x f d)
    (hWU : ∀ o o', rays c a o ≠ rays f d o') :
    (perps 𝕜 x (rays c a) (rays f d)).card < Fintype.card ι + Fintype.card κ := by
  have hUW : ∀ o o', rays f d o ≠ rays c a o' := fun o o' => (hWU o' o).symm
  have k1 : 0 < Fintype.card ι := Fintype.card_pos
  have l1 : 0 < Fintype.card κ := Fintype.card_pos
  by_cases h1 : ∃ t, Perp 𝕜 x c (d t)
  · obtain ⟨t, ht⟩ := h1
    exact fans_lt_centre hd hx hW hU hWU ht
  by_cases h2 : ∃ s, Perp 𝕜 x f (a s)
  · obtain ⟨s, hs⟩ := h2
    have := fans_lt_centre hd hx hU hW hUW hs
    rw [perps_swap] at this
    omega
  push Not at h1 h2
  by_cases h0 : Perp 𝕜 x c f
  · have hsub : perps 𝕜 x (rays c a) (rays f d) ⊆ {(none, none)} := by
      rintro ⟨o, o'⟩ h
      replace h : Perp 𝕜 x (rays c a o) (rays f d o') := by simpa [perps] using h
      rcases o with _ | s <;> rcases o' with _ | t
      · simp
      · exact absurd h (h1 t)
      · exact absurd (Perp.symm h) (h2 s)
      · exact (no_ring hd hx (hWU none (some t)) (hWU (some s) none).symm h0 (hU.centre t)
          (Perp.symm h) (hW.centre s).symm).elim
    have := Finset.card_le_card hsub
    simp at this
    omega
  · have hsub : perps 𝕜 x (rays c a) (rays f d) ⊆
        (perps 𝕜 x a d).image (fun st => (some st.1, some st.2)) := by
      rintro ⟨o, o'⟩ h
      replace h : Perp 𝕜 x (rays c a o) (rays f d o') := by simpa [perps] using h
      rcases o with _ | s <;> rcases o' with _ | t
      · exact absurd h h0
      · exact absurd h (h1 t)
      · exact absurd (Perp.symm h) (h2 s)
      · exact Finset.mem_image.2 ⟨(s, t), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩
    have h3 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h4 := arms_lt hd hx hW hU hWU
    omega

end Fans

/-! ## Colourings -/

/-- Two perpendicular vectors are not both less than 45 degrees from `p`.  Any dimension. -/
theorem close_not_perp {p u v : H} (hu : u ≠ 0) (hv : v ≠ 0) (pu : Close 𝕜 p u) (pv : Close 𝕜 p v) :
    inner 𝕜 u v ≠ 0 := by
  intro uv
  have vu := inner_eq_zero_symm.1 uv
  have ho : Orthonormal 𝕜 ![(‖u‖⁻¹ : 𝕜) • u, (‖v‖⁻¹ : 𝕜) • v] := by
    constructor
    · intro i; fin_cases i
      · exact unit hu
      · exact unit hv
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp [inner_smul_left, inner_smul_right, uv]
      · simp [inner_smul_left, inner_smul_right, vu]
      · exact absurd rfl hij
  have hb := ho.sum_inner_products_le (x := p) (s := Finset.univ)
  have nu : 0 < ‖u‖ := norm_pos_iff.2 hu
  have nv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have e : ∀ w : H, 0 < ‖w‖ → Close 𝕜 p w →
      ‖p‖ ^ 2 < 2 * ‖inner 𝕜 ((‖w‖⁻¹ : 𝕜) • w) p‖ ^ 2 := by
    intro w hw h
    unfold Close at h
    rw [inner_smul_left, norm_mul, mul_pow, norm_inner_symm]
    have : ‖(starRingEnd 𝕜) (‖w‖⁻¹ : 𝕜)‖ = ‖w‖⁻¹ := by simp
    rw [this, inv_pow, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc, inv_mul_eq_div,
      lt_div_iff₀ (pow_pos hw 2)]
    exact h
  have h1 := e u nu pu
  have h2 := e v nv pv
  rw [Fin.sum_univ_two] at hb
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb
  linarith

section Colour

variable {x : V → H} {𝓑 : Set (Set V)}

/-- **General cell lemma.**  Any dimension, real or complex, any uncolourable family `𝓑` of sets of
rays.  For every direction `p`, every set `D` of rays and every set `c` of rays without two
perpendicular members: a ray of `c` is perpendicular to a ray of `D` close to `p`, or some `b ∈ 𝓑`
has no ray in `c` and no ray of `D` close to `p`. -/
theorem cell_general (h0 : ∀ v, x v ≠ 0) (hU : ¬∃ c, Colouring 𝕜 x 𝓑 Set.univ c) (p : H)
    (D c : Set V) (hc : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → ¬Perp 𝕜 x v w) :
    (∃ v ∈ c, ∃ w ∈ D, Close 𝕜 p (x w) ∧ Perp 𝕜 x v w) ∨
      ∃ b ∈ 𝓑, ∀ v ∈ b, v ∉ c ∧ (v ∈ D → ¬Close 𝕜 p (x v)) := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  refine hU ⟨c ∪ {v | v ∈ D ∧ Close 𝕜 p (x v)}, fun _ _ => trivial, ?_, ?_⟩
  · rintro v (hv | hv) w (hw | hw) hvw
    · exact hc v hv w hw hvw
    · exact h1 v hv w hw.1 hw.2
    · exact fun o => h1 w hw v hv.1 hv.2 o.symm
    · exact close_not_perp (h0 _) (h0 _) hv.2 hw.2
  · intro b hb _
    obtain ⟨v, hv, h⟩ := h2 b hb
    by_cases hvc : v ∈ c
    · exact ⟨v, hv, Or.inl hvc⟩
    · exact ⟨v, hv, Or.inr (h hvc)⟩

/-- **The gaps cover all directions** (`c` empty, `D` everything): every direction `p` is 45 degrees
or more from all rays of some `b ∈ 𝓑`. -/
theorem gaps_cover (h0 : ∀ v, x v ≠ 0) (hU : ¬∃ c, Colouring 𝕜 x 𝓑 Set.univ c) (p : H) :
    ∃ b ∈ 𝓑, ∀ v ∈ b, ¬Close 𝕜 p (x v) := by
  rcases cell_general h0 hU p Set.univ ∅ (by simp) with ⟨v, hv, _⟩ | ⟨b, hb, h⟩
  · exact absurd hv (Set.notMem_empty v)
  · exact ⟨b, hb, fun v hv => (h v hv).2 trivial⟩

/-- **When is a new ray always 0?**  `w` a ray outside `C` that lies in no `b ∈ 𝓑` made of rays of
`C ∪ {w}`.  It is 0 in every colouring of `C ∪ {w}` exactly if every colouring of `C` has a 1
perpendicular to `w`. -/
theorem always_zero_iff (hx : Rays 𝕜 x) {C : Set V} {w : V} (hw : w ∉ C)
    (hb : ∀ b ∈ 𝓑, b ⊆ C ∪ {w} → w ∉ b) :
    (∀ c, Colouring 𝕜 x 𝓑 (C ∪ {w}) c → w ∉ c) ↔
      ∀ c, Colouring 𝕜 x 𝓑 C c → ∃ v ∈ c, Perp 𝕜 x w v := by
  constructor
  · intro h c hc
    by_contra hn
    push Not at hn
    refine h (insert w c) ⟨?_, ?_, ?_⟩ (Set.mem_insert _ _)
    · rintro v (rfl | hv)
      · exact Or.inr rfl
      · exact Or.inl (hc.subset hv)
    · rintro v (rfl | hv) v' (rfl | hv') hne
      · exact absurd rfl hne
      · exact hn v' hv'
      · exact fun o => hn v hv o.symm
      · exact hc.not_perp v hv v' hv' hne
    · intro b hbB hbS
      have hbC : b ⊆ C := fun v hv => (hbS hv).resolve_right (by
        rintro rfl; exact hb b hbB hbS hv)
      obtain ⟨v, hv, hvc⟩ := hc.meets b hbB hbC
      exact ⟨v, hv, Or.inr hvc⟩
  · intro h c hc hwc
    obtain ⟨v, hv, o⟩ := h (c ∩ C) ⟨Set.inter_subset_right,
      fun v hv v' hv' => hc.not_perp v hv.1 v' hv'.1, fun b hbB hbC => by
        obtain ⟨v, hv, hvc⟩ := hc.meets b hbB (hbC.trans Set.subset_union_left)
        exact ⟨v, hv, hvc, hbC hv⟩⟩
    exact hc.not_perp w hwc v hv.1 (hx.ne o) o

/-- **A base hung on a set, any size, any number of neighbours.**  `B` a set of rays outside `C`, the
only member of `𝓑` that is contained in `C ∪ B` and not in `C`.  A colouring `c` of `C` can be
continued exactly if some ray of `B` has no neighbour that is 1. -/
theorem hung_general {C B : Set V} (hBC : ∀ v ∈ B, v ∉ C) (hB : B ∈ 𝓑)
    (honly : ∀ b ∈ 𝓑, b ⊆ C ∪ B → b ⊆ C ∨ b = B) (hx : Rays 𝕜 x)
    {c : Set V} (hc : Colouring 𝕜 x 𝓑 C c) :
    (∃ c', Colouring 𝕜 x 𝓑 (C ∪ B) c' ∧ c' ∩ C = c) ↔ ∃ u ∈ B, ∀ v ∈ c, ¬Perp 𝕜 x u v := by
  constructor
  · rintro ⟨c', hc', rfl⟩
    obtain ⟨u, hu, huc⟩ := hc'.meets B hB Set.subset_union_right
    exact ⟨u, hu, fun v hv o => hc'.not_perp u huc v hv.1 (hx.ne o) o⟩
  · rintro ⟨u, hu, hn⟩
    refine ⟨insert u c, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro v (rfl | hv)
      · exact Or.inr hu
      · exact Or.inl (hc.subset hv)
    · rintro v (rfl | hv) v' (rfl | hv') hne
      · exact absurd rfl hne
      · exact hn v' hv'
      · exact fun o => hn v hv o.symm
      · exact hc.not_perp v hv v' hv' hne
    · intro b hb hbS
      rcases honly b hb hbS with h | rfl
      · obtain ⟨v, hv, hvc⟩ := hc.meets b hb h
        exact ⟨v, hv, Or.inr hvc⟩
      · exact ⟨u, hu, Or.inl rfl⟩
    · ext v
      constructor
      · rintro ⟨rfl | hv, hvC⟩
        · exact absurd hvC (hBC _ hu)
        · exact hv
      · exact fun hv => ⟨Or.inr hv, hc.subset hv⟩

end Colour

end BowTies.General
