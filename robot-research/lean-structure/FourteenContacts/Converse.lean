import FourteenContacts.Places
import FourteenContacts.Rigid

/-! The converse: every figure has `J = 31`, at most 25 on every eight, and `E = 14`. -/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace FourteenContacts

variable {V : Type} {x : V → E} {e : Fin 9 → Fin 3 → V}

theorem frame_of {f : Fin 3 → E} (F : Orthonormal ℝ f) : IsFrame (f 0) (f 1) (f 2) := ⟨F.1 0, F.1 1, F.1 2, F.2 (by decide), F.2 (by decide), F.2 (by decide)⟩

theorem along_co {f : Fin 3 → E} (F : IsFrame (f 0) (f 1) (f 2)) (z : Fin 3 → ℤ) : ∀ k, ⟪along f z, f k⟫_ℝ = z k := by
  obtain ⟨a, b, c, ab, ac, bc⟩ := F
  have a' : ⟪f 0, f 0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, a]; norm_num
  have b' : ⟪f 1, f 1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b]; norm_num
  have c' : ⟪f 2, f 2⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, c]; norm_num
  have ba : ⟪f 1, f 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  have ca : ⟪f 2, f 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact ac
  have cb : ⟪f 2, f 1⟫_ℝ = 0 := by rw [real_inner_comm]; exact bc
  intro k
  unfold along
  rw [Fin.sum_univ_three, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  fin_cases k
  · show (z 0 : ℝ) * ⟪f 0, f 0⟫_ℝ + z 1 * ⟪f 1, f 0⟫_ℝ + z 2 * ⟪f 2, f 0⟫_ℝ = z 0; rw [a', ba, ca]; ring
  · show (z 0 : ℝ) * ⟪f 0, f 1⟫_ℝ + z 1 * ⟪f 1, f 1⟫_ℝ + z 2 * ⟪f 2, f 1⟫_ℝ = z 1; rw [ab, b', cb]; ring
  · show (z 0 : ℝ) * ⟪f 0, f 2⟫_ℝ + z 1 * ⟪f 1, f 2⟫_ℝ + z 2 * ⟪f 2, f 2⟫_ℝ = z 2; rw [ac, bc, c']; ring

theorem axis_along (f : Fin 3 → E) : f 0 = along f ![1, 0, 0] := by simp [along, Fin.sum_univ_three]

/-- Twice the number of touching pairs, for a renumbering `g` into the table. -/
theorem twice_touching {n : ℕ} {y : Fin n → Fin 3 → V} {g : Fin n → Fin 9} (hg : Function.Injective g) (h : ∀ i j, Marked x y i j ↔ mkT (g i) (g j)) :
    2 * (touching x y).card = (((univ.image g) ×ˢ (univ.image g)).filter fun p => p.1 ≠ p.2 ∧ ¬mkT p.1 p.2).card := by
  have a : (touching x y).card = ((univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1 ∧ ¬Marked x y p.1 p.2).card := by
    refine card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p _ q _ k => ?_) fun p hp => ?_
    · have := mem_touching.1 hp; exact mem_filter.2 ⟨mem_univ _, this.1, fun m => this.2 m.symm⟩
    · rw [Prod.mk.injEq] at k; exact Prod.ext k.2 k.1
    · have := (mem_filter.1 hp).2; exact ⟨(p.2, p.1), mem_touching.2 ⟨this.1, fun m => this.2 m.symm⟩, rfl⟩
  have b : (touching x y).card + (touching x y).card = ((univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2 ∧ ¬Marked x y p.1 p.2).card := by
    conv_lhs => arg 2; rw [a]
    rw [← card_union_of_disjoint]
    · congr 1; ext p
      simp only [mem_union, mem_touching, mem_filter, mem_univ, true_and]
      constructor
      · rintro (h | h); exacts [⟨h.1.ne, h.2⟩, ⟨h.1.ne', h.2⟩]
      · rintro ⟨h1, h2⟩; rcases lt_or_gt_of_ne h1 with l | l; exacts [.inl ⟨l, h2⟩, .inr ⟨l, h2⟩]
    · refine disjoint_left.2 fun p h1 h2 => ?_
      exact lt_asymm (mem_touching.1 h1).1 (mem_filter.1 h2).2.1
  rw [two_mul, b]
  refine card_bij (fun p _ => (g p.1, g p.2)) (fun p hp => ?_) (fun p _ q _ k => ?_) fun p hp => ?_
  · have := (mem_filter.1 hp).2
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩, hg.ne this.1, fun m => this.2 ((h _ _).2 m)⟩
  · rw [Prod.mk.injEq] at k; exact Prod.ext (hg k.1) (hg k.2)
  · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hp
    obtain ⟨i, -, hi⟩ := mem_image.1 (mem_product.1 h1).1; obtain ⟨j, -, hj⟩ := mem_image.1 (mem_product.1 h1).2
    refine ⟨(i, j), mem_filter.2 ⟨mem_univ _, fun k => h2 ?_, fun m => h3 ?_⟩, Prod.ext hi hj⟩
    · rw [← hi, ← hj]; exact congrArg g k
    · rw [← hi, ← hj]; exact (h _ _).1 m

/-- **The counts**, from the two tables (equal rays, right angles). -/
theorem counts (σ : Equiv.Perm (Fin 9)) (τ : Fin 9 → Equiv.Perm (Fin 3)) (eq : ∀ i a j b, e (σ i) (τ i a) = e (σ j) (τ j b) ↔ cc i a = cc j b)
    (an : ∀ i a j b, ⟪x (e (σ i) (τ i a)), x (e (σ j) (τ j b))⟫_ℝ = 0 ↔ op i a j b = true) :
    (touching x e).card = 31 ∧ (∀ k : Fin 9, (touching x fun i : Fin 8 => e (k.succAbove i)).card ≤ 25) ∧ (contacts x e).card = 14 := by
  have sh : ∀ i j, Share e (σ i) (σ j) ↔ shT i j := fun i j => by
    constructor
    · rintro ⟨a, b, k⟩; exact ⟨(τ i).symm a, (τ j).symm b, (eq _ _ _ _).1 (by simpa using k)⟩
    · rintro ⟨a, b, k⟩; exact ⟨_, _, (eq _ _ _ _).2 k⟩
  have mk : ∀ i j, Marked x e (σ i) (σ j) ↔ mkT i j := fun i j => by
    unfold Marked mkT; rw [sh]
    refine or_congr Iff.rfl ⟨fun h a b => by rw [← Bool.not_eq_true, ← an]; exact h _ _, fun h a b k => ?_⟩
    have := h ((τ i).symm a) ((τ j).symm b)
    rw [← Bool.not_eq_true, ← an] at this; exact this (by simpa using k)
  have mk' : ∀ i j, Marked x e i j ↔ mkT (σ.symm i) (σ.symm j) := fun i j => by rw [← mk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨?_, fun k => ?_, ?_⟩
  · have := twice_touching (x := x) (y := e) σ.symm.injective mk'
    rw [image_univ_equiv] at this
    have c := count_all
    have : 2 * (touching x e).card = 62 := by rw [this]; convert c
    omega
  · have := twice_touching (x := x) (y := fun i : Fin 8 => e (k.succAbove i)) (g := fun i => σ.symm (k.succAbove i)) (σ.symm.injective.comp Fin.succAbove_right_injective) fun i j => mk' _ _
    have im : (univ.image fun i : Fin 8 => σ.symm (k.succAbove i)) = univ.erase (σ.symm k) := by
      ext m; simp only [mem_image, mem_univ, true_and, mem_erase, and_true]
      constructor
      · rintro ⟨i, rfl⟩ h; exact Fin.succAbove_ne k i (σ.symm.injective h)
      · intro h
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (x := σ m) (y := k) fun h' => h (by rw [← h', Equiv.symm_apply_apply])
        exact ⟨i, by rw [hi, Equiv.symm_apply_apply]⟩
    rw [im] at this
    have c := count_eight (σ.symm k)
    have : 2 * (touching x fun i : Fin 8 => e (k.succAbove i)).card ≤ 50 := by rw [this]; convert c
    omega
  · obtain ⟨code, hc⟩ : ∃ code : V → ℕ, ∀ i a, code (e (σ i) (τ i a)) = cc i a := ⟨fun v => if h : ∃ p : Fin 9 × Fin 3, e (σ p.1) (τ p.1 p.2) = v then cc h.choose.1 h.choose.2 else 0, fun i a => by
      have h : ∃ p : Fin 9 × Fin 3, e (σ p.1) (τ p.1 p.2) = e (σ i) (τ i a) := ⟨(i, a), rfl⟩
      simp only [dif_pos h]; exact (eq _ _ _ _).1 h.choose_spec⟩
    have mem : ∀ s, s ∈ contacts x e ↔ ∃ i j a b, i ≠ j ∧ ¬shT i j ∧ op i a j b = true ∧ s = s(e (σ i) (τ i a), e (σ j) (τ j b)) := fun s => by
      rw [mem_contacts]
      constructor
      · rintro ⟨⟨i, j⟩, lt, ns, a, b, rfl, z⟩
        refine ⟨σ.symm i, σ.symm j, (τ (σ.symm i)).symm a, (τ (σ.symm j)).symm b, σ.symm.injective.ne lt.ne, fun k => ns ?_, ?_, by simp⟩
        · rw [← sh] at k; simpa using k
        · rw [← an]; simpa using z
      · rintro ⟨i, j, a, b, ij, ns, z, rfl⟩
        rw [← sh] at ns; rw [← an] at z
        rcases lt_or_gt_of_ne (σ.injective.ne ij) with l | l
        · exact ⟨(σ i, σ j), l, ns, _, _, rfl, z⟩
        · exact ⟨(σ j, σ i), l, fun k => ns k.symm, _, _, Sym2.eq_swap, by rw [real_inner_comm]; exact z⟩
    let g : Sym2 V → ℕ × ℕ := Sym2.lift ⟨fun a b => (min (code a) (code b), max (code a) (code b)), fun a b => by simp only [min_comm, max_comm]⟩
    have hg : ∀ a b, g s(a, b) = (min (code a) (code b), max (code a) (code b)) := fun a b => rfl
    rw [← count_pairs, ← card_image_of_injOn (s := contacts x e) (f := g)]
    · refine congrArg Finset.card (Finset.ext fun p => ?_)
      refine mem_image.trans (Iff.trans ?_ (mem_pairsT p).symm)
      constructor
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨i, j, a, b, ij, ns, z, rfl⟩ := (mem s).1 hs
        exact ⟨i, j, a, b, ij, ns, z, by rw [hg, hc, hc]⟩
      · rintro ⟨i, j, a, b, ij, ns, z, rfl⟩
        exact ⟨_, (mem _).2 ⟨i, j, a, b, ij, ns, z, rfl⟩, by rw [hg, hc, hc]⟩
    · intro s hs t ht k
      obtain ⟨i, j, a, b, -, -, -, rfl⟩ := (mem s).1 hs
      obtain ⟨i', j', a', b', -, -, -, rfl⟩ := (mem t).1 ht
      rw [hg, hg, hc, hc, hc, hc, Prod.mk.injEq] at k
      rw [Sym2.eq_iff, eq, eq, eq, eq]; omega

/-- **The converse.** -/
theorem every_figure : EveryFigure := by
  rintro V x e f σ B ⟨F, hl, hX⟩ hF
  have I := frame_of F
  have co := along_co I
  have pick : ∀ i : Fin 9, ∃ τ : Equiv.Perm (Fin 3), ∀ a, known i a = true → ∃ r : ℝ, r ≠ 0 ∧ ∀ k, ⟪x (e (σ i) (τ a)), f k⟫_ℝ = r * vt i a k := fun i => by
    have go : ∀ {v : V} {r : ℝ} {z : Fin 3 → ℤ}, x v = r • along f z → r ≠ 0 ∧ ∀ k, ⟪x v, f k⟫_ℝ = r * z k := fun {v r z} h => by
      refine ⟨fun k => B.rays.1 v (by rw [h, k, zero_smul]), fun k => by rw [h, real_inner_smul_left, co]⟩
    rcases Nat.lt_or_ge i.val 6 with l | l
    · obtain ⟨τ, h⟩ := hl ⟨i.val, l⟩
      have e1 : Fin.castLE (by decide) (⟨i.val, l⟩ : Fin 6) = i := rfl
      refine ⟨τ, fun a _ => ?_⟩
      obtain ⟨r, hr⟩ := h a
      have v := vt_lines ⟨i.val, l⟩ a
      rw [e1] at v hr; rw [v]; exact ⟨r, go hr⟩
    · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, i = Fin.natAdd 6 j := ⟨⟨i.val - 6, by omega⟩, by ext; simp; omega⟩
      obtain ⟨a0, r, hr⟩ := hX j
      refine ⟨Equiv.swap 0 a0, fun a ha => ?_⟩
      rw [known_high, decide_eq_true_eq] at ha; subst ha
      rw [Equiv.swap_apply_left, vt_axis]
      rw [axis_along f] at hr; exact ⟨r, go hr⟩
  choose τ hk using pick
  have axis : ∀ i : Fin 9, ¬i.val < 6 → ∃ r : ℝ, r ≠ 0 ∧ x (e (σ i) (τ i 0)) = r • f 0 := fun i hi => by
    have kn : known i 0 = true := by simp [known]
    obtain ⟨r, r0, h⟩ := hk i 0 kn
    obtain ⟨-, v0, v1, v2⟩ := high_vec i 0 hi kn
    refine ⟨r, r0, smul_of I r ?_ ?_ ?_⟩
    · rw [h, v0, real_inner_self_eq_norm_sq, I.1]; norm_num
    · rw [h, v1, I.2.2.2.1]; norm_num
    · rw [h, v2, I.2.2.2.2.1]; norm_num
  have fr : ∀ i a, known i a = false → ⟪x (e (σ i) (τ i a)), f 0⟫_ℝ = 0 ∧ ⟪x (e (σ i) (τ i a)), f 1⟫_ℝ ≠ 0 ∧ ⟪x (e (σ i) (τ i a)), f 2⟫_ℝ ≠ 0 ∧ ⟪x (e (σ i) (τ i a)), f 1⟫_ℝ ≠ ⟪x (e (σ i) (τ i a)), f 2⟫_ℝ ∧
      ⟪x (e (σ i) (τ i a)), f 1⟫_ℝ ≠ -⟪x (e (σ i) (τ i a)), f 2⟫_ℝ := fun i a ha => by
    obtain ⟨i6, a0⟩ := not_known i a ha
    obtain ⟨r, r0, h⟩ := axis i i6
    have z := B.base (σ i) (τ i a) (τ i 0) ((τ i).injective.ne a0)
    rw [h, real_inner_smul_right, mul_eq_zero, or_iff_right r0] at z
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, i = Fin.natAdd 6 j := ⟨⟨i.val - 6, by omega⟩, by ext; simp; omega⟩
    have no := fun z hz r => hF j (τ i a) z hz r
    rw [← hj] at no
    have par : ∀ w ∈ [![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![0, 1, -1]], ∀ r : ℝ, ⟪x (e (σ i) (τ i a)), f 1⟫_ℝ = r * (w 1 : ℤ) → ⟪x (e (σ i) (τ i a)), f 2⟫_ℝ = r * (w 2 : ℤ) → (w 0 : ℤ) = 0 → False := fun w hw r h1 h2 h0 =>
      no w hw r (smul_of I r (by rw [z, co, h0]; simp) (by rw [h1, co]) (by rw [h2, co]))
    refine ⟨z, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
    · exact par ![0, 0, 1] (by simp) _ (by rw [k]; simp) (by simp; rfl) rfl
    · exact par ![0, 1, 0] (by simp) _ (by simp; rfl) (by rw [k]; simp) rfl
    · exact par ![0, 1, 1] (by simp) _ (by simp; rfl) (by rw [← k]; simp) rfl
    · exact par ![0, 1, -1] (by simp) _ (by simp; rfl) (by rw [k]; simp) rfl
  -- a fixed ray and a free one
  have mixed : ∀ i a j b, known i a = true → known j b = false → e (σ i) (τ i a) ≠ e (σ j) (τ j b) ∧ (⟪x (e (σ i) (τ i a)), x (e (σ j) (τ j b))⟫_ℝ = 0 ↔ 6 ≤ i.val) := fun i a j b ha hb => by
    obtain ⟨r, r0, h⟩ := hk i a ha
    obtain ⟨z, n1, n2, n3, n4⟩ := fr j b hb
    have in' : ⟪x (e (σ i) (τ i a)), x (e (σ j) (τ j b))⟫_ℝ = r * (vt i a 1 * ⟪x (e (σ j) (τ j b)), f 1⟫_ℝ + vt i a 2 * ⟪x (e (σ j) (τ j b)), f 2⟫_ℝ) := by rw [I.inner, z, h, h, h]; ring
    rcases Nat.lt_or_ge i.val 6 with l | l
    · obtain ⟨m0, m⟩ := low_vec i a l
      have cases : ∀ {p q u v : ℝ}, ¬(p = 0 ∧ q = 0) → (p = 0 ∨ q = 0 ∨ p = q ∨ p = -q) → u ≠ 0 → v ≠ 0 → u ≠ v → u ≠ -v → p * u + q * v ≠ 0 := fun {p q u v} m0 m u0 v0 uv uv' k => by
        rcases m with rfl | rfl | rfl | rfl
        · rw [zero_mul, zero_add, mul_eq_zero, or_iff_left v0] at k; exact m0 ⟨rfl, k⟩
        · rw [zero_mul, add_zero, mul_eq_zero, or_iff_left u0] at k; exact m0 ⟨k, rfl⟩
        · rw [← mul_add, mul_eq_zero] at k; exact k.elim (fun k => m0 ⟨k, k⟩) fun k => uv' (by linarith)
        · have : q * (v - u) = 0 := by linarith
          exact (mul_eq_zero.1 this).elim (fun k => m0 ⟨by rw [k, neg_zero], k⟩) fun k => uv (by linarith)
      have m0' : ¬((vt i a 1 : ℝ) = 0 ∧ (vt i a 2 : ℝ) = 0) := by exact_mod_cast m0
      have m' : (vt i a 1 : ℝ) = 0 ∨ (vt i a 2 : ℝ) = 0 ∨ (vt i a 1 : ℝ) = vt i a 2 ∨ (vt i a 1 : ℝ) = -vt i a 2 := by exact_mod_cast m
      have key := cases m0' m' n1 n2 n3 n4
      refine ⟨fun k => ?_, fun k => ?_, fun k => by omega⟩
      · rw [← k] at n1 n2 n3 n4; rw [h] at n1 n2; rw [h, h] at n3 n4
        rcases m' with q | q | q | q
        · exact n1 (by rw [q, mul_zero])
        · exact n2 (by rw [q, mul_zero])
        · exact n3 (by rw [q])
        · exact n4 (by rw [q]; ring)
      · rw [in', mul_eq_zero, or_iff_right r0] at k; exact (key k).elim
    · obtain ⟨-, v0, v1, v2⟩ := high_vec i a (by omega) ha
      refine ⟨fun k => ?_, fun _ => l, fun _ => by rw [in', v1, v2]; simp⟩
      rw [← k, h, v0] at z; simp [r0] at z
  have two : ∀ i a j b, known i a = true → known j b = true → (e (σ i) (τ i a) = e (σ j) (τ j b) ↔ cc i a = cc j b) ∧ (⟪x (e (σ i) (τ i a)), x (e (σ j) (τ j b))⟫_ℝ = 0 ↔ vt i a 0 * vt j b 0 + vt i a 1 * vt j b 1 + vt i a 2 * vt j b 2 = 0) := fun i a j b ha hb => by
    obtain ⟨r, r0, h⟩ := hk i a ha; obtain ⟨s, s0, g⟩ := hk j b hb
    refine ⟨⟨fun k => ?_, fun k => ?_⟩, ?_⟩
    · by_contra ne
      obtain ⟨m, l, ml⟩ := other_vec i a j b ha hb ne
      have a1 : r * (vt i a m : ℝ) = s * vt j b m := by rw [← h, ← g, k]
      have a2 : r * (vt i a l : ℝ) = s * vt j b l := by rw [← h, ← g, k]
      refine ml ?_
      have : (r * s) * ((vt i a m : ℝ) * vt j b l) = (r * s) * ((vt i a l : ℝ) * vt j b m) := by linear_combination s * (vt j b l : ℝ) * a1 - s * (vt j b m : ℝ) * a2
      exact_mod_cast mul_left_cancel₀ (mul_ne_zero r0 s0) this
    · have v := same_vec i a j b ha hb k
      by_contra ne
      have q : ∀ m, ⟪x (e (σ j) (τ j b)), f m⟫_ℝ = s / r * ⟪x (e (σ i) (τ i a)), f m⟫_ℝ := fun m => by rw [g, h, v]; field_simp
      exact B.rays.2 _ _ ne (s / r) (smul_of I _ (q 0) (q 1) (q 2))
    · have : ⟪x (e (σ i) (τ i a)), x (e (σ j) (τ j b))⟫_ℝ = (r * s) * ((vt i a 0 * vt j b 0 + vt i a 1 * vt j b 1 + vt i a 2 * vt j b 2 : ℤ) : ℝ) := by
        rw [I.inner, h, h, h, g, g, g]; push_cast; ring
      rw [this, mul_eq_zero, or_iff_right (mul_ne_zero r0 s0)]; exact_mod_cast Iff.rfl
  -- two free rays
  have mem : ∀ i a, e (σ i) (τ i a) ∈ StrongLinks.setOf e (σ i) := fun i a => StrongLinks.mem_setOf.2 ⟨_, rfl⟩
  have free : ∀ i a j b, known i a = false → known j b = false → (e (σ i) (τ i a) = e (σ j) (τ j b) ↔ i = j ∧ a = b) ∧ (⟪x (e (σ i) (τ i a)), x (e (σ j) (τ j b))⟫_ℝ = 0 ↔ i = j ∧ a ≠ b) := fun i a j b ha hb => by
    obtain ⟨i6, a0⟩ := not_known i a ha; obtain ⟨j6, b0⟩ := not_known j b hb
    have k0 : ∀ i, known i 0 = true := fun i => by simp [known]
    have X : e (σ i) (τ i 0) = e (σ j) (τ j 0) := by
      obtain ⟨r, r0, h⟩ := axis i i6; obtain ⟨s, s0, g⟩ := axis j j6
      by_contra ne
      exact B.rays.2 _ _ ne (s / r) (by rw [h, g, smul_smul, div_mul_cancel₀ _ r0])
    have inX : e (σ i) (τ i 0) ∈ StrongLinks.setOf e (σ j) := X ▸ mem j 0
    have ne : e (σ i) (τ i 0) ≠ e (σ i) (τ i a) := fun k => a0 ((τ i).injective (B.inj _ k)).symm
    have ne' : e (σ i) (τ i 0) ≠ e (σ j) (τ j b) := fun k => b0 ((τ j).injective (B.inj _ (X.symm.trans k))).symm
    have self : ⟪x (e (σ i) (τ i a)), x (e (σ i) (τ i a))⟫_ℝ ≠ 0 := by rw [inner_self_ne_zero]; exact B.rays.1 _
    refine ⟨⟨fun k => ?_, ?_⟩, fun k => ?_, ?_⟩
    · have ij : i = j := σ.injective (two_common B ne (mem i 0) (mem i a) inX (k ▸ mem j b))
      subst ij; exact ⟨rfl, (τ i).injective (B.inj _ k)⟩
    · rintro ⟨rfl, rfl⟩; rfl
    · have ij : i = j := by
        have w := third' B (mem i 0) (mem i a) ne (X ▸ inside B (mem j 0) (mem j b) fun q => b0 ((τ j).injective (B.inj _ q)).symm) (StrongLinks.adj_of B.rays k)
        exact σ.injective (two_common B ne' (mem i 0) w inX (mem j b))
      subst ij; exact ⟨rfl, fun ab => self (by subst ab; exact k)⟩
    · rintro ⟨rfl, ab⟩; exact B.base _ _ _ ((τ i).injective.ne ab)
  have main := counts (x := x) (e := e) σ τ (fun i a j b => by
      rcases ha : known i a with _ | _ <;> rcases hb : known j b with _ | _
      · rw [(free i a j b ha hb).1, free_free i a j b ha hb]
      · exact ⟨fun k => ((mixed j b i a hb ha).1 k.symm).elim, fun k => ((free_num j b i a hb ha).1 k.symm).elim⟩
      · exact ⟨fun k => ((mixed i a j b ha hb).1 k).elim, fun k => ((free_num i a j b ha hb).1 k).elim⟩
      · exact (two i a j b ha hb).1) fun i a j b => by
      unfold op
      rcases ha : known i a with _ | _ <;> rcases hb : known j b with _ | _
      · simpa using (free i a j b ha hb).2
      · rw [real_inner_comm]; simpa using (mixed j b i a hb ha).2
      · simpa using (mixed i a j b ha hb).2
      · simpa using (two i a j b ha hb).2
  exact ⟨⟨B, main.1, main.2.1⟩, main.2.2⟩

end FourteenContacts
