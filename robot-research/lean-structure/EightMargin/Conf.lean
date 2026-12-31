import EightMargin.Rows
import SevenApart.Residual
import NineRequired.Conf

/-!
# From bases to sign models (027d, "Sign exclusions with tilted pair planes")

`act v d`: the rays with height more than `d` ("active").  A base is *touched* if one of its rays is not active ("pair").  Two bases are *in
contact* (`InC`) if they are disjoint and have active rays at a right angle.
`Conf.no_A`, …: the rows of the table for bases; in `no_B`, `no_C`, `no_D` the bases without contact must not share an active ray.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart
open NineRequired (labelG expand disj_of_orth)

namespace EightMargin

variable {V : Type} {x : V → E} {v : E} {d : ℝ}

/-- The active rays: height more than `d`. -/
def act (x : V → E) (v : E) (d : ℝ) : Set V := {a | d < cosSq v (x a)}

/-- Two bases are in contact. -/
def InC (x : V → E) (A : Set V) (S T : Finset V) : Prop := ∃ a b, Contact x A S T a b

/-- One ray is not active. -/
def Touched (A : Set V) (t : Finset V) : Prop := ∃ a ∈ t, a ∉ A

theorem _root_.SevenApart.Contact.symm {A : Set V} {S T : Finset V} {a b : V} (h : Contact x A S T a b) : Contact x A T S b a :=
  ⟨h.disj.symm, h.memT, h.memS, h.avT, h.avS, by rw [real_inner_comm]; exact h.orth⟩

theorem InC.symm {A : Set V} {S T : Finset V} (h : InC x A S T) : InC x A T S := by
  obtain ⟨a, b, h⟩ := h; exact ⟨b, a, h.symm⟩

/-! ### Unit vectors on the side of `v` -/

noncomputable def yy (x : V → E) (v : E) (a : V) : E := ((if 0 ≤ ⟪v, x a⟫_ℝ then 1 else -1) * ‖x a‖⁻¹ : ℝ) • x a

theorem yy_coef (hx : IsRays x) (a : V) : ((if 0 ≤ ⟪v, x a⟫_ℝ then 1 else -1) * ‖x a‖⁻¹ : ℝ) ≠ 0 := by
  have := inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero a))
  split_ifs <;> simpa using this

theorem yy_norm (hx : IsRays x) (a : V) : ‖yy x v a‖ = 1 := by
  have := norm_ne_zero_iff.2 (hx.ne_zero a)
  unfold yy
  rw [norm_smul, norm_mul, norm_inv, norm_norm]
  split_ifs <;> simp [this]

theorem yy_inner (hx : IsRays x) (a b : V) : ⟪yy x v a, yy x v b⟫_ℝ = 0 ↔ ⟪x a, x b⟫_ℝ = 0 := by
  unfold yy
  rw [real_inner_smul_left, real_inner_smul_right]
  exact ⟨fun h => (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (yy_coef hx a))).resolve_left (yy_coef hx b), fun h => by rw [h, mul_zero, mul_zero]⟩

theorem yy_nonneg (a : V) : 0 ≤ ⟪v, yy x v a⟫_ℝ := by
  have := inv_nonneg.2 (norm_nonneg (x a))
  unfold yy
  rw [real_inner_smul_right]
  split_ifs with h
  · rw [one_mul]; exact mul_nonneg this h
  · push Not at h; nlinarith

theorem yy_sq (hx : IsRays x) (hv : v ≠ 0) (a : V) : ⟪v, yy x v a⟫_ℝ ^ 2 = ‖v‖ ^ 2 * cosSq v (x a) := by
  have h1 := norm_ne_zero_iff.2 (hx.ne_zero a)
  have h2 := norm_ne_zero_iff.2 hv
  unfold yy cosSq
  rw [real_inner_smul_right, mul_pow, mul_pow]
  have : (if 0 ≤ ⟪v, x a⟫_ℝ then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  rw [this]; field_simp

theorem yy_rays (hx : IsRays x) : BowTies.IsRays (yy x v) := by
  refine ⟨fun a => smul_ne_zero (yy_coef hx a) (hx.ne_zero a), fun a b hab r h => ?_⟩
  have ca := yy_coef (v := v) hx a; have cb := yy_coef (v := v) hx b
  unfold yy at h
  generalize ((if 0 ≤ ⟪v, x a⟫_ℝ then 1 else -1) * ‖x a‖⁻¹ : ℝ) = α at *
  generalize ((if 0 ≤ ⟪v, x b⟫_ℝ then 1 else -1) * ‖x b‖⁻¹ : ℝ) = β at *
  refine hx.not_parallel a b hab (β⁻¹ * (r * α)) ?_
  rw [mul_smul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ cb, one_smul]

/-- An active ray is higher than an inactive one. -/
theorem yy_lt (hx : IsRays x) (hv : v ≠ 0) {a h : V} (ha : a ∈ act x v d) (hh : h ∉ act x v d) : ⟪v, yy x v h⟫_ℝ < ⟪v, yy x v a⟫_ℝ := by
  refine lt_of_pow_lt_pow_left₀ 2 (yy_nonneg a) ?_
  rw [yy_sq hx hv, yy_sq hx hv]
  have h1 : cosSq v (x h) ≤ d := not_lt.1 hh
  have h2 : d < cosSq v (x a) := ha
  have := norm_pos_iff.2 hv
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- **Condition 1 with one deleted ray**: in the base `q, r, h` the ray `h` is lower than `a`; then `a` has a positive product with `q` or `r`. -/
theorem plus_two (hx : IsRays x) {q r h : V} (o1 : ⟪x q, x r⟫_ℝ = 0) (o2 : ⟪x q, x h⟫_ℝ = 0) (o3 : ⟪x r, x h⟫_ℝ = 0) {a : V}
    (ha : ⟪v, yy x v h⟫_ℝ < ⟪v, yy x v a⟫_ℝ) : 0 < ⟪yy x v q, yy x v a⟫_ℝ ∨ 0 < ⟪yy x v r, yy x v a⟫_ℝ := by
  by_contra hcon
  push Not at hcon
  have e := expand (yy_norm (v := v) hx q) (yy_norm (v := v) hx r) (yy_norm (v := v) hx h) ((yy_inner hx _ _).2 o1) ((yy_inner hx _ _).2 o2)
    ((yy_inner hx _ _).2 o3) v (yy x v a)
  rw [real_inner_comm (yy x v q) (yy x v a), real_inner_comm (yy x v r) (yy x v a)] at e
  have hle : ⟪yy x v a, yy x v h⟫_ℝ ≤ 1 := by
    have := real_inner_le_norm (yy x v a) (yy x v h)
    rwa [yy_norm hx, yy_norm hx, one_mul] at this
  have q0 := yy_nonneg (x := x) (v := v) q
  have r0 := yy_nonneg (x := x) (v := v) r
  have h0 := yy_nonneg (x := x) (v := v) h
  nlinarith [mul_nonneg q0 (neg_nonneg.2 hcon.1), mul_nonneg r0 (neg_nonneg.2 hcon.2), mul_le_mul_of_nonneg_left hle h0]

/-- Condition 1 for a full triple. -/
theorem plus_three (hx : IsRays x) {q r h : V} (o1 : ⟪x q, x r⟫_ℝ = 0) (o2 : ⟪x q, x h⟫_ℝ = 0) (o3 : ⟪x r, x h⟫_ℝ = 0) {a : V}
    (ha : 0 < ⟪v, yy x v a⟫_ℝ) : 0 < ⟪yy x v q, yy x v a⟫_ℝ ∨ 0 < ⟪yy x v r, yy x v a⟫_ℝ ∨ 0 < ⟪yy x v h, yy x v a⟫_ℝ := by
  by_contra hcon
  push Not at hcon
  have e := expand (yy_norm (v := v) hx q) (yy_norm (v := v) hx r) (yy_norm (v := v) hx h) ((yy_inner hx _ _).2 o1) ((yy_inner hx _ _).2 o2)
    ((yy_inner hx _ _).2 o3) v (yy x v a)
  rw [real_inner_comm (yy x v q) (yy x v a), real_inner_comm (yy x v r) (yy x v a), real_inner_comm (yy x v h) (yy x v a)] at e
  have q0 := yy_nonneg (x := x) (v := v) q
  have r0 := yy_nonneg (x := x) (v := v) r
  have h0 := yy_nonneg (x := x) (v := v) h
  nlinarith [mul_nonneg q0 (neg_nonneg.2 hcon.1), mul_nonneg r0 (neg_nonneg.2 hcon.2.1), mul_nonneg h0 (neg_nonneg.2 hcon.2.2)]

/-- The rays of a touched base with two active rays. -/
theorem labelT {A : Set V} {t : Finset V} (ht : IsBase x t) (h : Touched A t) (h2 : ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ a ∈ A ∧ b ∈ A) :
    ∃ (q : ℕ → V) (h : V), h ∈ t ∧ h ∉ A ∧ (∀ s < 2, q s ∈ t ∧ q s ∈ A ∧ q s ≠ h) ∧ q 0 ≠ q 1 ∧ ∀ a ∈ t, a ∈ A → ∃ s < 2, q s = a := by
  classical
  obtain ⟨h, hh, h0⟩ := h
  obtain ⟨a, ha, b, hb, hab, aA, bA⟩ := h2
  have ah : a ≠ h := fun e => h0 (e ▸ aA)
  have bh : b ≠ h := fun e => h0 (e ▸ bA)
  have e : ({a, b, h} : Finset V) = t := Finset.eq_of_subset_of_card_le (by
    intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> assumption) (by
    rw [ht.card_eq, Finset.card_eq_three.2 ⟨a, b, h, hab, ah, bh, rfl⟩])
  refine ⟨fun s => if s = 0 then a else b, h, hh, h0, fun s hs => ?_, by simpa using hab, fun c hc hca => ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨ha, aA, ah⟩
    · exact ⟨hb, bA, bh⟩
  · rw [← e] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by simp⟩
    · exact absurd hca h0

/-- **The model of a set of bases**: `T i`, `i < b`, are touched, the members of `G` are full; every contact with a full one exists, and
different touched ones share no active ray. -/
theorem model [Nonempty V] (hx : IsRays x) (hv : v ≠ 0) (hd : 0 ≤ d) {b f : ℕ} (T : ℕ → Finset V)
    (hT : ∀ i < b, IsBase x (T i) ∧ Touched (act x v d) (T i) ∧ ∃ a ∈ T i, ∃ b ∈ T i, a ≠ b ∧ a ∈ act x v d ∧ b ∈ act x v d)
    (share : ∀ i < b, ∀ j < b, i ≠ j → ∀ a ∈ T i, a ∈ T j → a ∉ act x v d)
    (G : Finset (Finset V)) (hG : ∀ t ∈ G, IsBase x t ∧ ¬Touched (act x v d) t) (hc : G.card = f)
    (tg : ∀ i < b, ∀ B ∈ G, InC x (act x v d) (T i) B) (gg : ∀ S ∈ G, ∀ B ∈ G, S ≠ B → InC x (act x v d) S B) :
    ∃ (p : ℕ → ℕ → V) (g : Fin f → ℕ → V), SignModel (yy x v) b f p g fun i j => InC x (act x v d) (T i) (T j) := by
  classical
  let e := (G.equivFinOfCardEq hc).symm
  have he : ∀ j, IsBase x (e j).val ∧ ¬Touched (act x v d) (e j).val := fun j => hG _ (e j).2
  have hq : ∀ i, ∃ (q : ℕ → V) (h : V), i < b → h ∈ T i ∧ h ∉ act x v d ∧ (∀ s < 2, q s ∈ T i ∧ q s ∈ act x v d ∧ q s ≠ h) ∧
      q 0 ≠ q 1 ∧ ∀ a ∈ T i, a ∈ act x v d → ∃ s < 2, q s = a := by
    intro i
    by_cases hi : i < b
    · obtain ⟨q, h, H⟩ := labelT (hT i hi).1 (hT i hi).2.1 (hT i hi).2.2
      exact ⟨q, h, fun _ => H⟩
    · obtain ⟨h⟩ := ‹Nonempty V›
      exact ⟨fun _ => h, h, fun h => absurd h hi⟩
  choose p h hp using hq
  choose g g1 g2 g3 using fun j => labelG (he j).1
  have gact : ∀ j, ∀ a ∈ (e j).val, a ∈ act x v d := fun j a ha => by
    by_contra h0; exact (he j).2 ⟨a, ha, h0⟩
  have ggc : ∀ j k, j ≠ k → InC x (act x v d) (e j).val (e k).val := fun j k hjk =>
    gg _ (e j).2 _ (e k).2 fun h => hjk (e.injective (Subtype.ext h))
  have porth : ∀ i < b, ⟪x (p i 0), x (p i 1)⟫_ℝ = 0 := fun i hi => by
    obtain ⟨-, -, h3, h4, -⟩ := hp i hi
    exact ((hT i hi).1.isClique (h3 0 (by norm_num)).1 (h3 1 (by norm_num)).1 h4).2
  have gorth : ∀ j, ∀ s < 3, ∀ t < 3, s ≠ t → ⟪x (g j s), x (g j t)⟫_ℝ = 0 := fun j s hs t ht hst =>
    ((he j).1.isClique (g1 j s hs) (g1 j t ht) fun h => hst (g2 j s hs t ht h)).2
  have pne : ∀ i < b, ∀ s < 2, ∀ i' < b, ∀ s' < 2, p i s = p i' s' → i = i' ∧ s = s' := by
    intro i hi s hs i' hi' s' hs' heq
    obtain ⟨-, -, h3, h4, -⟩ := hp i hi
    obtain ⟨-, -, k3, -, -⟩ := hp i' hi'
    have hii : i = i' := by
      by_contra hne
      exact share i hi i' hi' hne _ (h3 s hs).1 (by rw [heq]; exact (k3 s' hs').1) (h3 s hs).2.1
    subst hii
    refine ⟨rfl, ?_⟩
    interval_cases s <;> interval_cases s' <;> first | rfl | exact absurd heq h4 | exact absurd heq.symm h4
  -- condition 1
  have pp : ∀ i < b, ∀ a ∈ act x v d, ∃ s < 2, 0 < ⟪yy x v (p i s), yy x v a⟫_ℝ := by
    intro i hi a ha
    obtain ⟨h1, h2, h3, h4, -⟩ := hp i hi
    have cl := (hT i hi).1.isClique
    have k0 := h3 0 (by norm_num); have k1 := h3 1 (by norm_num)
    rcases plus_two hx (porth i hi) (cl k0.1 h1 k0.2.2).2 (cl k1.1 h1 k1.2.2).2 (yy_lt hx hv ha h2) with h | h
    · exact ⟨0, by norm_num, h⟩
    · exact ⟨1, by norm_num, h⟩
  have pg : ∀ j, ∀ a ∈ act x v d, ∃ t < 3, 0 < ⟪yy x v (g j t), yy x v a⟫_ℝ := by
    intro j a ha
    have hpos : 0 < ⟪v, yy x v a⟫_ℝ := by
      refine lt_of_pow_lt_pow_left₀ 2 (yy_nonneg a) ?_
      rw [yy_sq hx hv]
      have h2 : d < cosSq v (x a) := ha
      have := norm_pos_iff.2 hv
      have : 0 < ‖v‖ ^ 2 * cosSq v (x a) := mul_pos (by positivity) (by linarith)
      simpa using this
    rcases plus_three hx (gorth j 0 (by norm_num) 1 (by norm_num) (by norm_num)) (gorth j 0 (by norm_num) 2 (by norm_num) (by norm_num))
      (gorth j 1 (by norm_num) 2 (by norm_num) (by norm_num)) hpos with h | h | h
    · exact ⟨0, by norm_num, h⟩
    · exact ⟨1, by norm_num, h⟩
    · exact ⟨2, by norm_num, h⟩
  have pA : ∀ i < b, ∀ s < 2, p i s ∈ act x v d := fun i hi s hs => ((hp i hi).2.2.1 s hs).2.1
  have gA : ∀ j, ∀ t < 3, g j t ∈ act x v d := fun j t ht => gact j _ (g1 j t ht)
  refine ⟨p, g, ⟨yy_rays hx, yy_norm hx, fun i hi => (yy_inner hx _ _).2 (porth i hi), fun j s hs t ht hst => (yy_inner hx _ _).2 (gorth j s hs t ht hst),
    pne, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi j hj _ t ht => pp i hi _ (pA j hj t ht), fun i hi j t ht => pp i hi _ (gA j t ht), fun i hi s hs j => ?_,
    fun j k _ s hs => ?_⟩⟩
  · intro j s hs j' s' hs' heq
    have hjj : j = j' := by
      by_contra hne
      obtain ⟨a, b', hab⟩ := ggc j j' hne
      exact Finset.disjoint_left.1 hab.disj (g1 j s hs) (heq ▸ g1 j' s' hs')
    subst hjj
    exact ⟨rfl, g2 j s hs s' hs' heq⟩
  · intro i hi s hs j t ht heq
    obtain ⟨a, b', hab⟩ := tg i hi _ (e j).2
    exact Finset.disjoint_left.1 hab.disj ((hp i hi).2.2.1 s hs).1 (heq ▸ g1 j t ht)
  · intro i hi j
    obtain ⟨a, b', hab⟩ := tg i hi _ (e j).2
    obtain ⟨s, hs, rfl⟩ := (hp i hi).2.2.2.2 a hab.memS hab.avS
    obtain ⟨t, ht, rfl⟩ := g3 j b' hab.memT
    exact ⟨s, hs, t, ht, (yy_inner hx _ _).2 hab.orth⟩
  · intro j k hjk
    obtain ⟨a, b', hab⟩ := ggc j k hjk
    obtain ⟨s, hs, rfl⟩ := g3 j a hab.memS
    obtain ⟨t, ht, rfl⟩ := g3 k b' hab.memT
    exact ⟨s, hs, t, ht, (yy_inner hx _ _).2 hab.orth⟩
  · intro i hi j hj _ hC
    obtain ⟨a, b', hab⟩ := hC
    obtain ⟨s, hs, rfl⟩ := (hp i hi).2.2.2.2 a hab.memS hab.avS
    obtain ⟨t, ht, rfl⟩ := (hp j hj).2.2.2.2 b' hab.memT hab.avT
    exact ⟨s, hs, t, ht, (yy_inner hx _ _).2 hab.orth⟩
  · intro i hi j hj hij hC s hs t ht h0
    have h0 := (yy_inner hx _ _).1 h0
    obtain ⟨m1, a1, -⟩ := (hp i hi).2.2.1 s hs
    obtain ⟨m2, a2, -⟩ := (hp j hj).2.2.1 t ht
    exact hC ⟨_, _, disj_of_orth hx (hT i hi).1 (hT j hj).1 m1 m2 (fun h => share i hi j hj hij _ m1 h a1)
      (fun h => share j hj i hi hij.symm _ m2 h a2) h0, m1, m2, a1, a2, h0⟩
  · obtain ⟨t, ht, h⟩ := pg j _ (pA i hi s hs)
    exact ⟨t, ht, by rw [real_inner_comm]; exact h⟩
  · obtain ⟨t, ht, h⟩ := pg k _ (gA j s hs)
    exact ⟨t, ht, by rw [real_inner_comm]; exact h⟩

/-- A finite list of bases, each with at least two active rays. -/
structure Conf (x : V → E) (v : E) (d : ℝ) (F : Finset (Finset V)) : Prop where
  rays : IsRays x
  pole : v ≠ 0
  nonneg : 0 ≤ d
  base : ∀ t ∈ F, IsBase x t
  two : ∀ t ∈ F, ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ a ∈ act x v d ∧ b ∈ act x v d

open Classical in
/-- The touched and the full bases of `F`. -/
noncomputable def tou (A : Set V) (F : Finset (Finset V)) : Finset (Finset V) := F.filter (Touched A)

open Classical in
noncomputable def ful (A : Set V) (F : Finset (Finset V)) : Finset (Finset V) := F.filter fun t => ¬Touched A t

/-- Two different bases of the list without contact ("omission", "missing contact"). -/
structure Miss (x : V → E) (A : Set V) (F : Finset (Finset V)) (S T : Finset V) : Prop where
  left : S ∈ F
  right : T ∈ F
  ne : S ≠ T
  non : ¬InC x A S T

theorem Miss.symm {A : Set V} {F : Finset (Finset V)} {S T : Finset V} (h : Miss x A F S T) : Miss x A F T S :=
  ⟨h.right, h.left, h.ne.symm, fun h' => h.non h'.symm⟩

/-- No common active ray. -/
def Apart (A : Set V) (S T : Finset V) : Prop := ∀ a ∈ S, a ∈ T → a ∉ A

theorem InC.apart {A : Set V} {S T : Finset V} (h : InC x A S T) : Apart A S T := by
  obtain ⟨a, b, h⟩ := h
  exact fun a h1 h2 => absurd h2 (Finset.disjoint_left.1 h.disj h1)

theorem Apart.symm {A : Set V} {S T : Finset V} (h : Apart A S T) : Apart A T S := fun a h1 h2 => h a h2 h1

theorem mem_tou {A : Set V} {F : Finset (Finset V)} {t : Finset V} : t ∈ tou A F ↔ t ∈ F ∧ Touched A t := by
  classical
  unfold tou; rw [Finset.mem_filter]

theorem mem_ful {A : Set V} {F : Finset (Finset V)} {t : Finset V} : t ∈ ful A F ↔ t ∈ F ∧ ¬Touched A t := by
  classical
  unfold ful; rw [Finset.mem_filter]

theorem tne {A : Set V} {F : Finset (Finset V)} {S B : Finset V} (hS : S ∈ tou A F) (hB : B ∈ ful A F) : S ≠ B := by
  rintro rfl; exact (mem_ful.1 hB).2 (mem_tou.1 hS).2

theorem tou_add_ful (A : Set V) (F : Finset (Finset V)) : (tou A F).card + (ful A F).card = F.card := by
  classical
  unfold tou ful
  convert Finset.card_filter_add_card_filter_not (s := F) (Touched A)

namespace Conf
variable [Nonempty V] [DecidableEq (Finset V)] {F D : Finset (Finset V)} (H : Conf x v d F)
include H

/-- The model of touched bases `T i` and `f` full ones outside `D`, when `D` meets every missing contact except those between the `T i`. -/
theorem build {b f : ℕ} (T : ℕ → Finset V) (hT : ∀ i < b, T i ∈ tou (act x v d) F) (share : ∀ i < b, ∀ j < b, i ≠ j → Apart (act x v d) (T i) (T j))
    (hf : f ≤ (ful (act x v d) F \ D).card) (hTD : ∀ i < b, T i ∉ D)
    (hD : ∀ S B, Miss x (act x v d) F S B → B ∈ ful (act x v d) F → S ∈ D ∨ B ∈ D) :
    ∃ (p : ℕ → ℕ → V) (g : Fin f → ℕ → V), SignModel (yy x v) b f p g fun i j => InC x (act x v d) (T i) (T j) := by
  classical
  obtain ⟨G, hG, hc⟩ := Finset.exists_subset_card_eq hf
  have gF : ∀ B ∈ G, B ∈ ful (act x v d) F ∧ B ∉ D := fun B hB => Finset.mem_sdiff.1 (hG hB)
  have con : ∀ S ∈ F, S ∉ D → ∀ B ∈ G, S ≠ B → InC x (act x v d) S B := by
    intro S hS hSD B hB hne
    by_contra hcon
    rcases hD S B ⟨hS, (mem_ful.1 (gF B hB).1).1, hne, hcon⟩ (gF B hB).1 with h | h
    · exact hSD h
    · exact (gF B hB).2 h
  refine model H.rays H.pole H.nonneg T (fun i hi => ?_) share G (fun t ht => ?_) hc (fun i hi B hB => ?_) fun S hS B hB => ?_
  · have h := mem_tou.1 (hT i hi)
    exact ⟨H.base _ h.1, h.2, H.two _ h.1⟩
  · have h := mem_ful.1 (gF t ht).1
    exact ⟨H.base _ h.1, h.2⟩
  · exact con _ (mem_tou.1 (hT i hi)).1 (hTD i hi) B hB (tne (hT i hi) (gF B hB).1)
  · exact con _ (mem_ful.1 (gF S hS).1).1 (gF S hS).2 B hB

omit H [Nonempty V] [DecidableEq (Finset V)] in
/-- A function on 3 or 4 numbers with pairwise property. -/
theorem _root_.EightMargin.pair3 {P : Finset V → Finset V → Prop} (hP : ∀ {S T}, P S T → P T S) {a b c : Finset V} (ab : P a b) (ac : P a c) (bc : P b c) :
    ∀ i < 3, ∀ j < 3, i ≠ j → P ([a, b, c].getD i ∅) ([a, b, c].getD j ∅) := by
  intro i hi j hj hij
  interval_cases i <;> interval_cases j <;>
    first
    | exact absurd rfl hij
    | exact ab
    | exact ac
    | exact bc
    | exact hP ab
    | exact hP ac
    | exact hP bc

omit H [Nonempty V] [DecidableEq (Finset V)] in
theorem _root_.EightMargin.pair4 {P : Finset V → Finset V → Prop} (hP : ∀ {S T}, P S T → P T S) {a b c e : Finset V} (ab : P a b) (ac : P a c)
    (ae : P a e) (bc : P b c) (be : P b e) (ce : P c e) :
    ∀ i < 4, ∀ j < 4, i ≠ j → P ([a, b, c, e].getD i ∅) ([a, b, c, e].getD j ∅) := by
  intro i hi j hj hij
  interval_cases i <;> interval_cases j <;>
    first
    | exact absurd rfl hij
    | exact ab
    | exact ac
    | exact ae
    | exact bc
    | exact be
    | exact ce
    | exact hP ab
    | exact hP ac
    | exact hP ae
    | exact hP bc
    | exact hP be
    | exact hP ce

/-- **Row A**: three touched and four full bases outside a set `D` that meets all missing contacts. -/
theorem no_A (hD : ∀ S B, Miss x (act x v d) F S B → S ∈ D ∨ B ∈ D) (h3 : 3 ≤ (tou (act x v d) F \ D).card) (h4 : 4 ≤ (ful (act x v d) F \ D).card) :
    False := by
  classical
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 hc
  have ha := Finset.mem_sdiff.1 (hS (by simp : a ∈ _)); have hb := Finset.mem_sdiff.1 (hS (by simp : b ∈ _))
  have hc := Finset.mem_sdiff.1 (hS (by simp : c ∈ _))
  have con : ∀ {S T}, S ∈ tou (act x v d) F ∧ S ∉ D → T ∈ tou (act x v d) F ∧ T ∉ D → S ≠ T → InC x (act x v d) S T := fun {S T} h1 h2 hne => by
    by_contra hcon
    exact (hD S T ⟨(mem_tou.1 h1.1).1, (mem_tou.1 h2.1).1, hne, hcon⟩).elim h1.2 h2.2
  obtain ⟨p, g, M⟩ := H.build (D := D) (b := 3) (fun i => [a, b, c].getD i ∅) (fun i hi => by interval_cases i <;> first | exact ha.1 | exact hb.1 | exact hc.1)
    (pair3 (P := Apart _) (fun h => h.symm) (con ha hb ab).apart (con ha hc ac).apart (con hb hc bc).apart) h4
    (fun i hi => by interval_cases i <;> first | exact ha.2 | exact hb.2 | exact hc.2) (fun S B h _ => hD S B h)
  exact EightMargin.no_A M (con ha hb ab) (con ha hc ac) (con hb hc bc)

/-- **Row E**: four touched and two full bases outside a set `D` that meets all missing contacts. -/
theorem no_E (hD : ∀ S B, Miss x (act x v d) F S B → S ∈ D ∨ B ∈ D) (h4 : 4 ≤ (tou (act x v d) F \ D).card) (h2 : 2 ≤ (ful (act x v d) F \ D).card) :
    False := by
  classical
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq h4
  obtain ⟨a, b, c, e, ab, ac, ae, bc, be, ce, rfl⟩ := Finset.card_eq_four.1 hc
  have ha := Finset.mem_sdiff.1 (hS (by simp : a ∈ _)); have hb := Finset.mem_sdiff.1 (hS (by simp : b ∈ _))
  have hc := Finset.mem_sdiff.1 (hS (by simp : c ∈ _)); have he := Finset.mem_sdiff.1 (hS (by simp : e ∈ _))
  have con : ∀ {S T}, S ∈ tou (act x v d) F ∧ S ∉ D → T ∈ tou (act x v d) F ∧ T ∉ D → S ≠ T → InC x (act x v d) S T := fun {S T} h1 h2 hne => by
    by_contra hcon
    exact (hD S T ⟨(mem_tou.1 h1.1).1, (mem_tou.1 h2.1).1, hne, hcon⟩).elim h1.2 h2.2
  obtain ⟨p, g, M⟩ := H.build (D := D) (b := 4) (fun i => [a, b, c, e].getD i ∅)
    (fun i hi => by interval_cases i <;> first | exact ha.1 | exact hb.1 | exact hc.1 | exact he.1)
    (pair4 (P := Apart _) (fun h => h.symm) (con ha hb ab).apart (con ha hc ac).apart (con ha he ae).apart (con hb hc bc).apart (con hb he be).apart
      (con hc he ce).apart) h2
    (fun i hi => by interval_cases i <;> first | exact ha.2 | exact hb.2 | exact hc.2 | exact he.2) (fun S B h _ => hD S B h)
  exact EightMargin.no_E M (pair4 (P := InC x _) (fun h => h.symm) (con ha hb ab) (con ha hc ac) (con ha he ae) (con hb hc bc) (con hb he be) (con hc he ce))

/-- **Row B**: three touched bases, `i` and `j` without contact and without a common active ray, and five full ones. -/
theorem no_B {i j : Finset V} (hi : i ∈ tou (act x v d) F) (hj : j ∈ tou (act x v d) F) (hij : Miss x (act x v d) F i j) (ha : Apart (act x v d) i j)
    (hD : ∀ S B, Miss x (act x v d) F S B → (S = i ∧ B = j) ∨ (S = j ∧ B = i)) (h3 : 3 ≤ (tou (act x v d) F).card)
    (h5 : 5 ≤ (ful (act x v d) F).card) : False := by
  classical
  obtain ⟨k, hk⟩ : (((tou (act x v d) F).erase i).erase j).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.pred_card_le_card_erase (s := tou (act x v d) F) (a := i)
    have h2 := Finset.pred_card_le_card_erase (s := (tou (act x v d) F).erase i) (a := j)
    omega
  simp only [Finset.mem_erase] at hk
  obtain ⟨kj, ki, hk⟩ := hk
  have con : ∀ {S}, S ∈ tou (act x v d) F → S ≠ k → InC x (act x v d) S k := fun {S} h1 hne => by
    by_contra hcon
    rcases hD S k ⟨(mem_tou.1 h1).1, (mem_tou.1 hk).1, hne, hcon⟩ with ⟨-, h⟩ | ⟨-, h⟩
    exacts [kj h, ki h]
  obtain ⟨p, g, M⟩ := H.build (D := ∅) (b := 3) (f := 5) (fun n => [i, j, k].getD n ∅) (fun n hn => by interval_cases n <;> assumption)
    (pair3 (P := Apart _) (fun h => h.symm) ha (con hi ki.symm).apart (con hj kj.symm).apart) (by simpa using h5) (fun _ _ => by simp)
    (fun S B h hB => by rcases hD S B h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd rfl (tne ‹_› hB))
  exact EightMargin.no_B M hij.non (con hi ki.symm) (con hj kj.symm)

/-- **Row C**: four touched bases, `i` and `j` without contact and without a common active ray, and three full ones; `D` meets the other missing
contacts. -/
theorem no_C {i j : Finset V} (hi : i ∈ tou (act x v d) F \ D) (hj : j ∈ tou (act x v d) F \ D) (hij : Miss x (act x v d) F i j)
    (ha : Apart (act x v d) i j) (hD : ∀ S B, Miss x (act x v d) F S B → (S ∈ D ∨ B ∈ D) ∨ (S = i ∧ B = j) ∨ (S = j ∧ B = i))
    (h4 : 4 ≤ (tou (act x v d) F \ D).card) (h3 : 3 ≤ (ful (act x v d) F \ D).card) : False := by
  classical
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (s := ((tou (act x v d) F \ D).erase i).erase j) (n := 2) (by
    have h1 := Finset.pred_card_le_card_erase (s := tou (act x v d) F \ D) (a := i)
    have h2 := Finset.pred_card_le_card_erase (s := (tou (act x v d) F \ D).erase i) (a := j)
    omega)
  obtain ⟨k, l, kl, rfl⟩ := Finset.card_eq_two.1 hc
  have hk := hS (by simp : k ∈ _); have hl := hS (by simp : l ∈ _)
  simp only [Finset.mem_erase] at hk hl
  obtain ⟨kj, ki, hk⟩ := hk
  obtain ⟨lj, li, hl⟩ := hl
  rw [Finset.mem_sdiff] at hi hj hk hl
  have con : ∀ {S T}, S ∈ tou (act x v d) F ∧ S ∉ D → T ∈ tou (act x v d) F ∧ T ∉ D → S ≠ T → T ≠ i → T ≠ j → InC x (act x v d) S T :=
    fun {S T} h1 h2 hne n1 n2 => by
      by_contra hcon
      rcases hD S T ⟨(mem_tou.1 h1.1).1, (mem_tou.1 h2.1).1, hne, hcon⟩ with h | ⟨-, h⟩ | ⟨-, h⟩
      exacts [h.elim h1.2 h2.2, n2 h, n1 h]
  have c1 := con hi hk ki.symm ki kj
  have c2 := con hi hl li.symm li lj
  have c3 := con hj hk kj.symm ki kj
  have c4 := con hj hl lj.symm li lj
  have c5 := con hk hl kl li lj
  obtain ⟨p, g, M⟩ := H.build (D := D) (b := 4) (f := 3) (fun n => [i, j, k, l].getD n ∅)
    (fun n hn => by interval_cases n <;> first | exact hi.1 | exact hj.1 | exact hk.1 | exact hl.1)
    (pair4 (P := Apart _) (fun h => h.symm) ha c1.apart c2.apart c3.apart c4.apart c5.apart) h3
    (fun n hn => by interval_cases n <;> first | exact hi.2 | exact hj.2 | exact hk.2 | exact hl.2)
    (fun S B h hB => by
      rcases hD S B h with h | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact h
      · exact absurd rfl (tne hj.1 hB)
      · exact absurd rfl (tne hi.1 hB))
  exact EightMargin.no_C M hij.non c1 c2 c3 c4 c5

/-- **Row D**: four touched bases, only `i, j` and `k, l` without contact, both without a common active ray, and four full ones. -/
theorem no_D {i j k l : Finset V} (hi : i ∈ tou (act x v d) F) (hj : j ∈ tou (act x v d) F) (hk : k ∈ tou (act x v d) F) (hl : l ∈ tou (act x v d) F)
    (hij : Miss x (act x v d) F i j) (hkl : Miss x (act x v d) F k l) (aij : Apart (act x v d) i j) (akl : Apart (act x v d) k l)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (hD : ∀ S B, Miss x (act x v d) F S B → (S = i ∧ B = j) ∨ (S = j ∧ B = i) ∨ (S = k ∧ B = l) ∨ (S = l ∧ B = k))
    (h4 : 4 ≤ (ful (act x v d) F).card) : False := by
  classical
  have con : ∀ {S T}, S ∈ tou (act x v d) F → T ∈ tou (act x v d) F → (S = i ∨ S = j) → (T = k ∨ T = l) → InC x (act x v d) S T :=
    fun {S T} h1 h2 n1 n2 => by
      by_contra hcon
      have hne : S ≠ T := by rcases n1 with rfl | rfl <;> rcases n2 with rfl | rfl <;> assumption
      rcases hD S T ⟨(mem_tou.1 h1).1, (mem_tou.1 h2).1, hne, hcon⟩ with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · subst h; rcases n2 with h | h
        exacts [jk h, jl h]
      · subst h; rcases n2 with h | h
        exacts [ik h, il h]
      · subst h; rcases n1 with h | h
        exacts [ik h.symm, jk h.symm]
      · subst h; rcases n1 with h | h
        exacts [il h.symm, jl h.symm]
  have c1 := con hi hk (Or.inl rfl) (Or.inl rfl)
  have c2 := con hi hl (Or.inl rfl) (Or.inr rfl)
  have c3 := con hj hk (Or.inr rfl) (Or.inl rfl)
  have c4 := con hj hl (Or.inr rfl) (Or.inr rfl)
  obtain ⟨p, g, M⟩ := H.build (D := ∅) (b := 4) (f := 4) (fun n => [i, j, k, l].getD n ∅) (fun n hn => by interval_cases n <;> assumption)
    (pair4 (P := Apart _) (fun h => h.symm) aij c1.apart c2.apart c3.apart c4.apart akl) (by simpa using h4) (fun _ _ => by simp)
    (fun S B h hB => by
      rcases hD S B h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact absurd rfl (tne hj hB)
      · exact absurd rfl (tne hi hB)
      · exact absurd rfl (tne hl hB)
      · exact absurd rfl (tne hk hB))
  exact EightMargin.no_D M hij.non c1 c2 c3 c4 hkl.non

end Conf

end EightMargin
