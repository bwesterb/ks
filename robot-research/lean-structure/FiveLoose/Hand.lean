import FiveLoose.Binary
import ThreeSquares.Main
import OneException.Equality

/-!
# At most four bases, by hand

* `step`: if a set `S` of rays does not extend over at most four disjoint bases, some base has at most one ray left; it is taken.
* `pick_four : Pick 4 (1/2)`: math-model 041d, section 1.
* `pick_three : Pick 3 (1/4)`: 60 degrees are enough for three bases (not in the text).
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree OneException
open scoped InnerProductSpace

namespace FiveLoose
variable {V : Type} {x : V → E}

/-- A set of rays `S` extends over `L`. -/
def Ext (x : V → E) (S : Finset V) (L : Finset (Finset V)) : Prop :=
  ∃ c : Set V, Ind x c ∧ (∀ u ∈ S, u ∈ c) ∧ ∀ A ∈ L, ∃ v ∈ A, v ∈ c

/-- The standing hypotheses. -/
structure Sys (x : V → E) (L : Finset (Finset V)) (S : Finset V) : Prop where
  rays : IsRays x
  base : ∀ A ∈ L, IsBase x A
  disj : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A B
  ind : ∀ u ∈ S, ∀ v ∈ S, ¬(orthGraph x).Adj u v
  out : ∀ A ∈ L, ∀ u ∈ S, u ∉ A

/-- The base `A` has at most one ray left: `a ⟂ u`, `b ⟂ v`, and `z` is the third ray. -/
structure Forced (x : V → E) (A : Finset V) (S : Finset V) (u v a b z : V) : Prop where
  ha : a ∈ A
  hb : b ∈ A
  hz : z ∈ A
  ab : a ≠ b
  az : a ≠ z
  bz : b ≠ z
  hu : u ∈ S
  hv : v ∈ S
  ne : u ≠ v
  ua : (orthGraph x).Adj u a
  vb : (orthGraph x).Adj v b

theorem Sys.next {L : Finset (Finset V)} {S : Finset V} (H : Sys x L S) {A : Finset V} (hA : A ∈ L) {z : V} (hz : z ∈ A)
    (hf : ∀ w ∈ S, ¬(orthGraph x).Adj w z) : Sys x (L.erase A) (insert z S) where
  rays := H.rays
  base B hB := H.base B (Finset.mem_erase.1 hB).2
  disj B hB C hC := H.disj B (Finset.mem_erase.1 hB).2 C (Finset.mem_erase.1 hC).2
  ind u hu v hv e := by
    rw [Finset.mem_insert] at hu hv
    by_cases h1 : u = z
    · by_cases h2 : v = z
      · exact e.ne (h1.trans h2.symm)
      · exact hf v (hv.resolve_left h2) (h1 ▸ e.symm)
    · by_cases h2 : v = z
      · exact hf u (hu.resolve_left h1) (h2 ▸ e)
      · exact H.ind u (hu.resolve_left h1) v (hv.resolve_left h2) e
  out B hB u hu := by
    obtain ⟨n, hB⟩ := Finset.mem_erase.1 hB
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact Finset.disjoint_right.1 (H.disj B hB A hA n) hz
    · exact H.out B hB u hu

/-- What a step gives: a base with at most one ray left; either none is left, or the last one is taken and there is still no extension. -/
def Steps (x : V → E) (L : Finset (Finset V)) (S : Finset V) : Prop :=
  ∃ A ∈ L, ∃ u v a b z, Forced x A S u v a b z ∧
    ((∃ w ∈ S, (orthGraph x).Adj w z ∧ w ≠ u ∧ w ≠ v) ∨ (Sys x (L.erase A) (insert z S) ∧ ¬Ext x (insert z S) (L.erase A)))

/-- **One step**, any number of bases: a base with at most one ray left, or two rays are left in every base. -/
theorem step' {L : Finset (Finset V)} {S : Finset V} (H : Sys x L S) (hno : ¬Ext x S L) :
    (∀ A ∈ L, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ (∀ u ∈ S, ¬(orthGraph x).Adj u a) ∧ ∀ u ∈ S, ¬(orthGraph x).Adj u b) ∨ Steps x L S := by
  by_cases h2 : ∀ A ∈ L, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ (∀ u ∈ S, ¬(orthGraph x).Adj u a) ∧ ∀ u ∈ S, ¬(orthGraph x).Adj u b
  · exact Or.inl h2
  right
  push Not at h2
  obtain ⟨A, hA, h2⟩ := h2
  refine ⟨A, hA, ?_⟩
  have key : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (∀ u ∈ S, ¬(orthGraph x).Adj u a) → ∃ u ∈ S, (orthGraph x).Adj u b := fun a ha b hb n h => by
    simpa using h2 a ha b hb n h
  have hit : ∀ {u a b}, u ∈ S → a ∈ A → b ∈ A → a ≠ b → (orthGraph x).Adj u a → (orthGraph x).Adj u b → False :=
    fun hu ha hb n h1 h2 => n (hit1 H.rays (H.base A hA) (H.out A hA _ hu) ha hb h1 h2)
  -- the third ray
  obtain ⟨z, a, b, hz, ha, hb, az, bz, ab, u, hu, ua, v, hv, vb⟩ : ∃ z a b, z ∈ A ∧ a ∈ A ∧ b ∈ A ∧ a ≠ z ∧ b ≠ z ∧ a ≠ b ∧
      ∃ u ∈ S, (orthGraph x).Adj u a ∧ ∃ v ∈ S, (orthGraph x).Adj v b := by
    obtain ⟨p, q, r, n1, n2, n3, e⟩ := Finset.card_eq_three.1 (H.base A hA).2
    have hp : p ∈ A := by rw [e]; simp
    have hq : q ∈ A := by rw [e]; simp
    have hr : r ∈ A := by rw [e]; simp
    by_cases h3 : ∃ u ∈ S, (orthGraph x).Adj u p
    · by_cases h4 : ∃ u ∈ S, (orthGraph x).Adj u q
      · exact ⟨r, p, q, hr, hp, hq, n2, n3, n1, h3.choose, h3.choose_spec.1, h3.choose_spec.2, h4.choose, h4.choose_spec⟩
      · obtain ⟨v, hv, h5⟩ := key q hq r hr n3 (by simpa using h4)
        exact ⟨q, p, r, hq, hp, hr, n1, n3.symm, n2, h3.choose, h3.choose_spec.1, h3.choose_spec.2, v, hv, h5⟩
    · have h3 : ∀ u ∈ S, ¬(orthGraph x).Adj u p := by simpa using h3
      obtain ⟨v, hv, h5⟩ := key p hp q hq n1 h3
      obtain ⟨w, hw, h6⟩ := key p hp r hr n2 h3
      exact ⟨p, q, r, hp, hq, hr, n1.symm, n2.symm, n3, v, hv, h5, w, hw, h6⟩
  refine ⟨u, v, a, b, z, ⟨ha, hb, hz, ab, az, bz, hu, hv, fun e => hit hu ha hb ab ua (e ▸ vb), ua, vb⟩, ?_⟩
  by_cases h3 : ∃ w ∈ S, (orthGraph x).Adj w z
  · obtain ⟨w, hw, h4⟩ := h3
    exact Or.inl ⟨w, hw, h4, fun e => hit hu ha hz az ua (e ▸ h4), fun e => hit hv hb hz bz vb (e ▸ h4)⟩
  · have h3 : ∀ w ∈ S, ¬(orthGraph x).Adj w z := by simpa using h3
    refine Or.inr ⟨H.next hA hz h3, fun ⟨c, h5, h6, h7⟩ => hno ⟨c, h5, fun u hu => h6 u (Finset.mem_insert_of_mem hu), fun B hB => ?_⟩⟩
    by_cases e : B = A
    · exact ⟨z, e ▸ hz, h6 z (Finset.mem_insert_self _ _)⟩
    · exact h7 B (Finset.mem_erase.2 ⟨e, hB⟩)

/-- **One step.**  At most four bases and no extension: some base has at most one ray left. -/
theorem step {L : Finset (Finset V)} {S : Finset V} (H : Sys x L S) (h4 : L.card ≤ 4) (hno : ¬Ext x S L) : Steps x L S := by
  refine (step' H hno).resolve_left fun h2 => ?_
  obtain ⟨c, h5, h6, h7⟩ := two_choices H.rays H.base H.disj h4 (fun v => ∀ u ∈ S, ¬(orthGraph x).Adj u v) h2
  refine absurd ⟨c ∪ {v | v ∈ S}, ?_, fun u hu => Or.inr hu, fun A hA => ?_⟩ hno
  · rintro a (ha | ha) b (hb | hb) e
    · exact h5 a ha b hb e
    · exact h6 a ha b hb e.symm
    · exact h6 b hb a ha e
    · exact H.ind a ha b hb e
  · obtain ⟨v, hv, hvc⟩ := h7 A hA; exact ⟨v, hv, Or.inl hvc⟩

/-! ### Weights -/

/-- The weight of the ray `v` seen from the direction `s`. -/
noncomputable def wt (x : V → E) (s : E) (v : V) : ℝ := ThreeSquares.cosSq s (x v)

theorem wt_nonneg (s : E) (v : V) : 0 ≤ wt x s v := ThreeSquares.cosSq_nonneg _ _

theorem tbase (hx : IsRays x) {A : Finset V} (hA : IsBase x A) {a b z : V} (ha : a ∈ A) (hb : b ∈ A) (hz : z ∈ A) (ab : a ≠ b) (az : a ≠ z)
    (bz : b ≠ z) : ThreeSquares.IsBase (x a) (x b) (x z) :=
  ⟨hx.ne_zero a, hx.ne_zero b, hx.ne_zero z, (hA.1 ha hb ab).2, (hA.1 ha hz az).2, (hA.1 hb hz bz).2⟩

theorem wt_sum (hx : IsRays x) {A S : Finset V} (hA : IsBase x A) {u v a b z : V} (F : Forced x A S u v a b z) {s : E} (hs : s ≠ 0) :
    wt x s a + wt x s b + wt x s z = 1 := ThreeSquares.baseSum _ _ _ _ (tbase hx hA F.ha F.hb F.hz F.ab F.az F.bz) hs

/-- Orthogonal rays have weights with sum at most 1. -/
theorem wt_adj (hx : IsRays x) {s : E} (hs : s ≠ 0) {u v : V} (e : (orthGraph x).Adj u v) : wt x s u + wt x s v ≤ 1 := by
  have h1 := ThreeSquares.norm_nz (hx.ne_zero u)
  have h2 := ThreeSquares.norm_nz (hx.ne_zero v)
  have F := ThreeSquares.frame_cr h1 h2 (ThreeSquares.inner_nz_zero e.2)
  have h3 := ThreeSquares.unit_sq F (ThreeSquares.norm_nz hs)
  unfold wt
  rw [ThreeSquares.cosSq_nz, ThreeSquares.cosSq_nz]
  nlinarith [sq_nonneg ⟪ThreeSquares.nz s, ThreeSquares.cr (ThreeSquares.nz (x u)) (ThreeSquares.nz (x v))⟫_ℝ]

/-- The ray left over loses at most what `u` and `v` lose. -/
theorem wt_third (hx : IsRays x) {A S : Finset V} (hA : IsBase x A) {u v a b z : V} (F : Forced x A S u v a b z) {s : E} (hs : s ≠ 0) :
    1 - wt x s z ≤ (1 - wt x s u) + (1 - wt x s v) := by
  have := wt_sum hx hA F hs
  have := wt_adj hx hs F.ua
  have := wt_adj hx hs F.vb
  linarith

/-- A base none of whose rays is left: the three rays that hit it lose at least 1. -/
theorem wt_empty (hx : IsRays x) {A S : Finset V} (hA : IsBase x A) {u v w a b z : V} (F : Forced x A S u v a b z)
    (hw : (orthGraph x).Adj w z) {s : E} (hs : s ≠ 0) : 1 ≤ (1 - wt x s u) + (1 - wt x s v) + (1 - wt x s w) := by
  have := wt_third hx hA F hs
  have := wt_adj hx hs hw
  linarith

/-- The product rule for the ray left over. -/
theorem prod (hx : IsRays x) {A S : Finset V} (hA : IsBase x A) {u v a b z : V} (F : Forced x A S u v a b z) :
    ⟪ThreeSquares.nz (x u), ThreeSquares.nz (x z)⟫_ℝ * ⟪ThreeSquares.nz (x v), ThreeSquares.nz (x z)⟫_ℝ =
      ⟪ThreeSquares.nz (x u), ThreeSquares.nz (x v)⟫_ℝ := by
  have G := (tbase hx hA F.ha F.hb F.hz F.ab F.az F.bz).frame
  rw [G.inner (ThreeSquares.nz (x u)) (ThreeSquares.nz (x v)), ThreeSquares.inner_nz_zero F.ua.2, ThreeSquares.inner_nz_zero F.vb.2]
  ring

theorem prod_sq (hx : IsRays x) {A S : Finset V} (hA : IsBase x A) {u v a b z : V} (F : Forced x A S u v a b z) :
    cosSq x u z * cosSq x v z = cosSq x u v := by
  have := prod hx hA F
  change ThreeSquares.cosSq _ _ * ThreeSquares.cosSq _ _ = ThreeSquares.cosSq _ _
  rw [ThreeSquares.cosSq_nz, ThreeSquares.cosSq_nz, ThreeSquares.cosSq_nz, ← this]; ring

/-- **The bisector** `s` of `p` and `q`: with `c` the cosine of their angle, both have weight `(1 + c) / 2`, and the ray left over in
a base hit by `p` and `q` has weight at least `2 c / (1 + c)`. -/
theorem bisector (hx : IsRays x) (p q : V) : ∃ s : E, s ≠ 0 ∧ ∃ c : ℝ, 0 ≤ c ∧ c ^ 2 = cosSq x p q ∧
    wt x s p = (1 + c) / 2 ∧ wt x s q = (1 + c) / 2 ∧ ∀ A S a b z, IsBase x A → Forced x A S p q a b z → 2 * c ≤ wt x s z * (1 + c) := by
  set P := ThreeSquares.nz (x p) with hP
  obtain ⟨Q, hQ1, hQ, hQ0⟩ : ∃ Q : E, (Q = ThreeSquares.nz (x q) ∨ Q = -ThreeSquares.nz (x q)) ∧ ‖Q‖ = 1 ∧ 0 ≤ ⟪P, Q⟫_ℝ := by
    rcases le_total 0 ⟪P, ThreeSquares.nz (x q)⟫_ℝ with h | h
    · exact ⟨_, Or.inl rfl, ThreeSquares.norm_nz (hx.ne_zero q), h⟩
    · exact ⟨_, Or.inr rfl, by rw [norm_neg]; exact ThreeSquares.norm_nz (hx.ne_zero q), by rw [inner_neg_right]; linarith⟩
  have hP1 : ‖P‖ = 1 := ThreeSquares.norm_nz (hx.ne_zero p)
  set c := ⟪P, Q⟫_ℝ with hc
  have pp : ⟪P, P⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hP1]; norm_num
  have qq : ⟪Q, Q⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hQ]; norm_num
  have qp : ⟪Q, P⟫_ℝ = c := real_inner_comm _ _
  have nn : ‖P + Q‖ ^ 2 = 2 * (1 + c) := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, pp, qq, qp, ← hc]; ring
  have pos : 0 < 2 * (1 + c) := by linarith
  have wz : ∀ v, wt x (P + Q) v = (⟪P, ThreeSquares.nz (x v)⟫_ℝ + ⟪Q, ThreeSquares.nz (x v)⟫_ℝ) ^ 2 / (2 * (1 + c)) := fun v => by
    have h1 := norm_ne_zero_iff.2 (hx.ne_zero v)
    unfold wt ThreeSquares.cosSq ThreeSquares.nz
    rw [nn, inner_add_left, real_inner_smul_right, real_inner_smul_right]
    field_simp
  refine ⟨P + Q, fun h => ?_, c, hQ0, ?_, ?_, ?_, fun A S a b z hA F => ?_⟩
  · rw [h, norm_zero] at nn; linarith
  · change c ^ 2 = ThreeSquares.cosSq _ _
    rw [ThreeSquares.cosSq_nz, hc]
    rcases hQ1 with e | e <;> rw [e]
    rw [inner_neg_right]; ring
  · rw [wz, ← hP, pp, qp]; field_simp
  · rw [wz]
    have : (⟪P, ThreeSquares.nz (x q)⟫_ℝ + ⟪Q, ThreeSquares.nz (x q)⟫_ℝ) ^ 2 = (c + 1) ^ 2 := by
      rcases hQ1 with e | e
      · rw [← e, qq, ← hc]
      · have e' : ThreeSquares.nz (x q) = -Q := by rw [e, neg_neg]
        rw [e', inner_neg_right, inner_neg_right, qq, ← hc]; ring
    rw [this]; field_simp; ring
  · have h1 := prod hx hA F
    have h2 : ⟪P, ThreeSquares.nz (x z)⟫_ℝ * ⟪Q, ThreeSquares.nz (x z)⟫_ℝ = c := by
      rcases hQ1 with e | e
      · rw [hc, e]; exact h1
      · rw [hc, e, inner_neg_left, inner_neg_right, ← h1]; ring
    have h3 : wt x (P + Q) z * (1 + c) = (⟪P, ThreeSquares.nz (x z)⟫_ℝ + ⟪Q, ThreeSquares.nz (x z)⟫_ℝ) ^ 2 / 2 := by
      rw [wz]; field_simp
    rw [h3]
    nlinarith [sq_nonneg (⟪P, ThreeSquares.nz (x z)⟫_ℝ - ⟪Q, ThreeSquares.nz (x z)⟫_ℝ)]

/-! ### The first step: only `p` and `q` are given -/

theorem sys_start {L : Finset (Finset V)} {p q : V} (hx : IsRays x) (hL : ∀ A ∈ L, IsBase x A ∧ p ∉ A ∧ q ∉ A)
    (hd : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A B) (h : cosSq x p q ≠ 0) : Sys x L {p, q} where
  rays := hx
  base A hA := (hL A hA).1
  disj := hd
  ind u hu v hv e := by
    have h1 : ¬(orthGraph x).Adj p q := fun e => h ((cosSq_eq_zero hx).2 e.2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [e.ne rfl, h1 e, h1 e.symm, e.ne rfl]
  out A hA u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    exacts [(hL A hA).2.1, (hL A hA).2.2]

theorem ext_empty {S : Finset V} (H : Sys x ∅ S) : Ext x S ∅ :=
  ⟨{v | v ∈ S}, fun a ha b hb => H.ind a ha b hb, fun _ hu => hu, by simp⟩

theorem Forced.swap {A S : Finset V} {u v a b z : V} (F : Forced x A S u v a b z) : Forced x A S v u b a z :=
  ⟨F.hb, F.ha, F.hz, F.ab.symm, F.bz, F.az, F.hv, F.hu, F.ne.symm, F.vb, F.ua⟩

theorem Forced.mono {A S S' : Finset V} {u v a b z : V} (F : Forced x A S u v a b z) (hu : u ∈ S') (hv : v ∈ S') : Forced x A S' u v a b z :=
  { F with hu := hu, hv := hv }

/-- After the first step: a base with `a ⟂ p`, `b ⟂ q` and the ray `z` is used up. -/
theorem first {L : Finset (Finset V)} {p q : V} (H : Sys x L {p, q}) (h4 : L.card ≤ 4) (hno : ¬Ext x {p, q} L) :
    ∃ A ∈ L, ∃ a b z, Forced x A {p, q} p q a b z ∧ Sys x (L.erase A) {z, p, q} ∧ ¬Ext x {z, p, q} (L.erase A) := by
  obtain ⟨A, hA, u, v, a, b, z, F, h⟩ := step H h4 hno
  have hu := F.hu
  have hv := F.hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  have h1 : Sys x (L.erase A) {z, p, q} ∧ ¬Ext x {z, p, q} (L.erase A) := by
    rcases h with ⟨w, hw, -, n1, n2⟩ | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      have := F.ne
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> contradiction
    · exact h
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl F.ne
  · exact ⟨A, hA, a, b, z, F, h1⟩
  · exact ⟨A, hA, b, a, z, F.swap, h1⟩
  · exact absurd rfl F.ne

theorem pick_of {k : ℕ} {τ : ℝ} (h0 : 0 < τ) (h : ∀ {V : Type} (x : V → E) (L : Finset (Finset V)) (p q : V), Sys x L {p, q} → L.card ≤ k →
    p ≠ q → τ ≤ cosSq x p q → ¬Ext x {p, q} L → False) : Pick k τ := fun x L p q hx hL hd hk n hτ => by
  by_contra hno
  refine h x L p q (sys_start hx hL hd (by linarith)) hk n hτ fun ⟨c, h1, h2, h3⟩ => hno ⟨c, ind_iff.1 h1, h2 p (by simp), h2 q (by simp), h3⟩

/-- Three different members of a list with bounds 6, 6, 7, 13, 20 (in fortieths): the sum is below 40. -/
theorem three_lt {d : V → ℝ} {u v w z₃ z₂ z₁ p q : V} (dp : d p < 6 / 40) (dq : d q < 6 / 40) (d1 : d z₁ < 7 / 40) (d2 : d z₂ < 13 / 40)
    (d3 : d z₃ < 20 / 40) (hu : u = z₃ ∨ u = z₂ ∨ u = z₁ ∨ u = p ∨ u = q) (hv : v = z₃ ∨ v = z₂ ∨ v = z₁ ∨ v = p ∨ v = q)
    (hw : w = z₃ ∨ w = z₂ ∨ w = z₁ ∨ w = p ∨ w = q) (uv : u ≠ v) (wu : w ≠ u) (wv : w ≠ v) : d u + d v + d w < 1 := by
  have key : ∀ {y}, (y = z₃ ∨ y = z₂ ∨ y = z₁ ∨ y = p ∨ y = q) → y ≠ z₃ → d y < 13 / 40 ∧ (y ≠ z₂ → d y < 7 / 40) := fun {y} h n => by
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl n
    · exact ⟨d2, fun h => absurd rfl h⟩
    all_goals exact ⟨by linarith, fun _ => by linarith⟩
  have two : ∀ {y y'}, (y = z₃ ∨ y = z₂ ∨ y = z₁ ∨ y = p ∨ y = q) → (y' = z₃ ∨ y' = z₂ ∨ y' = z₁ ∨ y' = p ∨ y' = q) → y ≠ z₃ → y' ≠ z₃ →
      y ≠ y' → d y + d y' < 20 / 40 := fun {y y'} h h' n n' e => by
    by_cases e1 : y = z₂
    · have := (key h' n').2 fun h => e (e1.trans h.symm); have := (key h n).1; linarith
    · have := (key h n).2 e1; have := (key h' n').1; linarith
  by_cases e1 : u = z₃
  · subst e1; have := two hv hw uv.symm wu wv.symm; linarith
  by_cases e2 : v = z₃
  · subst e2; have := two hu hw uv wv wu.symm; linarith
  have := two hu hv e1 e2 uv
  by_cases e3 : w = z₃
  · subst e3; linarith
  · have := (key hw e3).1; linarith

/-- Two different ones of the smaller bounds. -/
theorem two_lt {d : V → ℝ} {u v z₂ z₁ p q : V} (dp : d p < 6 / 40) (dq : d q < 6 / 40) (d1 : d z₁ < 7 / 40) (d2 : d z₂ < 13 / 40)
    (hu : u = z₂ ∨ u = z₁ ∨ u = p ∨ u = q) (hv : v = z₂ ∨ v = z₁ ∨ v = p ∨ v = q) (uv : u ≠ v) : d u + d v < 20 / 40 := by
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> first | exact absurd rfl uv | linarith

/-- **Four bases, 45 degrees** (math-model 041d, section 1). -/
theorem pick_four : Pick 4 (1 / 2) := pick_of (by norm_num) fun {V} x L p q H hk n hτ hno => by
  obtain ⟨s, hs, c, c0, hc, wp, wq, wz⟩ := bisector H.rays p q
  rw [← hc] at hτ
  have hc7 : 7 / 10 < c := by nlinarith
  have hx := H.rays
  obtain ⟨A₁, hA₁, a₁, b₁, z₁, F₁, H₁, hno₁⟩ := first H hk hno
  have d1 : 1 - wt x s z₁ < 7 / 40 := by
    have := wz A₁ _ a₁ b₁ z₁ (H.base A₁ hA₁) F₁
    have h1 : (33 / 40 : ℝ) * (1 + c) < 2 * c := by nlinarith
    have h2 : (33 / 40 : ℝ) < wt x s z₁ := by
      by_contra h; push Not at h
      have := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 + c); linarith
    linarith
  have dp : 1 - wt x s p < 6 / 40 := by rw [wp]; linarith
  have dq : 1 - wt x s q < 6 / 40 := by rw [wq]; linarith
  have k1 := Finset.card_erase_of_mem hA₁
  obtain ⟨A₂, hA₂, u, v, a₂, b₂, z₂, F₂, h⟩ := step H₁ (by omega) hno₁
  have hu := F₂.hu; have hv := F₂.hv; have huv := F₂.ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  obtain ⟨H₂, hno₂⟩ : Sys x ((L.erase A₁).erase A₂) {z₂, z₁, p, q} ∧ ¬Ext x {z₂, z₁, p, q} ((L.erase A₁).erase A₂) := by
    rcases h with ⟨w, hw, h1, n1, n2⟩ | h
    · have := wt_empty hx (H₁.base A₂ hA₂) F₂ h1 hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      have := three_lt (d := fun v => 1 - wt x s v) dp dq d1 (z₂ := z₁) (z₃ := z₁) (by linarith) (by linarith) (Or.inr (Or.inr hu)) (Or.inr (Or.inr hv)) (Or.inr (Or.inr hw)) huv n1 n2
      linarith
    · exact h
  have d2 : 1 - wt x s z₂ < 13 / 40 := by
    have := wt_third hx (H₁.base A₂ hA₂) F₂ hs
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> first | contradiction | linarith
  have k2 := Finset.card_erase_of_mem hA₂
  obtain ⟨A₃, hA₃, u, v, a₃, b₃, z₃, F₃, h⟩ := step H₂ (by omega) hno₂
  have hu := F₃.hu; have hv := F₃.hv; have huv := F₃.ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  obtain ⟨H₃, hno₃⟩ : Sys x (((L.erase A₁).erase A₂).erase A₃) {z₃, z₂, z₁, p, q} ∧ ¬Ext x {z₃, z₂, z₁, p, q} (((L.erase A₁).erase A₂).erase A₃) := by
    rcases h with ⟨w, hw, h1, n1, n2⟩ | h
    · have := wt_empty hx (H₂.base A₃ hA₃) F₃ h1 hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      have := three_lt (d := fun v => 1 - wt x s v) dp dq d1 d2 (z₃ := z₂) (by linarith) (Or.inr hu) (Or.inr hv) (Or.inr hw) huv n1 n2
      linarith
    · exact h
  have d3 : 1 - wt x s z₃ < 20 / 40 := by
    have := wt_third hx (H₂.base A₃ hA₃) F₃ hs
    have := two_lt (d := fun v => 1 - wt x s v) dp dq d1 d2 hu hv huv
    linarith
  have k3 := Finset.card_erase_of_mem hA₃
  obtain ⟨A₄, hA₄, u, v, a₄, b₄, z₄, F₄, h⟩ := step H₃ (by omega) hno₃
  have hu := F₄.hu; have hv := F₄.hv; have huv := F₄.ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases h with ⟨w, hw, h1, n1, n2⟩ | ⟨H₄, hno₄⟩
  · have := wt_empty hx (H₃.base A₄ hA₄) F₄ h1 hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    have := three_lt (d := fun v => 1 - wt x s v) dp dq d1 d2 d3 hu hv hw huv n1 n2
    linarith
  · have k4 := Finset.card_erase_of_mem hA₄
    have := Finset.card_pos.2 ⟨A₄, hA₄⟩
    have e : (((L.erase A₁).erase A₂).erase A₃).erase A₄ = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [e] at H₄ hno₄
    exact hno₄ (ext_empty H₄)

/-! ### Three bases -/

theorem cosSq_symm (u v : V) : cosSq x u v = cosSq x v u := ThreeSquares.cosSq_comm _ _

/-- Two bases hit by `p` and `q`, with `cos² ≥ 1/4`: the rays left over are not orthogonal. -/
theorem no_pair (hx : IsRays x) {A B S S' : Finset V} (hA : IsBase x A) (hB : IsBase x B) {p q a b z a' b' z' : V} (F : Forced x A S p q a b z)
    (F' : Forced x B S' p q a' b' z') (h : 1 / 4 ≤ cosSq x p q) : ¬(orthGraph x).Adj z z' := fun e => by
  obtain ⟨s, hs, c, c0, hc, -, -, wz⟩ := bisector hx p q
  rw [← hc] at h
  have h1 : 1 / 2 ≤ c := by nlinarith
  have h2 := wt_adj hx hs e
  have h3 := wz A S a b z hA F
  have h4 := wz B S' a' b' z' hB F'
  nlinarith

/-- The first graph: two bases hit by `p` and `q`, and a third one hit by `p` and by both rays left over. -/
theorem no_first (hx : IsRays x) {A B D S S' S'' : Finset V} (hA : IsBase x A) (hB : IsBase x B) (hD : IsBase x D) {p q a b z a' b' z' u v w d e f : V}
    (F : Forced x A S p q a b z) (F' : Forced x B S' p q a' b' z') (h : 1 / 4 ≤ cosSq x p q) (G : Forced x D S'' u v d e f)
    (hw : (orthGraph x).Adj w f) (hs : ∀ d : V → ℝ, d u + d v + d w = d z + d z' + d p ∨ d u + d v + d w = d z + d z' + d q) : False := by
  obtain ⟨s, hs0, c, c0, hc, wp, wq, wz⟩ := bisector hx p q
  rw [← hc] at h
  have h1 : 1 / 2 ≤ c := by nlinarith
  have h3 := wz A S a b z hA F
  have h4 := wz B S' a' b' z' hB F'
  have h5 := wt_empty hx hD G hw hs0
  have h6 : (2 / 3 : ℝ) ≤ wt x s z := by
    by_contra h; push Not at h; have := mul_lt_mul_of_pos_right h (by linarith : 0 < 1 + c); linarith
  have h7 : (2 / 3 : ℝ) ≤ wt x s z' := by
    by_contra h; push Not at h; have := mul_lt_mul_of_pos_right h (by linarith : 0 < 1 + c); linarith
  rcases hs (wt x s) with h8 | h8 <;> linarith

/-- The second graph: `z` from `p, q`; `y` from `p, z`; a base hit by `q`, `z`, `y`. -/
theorem no_second (hx : IsRays x) {A B D S S' S'' : Finset V} (hA : IsBase x A) (hB : IsBase x B) (hD : IsBase x D) {p q a b z a' b' y u v w d e f : V}
    (F : Forced x A S p q a b z) (F' : Forced x B S' p z a' b' y) (h : 1 / 4 ≤ cosSq x p q) (hpy : y ≠ p) (G : Forced x D S'' u v d e f)
    (hw : (orthGraph x).Adj w f) (hs : ∀ d : V → ℝ, d u + d v + d w = d z + d y + d q) : False := by
  have h1 := prod_sq hx hA F
  have h2 := prod_sq hx hB F'
  have h3 := wt_empty hx hD G hw (hx.ne_zero z)
  have h4 := hs (wt x (x z))
  have h5 : wt x (x z) z = 1 := cosSq_self hx z
  have h6 : wt x (x z) y = cosSq x z y := rfl
  have h7 : wt x (x z) q = cosSq x q z := cosSq_symm _ _
  have h8 := cosSq_lt_one (h := p) hx hpy
  have h9 : 0 < cosSq x p z := by
    rcases (cosSq_nonneg (x := x) (h := p) z).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h1; linarith
  have h10 : 0 ≤ cosSq x z y := cosSq_nonneg _
  have h11 : cosSq x p z < cosSq x z y := by
    rcases h10.lt_or_eq with h | h
    · nlinarith
    · rw [← h, mul_zero] at h2; linarith
  have h12 : cosSq x p z + cosSq x q z < 1 := by linarith
  have h13 : 0 ≤ cosSq x q z := cosSq_nonneg _
  nlinarith [sq_nonneg (cosSq x p z - cosSq x q z)]

/-- No ray of the base `A` is left: `u`, `v`, `w` hit its three rays. -/
def Dead (x : V → E) (A : Finset V) (u v w : V) : Prop :=
  ∃ a b z, a ∈ A ∧ b ∈ A ∧ z ∈ A ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ (orthGraph x).Adj u a ∧ (orthGraph x).Adj v b ∧ (orthGraph x).Adj w z

theorem Dead.rot {A : Finset V} {u v w : V} : Dead x A u v w → Dead x A v w u :=
  fun ⟨a, b, z, h1, h2, h3, n1, n2, n3, e1, e2, e3⟩ => ⟨b, z, a, h2, h3, h1, n3, n1.symm, n2.symm, e2, e3, e1⟩

theorem Dead.swap {A : Finset V} {u v w : V} : Dead x A u v w → Dead x A v u w :=
  fun ⟨a, b, z, h1, h2, h3, n1, n2, n3, e1, e2, e3⟩ => ⟨b, a, z, h2, h1, h3, n1.symm, n3, n2, e2, e1, e3⟩

theorem Dead.forced {A : Finset V} {u v w : V} (n : u ≠ v) : Dead x A u v w → ∃ a b z, Forced x A {u, v} u v a b z ∧ (orthGraph x).Adj w z :=
  fun ⟨a, b, z, h1, h2, h3, n1, n2, n3, e1, e2, e3⟩ => ⟨a, b, z, ⟨h1, h2, h3, n1, n2, n3, by simp, by simp, n, e1, e2⟩, e3⟩

theorem Forced.dead {A S : Finset V} {u v w a b z : V} (F : Forced x A S u v a b z) (hw : (orthGraph x).Adj w z) : Dead x A u v w :=
  ⟨a, b, z, F.ha, F.hb, F.hz, F.ab, F.az, F.bz, F.ua, F.vb, hw⟩

/-- Three different ones of four rays. -/
theorem Dead.cases {A : Finset V} {u v w z₂ z₁ p q : V} (h : Dead x A u v w) (hu : u = z₂ ∨ u = z₁ ∨ u = p ∨ u = q)
    (hv : v = z₂ ∨ v = z₁ ∨ v = p ∨ v = q) (hw : w = z₂ ∨ w = z₁ ∨ w = p ∨ w = q) (uv : u ≠ v) (wu : w ≠ u) (wv : w ≠ v) :
    Dead x A p q z₁ ∨ Dead x A p q z₂ ∨ Dead x A p z₁ z₂ ∨ Dead x A q z₁ z₂ := by
  have h1 := h.rot
  have h2 := h1.rot
  have h3 := h.swap
  have h4 := h1.swap
  have h5 := h2.swap
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> first
    | exact absurd rfl uv
    | (rcases hw with rfl | rfl | rfl | rfl <;> first
        | exact absurd rfl wu
        | exact absurd rfl wv
        | exact Or.inl (by assumption)
        | exact Or.inr (Or.inl (by assumption))
        | exact Or.inr (Or.inr (Or.inl (by assumption)))
        | exact Or.inr (Or.inr (Or.inr (by assumption))))

/-- The last base, when `z₂` comes from `p` and `z₁`. -/
theorem last (hx : IsRays x) {A₁ A₂ A₃ S₁ S₂ : Finset V} (B₁ : IsBase x A₁) (B₂ : IsBase x A₂) (B₃ : IsBase x A₃) {p q z₁ z₂ a₁ b₁ a₂ b₂ : V}
    (n : p ≠ q) (F₁ : Forced x A₁ S₁ p q a₁ b₁ z₁) (F₂ : Forced x A₂ S₂ p z₁ a₂ b₂ z₂) (hτ : 1 / 4 ≤ cosSq x p q) (P1 : 1 / 4 ≤ cosSq x p z₁)
    (h2p : z₂ ≠ p) (hz : z₁ ≠ q)
    (h : Dead x A₃ p q z₁ ∨ Dead x A₃ p q z₂ ∨ Dead x A₃ p z₁ z₂ ∨ Dead x A₃ q z₁ z₂) : False := by
  rcases h with h | h | h | h
  · obtain ⟨a, b, z, F, hw⟩ := h.forced n
    exact no_pair hx B₁ B₃ F₁ F hτ hw
  · obtain ⟨a, b, y, F, hw⟩ := h.forced n
    exact no_first hx B₁ B₃ B₂ F₁ F hτ F₂ hw.symm fun d => Or.inl (by ring)
  · obtain ⟨a, b, z, F, hw⟩ := h.forced F₂.ne
    exact no_pair hx B₂ B₃ F₂ F P1 hw
  · obtain ⟨a, b, z, F, hw⟩ := h.forced hz.symm
    exact no_second hx B₁ B₂ B₃ F₁ F₂ hτ h2p F hw fun d => by ring

/-- **Three bases, 60 degrees.** -/
theorem pick_three : Pick 3 (1 / 4) := pick_of (by norm_num) fun {V} x L p q H hk n hτ hno => by
  have hx := H.rays
  obtain ⟨A₁, hA₁, a₁, b₁, z₁, F₁, H₁, hno₁⟩ := first H (by omega) hno
  have k1 := Finset.card_erase_of_mem hA₁
  have hp1 : z₁ ≠ p := fun e => H.out A₁ hA₁ p (by simp) (e ▸ F₁.hz)
  have hq1 : z₁ ≠ q := fun e => H.out A₁ hA₁ q (by simp) (e ▸ F₁.hz)
  have B₁ := H.base A₁ hA₁
  have pr := prod_sq hx B₁ F₁
  have P1 : 1 / 4 ≤ cosSq x p z₁ := by
    have := cosSq_nonneg (x := x) (h := p) z₁; have := cosSq_lt_one (h := q) hx hq1; nlinarith
  have Q1 : 1 / 4 ≤ cosSq x q z₁ := by
    have := cosSq_nonneg (x := x) (h := q) z₁; have := cosSq_lt_one (h := p) hx hp1; nlinarith
  obtain ⟨A₂, hA₂, u, v, a₂, b₂, z₂, F₂, h⟩ := step H₁ (by omega) hno₁
  have k2 := Finset.card_erase_of_mem hA₂
  have B₂ := H₁.base A₂ hA₂
  have hu := F₂.hu; have hv := F₂.hv; have huv := F₂.ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  have h2p : z₂ ≠ p := fun e => H₁.out A₂ hA₂ p (by simp) (e ▸ F₂.hz)
  have h2q : z₂ ≠ q := fun e => H₁.out A₂ hA₂ q (by simp) (e ▸ F₂.hz)
  rcases h with ⟨w, hw, h1, n1, n2⟩ | ⟨H₂, hno₂⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    have := (F₂.dead h1).cases (z₂ := z₁) (Or.inr hu) (Or.inr hv) (Or.inr hw) huv n1 n2
    rcases this with h | h | ⟨a, b, z, ha, hb, hz, -, -, n3, -, e1, e2⟩ | ⟨a, b, z, ha, hb, hz, -, -, n3, -, e1, e2⟩
    · obtain ⟨a, b, z, F, hw⟩ := h.forced n; exact no_pair hx B₁ B₂ F₁ F hτ hw
    · obtain ⟨a, b, z, F, hw⟩ := h.forced n; exact no_pair hx B₁ B₂ F₁ F hτ hw
    all_goals exact n3 (hit1 hx B₂ (H₁.out A₂ hA₂ _ (by simp)) hb hz e1 e2)
  obtain ⟨A₃, hA₃, u', v', a₃, b₃, z₃, F₃, h⟩ := step H₂ (by omega) hno₂
  have k3 := Finset.card_erase_of_mem hA₃
  have B₃ := H₂.base A₃ hA₃
  rcases h with ⟨w, hw, h1, n1, n2⟩ | ⟨H₃, hno₃⟩
  · have hu' := F₃.hu; have hv' := F₃.hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv' hw
    have hD := (F₃.dead h1).cases hu' hv' hw F₃.ne n1 n2
    have hqp : 1 / 4 ≤ cosSq x q p := by rw [cosSq_symm]; exact hτ
    have hD' : Dead x A₃ q p z₁ ∨ Dead x A₃ q p z₂ ∨ Dead x A₃ q z₁ z₂ ∨ Dead x A₃ p z₁ z₂ := by
      rcases hD with h | h | h | h
      exacts [Or.inl h.swap, Or.inr (Or.inl h.swap), Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))]
    have case0 : ∀ {a b}, Forced x A₂ {z₁, p, q} p q a b z₂ → False := fun F => by
      rcases hD with h | h | h | h
      · obtain ⟨a, b, z, G, hw⟩ := h.forced n; exact no_pair hx B₁ B₃ F₁ G hτ hw
      · obtain ⟨a, b, z, G, hw⟩ := h.forced n; exact no_pair hx B₂ B₃ F G hτ hw
      · obtain ⟨a, b, z, G, hw⟩ := h.forced hp1.symm; exact no_first hx B₁ B₂ B₃ F₁ F hτ G hw fun d => Or.inl (by ring)
      · obtain ⟨a, b, z, G, hw⟩ := h.forced hq1.symm; exact no_first hx B₁ B₂ B₃ F₁ F hτ G hw fun d => Or.inr (by ring)
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact huv rfl
    · exact last hx B₁ B₂ B₃ n F₁ F₂.swap hτ P1 h2p hq1 hD
    · exact last hx B₁ B₂ B₃ n.symm F₁.swap F₂.swap hqp Q1 h2q hp1 hD'
    · exact last hx B₁ B₂ B₃ n F₁ F₂ hτ P1 h2p hq1 hD
    · exact huv rfl
    · exact case0 F₂
    · exact last hx B₁ B₂ B₃ n.symm F₁.swap F₂ hqp Q1 h2q hp1 hD'
    · exact case0 F₂.swap
    · exact huv rfl
  · have := Finset.card_pos.2 ⟨A₃, hA₃⟩
    have e : ((L.erase A₁).erase A₂).erase A₃ = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [e] at H₃ hno₃
    exact hno₃ (ext_empty H₃)

end FiveLoose
