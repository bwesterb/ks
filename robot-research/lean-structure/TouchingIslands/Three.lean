import TouchingIslands.Touch

/-! # The case of three transfer points -/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake

namespace TouchingIslands
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S : Set V} {F : Finset V} {P : Set E}

lemma three_zero {a b c : ℝ} (ab : 0 ≤ a * b) (ac : 0 ≤ a * c) (bc : 0 ≤ b * c) (h : a + b + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have : a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b + a * c + b * c) = 0 := by
    have : (a + b + c) ^ 2 = 0 := by rw [h]; norm_num
    linarith
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

section
variable (hU : RaySystem x T)
include hU

/-- A selected ray other than the blocker `u` has a coordinate along the axis `y`, of the sign of the transfer point. -/
lemma At.sign {p : E} {y u z : V} (a : At x T S F p y u) (hz : z ∈ S) (hzu : z ≠ u) :
    0 < ⟪ray x z, ray x y⟫_ℝ * ⟪p, ray x y⟫_ℝ * ⟪p, ray x z⟫_ℝ := by
  have hp := a.closed.1
  have e := two_ties hp (hU.unit u) (hU.unit y) a.tie_u a.tie_y (hU.adj a.adj)
  have i1 : ⟪p, ray x z⟫_ℝ = ⟪p, ray x u⟫_ℝ * ⟪ray x z, ray x u⟫_ℝ + ⟪p, ray x y⟫_ℝ * ⟪ray x z, ray x y⟫_ℝ := by
    conv_lhs => rw [e]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (ray x z), real_inner_comm (ray x z)]
  have b := a.closed.2 z hz
  have t := a.tie_u
  have ne1 : ⟪ray x z, ray x u⟫_ℝ ^ 2 < 1 := by
    by_contra hn; exact hzu (hU.eq_of (not_lt.1 hn))
  set X := ⟪ray x z, ray x u⟫_ℝ
  set Z := ⟪ray x z, ray x y⟫_ℝ
  set A := ⟪p, ray x u⟫_ℝ
  set B := ⟪p, ray x y⟫_ℝ
  set R := ⟪p, ray x z⟫_ℝ
  have h1 : (A * X * R) ^ 2 < (R ^ 2) ^ 2 := by
    rw [show (A * X * R) ^ 2 = A ^ 2 * X ^ 2 * R ^ 2 by ring, t]
    nlinarith
  have h2 := lt_of_pow_lt_pow_left₀ 2 (sq_nonneg R) h1
  have : R ^ 2 = A * X * R + Z * B * R := by
    calc R ^ 2 = R * R := sq R
      _ = (A * X + B * Z) * R := by rw [← i1]
      _ = _ := by ring
  linarith

/-- **An island with a transfer point at every axis.** -/
theorem three_case (h : IsIsland x T P S F) (hall : ∀ y ∈ F, ∃ p u, At x T S F p y u) {q : E} (hq : q ∈ P) : ∃ u, ThreeCase x T S F q u := by
  obtain ⟨hS, hP, -⟩ := h.spec hU
  have hqo : q ∈ openCaps x S := hP ▸ hq
  have hF : failing T (cap x q) = {F} := by rw [← failing_sel, sel_eq hU hS hqo, hS.one.fails]
  obtain ⟨hFT, hm⟩ := hS.miss
  obtain ⟨z0, hz0, -⟩ : ∃ z ∈ S, True := by
    obtain ⟨v, -⟩ := Finset.card_pos.1 (by rw [(hU.sys.tri F hFT).card_eq]; norm_num : 0 < F.card)
    obtain ⟨z, hz, -⟩ := hS.two hU.sys v; exact ⟨z, hz, trivial⟩
  have q0 : q ≠ 0 := near_ne (hqo z0 hz0)
  -- the sign of every axis
  have ch : ∀ a : V, ∃ (u : V) (τ : ℝ), a ∈ F → (∃ p, At x T S F p a u) ∧
      ∀ z ∈ S, z ≠ u → 0 < ⟪x z, x a⟫_ℝ * τ * ⟪q, x z⟫_ℝ := by
    intro a
    by_cases ha : a ∈ F
    · obtain ⟨p, u, k⟩ := hall a ha
      obtain ⟨s, -, hs⟩ := same_signs hU hS.one.indep k.closed (StarBases.norm_un q0)
        (fun v hv => smul_near (inv_ne_zero (norm_ne_zero_iff.2 q0)) (hqo v hv))
      refine ⟨u, s * ⟪p, ray x a⟫_ℝ, fun _ => ⟨⟨p, k⟩, fun z hz hzu => ?_⟩⟩
      have h1 := At.sign hU k hz hzu
      have h2 := hs z hz
      obtain ⟨r, hr, e⟩ := hU.inner_eq z a
      have e2 : ⟪StarBases.un q, ray x z⟫_ℝ = ‖q‖⁻¹ * ‖x z‖⁻¹ * ⟪q, x z⟫_ℝ := by
        unfold ray StarBases.un; rw [real_inner_smul_left, real_inner_smul_right]; ring
      have r2 : 0 < ‖q‖⁻¹ * ‖x z‖⁻¹ := mul_pos (inv_pos.2 (norm_pos_iff.2 q0)) (inv_pos.2 (norm_pos_iff.2 (hU.rays.ne_zero z)))
      rw [e] at h1
      rw [e2] at h2
      have h3 := mul_pos h1 h2
      have ne : ⟪p, ray x z⟫_ℝ ≠ 0 := fun c => by rw [c] at h1; simp at h1
      have h4 : 0 < r * (‖q‖⁻¹ * ‖x z‖⁻¹) * ⟪p, ray x z⟫_ℝ ^ 2 := by positivity
      exact (mul_pos_iff_of_pos_left h4).1 (h3.trans_eq (by ring))
    · exact ⟨a, 0, fun k => absurd k ha⟩
  choose u τ hu using ch
  have uS : ∀ a ∈ F, u a ∈ S := fun a ha => by obtain ⟨p, k⟩ := (hu a ha).1; exact k.mem
  have uadj : ∀ a ∈ F, (orthGraph x).Adj a (u a) := fun a ha => by obtain ⟨p, k⟩ := (hu a ha).1; exact k.adj.symm
  have uonly : ∀ a ∈ F, ∀ z ∈ S, (orthGraph x).Adj a z → z = u a := fun a ha => by obtain ⟨p, k⟩ := (hu a ha).1; exact k.only
  have third : ∀ b ∈ F, ∀ c ∈ F, ∃ a ∈ F, a ≠ b ∧ a ≠ c := by
    intro b _ c _
    obtain ⟨a, ha, h'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {b, c}) (t := F) (Finset.card_le_two.trans_lt (by
      rw [(hU.sys.tri F hFT).card_eq]; norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h'
    exact ⟨a, ha, h'.1, h'.2⟩
  have inj : ∀ a ∈ F, ∀ b ∈ F, u a = u b → a = b := by
    intro a ha b hb e
    by_contra ab
    obtain ⟨c, hc, ca, cb⟩ := third a ha b hb
    have := hU.sys.unique ab (uadj a ha) (e ▸ (uadj b hb).symm) (hU.sys.adj hFT hb hc (Ne.symm cb)) (hU.sys.adj hFT hc ha ca)
    exact hm c hc (this ▸ uS a ha)
  -- signs at two axes
  have face1 : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, b ≠ a → c ≠ a → b ≠ c →
      0 < (⟪q, x b⟫_ℝ * ⟪q, x c⟫_ℝ) * (⟪x (u a), x b⟫_ℝ * ⟪x (u a), x c⟫_ℝ) := fun a ha b hb c hc ba ca bc =>
    Islands.blocker_sign hU.uncol hF ha hb hc (Ne.symm ba) (Ne.symm ca) bc (hqo _ (uS a ha)) (uadj a ha).symm.2
  have pairτ : ∀ z ∈ S, ∀ b ∈ F, ∀ c ∈ F, z ≠ u b → z ≠ u c → 0 < (⟪x z, x b⟫_ℝ * ⟪x z, x c⟫_ℝ) * (τ b * τ c) := by
    intro z hz b hb c hc zb zc
    have h1 := (hu b hb).2 z hz zb
    have h2 := (hu c hc).2 z hz zc
    have ne : ⟪q, x z⟫_ℝ ≠ 0 := fun k => by rw [k] at h1; simp at h1
    have h4 : 0 < ⟪q, x z⟫_ℝ ^ 2 := by positivity
    exact (mul_pos_iff_of_pos_left h4).1 ((mul_pos h1 h2).trans_eq (by ring))
  have ax : ∀ b ∈ F, ∀ c ∈ F, b ≠ c → 0 < (⟪q, x b⟫_ℝ * ⟪q, x c⟫_ℝ) * (τ b * τ c) := by
    intro b hb c hc bc
    obtain ⟨a, ha, ab, ac⟩ := third b hb c hc
    exact Islands.pos_trans (face1 a ha b hb c hc (Ne.symm ab) (Ne.symm ac) bc)
      (pairτ _ (uS a ha) b hb c hc (fun k => ab (inj a ha b hb k)) (fun k => ac (inj a ha c hc k)))
  have qne : ∀ b ∈ F, ⟪q, x b⟫_ℝ ≠ 0 := by
    intro b hb k
    obtain ⟨c, hc, cb, -⟩ := third b hb b hb
    have := ax b hb c hc (Ne.symm cb)
    rw [k] at this; simp at this
  have pos : ∀ z ∈ S, ∀ b ∈ F, ∀ c ∈ F, z ≠ u b → z ≠ u c → 0 < (⟪q, x b⟫_ℝ * ⟪q, x c⟫_ℝ) * (⟪x z, x b⟫_ℝ * ⟪x z, x c⟫_ℝ) := by
    intro z hz b hb c hc zb zc
    have h1 := pairτ z hz b hb c hc zb zc
    by_cases bc : b = c
    · subst bc
      have := qne b hb
      have h2 : ⟪x z, x b⟫_ℝ ≠ 0 := fun k => by rw [k] at h1; simp at h1
      have : 0 < ⟪q, x b⟫_ℝ ^ 2 * ⟪x z, x b⟫_ℝ ^ 2 := by positivity
      exact this.trans_eq (by ring)
    · exact Islands.pos_trans (ax b hb c hc bc) (by rw [mul_comm]; exact h1)
  have face : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, b ≠ a → c ≠ a →
      0 < (⟪q, x b⟫_ℝ * ⟪q, x c⟫_ℝ) * (⟪x (u a), x b⟫_ℝ * ⟪x (u a), x c⟫_ℝ) := fun a ha b hb c hc ba ca =>
    pos _ (uS a ha) b hb c hc (fun k => ba (inj a ha b hb k).symm) (fun k => ca (inj a ha c hc k).symm)
  have inner : ∀ z ∈ S, (∀ a ∈ F, z ≠ u a) → x z ∈ Islands.sector x F q := fun z hz k b hb c hc => pos z hz b hb c hc (k b hb) (k c hc)
  have closedS : ∀ z ∈ S, x z ∈ closedSector x F q := by
    intro z hz b hb c hc
    by_cases zb : z = u b
    · rw [zb, (uadj b hb).symm.2]; simp
    by_cases zc : z = u c
    · rw [zc, (uadj c hc).symm.2]; simp
    exact (pos z hz b hb c hc zb zc).le
  obtain ⟨a1, a2, a3, a12, a13, a23, eF⟩ := Finset.card_eq_three.1 (hU.sys.tri F hFT).card_eq
  have m1 : a1 ∈ F := by rw [eF]; simp
  have m2 : a2 ∈ F := by rw [eF]; simp
  have m3 : a3 ∈ F := by rw [eF]; simp
  have all : ∀ v, v ∈ S ↔ v ∈ used T ∧ v ∉ F ∧ x v ∈ closedSector x F q := by
    intro v
    refine ⟨fun hv => ⟨hS.sub hv, fun k => hm v k hv, closedS v hv⟩, fun ⟨h1, h2, h3⟩ => ?_⟩
    by_contra hv
    obtain ⟨z, hz, hvz⟩ := hS.blocked hU.sys h1 hv
    have fr := TenBases.frame_inner (x a1) (x a2) (x a3) (hU.rays.ne_zero _) (hU.rays.ne_zero _) (hU.rays.ne_zero _)
      (hU.sys.adj hFT m1 m2 a12).2 (hU.sys.adj hFT m1 m3 a13).2 (hU.sys.adj hFT m2 m3 a23).2 (x v) (x z)
    rw [hvz.2] at fr
    have pr : ∀ b ∈ F, ∀ c ∈ F, 0 ≤ ⟪x v, x b⟫_ℝ * ⟪x z, x b⟫_ℝ / ‖x b‖ ^ 2 * (⟪x v, x c⟫_ℝ * ⟪x z, x c⟫_ℝ / ‖x c‖ ^ 2) := by
      intro b hb c hc
      have k1 := mul_nonneg (h3 b hb c hc) (closedS z hz b hb c hc)
      have := qne b hb; have := qne c hc
      have k2 : 0 < (⟪q, x b⟫_ℝ * ⟪q, x c⟫_ℝ) ^ 2 := by positivity
      have k3 : 0 ≤ (⟪x v, x b⟫_ℝ * ⟪x z, x b⟫_ℝ) * (⟪x v, x c⟫_ℝ * ⟪x z, x c⟫_ℝ) :=
        nonneg_of_mul_nonneg_right (k1.trans_eq (by ring)) k2
      rw [div_mul_div_comm]
      exact div_nonneg k3 (by positivity)
    obtain ⟨e1, e2, e3⟩ := three_zero (pr a1 m1 a2 m2) (pr a1 m1 a3 m3) (pr a2 m2 a3 m3) fr.symm
    have zero : ∀ b ∈ F, ⟪x v, x b⟫_ℝ = 0 ∨ ⟪x z, x b⟫_ℝ = 0 := by
      have : ∀ b, ⟪x v, x b⟫_ℝ * ⟪x z, x b⟫_ℝ / ‖x b‖ ^ 2 = 0 → ⟪x v, x b⟫_ℝ = 0 ∨ ⟪x z, x b⟫_ℝ = 0 := by
        intro b e
        have : ‖x b‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hU.rays.ne_zero b))
        rcases div_eq_zero_iff.1 e with e | e
        · exact mul_eq_zero.1 e
        · exact absurd e this
      intro b hb
      rw [eF] at hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      exacts [this _ e1, this _ e2, this _ e3]
    -- `v` is orthogonal to two axes, so it is the third
    have two : ∃ a ∈ F, ∀ b ∈ F, b ≠ a → ⟪x v, x b⟫_ℝ = 0 := by
      by_cases c : ∃ a ∈ F, z = u a
      · obtain ⟨a, ha, rfl⟩ := c
        refine ⟨a, ha, fun b hb ba => (zero b hb).resolve_right fun k => ?_⟩
        have := face a ha b hb b hb ba ba
        rw [k] at this; simp at this
      · push Not at c
        refine ⟨a1, m1, fun b hb _ => (zero b hb).resolve_right fun k => ?_⟩
        have := inner z hz c b hb b hb
        rw [k] at this; simp at this
    obtain ⟨a, ha, k⟩ := two
    obtain ⟨b, hb, ba, -⟩ := third a ha a ha
    obtain ⟨c, hc, ca, cb⟩ := third a ha b hb
    have nv : ∀ b ∈ F, v ≠ b := fun b hb e => h2 (e ▸ hb)
    have := hU.sys.unique (Ne.symm cb) (b := v) (d := a) ⟨(nv b hb).symm, by rw [real_inner_comm]; exact k b hb ba⟩ ⟨nv c hc, k c hc ca⟩
      (hU.sys.adj hFT hc ha ca) (hU.sys.adj hFT ha hb (Ne.symm ba))
    exact h2 (this ▸ ha)
  have mults : ∀ a ∈ F, mult T (u a) = mult T a ∧ (mult T a = 1 ∨ mult T a = 2) := by
    intro a ha
    obtain ⟨p, k⟩ := (hu a ha).1
    obtain ⟨F', t, -, -⟩ := k.out
    rcases t.kind with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> omega
  have secS : ∀ v ∈ used T, x v ∈ Islands.sector x F q → v ∈ S := fun v hv k => (all v).2 ⟨hv, fun hvF => by
    obtain ⟨b, hb, bv, -⟩ := third v hvF v hvF
    have := k v hvF b hb
    rw [(hU.sys.adj hFT hvF hb (Ne.symm bv)).2] at this; simp at this, fun b hb c hc => (k b hb c hc).le⟩
  have notsec : ∀ a ∈ F, x (u a) ∉ Islands.sector x F q := fun a ha k => by
    have := k a ha a ha
    rw [(uadj a ha).symm.2] at this; simp at this
  refine ⟨u, fun a ha => ⟨uS a ha, uadj a ha, uonly a ha, mults a ha⟩, inj, face, inner, all, ?_, ?_, ?_⟩
  · -- the count
    have e : T = insert F ({t ∈ T | ∃ v ∈ t, x v ∈ Islands.sector x F q} ∪ F.biUnion fun a => through T (u a)) := by
      ext t
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, mem_through]
      constructor
      · intro ht
        by_cases c : t = F
        · exact .inl c
        obtain ⟨v, hv, hvS⟩ := hS.met ht c
        by_cases d : ∃ a ∈ F, v = u a
        · obtain ⟨a, ha, rfl⟩ := d; exact .inr (.inr ⟨a, ha, ht, hv⟩)
        · push Not at d; exact .inr (.inl ⟨ht, v, hv, inner v hvS d⟩)
      · rintro (rfl | ⟨h, -⟩ | ⟨a, -, h, -⟩)
        exacts [hFT, h, h]
    have one : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, v ∈ S → w ∈ S → v = w := fun t ht v hv w hw k1 k2 => by
      by_contra c; exact hS.one.indep v k1 w k2 (hU.sys.adj ht hv hw c)
    have d1 : F ∉ {t ∈ T | ∃ v ∈ t, x v ∈ Islands.sector x F q} ∪ F.biUnion fun a => through T (u a) := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, mem_through, not_or, not_and, not_exists]
      exact ⟨fun _ v hv k => hm v hv (secS v ⟨F, hFT, hv⟩ k), fun a ha _ k => hm _ k (uS a ha)⟩
    have d2 : Disjoint {t ∈ T | ∃ v ∈ t, x v ∈ Islands.sector x F q} (F.biUnion fun a => through T (u a)) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_filter, Finset.mem_biUnion, mem_through, not_exists, not_and]
      rintro t ⟨ht, v, hv, k⟩ a ha - hua
      have := one t ht v hv _ hua (secS v ⟨t, ht, hv⟩ k) (uS a ha)
      exact notsec a ha (this ▸ k)
    have d3 : (F : Set V).PairwiseDisjoint fun a => through T (u a) := by
      intro a ha b hb ab
      refine Finset.disjoint_left.2 fun t h1 h2 => ab (inj a ha b hb ?_)
      rw [mem_through] at h1 h2
      exact one t h1.1 _ h1.2 _ h2.2 (uS a ha) (uS b hb)
    have s : ∑ a ∈ F, (through T (u a)).card = 3 + {a ∈ F | mult T a = 2}.card := by
      rw [Finset.card_filter, ← (hU.sys.tri F hFT).card_eq, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have := mults a ha
      change mult T (u a) = _
      rw [this.1]
      rcases this.2 with k | k <;> simp [k]
    have := congrArg Finset.card e
    rw [Finset.card_insert_of_notMem d1, Finset.card_union_of_disjoint d2, Finset.card_biUnion d3, s] at this
    omega
  · -- interior bases
    intro t ht k
    have c : t ≠ F := by
      rintro rfl
      obtain ⟨b, hb, ba, -⟩ := third a1 m1 a1 m1
      exact k a1 m1 b hb (hU.sys.adj hFT m1 hb (Ne.symm ba)).2
    obtain ⟨v, hv, hvS⟩ := hS.met ht c
    exact ⟨v, hv, inner v hvS fun a ha e => k v hv a ha (e ▸ (uadj a ha).symm.2)⟩
  · -- side bases
    intro a ha
    obtain ⟨p, k⟩ := (hu a ha).1
    obtain ⟨F', t, hF', rest⟩ := k.out
    have dis := Finset.disjoint_left.1 t.disjoint
    refine ⟨F', ⟨hF', u a, t.mem.2, fun h => hm _ h (uS a ha), (uadj a ha).symm.2, face a ha, fun w hw wu e he o => ?_⟩, ?_⟩
    · have we : w ≠ e := by rintro rfl; exact dis he hw
      have wa : w ≠ a := by rintro rfl; exact dis ha hw
      have awu := hU.sys.adj hF' hw t.mem.2 wu
      by_cases ea : e = a
      · subst ea
        obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {u e, w}) (t := F') (Finset.card_le_two.trans_lt (by
          rw [(hU.sys.tri F' hF').card_eq]; norm_num))
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
        have := hU.sys.unique (Ne.symm wu) (b := e) (d := z) t.adj (show (orthGraph x).Adj e w from (show (orthGraph x).Adj w e from ⟨we, o⟩).symm)
          (hU.sys.adj hF' hw hz (Ne.symm hz'.2)) (hU.sys.adj hF' hz t.mem.2 hz'.1)
        exact dis he (this ▸ hz)
      · exact hU.sys.noRing w (u a) a e wa (by rintro h; exact hm e he (h ▸ uS a ha)) awu t.adj (hU.sys.adj hFT ha he (Ne.symm ea))
          (show (orthGraph x).Adj w e from ⟨we, o⟩).symm
    · rintro s ⟨hs, v, hv, hvF, o, hf, hint⟩
      have hvS : v ∈ S := by
        refine (all v).2 ⟨⟨s, hs, hv⟩, hvF, fun b hb c hc => ?_⟩
        by_cases ba : b = a
        · rw [ba, o]; simp
        by_cases ca : c = a
        · rw [ca, o]; simp
        exact (hf b hb c hc ba ca).le
      have va : v ≠ a := by rintro rfl; exact hvF ha
      have e : v = u a := uonly a ha v hvS (show (orthGraph x).Adj v a from ⟨va, o⟩).symm
      subst e
      by_contra c
      obtain ⟨b, hb, ba, -⟩ := third a ha a ha
      exact hint a (rest s hs hv c) (Ne.symm va) b hb (hU.sys.adj hFT ha hb (Ne.symm ba)).2

end
end TouchingIslands
