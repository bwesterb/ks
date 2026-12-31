import FourBlockers.Statement
import ThreeForced.Main

/-!
# 057m, section 1: deleting the private base, and the four blockers

`exists_four`: from a private base with at most four outgoing right angles to a family of ten bases with four rays `z 0, z 1, u 0, u 1`.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace FourBlockers

open ThreeForced
open EndPrices
open StarBases (un norm_un)
open Polygon (Frame)
open SharedWinner (basesAt)
open EndpointCaps (Sh mem_Sh)
open Turns (untouched pairsU)
open TurnsHarmonic (mem_pairsU)

/-- **What is left after the deletion**: ten bases; every colouring contains `z 0`, `z 1` (`x₁, x₂` in the text) and one of `u 0`, `u 1` (`y₁, y₂`);
`z 0 ⟂ e 0`, `z 1 ⟂ e 1`, `u j ⟂ e 2`, where `e` is an orthonormal base with no member in the family. -/
structure Four {W : Type} [Fintype W] (y : W → E) (e : Fin 3 → E) (z u : Fin 2 → W) : Prop where
  bounded : Bounded y 10
  frame : Frame (e 0) (e 1) (e 2)
  zz_ne : z 0 ≠ z 1
  uu_ne : u 0 ≠ u 1
  zu_ne : ∀ i j, z i ≠ u j
  orth0 : ⟪y (z 0), e 0⟫_ℝ = 0
  orth1 : ⟪y (z 1), e 1⟫_ℝ = 0
  orthu : ∀ j, ⟪y (u j), e 2⟫_ℝ = 0
  /-- No ray of the family lies on an axis. -/
  off : ∀ v i j, i ≠ j → ⟪y v, e i⟫_ℝ = 0 → ⟪y v, e j⟫_ℝ ≠ 0
  /-- `u 0`, `u 1` are not at a right angle: they would form a second base through a private ray. -/
  uu_orth : ⟪y (u 0), y (u 1)⟫_ℝ ≠ 0
  must : Must (orthGraph y) (bases (orthGraph y)) {c | (z 0 ∈ c ∧ z 1 ∈ c) ∧ (u 0 ∈ c ∨ u 1 ∈ c)}
  missing : ∀ {k n : ℕ}, Missing k n → ∀ R ⊆ bases (orthGraph y), R.card = k → (∀ s ∈ R, ∀ t ∈ R, s ≠ t → Disjoint s t) → NoTransverse y R → n ≤ untouched y R

variable {V : Type} [Fintype V] {x : V → E}

/-- Missing contacts in a part of the system. -/
theorem missing_part {U : Set V} (h : IsKS x) (h11 : (bases (orthGraph x)).card = 11) {k n : ℕ} (H : Missing k n) {R : Finset (Finset {v // v ∈ U})}
    (hR : R ⊆ bases (orthGraph (part x U))) (hk : R.card = k) (hd : ∀ s ∈ R, ∀ t ∈ R, s ≠ t → Disjoint s t) (hn : NoTransverse (part x U) R) :
    n ≤ untouched (part x U) R := by
  let f : Finset {v // v ∈ U} ↪ Finset V := ⟨fun s => s.map (inc U), Finset.map_injective _⟩
  have h1 := H x h h11 (R.map f) (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
      exact mem_part.1 (hR hs)) (by rw [Finset.card_map, hk]) (fun s hs t ht hst => by
      obtain ⟨s', hs', rfl⟩ := Finset.mem_map.1 hs
      obtain ⟨t', ht', rfl⟩ := Finset.mem_map.1 ht
      exact (Finset.disjoint_map _).2 (hd s' hs' t' ht' fun h => hst (by rw [h]))) (by
      intro s hs t ht r hr d1 d2 d3 a ha b hb c hc
      obtain ⟨s', hs', rfl⟩ := Finset.mem_map.1 hs
      obtain ⟨t', ht', rfl⟩ := Finset.mem_map.1 ht
      obtain ⟨r', hr', rfl⟩ := Finset.mem_map.1 hr
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
      obtain ⟨c', hc', rfl⟩ := Finset.mem_map.1 hc
      exact hn s' hs' t' ht' r' hr' ((Finset.disjoint_map _).1 d1) ((Finset.disjoint_map _).1 d2) ((Finset.disjoint_map _).1 d3) a' ha' b' hb' c' hc')
  refine h1.trans ?_
  have e : ∀ P ∈ pairsU x (R.map f), ∃ Q ∈ pairsU (part x U) R, Q.map f = P := by
    intro P hP
    obtain ⟨p1, p2⟩ := mem_pairsU.1 hP
    obtain ⟨p3, p4⟩ := Finset.mem_powersetCard.1 p1
    obtain ⟨Q, hQ, rfl⟩ := Finset.subset_map_iff.1 p3
    refine ⟨Q, mem_pairsU.2 ⟨Finset.mem_powersetCard.2 ⟨hQ, by rwa [Finset.card_map] at p4⟩, ?_⟩, rfl⟩
    intro B hB C hC hBC
    obtain ⟨d, o⟩ := p2 (f B) (Finset.mem_map_of_mem _ hB) (f C) (Finset.mem_map_of_mem _ hC) fun h => hBC (f.injective h)
    exact ⟨(Finset.disjoint_map _).1 d, fun b hb c hc => o _ (mem_map_inc.2 hb) _ (mem_map_inc.2 hc)⟩
  have : pairsU x (R.map f) ⊆ (pairsU (part x U) R).image fun Q => Q.map f := fun P hP => by
    obtain ⟨Q, hQ, rfl⟩ := e P hP
    exact Finset.mem_image_of_mem _ hQ
  exact (Finset.card_le_card this).trans Finset.card_image_le

/-- **057m, section 1.**  `x`: eleven bases, every ray in one of them; `a, b, c`: a base of private rays, `a` and `b` with one extra neighbour, `c` with two. -/
theorem exists_four (S : TwoMoreLines.Covered11 x) {t0 : Finset V} (h0 : t0 ∈ bases (orthGraph x)) {a b c : V} (ta : a ∈ t0) (tb : b ∈ t0) (tc : c ∈ t0)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hp : ∀ v ∈ t0, numBases (orthGraph x) v = 1) (ma : mm (orthGraph x) a ≤ 1) (mb : mm (orthGraph x) b ≤ 1)
    (mc : mm (orthGraph x) c = 2) :
    Fintype.card {v // v ∈ off t0} + 3 = Fintype.card V ∧ ∃ e z u, Four (part x (off t0)) e z u := by
  obtain ⟨By, ext⟩ := rest_of_private S h0 hp
  have hx : BowTies.IsRays x := ⟨S.ks.ne_zero, S.ks.not_parallel⟩
  have sq : NoSquare (orthGraph x) := TurnsHarmonic.noSq hx
  set y := part x (off t0) with hy
  obtain ⟨c0, c1, c2⟩ : ∃ c : Set {v // v ∈ off t0}, (∀ v ∈ c, ∀ w ∈ c, ¬(orthGraph y).Adj v w) ∧ ∀ t ∈ bases (orthGraph y), ∃ v ∈ t, v ∈ c := by
    have := TenRequired.ten_graph (orthGraph y) y (bases (orthGraph y)) By.rays.ne_zero (fun v w h => h.2) (fun t ht => mem_bases.1 ht) By.card.le
    unfold GraphUncolourable at this
    push Not at this
    exact this
  -- a partner of a private ray lies outside the base
  have out : ∀ v ∈ t0, ∀ w ∈ partners (orthGraph x) v, w ∈ off t0 := by
    intro v hv w hw hw0
    exact (partner_iff.1 (Finset.mem_filter.1 hw).2).2 ⟨t0, h0, hv, hw0⟩
  obtain ⟨z0, -, zp0⟩ := ext c0 c1 c2 a ta
  obtain ⟨z1, -, zp1⟩ := ext c0 c1 c2 b tb
  obtain ⟨p, q, hpq, hc⟩ := Finset.card_eq_two.1 mc
  have pp : p ∈ partners (orthGraph x) c := by rw [hc]; simp
  have pq : q ∈ partners (orthGraph x) c := by rw [hc]; simp
  let u0 : {v // v ∈ off t0} := ⟨p, out c tc p pp⟩
  let u1 : {v // v ∈ off t0} := ⟨q, out c tc q pq⟩
  have adj : ∀ {v w}, w ∈ partners (orthGraph x) v → (orthGraph x).Adj v w := fun h => (partner_iff.1 (Finset.mem_filter.1 h).2).1
  have o : ∀ {v w}, v ∈ t0 → w ∈ t0 → v ≠ w → ⟪x v, x w⟫_ℝ = 0 := fun hv hw h => (adj_of h0 hv hw h).2
  have two : ∀ {v w : V} {r : {v // v ∈ off t0}}, v ∈ t0 → w ∈ t0 → v ≠ w → (orthGraph x).Adj v r.1 → (orthGraph x).Adj w r.1 → False :=
    fun {v w r} hv hw hvw h1 h2 => r.2 (mem_of_two sq h0 hv hw hvw h1.symm h2.symm)
  have or : ∀ {v : V} {r : {v // v ∈ off t0}}, (orthGraph x).Adj v r.1 → ⟪y r, un (x v)⟫_ℝ = 0 := fun {v r} h => by
    show ⟪x r.1, un (x v)⟫_ℝ = 0
    unfold un
    rw [real_inner_smul_right, real_inner_comm, h.2, mul_zero]
  have ro : ∀ {v : V} {r : {v // v ∈ off t0}}, v ∈ t0 → ⟪y r, un (x v)⟫_ℝ = 0 → (orthGraph x).Adj v r.1 := fun {v r} hv h => by
    refine ⟨fun h' => r.2 (h' ▸ hv), ?_⟩
    unfold un at h
    rw [real_inner_smul_right] at h
    have : ⟪y r, x v⟫_ℝ = 0 := (mul_eq_zero.1 h).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero v)))
    rw [real_inner_comm]; exact this
  let f : Fin 3 → V := ![a, b, c]
  have ft : ∀ i, f i ∈ t0 := fun i => by fin_cases i <;> assumption
  have fi : ∀ i j, i ≠ j → f i ≠ f j := fun i j h => by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl h, ab, ac, ab.symm, absurd rfl h, bc, ac.symm, bc.symm, absurd rfl h]
  refine ⟨?_, fun i => un (x (f i)), ![z0, z1], ![u0, u1], By, ?_, ?_, ?_, ?_, or (adj zp0), or (adj zp1), ?_, ?_, ?_, ?_, ?_⟩
  · have h3 : t0.card = 3 := (mem_bases.1 h0).card_eq
    have h1 := Finset.card_le_univ t0
    have h2 : Fintype.card {v // v ∈ off t0} = Fintype.card V - t0.card := by
      rw [← Finset.card_compl, Fintype.card_subtype]
      congr 1; ext v; rw [Finset.mem_filter, Finset.mem_compl]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    omega
  · exact ⟨norm_un (hx.ne_zero _), norm_un (hx.ne_zero _), norm_un (hx.ne_zero _), un_inner (o ta tb ab), un_inner (o ta tc ac), un_inner (o tb tc bc)⟩
  · intro h
    have h : z0 = z1 := h
    exact two ta tb ab (adj zp0) (h ▸ adj zp1)
  · intro h
    exact hpq (congrArg Subtype.val h)
  · intro i j h
    fin_cases i <;> fin_cases j
    · exact two (r := z0) ta tc ac (adj zp0) (by rw [show z0 = u0 from h]; exact adj pp)
    · exact two (r := z0) ta tc ac (adj zp0) (by rw [show z0 = u1 from h]; exact adj pq)
    · exact two (r := z1) tb tc bc (adj zp1) (by rw [show z1 = u0 from h]; exact adj pp)
    · exact two (r := z1) tb tc bc (adj zp1) (by rw [show z1 = u1 from h]; exact adj pq)
  · intro j
    fin_cases j
    · exact or (r := u0) (adj pp)
    · exact or (r := u1) (adj pq)
  · intro v i j hij h1 h2
    exact two (ft i) (ft j) (fi i j hij) (ro (ft i) h1) (ro (ft j) h2)
  · intro h
    have h1 := base_of (adj pp) (adj pq) (⟨hpq, h⟩ : (orthGraph x).Adj p q)
    have h2 := Finset.card_le_one.1 (hp c tc).le _ (mem_basesAt.2 ⟨h1, by simp⟩) t0 (mem_basesAt.2 ⟨h0, tc⟩)
    exact u0.2 (by show p ∈ t0; rw [← h2]; simp)
  · intro s s1 s2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨v, hv, hav⟩ := ext s s1 s2 a ta
      have := Finset.card_le_one.1 ma _ hav _ zp0
      rwa [show v = z0 from Subtype.ext this] at hv
    · obtain ⟨v, hv, hav⟩ := ext s s1 s2 b tb
      have := Finset.card_le_one.1 mb _ hav _ zp1
      rwa [show v = z1 from Subtype.ext this] at hv
    · obtain ⟨v, hv, hav⟩ := ext s s1 s2 c tc
      rw [hc, Finset.mem_insert, Finset.mem_singleton] at hav
      rcases hav with h | h
      · exact Or.inl (by rwa [show v = u0 from Subtype.ext h] at hv)
      · exact Or.inr (by rwa [show v = u1 from Subtype.ext h] at hv)
  · intro k n H R hR hk hd hn
    exact missing_part S.ks S.eleven H hR hk hd hn

/-- The extra neighbours give outgoing right angles. -/
theorem sum_mm_le {U : Set V} {s : Finset {v // v ∈ U}} (hs : s ∈ bases (orthGraph (part x U))) :
    ∑ v ∈ s, mm (orthGraph (part x U)) v ≤ outgoing x (s.map (inc U)) := by
  have e : ∑ v ∈ s, mm (orthGraph (part x U)) v = (s.sigma fun v => partners (orthGraph (part x U)) v).card := by
    rw [Finset.card_sigma]; rfl
  rw [e]
  refine Finset.card_le_card_of_injOn (fun p => (p.1.1, p.2.1)) (fun p hp => ?_) fun p _ q _ h => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hp
    have h3 := partner_iff.1 (Finset.mem_filter.1 h2).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_map_inc.2 h1, fun h => h3.2 ⟨s, hs, h1, mem_map_inc.1 h⟩, adj_part.1 h3.1⟩
  · obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain rfl := Subtype.ext h1
    obtain rfl := Subtype.ext h2
    rfl

/-- **From a private base with at most four outgoing right angles to the four blockers.** -/
theorem four_of_outgoing (H : NoCubicBase 30) (h : IsKS x) (hn : Fintype.card V ≤ 30) (h11 : (bases (orthGraph x)).card = 11) {t : Finset V}
    (ht : t ∈ bases (orthGraph x)) (hp : ∀ v ∈ t, numBases (orthGraph x) v = 1) (h4 : outgoing x t ≤ 4) :
    ∃ (W : Type) (_ : Fintype W) (y : W → E) (e : Fin 3 → E) (z u : Fin 2 → W), Four y e z u ∧ Fintype.card W + 3 ≤ Fintype.card V := by
  have S := covered_inBases h h11
  obtain ⟨s, hs, rfl⟩ := exists_part (U := inBases x) ht fun a ha => ⟨t, ht, ha⟩
  have p' : ∀ v ∈ s, numBases (orthGraph (part x (inBases x))) v = 1 := fun v hv => by
    rw [numBases_part closed_inBases]; exact hp v.1 (mem_map_inc.2 hv)
  have cV := Fintype.card_le_of_injective (Subtype.val : {v // v ∈ inBases x} → V) Subtype.val_injective
  have h5 := (sum_mm_le hs).trans h4
  obtain ⟨c, hc, hc2⟩ := two_extra H S.ks (cV.trans hn) S.eleven hs p'
  -- every ray of the base has an extra neighbour
  obtain ⟨By, ext⟩ := rest_of_private S hs p'
  obtain ⟨c0, c1, c2⟩ : ∃ c : Set {v // v ∈ off s}, (∀ v ∈ c, ∀ w ∈ c, ¬(orthGraph (part (part x (inBases x)) (off s))).Adj v w) ∧
      ∀ t ∈ bases (orthGraph (part (part x (inBases x)) (off s))), ∃ v ∈ t, v ∈ c := by
    have := TenRequired.ten_graph (orthGraph (part (part x (inBases x)) (off s))) _ (bases (orthGraph (part (part x (inBases x)) (off s))))
      By.rays.ne_zero (fun v w h => h.2) (fun t ht => mem_bases.1 ht) By.card.le
    unfold GraphUncolourable at this
    push Not at this
    exact this
  have pos : ∀ v ∈ s, 1 ≤ mm (orthGraph (part x (inBases x))) v := fun v hv => by
    obtain ⟨u, -, hu⟩ := ext c0 c1 c2 v hv
    exact Finset.card_pos.2 ⟨_, hu⟩
  obtain ⟨a, b, h1, h2, h3, e⟩ := tri_mem (mem_bases.1 hs) hc
  have ab := h3.1
  have ac := h1.1.symm
  have bc := h2.1.symm
  have e' : s = {a, b, c} := by rw [e]; ext v; simp; tauto
  subst e'
  have sum : ∑ v ∈ ({a, b, c} : Finset {v // v ∈ inBases x}), mm (orthGraph (part x (inBases x))) v =
      mm (orthGraph (part x (inBases x))) a + mm (orthGraph (part x (inBases x))) b + mm (orthGraph (part x (inBases x))) c := by
    rw [Finset.sum_insert (by simp [ab, ac]), Finset.sum_pair bc, add_assoc]
  rw [sum] at h5
  have pa := pos a (by simp)
  have pb := pos b (by simp)
  obtain ⟨n, e, z, u, F⟩ := exists_four S hs (a := a) (b := b) (c := c) (by simp) (by simp) (by simp) ab ac bc p' (by omega) (by omega) (by omega)
  exact ⟨_, _, _, e, z, u, F, by omega⟩

/-! ### The number of centres; the overlap; the forced ones -/

section four
variable {W : Type} [Fintype W] {y : W → E} {e : Fin 3 → E} {z u : Fin 2 → W}

theorem Four.forced (D : Four y e z u) : ForcedSet (orthGraph y) (bases (orthGraph y)) (Set.range z) := by
  rintro c c1 c2 _ ⟨i, rfl⟩
  have := D.must c c1 c2
  fin_cases i
  exacts [this.1.1, this.1.2]

/-- 037b: at least 23 rays. -/
theorem Four.many (D : Four y e z u) (h23 : TypeCosts.ForcedOneNeeds 23) : 23 ≤ Fintype.card W :=
  h23 W y (bases (orthGraph y)) (z 0) (cut_rays D.bounded.rays) (fun _ => mem_bases) fun c hc => D.forced c hc.indep hc.meets ⟨0, rfl⟩

theorem Four.centres (D : Four y e z u) : Fintype.card W + (Sh (orthGraph y)).card = 30 := by
  have := counts D.bounded.flat
  rw [D.bounded.card] at this
  have h : numShared (orthGraph y) = (Sh (orthGraph y)).card := rfl
  omega

omit [Fintype W] in
theorem inner_un_un {a b : W} : |⟪un (y a), un (y b)⟫_ℝ| = TwoTerminals.absCos (y a) (y b) := by
  unfold TwoTerminals.absCos ThreeSquares.cosSq un
  rw [real_inner_smul_left, real_inner_smul_right, ← Real.sqrt_sq_eq_abs]
  congr 1
  rw [mul_pow, mul_pow, inv_pow, inv_pow, div_eq_mul_inv, mul_inv]
  ring

/-- 057d (057j in the text, which has no bound for the number of rays). -/
theorem Four.overlap (D : Four y e z u) {N : ℕ} (hF : PentagonCut.ForcedPair N) (hN : Fintype.card W ≤ N) :
    1 / 3 < |⟪un (y (z 0)), un (y (z 1))⟫_ℝ| := by
  have fo : ∀ i, PentagonCut.ForcedAt y (Cutting.bases y) (z i) := fun i s hs => by
    rw [cut_bases] at hs
    exact D.forced s (fun v hv w hw h => hs.1 v hv w hw h.1 h.2) hs.2 ⟨i, rfl⟩
  have ry := D.bounded.rays
  have := hF W y (z 0) (z 1) (cut_rays ry) hN (by rw [cut_bases, D.bounded.card]) (by
    have := TenRequired.ten_graph (orthGraph y) y (bases (orthGraph y)) ry.ne_zero (fun v w h => h.2) (fun t ht => mem_bases.1 ht) D.bounded.card.le
    unfold GraphUncolourable at this
    push Not at this
    obtain ⟨c, c1, c2⟩ := this
    exact ⟨c, fun a ha b hb hne h => c1 a ha b hb ⟨hne, h⟩, by rw [cut_bases]; exact c2⟩) D.zz_ne (fo 0) (fo 1)
  rwa [inner_un_un]

theorem Four.zz_zero (D : Four y e z u) (i : Fin 2) : zz (orthGraph y) (z i) = 0 := forced_zz D.bounded le_rfl D.forced ⟨i, rfl⟩

end four

end FourBlockers
