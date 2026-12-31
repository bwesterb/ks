import SwitchOffCap.Pentagon
import SwitchOffCap.Tree
import NineRequired.Main

/-!
# From rays to configurations

`A` coherent, all rays of `A` equal to 0.  A smallest part `W` of the unmarked rays that cannot be coloured is a `Conf`.  With at most two normals the
eight-base theorem (`NineRequired.exists_choice`, 027c) and a count of bases on 13 rays decide; with three normals and no triangle the theorem on
two stars (`StarsApart.selectIn_one`, 056br).
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open Exchange Cutting
open BowTies (cross perp_unique cross_orth_left cross_orth_right)

namespace SwitchOffCap

variable {V : Type} {x : V → E} {A : Set V}

/-! ### Uniqueness of common perpendiculars -/

/-- Two different rays have only one common perpendicular. -/
theorem mate (hx : IsRays x) {a b c d : V} (ne : a ≠ b) (ca : ⟪x c, x a⟫_ℝ = 0) (cb : ⟪x c, x b⟫_ℝ = 0) (da : ⟪x d, x a⟫_ℝ = 0)
    (db : ⟪x d, x b⟫_ℝ = 0) : c = d := by
  by_contra n
  obtain ⟨r, hr⟩ := perp_unique (hx.ne_zero a) (hx.ne_zero c) (hx.not_parallel a b ne) ca cb da db
  exact hx.not_parallel c d n r hr

theorem fourFree (hx : IsRays x) : FourFree (H x A).Adj where
  symm _ _ h := h.symm
  irrefl _ h := h.ne rfl
  one _ _ _ _ ne h1 h2 h3 h4 := mate hx ne (sy h1.2.2.2) (sy h2.2.2.2) (sy h3.2.2.2) (sy h4.2.2.2)

theorem Marked.symm {a b p : V} (h : Marked x A a b p) : Marked x A b a p := ⟨h.1.symm, h.2.1, h.2.2.2, h.2.2.1⟩

theorem ne_mark {a p : V} (h : a ∉ A) (hp : p ∈ A) : a ≠ p := fun e => h (e ▸ hp)

/-! ### Coherence and three normals -/

/-- Three rays of a coherent set: the product of the mutual dot products is positive.  (They may coincide.) -/
theorem Coherent.triple (h0 : ∀ v, x v ≠ 0) (h : Coherent x A) {p q r : V} (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A) :
    0 < ⟪x p, x q⟫_ℝ * ⟪x p, x r⟫_ℝ * ⟪x q, x r⟫_ℝ := by
  obtain ⟨ε, h1, h2⟩ := h
  have pos : ∀ a ∈ A, ∀ b ∈ A, 0 < ε a * ε b * ⟪x a, x b⟫_ℝ := by
    intro a ha b hb
    by_cases e : a = b
    · subst e
      have := self_pos (h0 a)
      rcases h1 a ha with k | k <;> rw [k] <;> linarith
    · have := h2 a ha b hb e
      rw [real_inner_smul_left, real_inner_smul_right] at this
      linarith
  have sq : ∀ a ∈ A, ε a ^ 2 = 1 := fun a ha => by rcases h1 a ha with k | k <;> rw [k] <;> norm_num
  have := mul_pos (mul_pos (pos p hp q hq) (pos p hp r hr)) (pos q hq r hr)
  have e : ε p * ε q * ⟪x p, x q⟫_ℝ * (ε p * ε r * ⟪x p, x r⟫_ℝ) * (ε q * ε r * ⟪x q, x r⟫_ℝ) =
      ε p ^ 2 * ε q ^ 2 * ε r ^ 2 * (⟪x p, x q⟫_ℝ * ⟪x p, x r⟫_ℝ * ⟪x q, x r⟫_ℝ) := by ring
  rw [e, sq p hp, sq q hq, sq r hr] at this
  linarith

/-- Rays of a coherent set are not at a right angle. -/
theorem Coherent.not_orth (h : Coherent x A) {p q : V} (hp : p ∈ A) (hq : q ∈ A) (ne : p ≠ q) : ⟪x p, x q⟫_ℝ ≠ 0 := by
  obtain ⟨ε, -, h2⟩ := h
  intro e
  have := h2 p hp q hq ne
  rw [real_inner_smul_left, real_inner_smul_right, e] at this
  simp at this

theorem ring_five (hx : IsRays x) (hA : Coherent x A) {a b c d e p q r : V} (ab : (H x A).Adj a b) (bc : (H x A).Adj b c)
    (cd : (H x A).Adj c d) (de : (H x A).Adj d e) (ea : (H x A).Adj e a) (nac : a ≠ c) (nad : a ≠ d) (nbd : b ≠ d) (nbe : b ≠ e) (nce : c ≠ e)
    (h1 : Marked x A a b p) (h2 : Marked x A b c q) (h3 : Marked x A d e r) : False := by
  have np := hx.not_parallel
  have ac : ⟪x a, x c⟫_ℝ ≠ 0 := fun o => nad (mate hx nce o (sy ea.2.2.2) (sy cd.2.2.2) de.2.2.2)
  have be : ⟪x b, x e⟫_ℝ ≠ 0 := fun o => nbd (mate hx nce bc.2.2.2 o (sy cd.2.2.2) de.2.2.2)
  have ce : ⟪x c, x e⟫_ℝ ≠ 0 := fun o => nbe (mate hx nac ab.symm.2.2.2 bc.2.2.2 ea.2.2.2 (sy o))
  have k := three_negative (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero c) (hx.ne_zero d) (np a b ab.ne) (np b c bc.ne) (np d e de.ne) (np c e nce)
    ab.2.2.2 bc.2.2.2 cd.2.2.2 de.2.2.2 ea.2.2.2 ac be ce (hx.ne_zero p) (hx.ne_zero q) (hx.ne_zero r) h1.2.2.1 h1.2.2.2 h2.2.2.1 h2.2.2.2
    h3.2.2.1 h3.2.2.2
  exact absurd (hA.triple hx.ne_zero h1.2.1 h2.2.1 h3.2.1) (not_lt.2 k.le)

theorem five (hx : IsRays x) {v p a a' w q b b' X Y : V} (h1 : Marked x A v p X) (h2 : Marked x A a a' X) (h3 : Marked x A w q Y)
    (h4 : Marked x A b b' Y) (vw : (H x A).Adj v w) (aq : (H x A).Adj a' q) (bp : (H x A).Adj b' p) (ab : (H x A).Adj a b)
    (pw : p ≠ w) (qv : q ≠ v) : False := by
  have np := hx.not_parallel
  have m : ∀ {c d p}, Marked x A c d p → p ≠ c ∧ p ≠ d := fun h => ⟨(ne_mark h.1.1 h.2.1).symm, (ne_mark h.1.2.1 h.2.1).symm⟩
  refine five_bases (hx.ne_zero X) (hx.ne_zero Y) (hx.ne_zero p) (hx.ne_zero a) (hx.ne_zero a') (hx.ne_zero q) (hx.ne_zero b) (hx.ne_zero b')
    (np X v (m h1).1) (np X a' (m h2).2) (np X q (ne_mark h3.1.2.1 h1.2.1).symm) (np Y w (m h3).1) (np Y b' (m h4).2)
    (np Y p (ne_mark h1.1.2.1 h3.2.1).symm) h1.2.2.1 h1.2.2.2 h1.1.2.2.2 h2.2.2.1 h2.2.2.2 h2.1.2.2.2 h3.2.2.1 h3.2.2.2 h3.1.2.2.2 h4.2.2.1 h4.2.2.2
    h4.1.2.2.2 vw.2.2.2 aq.2.2.2 bp.2.2.2 (fun o => ?_) (fun o => ?_) ab.2.2.2
  · exact qv (mate hx (m h3).1.symm (sy h3.1.2.2.2) (sy h3.2.2.2) vw.2.2.2 (sy o))
  · exact pw (mate hx (m h1).1.symm (sy h1.1.2.2.2) (sy h1.2.2.2) (sy vw.2.2.2) (sy o))

/-! ### At most two normals -/

/-- **Eight bases, any direction `v`** (027c, also if `v` is not a ray of the family): some choice meets the bases and contains no ray at a right angle
to `v`. -/
theorem exists_off (hx : IsRays x) {v : E} (hv : v ≠ 0) {F : Finset (Finset V)} (hF : ∀ t ∈ F, IsBase x t) (h8 : F.card ≤ 8) :
    ∃ c : Set V, NoRightAngle x c ∧ (∀ a ∈ c, ⟪x a, v⟫_ℝ ≠ 0) ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c := by
  classical
  by_cases hp : ∃ j, ∃ r : ℝ, x j = r • v
  · obtain ⟨j, r, hr⟩ := hp
    have r0 : r ≠ 0 := by rintro rfl; exact hx.ne_zero j (by rw [hr, zero_smul])
    obtain ⟨c, h1, h2, h3⟩ := NineRequired.exists_choice hx (v := j) (F := F.filter fun t => j ∉ t)
      (fun t ht => ⟨hF t (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩) ((Finset.card_filter_le _ _).trans h8)
    refine ⟨c, h1, fun a ha o => ?_, fun t ht => ?_⟩
    · by_cases e : a = j
      · subst e
        rw [hr, real_inner_smul_left] at o
        exact mul_ne_zero r0 (self_ne hv) o
      · exact h1 a ha j h2 e (by rw [hr, real_inner_smul_right, o, mul_zero])
    · by_cases e : j ∈ t
      · exact ⟨j, e, h2⟩
      · exact h3 t (Finset.mem_filter.2 ⟨ht, e⟩)
  · push Not at hp
    let y : Option V → E := fun o => o.elim v x
    have hy : IsRays y := by
      refine ⟨fun o => ?_, fun o o' ne r => ?_⟩
      · cases o; exacts [hv, hx.ne_zero _]
      · cases o with
        | none => cases o' with
          | none => exact absurd rfl ne
          | some b => exact hp b r
        | some a => cases o' with
          | none =>
            intro h
            have h : v = r • x a := h
            have r0 : r ≠ 0 := by rintro rfl; exact hv (by rw [h, zero_smul])
            exact hp a r⁻¹ (by rw [h, smul_smul, inv_mul_cancel₀ r0, one_smul])
          | some b => exact hx.not_parallel a b (fun e => ne (by rw [e])) r
    have base : ∀ t ∈ F, IsBase y (t.map Function.Embedding.some) := by
      intro t ht
      have h := hF t ht
      refine ⟨?_, by rw [Finset.card_map]; exact h.2⟩
      intro a ha b hb ne
      obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
      obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
      exact ⟨ne, (h.1 ha' hb' fun e => ne (by rw [e])).2⟩
    obtain ⟨c, h1, h2, h3⟩ := NineRequired.exists_choice hy (v := none) (F := F.image fun t => t.map Function.Embedding.some)
      (fun t ht => by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
        exact ⟨base s hs, by simp⟩) (Finset.card_image_le.trans h8)
    refine ⟨{a | some a ∈ c}, fun a ha b hb ne => h1 _ ha _ hb fun e => ne (Option.some.inj e), fun a ha => h1 _ ha _ h2 (by simp), fun t ht => ?_⟩
    obtain ⟨a, ha, hc⟩ := h3 _ (Finset.mem_image_of_mem _ ht)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨b, hb, hc⟩

theorem base_eq (hx : IsRays x) {s t : Finset V} (hs : IsBase x s) (ht : IsBase x t) {a b : V} (ne : a ≠ b) (as : a ∈ s) (bs : b ∈ s) (at' : a ∈ t)
    (bt : b ∈ t) : s = t := by
  classical
  have sub : ∀ {s t : Finset V}, IsBase x s → IsBase x t → a ∈ s → b ∈ s → a ∈ t → b ∈ t → s ⊆ t := by
    intro s t hs ht as bs at' bt c hc
    by_cases ca : c = a; · rwa [ca]
    by_cases cb : c = b; · rwa [cb]
    obtain ⟨d, hd, da, db⟩ : ∃ d ∈ t, d ≠ a ∧ d ≠ b := by
      have : 0 < ((t.erase a).erase b).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ne.symm, bt⟩), Finset.card_erase_of_mem at', ht.2]; norm_num
      obtain ⟨d, hd⟩ := Finset.card_pos.1 this
      exact ⟨d, (Finset.mem_erase.1 (Finset.mem_erase.1 hd).2).2, (Finset.mem_erase.1 (Finset.mem_erase.1 hd).2).1, (Finset.mem_erase.1 hd).1⟩
    rw [mate hx ne (hs.1 hc as ca).2 (hs.1 hc bs cb).2 (ht.1 hd at' da).2 (ht.1 hd bt db).2]
    exact hd
  exact Finset.Subset.antisymm (sub hs ht as bs at' bt) (sub ht hs at' bt as bs)

open Classical in
/-- **At most eight bases fit on thirteen rays.** -/
theorem eight_bases (hx : IsRays x) {F : Finset (Finset V)} (hF : ∀ t ∈ F, IsBase x t) {S : Finset V} (hS : ∀ t ∈ F, t ⊆ S) (h13 : S.card ≤ 13) :
    F.card ≤ 8 := by
  by_contra h9
  let T : V → Finset (Finset V) := fun u => F.filter (u ∈ ·)
  let N : V → Finset V := fun u => (T u).biUnion fun t => t.erase u
  have cN : ∀ u, (N u).card = 2 * (T u).card := by
    intro u
    rw [Finset.card_biUnion, Finset.sum_congr rfl fun t ht => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
    · rw [Finset.card_erase_of_mem (Finset.mem_filter.1 ht).2, (hF t (Finset.mem_filter.1 ht).1).2]
    · intro s hs t ht ne
      refine Finset.disjoint_left.2 fun a h1 h2 => ne ?_
      obtain ⟨a1, a2⟩ := Finset.mem_erase.1 h1
      exact base_eq hx (hF s (Finset.mem_filter.1 hs).1) (hF t (Finset.mem_filter.1 ht).1) a1 a2 (Finset.mem_filter.1 hs).2
        (Finset.mem_erase.1 h2).2 (Finset.mem_filter.1 ht).2
  have orth : ∀ u a, a ∈ N u → a ∈ S ∧ ⟪x u, x a⟫_ℝ = 0 := by
    intro u a ha
    obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 h
    exact ⟨hS t (Finset.mem_filter.1 ht).1 h2, ((hF t (Finset.mem_filter.1 ht).1).1 (Finset.mem_filter.1 ht).2 h2 h1.symm).2⟩
  have k1 : ∑ u ∈ S, (N u).offDiag.card ≤ S.offDiag.card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun p hp => ?_
      obtain ⟨u, -, h⟩ := Finset.mem_biUnion.1 hp
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 h
      exact Finset.mem_offDiag.2 ⟨(orth u _ h1).1, (orth u _ h2).1, h3⟩
    · intro u _ w _ ne
      refine Finset.disjoint_left.2 fun p h1 h2 => ne ?_
      obtain ⟨a1, a2, a3⟩ := Finset.mem_offDiag.1 h1
      obtain ⟨b1, b2, -⟩ := Finset.mem_offDiag.1 h2
      exact mate hx a3 (orth u _ a1).2 (orth u _ a2).2 (orth w _ b1).2 (orth w _ b2).2
  have k2 : ∑ u ∈ S, (T u).card = 3 * F.card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := F) (fun u t => u ∈ t)
    refine this.trans ?_
    rw [Finset.sum_congr rfl fun t ht => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← (hF t ht).2]; congr 1; ext a
    exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨hS t ht h, h⟩⟩
  have k3 : ∀ u, 18 * (T u).card ≤ (N u).offDiag.card + 24 := by
    intro u
    rw [Finset.offDiag_card, cN]
    generalize (T u).card = m
    have : 2 * m ≤ 2 * m * (2 * m) := by nlinarith
    zify [this]
    have : ((m : ℤ) - 2) * (m - 3) ≥ 0 := by
      rcases le_or_gt m 2 with h | h
      · have : (m : ℤ) ≤ 2 := by exact_mod_cast h
        nlinarith
      · have : (3 : ℤ) ≤ m := by exact_mod_cast h
        nlinarith
    nlinarith
  have k4 : 18 * (3 * F.card) ≤ S.offDiag.card + 24 * S.card := by
    calc 18 * (3 * F.card) = ∑ u ∈ S, 18 * (T u).card := by rw [← Finset.mul_sum, k2]
      _ ≤ ∑ u ∈ S, ((N u).offDiag.card + 24) := Finset.sum_le_sum fun u _ => k3 u
      _ ≤ _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; omega
  rw [Finset.offDiag_card] at k4
  have : S.card * S.card ≤ 13 * S.card := Nat.mul_le_mul_right _ h13
  omega

theorem marked_base {a b p : V} (h : Marked x A a b p) : ∀ t : Finset V, (∀ c, c ∈ t ↔ c = a ∨ c = b ∨ c = p) → IsBase x t := by
  classical
  intro t ht
  obtain rfl : t = {a, b, p} := by ext c; simp [ht c]
  have n1 := ne_mark h.1.1 h.2.1
  have n2 := ne_mark h.1.2.1 h.2.1
  exact SimpleGraph.is3Clique_triple_iff.2 ⟨⟨h.1.ne, h.1.2.2.2⟩, ⟨n1, sy h.2.2.1⟩, ⟨n2, sy h.2.2.2⟩⟩

theorem finite_normals (hx : IsRays x) (W : Finset V) : (normals x A (W : Set V)).Finite ∧ (normals x A (W : Set V)).ncard ≤ W.card ^ 2 := by
  classical
  have : normals x A (W : Set V) ⊆ ((W ×ˢ W).image fun q => if h : ∃ p, Marked x A q.1 q.2 p then h.choose else q.1 : Finset V) := by
    rintro p ⟨a, ha, b, hb, h⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, ?_⟩)
    have hh : ∃ p, Marked x A a b p := ⟨p, h⟩
    have hc := hh.choose_spec
    simp only [hh, dite_eq_left]
    exact mate hx h.1.ne hc.2.2.1 hc.2.2.2 h.2.2.1 h.2.2.2
  refine ⟨(Finset.finite_toSet _).subset this, ?_⟩
  calc _ ≤ _ := Set.ncard_le_ncard this (Finset.finite_toSet _)
    _ ≤ (W ×ˢ W).card := by rw [Set.ncard_coe_finset]; exact Finset.card_image_le
    _ = _ := by rw [Finset.card_product, pow_two]

/-- **At most two normals**: 14 rays at least. -/
theorem two_normals (hx : IsRays x) {W : Finset V} (hs : Stuck x A W) (h2 : (normals x A (W : Set V)).ncard ≤ 2) :
    14 ≤ W.card + (normals x A (W : Set V)).ncard := by
  classical
  by_contra h14
  have hfin := (finite_normals (A := A) hx W).1
  set B := hfin.toFinset
  have cB : B.card = (normals x A (W : Set V)).ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
  have mB : ∀ p, p ∈ B ↔ p ∈ normals x A (W : Set V) := fun p => hfin.mem_toFinset
  -- a direction at a right angle to the normals
  obtain ⟨v, v0, hv⟩ : ∃ v : E, v ≠ 0 ∧ ∀ p ∈ B, ⟪x p, v⟫_ℝ = 0 := by
    have key : ∀ p q : V, p ≠ q → cross (x p) (x q) ≠ 0 := by
      intro p q ne h
      have k := BowTies.inner_coord (x p) (x p)
      have i := inner_cross (x p) (x q) (x p) (x q)
      rw [h, inner_zero_left] at i
      have p0 := self_ne (hx.ne_zero p)
      refine hx.not_parallel p q ne (⟪x p, x q⟫_ℝ / ⟪x p, x p⟫_ℝ) ?_
      have z := cross_cross (x p) (x q)
      rw [h] at z
      have z' : cross (x p) 0 = 0 := by ext i; fin_cases i <;> simp [cross]
      rw [z'] at z
      rw [div_eq_inv_mul, mul_smul, sub_eq_zero.1 z.symm, smul_smul, inv_mul_cancel₀ p0, one_smul]
    have : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 := by omega
    rcases this with h | h | h
    · refine ⟨EuclideanSpace.single 0 1, by simp, fun p hp => ?_⟩
      rw [Finset.card_eq_zero.1 h] at hp; simp at hp
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h
      obtain ⟨a, ha, b, hb, m⟩ := (mB p).1 (by rw [hp]; simp)
      refine ⟨x a, hx.ne_zero a, fun q hq => ?_⟩
      rw [hp, Finset.mem_singleton] at hq
      rw [hq]; exact m.2.2.1
    · obtain ⟨p, q, ne, hp⟩ := Finset.card_eq_two.1 h
      refine ⟨cross (x p) (x q), key p q ne, fun r hr => ?_⟩
      rw [hp, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      exacts [sy (cross_orth_left _ _), sy (cross_orth_right _ _)]
  let F : Finset (Finset V) := (W ∪ B).powerset.filter fun t => IsBase x t
  have h8 : F.card ≤ 8 := eight_bases hx (S := W ∪ B) (fun t ht => (Finset.mem_filter.1 ht).2) (fun t ht => Finset.mem_powerset.1 (Finset.mem_filter.1 ht).1)
    ((Finset.card_union_le _ _).trans (by omega))
  obtain ⟨c, h1, h3, h4⟩ := exists_off hx v0 (fun t ht => (Finset.mem_filter.1 ht).2) h8
  refine hs ⟨c, fun a ha b hb h => h1 a ha b hb h.ne h.2.2.2, fun a ha b hb d hd ab bd ad => ?_, fun a ha b hb p m => ?_⟩
  · have : ({a, b, d} : Finset V) ∈ F := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun u hu => Finset.mem_union_left _ ?_, ?_⟩
      · rcases (by simpa using hu : u = a ∨ u = b ∨ u = d) with rfl | rfl | rfl; exacts [ha, hb, hd]
      · exact SimpleGraph.is3Clique_triple_iff.2 ⟨⟨ab.ne, ab.2.2.2⟩, ⟨ad.ne, ad.2.2.2⟩, ⟨bd.ne, bd.2.2.2⟩⟩
    obtain ⟨u, hu, uc⟩ := h4 _ this
    rcases (by simpa using hu : u = a ∨ u = b ∨ u = d) with rfl | rfl | rfl
    exacts [Or.inl uc, Or.inr (Or.inl uc), Or.inr (Or.inr uc)]
  · have pB : p ∈ B := (mB p).2 ⟨a, ha, b, hb, m⟩
    have : ({a, b, p} : Finset V) ∈ F := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun u hu => ?_, marked_base m _ (by simp)⟩
      rcases (by simpa using hu : u = a ∨ u = b ∨ u = p) with rfl | rfl | rfl
      exacts [Finset.mem_union_left _ ha, Finset.mem_union_left _ hb, Finset.mem_union_right _ pB]
    obtain ⟨u, hu, uc⟩ := h4 _ this
    rcases (by simpa using hu : u = a ∨ u = b ∨ u = p) with rfl | rfl | rfl
    exacts [Or.inl uc, Or.inr uc, absurd (hv u pB) (h3 u uc)]

/-! ### Three normals, no triangle -/

/-- With exactly three normals and no triangle every normal belongs to two edges (056br). -/
theorem second_edge (hx : IsRays x) {W : Finset V} (hs : Stuck x A W) (h3 : (normals x A (W : Set V)).ncard = 3)
    (nt : ∀ a ∈ W, ∀ b ∈ W, ∀ d ∈ W, (H x A).Adj a b → (H x A).Adj b d → (H x A).Adj a d → False) {a b Z : V} (ha : a ∈ W) (hb : b ∈ W)
    (h : Marked x A a b Z) : ∃ c ∈ W, ∃ d ∈ W, Marked x A c d Z ∧ c ≠ a ∧ c ≠ b := by
  classical
  by_contra n
  push Not at n
  obtain ⟨X, Y, XY, XZ, YZ, hN⟩ : ∃ X Y, X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧ ∀ p, p ∈ normals x A (W : Set V) → p = X ∨ p = Y ∨ p = Z := by
    obtain ⟨p, q, r, pq, pr, qr, e⟩ := Set.ncard_eq_three.1 h3
    have hZ : Z ∈ normals x A (W : Set V) := ⟨a, ha, b, hb, h⟩
    rw [e] at hZ ⊢
    rcases (by simpa using hZ : Z = p ∨ Z = q ∨ Z = r) with rfl | rfl | rfl
    · exact ⟨q, r, qr, pq.symm, pr.symm, fun u hu => by have : u = Z ∨ u = q ∨ u = r := by simpa using hu
                                                        tauto⟩
    · exact ⟨p, r, pr, pq, qr.symm, fun u hu => by have : u = p ∨ u = Z ∨ u = r := by simpa using hu
                                                   tauto⟩
    · exact ⟨p, q, pq, pr, qr, fun u hu => by have : u = p ∨ u = q ∨ u = Z := by simpa using hu
                                              tauto⟩
  let T : Set (Finset V) := {t | ∃ c ∈ W, ∃ d ∈ W, ∃ p, (p = X ∨ p = Y) ∧ Marked x A c d p ∧ t = {c, d, p}}
  by_cases hXY : X ∈ A ∧ Y ∈ A
  · obtain ⟨XA, YA⟩ := hXY
    have S : StarsApart.Stars x X Y T := by
      refine ⟨hx, XY, ?_, ?_, ?_⟩
      · rintro t ⟨c, -, d, -, p, -, m, rfl⟩; exact marked_base m _ (by simp)
      · rintro t ⟨c, -, d, -, p, rfl | rfl, m, rfl⟩ <;> simp
      · rintro t ⟨c, -, d, -, p, -, m, rfl⟩ ⟨h1, h2⟩
        have e : ∀ {u}, u ∈ A → u ∈ ({c, d, p} : Finset V) → u = p := by
          intro u hu hh
          rcases (by simpa using hh : u = c ∨ u = d ∨ u = p) with rfl | rfl | rfl
          exacts [absurd hu m.1.1, absurd hu m.1.2.1, rfl]
        exact XY ((e XA h1).trans (e YA h2).symm)
    have sel : ∃ c : Set V, NoRightAngle x c ∧ (a ∈ c ∨ b ∈ c) ∧ X ∉ c ∧ Y ∉ c ∧ ∀ t ∈ T, ∃ u ∈ t, u ∈ c := by
      rcases StarsApart.selectIn_one S (ne_mark h.1.1 XA) (ne_mark h.1.1 YA) (ne_mark h.1.2.1 XA) (ne_mark h.1.2.1 YA) h.1.2.2.2 with k | k
      · obtain ⟨c, h1, h2, h3, h4, h5⟩ := k.can; exact ⟨c, h1, Or.inl h2, h3, h4, h5⟩
      · obtain ⟨c, h1, h2, h3, h4, h5⟩ := k.can; exact ⟨c, h1, Or.inr h2, h3, h4, h5⟩
    obtain ⟨c, h1, h2, hX, hY, h5⟩ := sel
    refine hs ⟨c, fun u hu w hw k => h1 u hu w hw k.ne k.2.2.2, fun a ha b hb d hd ab bd ad => (nt a ha b hb d hd ab bd ad).elim,
      fun u hu w hw p m => ?_⟩
    have hp := hN p ⟨u, hu, w, hw, m⟩
    by_cases pZ : p = Z
    · subst pZ
      have k1 := n u hu w hw m
      have k2 := n w hw u hu m.symm
      by_cases ua : u = a
      · subst ua
        by_cases wa : w = u
        · exact absurd wa m.1.ne.symm
        · rw [k2 wa]; exact h2
      · have ub := k1 ua
        subst ub
        by_cases wa : w = a
        · rw [wa]; exact h2.symm
        · exact absurd (k2 wa) m.1.ne.symm
    · have hp' : p = X ∨ p = Y := by tauto
      obtain ⟨z, hz, zc⟩ := h5 {u, w, p} ⟨u, hu, w, hw, p, hp', m, rfl⟩
      rcases (by simpa using hz : z = u ∨ z = w ∨ z = p) with rfl | rfl | rfl
      · exact Or.inl zc
      · exact Or.inr zc
      · rcases hp' with rfl | rfl; exacts [absurd zc hX, absurd zc hY]
  · -- not both are marked rays: then there are fewer than three normals
    exfalso
    have sub : ∀ p ∈ normals x A (W : Set V), p ∈ A := fun p ⟨_, _, _, _, m⟩ => m.2.1
    have : normals x A (W : Set V) ⊆ (({X, Y, Z} : Finset V).filter (· ∈ A) : Finset V) := fun p hp => by
      have := hN p hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨this, sub p hp⟩
    have c1 := Set.ncard_le_ncard this (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, h3] at c1
    have c2 : (({X, Y, Z} : Finset V).filter (· ∈ A)).card < ({X, Y, Z} : Finset V).card := by
      refine Finset.card_lt_card (Finset.filter_ssubset.2 ?_)
      by_cases XA : X ∈ A
      · exact ⟨Y, by simp, fun k => hXY ⟨XA, k⟩⟩
      · exact ⟨X, by simp, XA⟩
    have := Finset.card_le_three (a := X) (b := Y) (c := Z)
    omega

/-! ### A smallest part that cannot be coloured -/

theorem Stuck.mono {W W' : Set V} (h : Stuck x A W) (s : W ⊆ W') : Stuck x A W' := by
  rintro ⟨c, h1, h2, h3⟩
  exact h ⟨c, h1, fun a ha b hb d hd => h2 a (s ha) b (s hb) d (s hd), fun a ha b hb => h3 a (s ha) b (s hb)⟩

theorem normals_mono {W W' : Set V} (s : W ⊆ W') : normals x A W ⊆ normals x A W' :=
  fun _ ⟨a, ha, b, hb, h⟩ => ⟨a, s ha, b, s hb, h⟩

open Classical in
theorem exists_least (W : Finset V) (h : Stuck x A W) : ∃ W' ⊆ W, Stuck x A W' ∧ ∀ v ∈ W', ¬Stuck x A (W'.erase v : Finset V) := by
  induction W using Finset.strongInduction with
  | H W ih =>
    by_cases k : ∃ v ∈ W, Stuck x A (W.erase v : Finset V)
    · obtain ⟨v, hv, k⟩ := k
      obtain ⟨W', h1, h2⟩ := ih _ (Finset.erase_ssubset hv) k
      exact ⟨W', h1.trans (Finset.erase_subset _ _), h2⟩
    · push Not at k; exact ⟨W, subset_rfl, h, k⟩

open Classical in
/-- In a smallest such part every ray has two neighbours that are not joined. -/
theorem two_neighbours (hx : IsRays x) {W : Finset V} (h : Stuck x A W) (hm : ∀ v ∈ W, ¬Stuck x A (W.erase v : Finset V)) {v : V} (hv : v ∈ W) :
    ∃ a ∈ W, ∃ b ∈ W, (H x A).Adj v a ∧ (H x A).Adj v b ∧ a ≠ b ∧ ¬(H x A).Adj a b := by
  have F := fourFree (A := A) hx
  by_contra n
  push Not at n
  have k := hm v hv
  rw [Stuck, not_not] at k
  obtain ⟨c, h1, h2, h3⟩ := k
  have me : ∀ {u}, u ∈ W → u ≠ v → u ∈ ((W.erase v : Finset V) : Set V) := fun hu ne => Finset.mem_coe.2 (Finset.mem_erase.2 ⟨ne, hu⟩)
  by_cases s : ∃ w ∈ W, w ∈ c ∧ (H x A).Adj v w
  · -- a neighbour of `v` is selected: `c` is good for `W`
    obtain ⟨w, hw, wc, vw⟩ := s
    have tri : ∀ b ∈ W, ∀ d ∈ W, (H x A).Adj v b → (H x A).Adj b d → (H x A).Adj v d → b ∈ c ∨ d ∈ c := by
      intro b hb d hd vb bd vd
      by_cases bw : b = w; · rw [bw]; exact Or.inl wc
      have bw' := n b hb w hw vb vw bw
      rw [F.one v b d w vb.ne vd bd vw bw']; exact Or.inr wc
    have edge : ∀ b ∈ W, ∀ p, Marked x A v b p → b ∈ c := by
      intro b hb p m
      by_cases bw : b = w; · rw [bw]; exact wc
      have bw' := n b hb w hw m.1 vw bw
      have : w = p := mate hx m.1.ne (sy vw.2.2.2) (sy bw'.2.2.2) m.2.2.1 m.2.2.2
      exact absurd (this ▸ m.2.1) vw.2.1
    refine h ⟨c, h1, fun a ha b hb d hd ab bd ad => ?_, fun a ha b hb p m => ?_⟩
    · by_cases av : a = v; · subst av; exact Or.inr (tri b hb d hd ab bd ad)
      by_cases bv : b = v; · subst bv; rcases tri a ha d hd ab.symm ad bd with k | k; exacts [Or.inl k, Or.inr (Or.inr k)]
      by_cases dv : d = v; · subst dv; rcases tri a ha b hb ad.symm ab bd.symm with k | k; exacts [Or.inl k, Or.inr (Or.inl k)]
      exact h2 a (me ha av) b (me hb bv) d (me hd dv) ab bd ad
    · by_cases av : a = v; · subst av; exact Or.inr (edge b hb p m)
      by_cases bv : b = v; · subst bv; exact Or.inl (edge a ha p m.symm)
      exact h3 a (me ha av) b (me hb bv) p m
  · -- no neighbour of `v` is selected: select `v` as well
    push Not at s
    refine h ⟨(c ∩ W) ∪ {v}, ?_, fun a ha b hb d hd ab bd ad => ?_, fun a ha b hb p m => ?_⟩
    · rintro a (⟨ac, aW⟩ | rfl) b (⟨bc, bW⟩ | rfl) o
      exacts [h1 a ac b bc o, s a aW ac o.symm, s b bW bc o, o.ne rfl]
    · by_cases av : a = v; · exact Or.inl (Or.inr av)
      by_cases bv : b = v; · exact Or.inr (Or.inl (Or.inr bv))
      by_cases dv : d = v; · exact Or.inr (Or.inr (Or.inr dv))
      rcases h2 a (me ha av) b (me hb bv) d (me hd dv) ab bd ad with k | k | k
      exacts [Or.inl (Or.inl ⟨k, ha⟩), Or.inr (Or.inl (Or.inl ⟨k, hb⟩)), Or.inr (Or.inr (Or.inl ⟨k, hd⟩))]
    · by_cases av : a = v; · exact Or.inl (Or.inr av)
      by_cases bv : b = v; · exact Or.inr (Or.inr bv)
      rcases h3 a (me ha av) b (me hb bv) p m with k | k
      exacts [Or.inl (Or.inl ⟨k, ha⟩), Or.inr (Or.inl ⟨k, hb⟩)]

/-- **A smallest part that cannot be coloured is a configuration.** -/
theorem conf (hx : IsRays x) (hA : Coherent x A) {W : Finset V} (h : Stuck x A W)
    (hm : ∀ v ∈ W, ∃ a ∈ W, ∃ b ∈ W, (H x A).Adj v a ∧ (H x A).Adj v b ∧ a ≠ b ∧ ¬(H x A).Adj a b) {L : ℕ}
    (hL : (normals x A (W : Set V)).ncard ≤ L) (h3 : L = 3 → (normals x A (W : Set V)).ncard = 3) : Conf (H x A).Adj (Marked x A) W L where
  four := fourFree hx
  mk_adj _ _ _ m := m.1
  mk_symm _ _ _ m := m.symm
  no_third a b p c m h1 h2 := h1.2.1 (by rw [mate hx m.1.ne (sy h1.2.2.2) (sy h2.2.2.2) m.2.2.1 m.2.2.2]; exact m.2.1)
  far a b c d p u m m' h1 h2 := by
    by_contra ne
    exact h1.2.1 (by rw [mate hx (Ne.symm ne) (sy h1.2.2.2) (sy h2.2.2.2) m.2.2.1 m'.2.2.1]; exact m.2.1)
  mate a b d p m m' := mate hx (ne_mark m.1.1 m.2.1) (sy m.1.2.2.2) (sy m.2.2.2) (sy m'.1.2.2.2) (sy m'.2.2.2)
  ring _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 n1 n2 n3 n4 n5 m1 m2 m3 := ring_five hx hA h1 h2 h3 h4 h5 n1 n2 n3 n4 n5 m1 m2 m3
  five _ _ _ _ _ _ _ _ _ _ m1 m2 m3 m4 _ h1 h2 h3 h4 n1 n2 := five hx m1 m2 m3 m4 h1 h2 h3 h4 n1 n2
  second hL3 nt _ ha _ hb _ m := second_edge hx h (h3 hL3) nt ha hb m
  few l nd hl := by
    classical
    have k := Set.ncard_le_ncard (s := (l.toFinset : Set V)) (t := normals x A (W : Set V)) (fun p hp => by
      obtain ⟨a, ha, b, hb, m⟩ := hl p (by simpa using hp)
      exact ⟨a, ha, b, hb, m⟩) (finite_normals hx W).1
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup nd] at k
    exact k.trans hL
  core := hm
  stuck c h1 h2 h3 := h ⟨c, h1, h2, h3⟩

end SwitchOffCap
