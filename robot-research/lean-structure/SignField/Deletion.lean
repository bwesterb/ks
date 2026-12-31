import SignField.SecondRoot
import NineRequired.Main

/-!
# Deleting a ray when every ray is in two bases (math-model 064h, section 2)

No computer search and no bound on the number of rays.  `NineRequired` (027c, proved in Lean without hypotheses): at least nine bases avoid any given ray.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField OneFailure SevenPairs

namespace SignField

variable {V : Type} {x : V → E} {S : Set V} {v : V}

/-- A base whose two rays outside `S` are both blocked by further rays of `S` has a middle. -/
theorem middle_of_base (hx : IsKS x) (hi : ∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b) {s y z a b : V} (hb : Base (orthGraph x) s y z) (hs : s ∈ S) (ha : a ∈ S) (hb' : b ∈ S)
    (as : a ≠ s) (bs : b ≠ s) (ya : (orthGraph x).Adj y a) (zb : (orthGraph x).Adj z b) : Middle x S s a b := by
  have sq := square_of_ks hx
  have sel := selection_of_indep hx hi
  have ab : a ≠ b := by
    rintro rfl
    exact sq a y s z as hb.2.2.ne ya.symm hb.1.symm hb.2.1 zb
  have n := hx.ne_zero
  have ss := (real_inner_self_pos.2 (n s)).ne'
  have e := parseval (n s) (n y) (n z) hb.1.2 hb.2.1.2 hb.2.2.2 (x a) (x b)
  rw [show ⟪x a, x y⟫_ℝ = 0 from ya.symm.2, zb.2, zero_mul, mul_zero, zero_div, zero_div, add_zero, add_zero] at e
  have p : ⟪x a, x b⟫_ℝ * ⟪x s, x s⟫_ℝ = ⟪x a, x s⟫_ℝ * ⟪x s, x b⟫_ℝ := by rw [e]; field_simp
  refine ⟨⟨hs, ha, hb'⟩, ⟨as, bs, ab⟩, p, ?_, ⟨cosSq_pos (sel.oblique a ha s hs), cosSq_lt_one hx as⟩, cosSq_pos (sel.oblique s hs b hb'), cosSq_lt_one hx bs.symm⟩
  have na' := norm_ne_zero_iff.2 (n a); have nb' := norm_ne_zero_iff.2 (n b); have ns := norm_ne_zero_iff.2 (n s)
  rw [real_inner_self_eq_norm_sq] at p
  unfold cosSq
  rw [div_mul_div_comm, ← mul_pow ⟪x a, x s⟫_ℝ, ← p]
  field_simp

section
variable [Fintype V]

theorem mult_eq (v : V) : mult (orthGraph x) v = (Cutting.through x v).card := by
  rw [mult, ← Set.ncard_coe_finset]
  congr 1
  ext t; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Cutting.mem_through]; rfl

/-- The three members of a base, one of them given. -/
theorem base_of_mem {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) {w : V} (hw : w ∈ t) : ∃ a b, Base (orthGraph x) w a b ∧ ∀ z, z ∈ t ↔ z = w ∨ z = a ∨ z = b := by
  classical
  obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨q, r, ⟨pq, pr, qr⟩, fun z => by simp⟩
  · exact ⟨p, r, ⟨pq.symm, qr, pr⟩, fun z => by simp; tauto⟩
  · exact ⟨p, q, ⟨pr.symm, qr.symm, pq⟩, fun z => by simp; tauto⟩

theorem clique_of_base [DecidableEq V] {a b c : V} (h : Base (orthGraph x) a b c) : (orthGraph x).IsNClique 3 {a, b, c} := SimpleGraph.is3Clique_iff.2 ⟨a, b, c, h.1, h.2.1, h.2.2, rfl⟩

variable (hx : IsKS x) (d : DeletionColouring (orthGraph x) S v)

/-- The **mates**: the other rays of the bases that `S` misses (all these bases contain `v`). -/
def Mate (x : V → E) (S : Set V) (v w : V) : Prop := ∃ b, Base (orthGraph x) v w b ∧ w ∉ S ∧ b ∉ S

include d in
omit [Fintype V] in
/-- A base through `w` that is not a missed one has a ray of `S`. -/
theorem met_or {w : V} (hw : w ∉ S) (wv : w ≠ v) (nm : ¬Mate x S v w) {a b : V} (hb : Base (orthGraph x) w a b) : a ∈ S ∨ b ∈ S := by
  by_cases av : a = v
  · subst av
    by_contra k
    exact nm ⟨b, ⟨hb.1.symm, hb.2.2, hb.2.1⟩, hw, fun m => k (Or.inr m)⟩
  by_cases bv : b = v
  · subst bv
    by_contra k
    exact nm ⟨a, ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩, hw, fun m => k (Or.inl m)⟩
  exact (d.met w a b hb wv av bv).resolve_left hw

include hx in
/-- Two different bases through `w` have nothing else in common. -/
theorem two_bases {w a b p q : V} (h : Base (orthGraph x) w a b) (h' : Base (orthGraph x) w p q) (ne : ∃ z, (z = p ∨ z = q) ∧ z ≠ a ∧ z ≠ b) : a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q := by
  have sq := square_of_ks hx
  have key : ∀ {a b p q : V}, Base (orthGraph x) w a b → Base (orthGraph x) w p q → a = p → b = q := fun {a b p q} h h' e => by
    by_contra k
    subst e
    exact sq w b a q h.1.ne k h.2.1 h.2.2.symm h'.2.2 h'.2.1.symm
  have k1 := fun e => key h h' e
  have k2 := fun e => key h (Base.swap h') e
  have k3 := fun e => key (Base.swap h) h' e
  have k4 := fun e => key (Base.swap h) (Base.swap h') e
  obtain ⟨z, hz, za, zb⟩ := ne
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := k1 e; rcases hz with rfl | rfl; exacts [za e.symm, zb this.symm]
  · have := k2 e; rcases hz with rfl | rfl; exacts [zb this.symm, za e.symm]
  · have := k3 e; rcases hz with rfl | rfl; exacts [zb e.symm, za this.symm]
  · have := k4 e; rcases hz with rfl | rfl; exacts [za this.symm, zb e.symm]

/-- A second base through `w`. -/
theorem other_base {w a b : V} (h2 : 2 ≤ mult (orthGraph x) w) (h : Base (orthGraph x) w a b) : ∃ p q, Base (orthGraph x) w p q ∧ ∃ z, (z = p ∨ z = q) ∧ z ≠ a ∧ z ≠ b := by
  classical
  rw [mult_eq] at h2
  obtain ⟨t, ht, ne⟩ := Finset.exists_mem_ne (by omega : 1 < (Cutting.through x w).card) {w, a, b}
  obtain ⟨ht, hw⟩ := Cutting.mem_through.1 ht
  obtain ⟨p, q, hb, mem⟩ := base_of_mem ht hw
  refine ⟨p, q, hb, ?_⟩
  by_contra k
  push Not at k
  refine ne (Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [ht.card_eq, (clique_of_base h).card_eq]))
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases (mem z).1 hz with e | e
  · exact Or.inl e
  · by_cases za : z = a
    · exact Or.inr (Or.inl za)
    · exact Or.inr (Or.inr (k z e za))

theorem exists_base {w : V} (h1 : 1 ≤ mult (orthGraph x) w) : ∃ a b, Base (orthGraph x) w a b := by
  rw [mult_eq] at h1
  obtain ⟨t, ht⟩ := Finset.card_pos.1 h1
  obtain ⟨ht, hw⟩ := Cutting.mem_through.1 ht
  obtain ⟨p, q, hb, -⟩ := base_of_mem ht hw
  exact ⟨p, q, hb⟩

include hx d in
/-- A ray outside `S` that is no mate has two blockers. -/
theorem two_blockers (h2 : ∀ w, 2 ≤ mult (orthGraph x) w) {w : V} (hw : w ∉ S) (wv : w ≠ v) (nm : ¬Mate x S v w) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (orthGraph x).Adj w a ∧ (orthGraph x).Adj w b := by
  obtain ⟨a, b, h⟩ := exists_base (x := x) (w := w) (le_trans (by norm_num) (h2 w))
  obtain ⟨p, q, h', ne⟩ := other_base (h2 w) h
  obtain ⟨n1, n2, n3, n4⟩ := two_bases hx h h' ne
  rcases met_or d hw wv nm h with m | m <;> rcases met_or d hw wv nm h' with m' | m'
  exacts [⟨a, m, p, m', n1, h.1, h'.1⟩, ⟨a, m, q, m', n2, h.1, h'.2.1⟩, ⟨b, m, p, m', n3, h.2.1, h'.1⟩, ⟨b, m, q, m', n4, h.2.1, h'.2.1⟩]

include hx d in
/-- **`S` alone reaches every ray**, if every ray is in at least two bases. -/
theorem reached_all (h2 : ∀ w, 2 ≤ mult (orthGraph x) w) : reached x S = Set.univ := by
  have sq := square_of_ks hx
  have easy : ∀ w, w ≠ v → ¬Mate x S v w → w ∈ reached x S := fun w wv nm => by
    by_cases hw : w ∈ S
    · exact .start w hw
    · obtain ⟨a, ha, b, hb, ab, wa, wb⟩ := two_blockers hx d h2 hw wv nm
      exact .perp w a b (.start a ha) (.start b hb) ab wa wb
  have mate : ∀ w, Mate x S v w → w ∈ reached x S := fun w ⟨b, hb, wS, bS⟩ => by
    have hb' : Base (orthGraph x) w v b := ⟨hb.1.symm, hb.2.2, hb.2.1⟩
    obtain ⟨p, q, h', ne⟩ := other_base (h2 w) hb'
    obtain ⟨n1, n2, n3, n4⟩ := two_bases hx hb' h' ne
    have go : ∀ p, (orthGraph x).Adj w p → v ≠ p → b ≠ p → p ∈ reached x S := fun p wp vp bp => easy p vp.symm fun ⟨c, hc, _⟩ =>
      sq v p w b hb.1.ne bp.symm hc.1 wp.symm hb.2.2 hb.2.1.symm
    exact .perp w p q (go p h'.1 n1 n3) (go q h'.2.1 n2 n4) h'.2.2.ne h'.1 h'.2.1
  refine Set.eq_univ_of_forall fun w => ?_
  by_cases wv : w = v
  · subst wv
    obtain ⟨p, q, r, hb, hp, hq, hr⟩ := noColouring_of_ks hx S d.indep
    have : ∃ a b, Base (orthGraph x) w a b ∧ a ∉ S ∧ b ∉ S := by
      by_contra k
      push Not at k
      by_cases e1 : p = w; · subst e1; exact hr (k q r hb hq)
      by_cases e2 : q = w; · subst e2; exact hr (k p r (Base.rot hb) hp)
      by_cases e3 : r = w; · subst e3; exact hq (k p q ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩ hp)
      rcases d.met p q r hb e1 e2 e3 with m | m | m
      exacts [hp m, hq m, hr m]
    obtain ⟨a, b, h, ha, hb⟩ := this
    exact .perp w a b (mate a ⟨b, h, ha, hb⟩) (mate b ⟨a, Base.swap h, hb, ha⟩) h.2.2.ne h.1 h.2.1
  · by_cases m : Mate x S v w
    · exact mate w m
    · exact easy w wv m

include hx d in
/-- **Some base has a middle**, if every ray is in two bases and either `v` is in at most four or every ray is in three. -/
theorem exists_middle (h2 : ∀ w, 2 ≤ mult (orthGraph x) w) (hv : mult (orthGraph x) v ≤ 4 ∨ ∀ w, 3 ≤ mult (orthGraph x) w) : ∃ s a b, Middle x S s a b := by
  classical
  have sq := square_of_ks hx
  -- a ray `y` outside `S` of a base `t` avoiding `v` has a further blocker, unless `y` is a mate and `t` its only base avoiding `v`
  let Poor : Finset V → V → Prop := fun t y => y ∈ t ∧ Mate x S v y ∧ ∀ t', (orthGraph x).IsNClique 3 t' → y ∈ t' → v ∉ t' → t' = t
  have further : ∀ {s y z : V}, Base (orthGraph x) s y z → s ∈ S → y ∉ S → y ≠ v → ¬Poor {s, y, z} y → ∃ a ∈ S, a ≠ s ∧ (orthGraph x).Adj y a := fun {s y z} hb hs hy yv np => by
    by_cases m : Mate x S v y
    · have : ∃ t', (orthGraph x).IsNClique 3 t' ∧ y ∈ t' ∧ v ∉ t' ∧ t' ≠ {s, y, z} := by
        by_contra k
        push Not at k
        exact np ⟨by simp, m, k⟩
      obtain ⟨t', ht', yt, vt, ne⟩ := this
      obtain ⟨p, q, h', mem⟩ := base_of_mem ht' yt
      have pv : p ≠ v := fun e => vt ((mem v).2 (Or.inr (Or.inl e.symm)))
      have qv : q ≠ v := fun e => vt ((mem v).2 (Or.inr (Or.inr e.symm)))
      have hsy : (orthGraph x).Adj y s := hb.1.symm
      have ns : ∀ a, a ∈ t' → a ≠ s := fun a ha e => ne (base_unique hx hsy ht' (clique_of_base hb) ⟨yt, e ▸ ha⟩ ⟨by simp, by simp⟩)
      rcases (d.met y p q h' yv pv qv).resolve_left hy with k | k
      · exact ⟨p, k, ns p ((mem p).2 (Or.inr (Or.inl rfl))), h'.1⟩
      · exact ⟨q, k, ns q ((mem q).2 (Or.inr (Or.inr rfl))), h'.2.1⟩
    · obtain ⟨a, ha, b, hb', ab, ya, yb⟩ := two_blockers hx d h2 hy yv m
      by_cases as : a = s
      · exact ⟨b, hb', fun e => ab (as.trans e.symm), yb⟩
      · exact ⟨a, ha, as, ya⟩
  -- a base avoiding `v` without poor rays
  have good : ∃ t, (orthGraph x).IsNClique 3 t ∧ v ∉ t ∧ ∀ y, ¬Poor t y := by
    by_contra k
    push Not at k
    have nine := NineRequired.through_le hx v
    set A := Cutting.bases x \ Cutting.through x v with hA
    have cA : 9 ≤ A.card := by
      have sub : Cutting.through x v ⊆ Cutting.bases x := Finset.filter_subset _ _
      rw [hA, Finset.card_sdiff_of_subset sub]; omega
    have memA : ∀ t, t ∈ A → (orthGraph x).IsNClique 3 t ∧ v ∉ t := fun t ht => by
      rw [hA, Finset.mem_sdiff, Cutting.mem_bases, Cutting.mem_through] at ht
      exact ⟨ht.1, fun c => ht.2 ⟨ht.1, c⟩⟩
    choose f hf using k
    let g' : Finset V → V := fun t => if ht : (orthGraph x).IsNClique 3 t ∧ v ∉ t then f t ht.1 ht.2 else v
    have hg : ∀ t ∈ A, Poor t (g' t) := fun t ht => by
      have := memA t ht
      simp only [g', dite_eq_left this]; exact hf t this.1 this.2
    rcases hv with hv | hv
    · let M : Finset V := (Cutting.through x v).biUnion fun t => t.erase v
      have cM : M.card ≤ 8 := by
        refine (Finset.card_biUnion_le_card_mul _ _ 2 fun t ht => ?_).trans (by rw [← mult_eq]; omega)
        obtain ⟨h, hv⟩ := Cutting.mem_through.1 ht
        have h3 : t.card = 3 := h.card_eq
        rw [Finset.card_erase_of_mem hv, h3]
      have map : ∀ t ∈ A, g' t ∈ M := fun t ht => by
        obtain ⟨-, ⟨b, hb, -⟩, -⟩ := hg t ht
        refine Finset.mem_biUnion.2 ⟨{v, g' t, b}, Cutting.mem_through.2 ⟨clique_of_base hb, by simp⟩, ?_⟩
        rw [Finset.mem_erase]; exact ⟨hb.1.ne.symm, by simp⟩
      obtain ⟨t, ht, t', ht', ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by omega : M.card < A.card) map
      have p := hg t ht; have p' := hg t' ht'
      rw [← e] at p'
      exact ne (p'.2.2 t (memA t ht).1 p.1 (memA t ht).2)
    · obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
      obtain ⟨yt, ⟨b, hb, -⟩, only⟩ := hg t ht
      -- the bases through this mate are `t` and the missed one
      have h3 := hv (g' t)
      rw [mult_eq] at h3
      have : Cutting.through x (g' t) ⊆ {t, {v, g' t, b}} := fun t' ht' => by
        obtain ⟨h, hy⟩ := Cutting.mem_through.1 ht'
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases vt : v ∈ t'
        · exact Or.inr (base_unique hx hb.1 h (clique_of_base hb) ⟨vt, hy⟩ ⟨by simp, by simp⟩)
        · exact Or.inl (only t' h hy vt)
      have := (Finset.card_le_card this).trans Finset.card_le_two
      omega
  obtain ⟨t, ht, vt, np⟩ := good
  have start : ∃ s ∈ t, s ∈ S := by
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at vt
    rcases d.met p q r ⟨pq, pr, qr⟩ (Ne.symm vt.1) (Ne.symm vt.2.1) (Ne.symm vt.2.2) with m | m | m
    exacts [⟨p, by simp, m⟩, ⟨q, by simp, m⟩, ⟨r, by simp, m⟩]
  obtain ⟨s, st, hs⟩ := start
  obtain ⟨y, z, hb, mem⟩ := base_of_mem ht st
  have et : t = {s, y, z} := by ext w; rw [mem]; simp
  have yS : y ∉ S := fun m => d.indep s hs y m hb.1
  have zS : z ∉ S := fun m => d.indep s hs z m hb.2.1
  have yv : y ≠ v := fun e => vt ((mem v).2 (Or.inr (Or.inl e.symm)))
  have zv : z ≠ v := fun e => vt ((mem v).2 (Or.inr (Or.inr e.symm)))
  obtain ⟨a, ha, as, ya⟩ := further hb hs yS yv (et ▸ np y)
  obtain ⟨b, hb', bs, zb⟩ := further (Base.swap hb) hs zS zv (by rw [show ({s, z, y} : Finset V) = {s, y, z} by ext w; simp; tauto]; exact et ▸ np z)
  exact ⟨s, a, b, middle_of_base hx d.indep hb hs ha hb' as bs ya zb⟩

include hx d in
/-- A ray in only one base: the colouring misses exactly this base. -/
theorem oneFailure_of_private (h1 : mult (orthGraph x) v = 1) : ∃ F : Fin 3 → V, F 0 = v ∧ IsOneFailure (orthGraph x) S F := by
  classical
  obtain ⟨a, b, h⟩ := exists_base (x := x) (w := v) h1.ge
  have only : ∀ p q, Base (orthGraph x) v p q → (p = a ∧ q = b) ∨ (p = b ∧ q = a) := fun p q h' => by
    rw [mult_eq] at h1
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h1
    have m1 : ({v, a, b} : Finset V) ∈ Cutting.through x v := Cutting.mem_through.2 ⟨clique_of_base h, by simp⟩
    have m2 : ({v, p, q} : Finset V) ∈ Cutting.through x v := Cutting.mem_through.2 ⟨clique_of_base h', by simp⟩
    rw [ht, Finset.mem_singleton] at m1 m2
    have e : ({v, p, q} : Finset V) = {v, a, b} := m2.trans m1.symm
    have hp : p ∈ ({v, a, b} : Finset V) := by rw [← e]; simp
    have hq : q ∈ ({v, a, b} : Finset V) := by rw [← e]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    have n1 := h'.1.ne; have n2 := h'.2.1.ne; have n3 := h'.2.2.ne
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> simp_all
  have miss : a ∉ S ∧ b ∉ S := by
    obtain ⟨p, q, r, hb, hp, hq, hr⟩ := noColouring_of_ks hx S d.indep
    have go : ∀ p q, Base (orthGraph x) v p q → p ∉ S → q ∉ S → a ∉ S ∧ b ∉ S := fun p q h' hp hq => by
      rcases only p q h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hp, hq⟩, ⟨hq, hp⟩]
    by_cases pv : p = v; · subst pv; exact go q r hb hq hr
    by_cases qv : q = v; · subst qv; exact go p r (Base.rot hb) hp hr
    by_cases rv : r = v; · subst rv; exact go p q ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩ hp hq
    rcases d.met p q r hb pv qv rv with m | m | m
    exacts [(hp m).elim, (hq m).elim, (hr m).elim]
  refine ⟨![v, a, b], rfl, ?_, d.indep, ?_, fun p q r hb => ?_⟩
  · intro i j ij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | exact h.1 | exact h.2.1 | exact h.2.2 | exact h.1.symm | exact h.2.1.symm | exact h.2.2.symm
  · intro i; fin_cases i; exacts [d.out, miss.1, miss.2]
  · have fin : ∀ p q r, (∀ w, (w = v ∨ w = a ∨ w = b) → (w = p ∨ w = q ∨ w = r)) → p ∈ S ∨ q ∈ S ∨ r ∈ S ∨ ∀ i, ![v, a, b] i = p ∨ ![v, a, b] i = q ∨ ![v, a, b] i = r :=
      fun p q r k => Or.inr (Or.inr (Or.inr fun i => by
        fin_cases i
        exacts [k v (Or.inl rfl), k a (Or.inr (Or.inl rfl)), k b (Or.inr (Or.inr rfl))]))
    by_cases pv : p = v
    · subst pv; refine fin _ _ _ fun w hw => ?_
      rcases only q r hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    by_cases qv : q = v
    · subst qv; refine fin _ _ _ fun w hw => ?_
      rcases only p r (Base.rot hb) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    by_cases rv : r = v
    · subst rv; refine fin _ _ _ fun w hw => ?_
      rcases only p q ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    rcases d.met p q r hb pv qv rv with m | m | m
    exacts [Or.inl m, Or.inr (Or.inl m), Or.inr (Or.inr (Or.inl m))]

end

end SignField
