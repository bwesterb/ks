import OverlapIslands.Helpers

/-! # Helpers of one base, and the sum over all bases -/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands

namespace OverlapIslands

open StarBases (sh gap)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The bases of `T` disjoint from `A`. -/
noncomputable def apart (T : Finset (Finset V)) (A : Finset V) : Finset (Finset V) := {B ∈ T | Disjoint A B}

section
variable (hU : Uncolourable x T)
include hU

/-- **A blocker from a disjoint base.** -/
theorem blocker2 {p : E} {A : Finset V} (hp : failing T (cap x p) = {A}) {a : V} (ha : a ∈ A) :
    ∃ v, ∃ t ∈ apart T A, v ∈ t ∧ Exchange.Near p (x v) ∧ ⟪x v, x a⟫_ℝ = 0 := by
  obtain ⟨hA, fA⟩ := fails_all hp
  have h : ∃ v, ∃ t ∈ T, a ∉ t ∧ v ∈ t ∧ Exchange.Near p (x v) ∧ ⟪x v, x a⟫_ℝ = 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨t, ht, h⟩ := hU.uncol ({v | Exchange.Near p (x v) ∧ ⟪x v, x a⟫_ℝ ≠ 0} ∪ {a}) (by
      rintro v (hv | hv) w (hw | hw) e
      · exact capSet_indep le_rfl (orthogonal x) p v (near_iff_cap.1 hv.1) w (near_iff_cap.1 hw.1) e
      · rw [mem_singleton_iff] at hw; subst hw; exact hv.2 e.2
      · rw [mem_singleton_iff] at hv; subst hv
        exact hw.2 (by rw [real_inner_comm]; exact e.2)
      · rw [mem_singleton_iff] at hv hw; subst hv; subst hw; exact e.1 rfl)
    have hat : a ∉ t := fun k => h a k (Or.inr rfl)
    have : t ∈ failing T (cap x p) := by
      unfold failing
      refine Finset.mem_filter.2 ⟨ht, fun v hv hc => h v hv (Or.inl ⟨hc, hn v t ht hat hv hc⟩)⟩
    rw [hp, Finset.mem_singleton] at this
    exact hat (this ▸ ha)
  obtain ⟨v, t, ht, hat, hv, hn, ho⟩ := h
  refine ⟨v, t, Finset.mem_filter.2 ⟨ht, Finset.disjoint_left.2 fun b hb hbt => ?_⟩, hv, hn, ho⟩
  have ab : a ≠ b := by rintro rfl; exact hat hbt
  by_cases vb : v = b
  · subst vb; exact fA v hb hn
  have ob : ⟪x v, x b⟫_ℝ = 0 := (cliques hU t ht v hv b hbt vb).2
  obtain ⟨c, hc, hcab⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := A) (by
    rw [(hU.triples A hA).card_eq]; exact Finset.card_le_two.trans_lt (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcab
  have k := blocker_sign hU hp ha hb hc ab (Ne.symm hcab.1) (Ne.symm hcab.2) hn ho
  rw [ob] at k; simp at k

/-- No ring of four right angles. -/
lemma no_ring (hd : Distinct x T) {a b c d : V} (ma : ∃ t ∈ T, a ∈ t) (mb : ∃ t ∈ T, b ∈ t) (mc : ∃ t ∈ T, c ∈ t)
    (md : ∃ t ∈ T, d ∈ t) (ac : a ≠ c) (bd : b ≠ d) (h1 : ⟪x a, x b⟫_ℝ = 0) (h2 : ⟪x b, x c⟫_ℝ = 0)
    (h3 : ⟪x c, x d⟫_ℝ = 0) (h4 : ⟪x d, x a⟫_ℝ = 0) : False := by
  obtain ⟨ta, ia, ja⟩ := ma; obtain ⟨tb, ib, jb⟩ := mb; obtain ⟨tc, ic, jc⟩ := mc; obtain ⟨td, id, jd⟩ := md
  obtain ⟨r, hr⟩ := BowTies.perp_unique (hU.ne_zero b) (hU.ne_zero a) (hd tb ib td id b jb d jd bd) h1
    (by rw [real_inner_comm]; exact h4) (by rw [real_inner_comm]; exact h2) h3
  exact hd ta ia tc ic a ja c jc ac r hr

omit hU in
/-- The signs of the coordinates name the sector. -/
lemma sector_eq {A : Finset V} {ax : Fin 3 → V} (hA : A = {ax 0, ax 1, ax 2}) {p q : E} (h0 : ∀ i, ⟪p, x (ax i)⟫_ℝ ≠ 0 ∧ ⟪q, x (ax i)⟫_ℝ ≠ 0)
    (h1 : 0 < ⟪p, x (ax 0)⟫_ℝ * ⟪p, x (ax 2)⟫_ℝ ↔ 0 < ⟪q, x (ax 0)⟫_ℝ * ⟪q, x (ax 2)⟫_ℝ)
    (h2 : 0 < ⟪p, x (ax 0)⟫_ℝ * ⟪p, x (ax 1)⟫_ℝ ↔ 0 < ⟪q, x (ax 0)⟫_ℝ * ⟪q, x (ax 1)⟫_ℝ) :
    sector x A p = sector x A q := by
  have pr : ∀ {u v : ℝ}, u ≠ 0 → v ≠ 0 → (0 < u ↔ 0 < v) → 0 < u * v := by
    intro u v hu hv h
    rcases lt_or_gt_of_ne hu with a | a
    · have : v < 0 := lt_of_le_of_ne (not_lt.1 fun k => lt_asymm a (h.2 k)) hv
      exact mul_pos_of_neg_of_neg a this
    · exact mul_pos a (h.1 a)
  have k1 := pr (mul_ne_zero (h0 0).1 (h0 2).1) (mul_ne_zero (h0 0).2 (h0 2).2) h1
  have k2 := pr (mul_ne_zero (h0 0).1 (h0 1).1) (mul_ne_zero (h0 0).2 (h0 1).2) h2
  have k0 : 0 < (⟪p, x (ax 0)⟫_ℝ * ⟪p, x (ax 0)⟫_ℝ) * (⟪q, x (ax 0)⟫_ℝ * ⟪q, x (ax 0)⟫_ℝ) :=
    mul_pos (mul_self_pos.2 (h0 0).1) (mul_self_pos.2 (h0 0).2)
  have m : ∀ i j, 0 < (⟪p, x (ax 0)⟫_ℝ * ⟪p, x (ax i)⟫_ℝ) * (⟪q, x (ax 0)⟫_ℝ * ⟪q, x (ax i)⟫_ℝ) →
      0 < (⟪p, x (ax 0)⟫_ℝ * ⟪p, x (ax j)⟫_ℝ) * (⟪q, x (ax 0)⟫_ℝ * ⟪q, x (ax j)⟫_ℝ) →
      0 < (⟪q, x (ax i)⟫_ℝ * ⟪q, x (ax j)⟫_ℝ) * (⟪p, x (ax i)⟫_ℝ * ⟪p, x (ax j)⟫_ℝ) := by
    intro i j a b
    have c := mul_pos a b
    have : (⟪p, x (ax 0)⟫_ℝ * ⟪p, x (ax i)⟫_ℝ) * (⟪q, x (ax 0)⟫_ℝ * ⟪q, x (ax i)⟫_ℝ) *
      ((⟪p, x (ax 0)⟫_ℝ * ⟪p, x (ax j)⟫_ℝ) * (⟪q, x (ax 0)⟫_ℝ * ⟪q, x (ax j)⟫_ℝ)) =
      (⟪p, x (ax 0)⟫_ℝ * ⟪p, x (ax 0)⟫_ℝ) * (⟪q, x (ax 0)⟫_ℝ * ⟪q, x (ax 0)⟫_ℝ) *
        ((⟪q, x (ax i)⟫_ℝ * ⟪q, x (ax j)⟫_ℝ) * (⟪p, x (ax i)⟫_ℝ * ⟪p, x (ax j)⟫_ℝ)) := by ring
    rw [this] at c
    exact (mul_pos_iff_of_pos_left k0).1 c
  refine sector_congr fun a ha b hb => ?_
  have g : ∀ i, 0 < (⟪p, x (ax 0)⟫_ℝ * ⟪p, x (ax i)⟫_ℝ) * (⟪q, x (ax 0)⟫_ℝ * ⟪q, x (ax i)⟫_ℝ) := by
    intro i; fin_cases i; exacts [k0, k2, k1]
  have mem : ∀ a ∈ A, ∃ i, a = ax i := by
    intro a ha; rw [hA] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h; exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  obtain ⟨i, rfl⟩ := mem a ha
  obtain ⟨j, rfl⟩ := mem b hb
  exact m i j (g i) (g j)

/-- **One base.**  `S` a finite set of islands whose failing base is `A`, `κ` their sectors. -/
theorem base_charge (hd : Distinct x T) {N : ℕ} {α β' : ℝ} (hc : Cost N α β') (hT : T.card ≤ N + 1) {A : Finset V} (hA : A ∈ T) (S : Finset (Set E)) (κ : Set E → Finset V × Set E)
    (hS : ∀ P ∈ S, InSector x T P (κ P) ∧ (κ P).1 = A) :
    ∑ σ ∈ S.image κ, sh (⋃ P ∈ S.filter fun P => κ P = σ, P) ≤ α * (S.image κ).card + β' * (apart T A).card := by
  obtain ⟨a, b, c, ab, ac, bc, eA⟩ := Finset.card_eq_three.1 (hU.triples A hA).card_eq
  let ax : Fin 3 → V := ![a, b, c]
  have axA : ∀ i, ax i ∈ A := by intro i; rw [eA]; fin_cases i <;> simp [ax]
  have axi : ∀ i j, i ≠ j → ax i ≠ ax j := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp [ax, ab, ac, bc, Ne.symm ab, Ne.symm ac, Ne.symm bc] at h ⊢
  have o := cliques hU A hA
  have inT : ∀ i, ∃ t ∈ T, ax i ∈ t := fun i => ⟨A, hA, axA i⟩
  have i12 : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide
  -- a direction for every island, and helpers
  have ch : ∀ P : Set E, ∃ p : E, P ∈ S → p ∈ single x T ∧ P = island x T p ∧ failing T (cap x p) = {A} ∧
      κ P = (A, sector x A p) := fun P => by
    by_cases h : P ∈ S
    · obtain ⟨⟨p, h1, h2, h3, h4⟩, h5⟩ := hS P h
      rw [h5] at h3 h4
      exact ⟨p, fun _ => ⟨h1, h2, h3, Prod.ext h5 h4⟩⟩
    · exact ⟨0, fun k => absurd k h⟩
  choose π hπ using ch
  have ch2 : ∀ (P : Set E) (i : Fin 3), ∃ v : V, ∃ t : Finset V, P ∈ S → t ∈ apart T A ∧ v ∈ t ∧
      Exchange.Near (π P) (x v) ∧ ⟪x v, x (ax i)⟫_ℝ = 0 := fun P i => by
    by_cases h : P ∈ S
    · obtain ⟨v, t, ht, h1, h2, h3⟩ := blocker2 hU (hπ P h).2.2.1 (axA i); exact ⟨v, t, fun _ => ⟨ht, h1, h2, h3⟩⟩
    · exact ⟨a, ∅, fun h1 => absurd h1 h⟩
  choose β τ hβ using ch2
  have sg : ∀ P ∈ S, ∀ i, 0 < (⟪π P, x (ax (i + 1))⟫_ℝ * ⟪π P, x (ax (i + 2))⟫_ℝ) *
      (⟪x (β P i), x (ax (i + 1))⟫_ℝ * ⟪x (β P i), x (ax (i + 2))⟫_ℝ) := fun P hP i =>
    blocker_sign hU (hπ P hP).2.2.1 (axA i) (axA _) (axA _) (axi _ _ (i12 i).1) (axi _ _ (i12 i).2.1) (axi _ _ (i12 i).2.2)
      (hβ P i hP).2.2.1 (hβ P i hP).2.2.2
  have nz : ∀ P ∈ S, ∀ i, ⟪π P, x (ax i)⟫_ℝ ≠ 0 := by
    intro P hP i h
    have := sg P hP (i + 2)
    rw [show i + 2 + 1 = i by omega, h] at this; simp at this
  let sn : Set E → Fin 3 → Bool := fun P i => decide (0 < ⟪π P, x (ax (i + 1))⟫_ℝ * ⟪π P, x (ax (i + 2))⟫_ℝ)
  -- helpers of the axis `j.1` with the sign `j.2`
  let K : Fin 3 × Bool → Finset V := fun j => (S.filter fun P => sn P j.1 = j.2).image fun P => β P j.1
  have hK : ∀ j, ∀ v ∈ K j, ∃ P ∈ S, sn P j.1 = j.2 ∧ β P j.1 = v := by
    intro j v hv
    obtain ⟨P, hP, e⟩ := Finset.mem_image.1 hv
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hP
    exact ⟨P, h1, h2, e⟩
  -- different helpers use different bases
  have count : ∑ j, (K j).card ≤ (apart T A).card := by
    rw [← Finset.card_sigma]
    have ex : ∀ q : (Σ _ : Fin 3 × Bool, V), ∃ t : Finset V, q ∈ Finset.univ.sigma K → t ∈ apart T A ∧ q.2 ∈ t := by
      intro q
      by_cases h : q ∈ Finset.univ.sigma K
      · obtain ⟨P, hP, -, e⟩ := hK q.1 q.2 (Finset.mem_sigma.1 h).2
        obtain ⟨h1, h2, -⟩ := hβ P q.1.1 hP
        exact ⟨τ P q.1.1, fun _ => ⟨h1, e ▸ h2⟩⟩
      · exact ⟨∅, fun k => absurd k h⟩
    choose t ht using ex
    refine Finset.card_le_card_of_injOn t (fun q hq => (ht q hq).1) ?_
    rintro ⟨⟨i, ε⟩, y⟩ hq ⟨⟨i', ε'⟩, y'⟩ hq' e
    obtain ⟨tA, yt⟩ := ht _ hq
    obtain ⟨-, yt'⟩ := ht _ hq'
    rw [← e] at yt'
    obtain ⟨tT, dis⟩ := Finset.mem_filter.1 tA
    obtain ⟨P, hP, sP, bP⟩ := hK _ _ (Finset.mem_sigma.1 hq).2
    obtain ⟨P', hP', sP', bP'⟩ := hK _ _ (Finset.mem_sigma.1 hq').2
    simp only at sP bP sP' bP' yt yt'
    have o1 := (hβ P i hP).2.2.2
    have o2 := (hβ P' i' hP').2.2.2
    rw [bP] at o1; rw [bP'] at o2
    set t0 := t ⟨(i, ε), y⟩
    have ot := cliques hU t0 tT
    have nA : ∀ i, ∀ z ∈ t0, ax i ≠ z := fun i z hz e => Finset.disjoint_left.1 dis (axA i) (e ▸ hz)
    have yT : ∀ z ∈ t0, ∃ t ∈ T, z ∈ t := fun z hz => ⟨t0, tT, hz⟩
    have com : ∀ {u v : V}, ⟪x u, x v⟫_ℝ = 0 → ⟪x v, x u⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
    by_cases hii : i = i'
    · subst hii
      by_cases hy : y = y'
      · subst hy
        have s1 := sg P hP i
        have s2 := sg P' hP' i
        rw [bP] at s1; rw [bP'] at s2
        have s3 := pos_trans s1 (by rw [mul_comm]; exact s2)
        have : ε = ε' := by
          rw [← sP, ← sP']; simp only [sn, decide_eq_decide]
          exact ⟨fun k => (mul_pos_iff_of_pos_left k).1 s3, fun k => (mul_pos_iff_of_pos_right k).1 s3⟩
        rw [this]
      · exfalso
        obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {y, y'}) (t := t0) (by
          rw [(hU.triples t0 tT).card_eq]; exact Finset.card_le_two.trans_lt (by norm_num))
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzy
        exact no_ring hU hd (inT i) (yT y yt) (yT z hz) (yT y' yt') (nA i z hz) hy (com o1) (ot y yt z hz (Ne.symm hzy.1)).2
          (ot z hz y' yt' hzy.2).2 o2
    · exfalso
      by_cases hy : y = y'
      · subst hy
        obtain ⟨k, hk1, hk2⟩ : ∃ k, k ≠ i ∧ k ≠ i' := by
          have : ∀ i i' : Fin 3, ∃ k, k ≠ i ∧ k ≠ i' := by decide
          exact this i i'
        -- `y` is orthogonal to two axes: ring `y, ax i, ax k, ax i'`
        exact no_ring hU hd (yT y yt) (inT i) (inT k) (inT i') (nA k y yt).symm (axi _ _ hii) o1
          (o _ (axA i) _ (axA k) (axi _ _ (Ne.symm hk1))).2 (o _ (axA k) _ (axA i') (axi _ _ hk2)).2 (com o2)
      · exact no_ring hU hd (yT y yt) (inT i) (inT i') (yT y' yt') (nA i' y yt).symm (nA i y' yt') o1
          (o _ (axA i) _ (axA i') (axi _ _ hii)).2 (com o2) (ot y' yt' y yt (Ne.symm hy)).2
  have cap10 : (apart T A).card ≤ N := by
    have : apart T A ⊆ T.erase A := fun B hB => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hB
      refine Finset.mem_erase.2 ⟨?_, h1⟩
      rintro rfl
      exact Finset.disjoint_left.1 h2 (axA 0) (axA 0)
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem hA] at this; omega
  -- the code of a sector
  have pick : ∀ σ : Finset V × Set E, ∃ P : Set E, σ ∈ S.image κ → P ∈ S ∧ κ P = σ := fun σ => by
    by_cases h : σ ∈ S.image κ
    · obtain ⟨P, h1, h2⟩ := Finset.mem_image.1 h; exact ⟨P, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun k => absurd k h⟩
  choose ρ hρ using pick
  let code : Finset V × Set E → Bool × Bool := fun σ => (sn (ρ σ) 1, sn (ρ σ) 2)
  have eA' : A = {ax 0, ax 1, ax 2} := eA
  have third_sign : ∀ P ∈ S, sn P 0 = (sn P 1 == sn P 2) := by
    intro P hP
    have n0 := nz P hP 0; have n1 := nz P hP 1; have n2 := nz P hP 2
    simp only [sn, show (0:Fin 3) + 1 = 1 from rfl, show (0:Fin 3) + 2 = 2 from rfl, show (1:Fin 3) + 1 = 2 from rfl,
      show (1:Fin 3) + 2 = 0 from rfl, show (2:Fin 3) + 1 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl]
    rcases lt_or_gt_of_ne n0 with h0 | h0 <;> rcases lt_or_gt_of_ne n1 with h1 | h1 <;> rcases lt_or_gt_of_ne n2 with h2 | h2 <;>
      simp [mul_pos_iff, h0, h1, h2, not_lt.2 h0.le, not_lt.2 h1.le, not_lt.2 h2.le]
  have inj : Set.InjOn code (S.image κ) := by
    intro σ hσ σ' hσ' e
    obtain ⟨h1, h2⟩ := hρ σ hσ
    obtain ⟨h1', h2'⟩ := hρ σ' hσ'
    rw [← h2, ← h2', (hπ _ h1).2.2.2, (hπ _ h1').2.2.2]
    congr 1
    have e1 : sn (ρ σ) 1 = sn (ρ σ') 1 := congrArg Prod.fst e
    have e2 : sn (ρ σ) 2 = sn (ρ σ') 2 := congrArg Prod.snd e
    simp only [sn, decide_eq_decide, show (1:Fin 3) + 1 = 2 from rfl,
      show (1:Fin 3) + 2 = 0 from rfl, show (2:Fin 3) + 1 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl] at e1 e2
    refine sector_eq eA' (fun i => ⟨nz _ h1 i, nz _ h1' i⟩) ?_ e2
    rw [mul_comm, mul_comm (⟪π (ρ σ'), x (ax 0)⟫_ℝ)]; exact e1
  -- islands in one sector have the same signs
  have same_sn : ∀ P ∈ S, ∀ P' ∈ S, κ P = κ P' → ∀ i, sn P i = sn P' i := by
    intro P hP P' hP' e i
    obtain ⟨h1, -, h3, h4⟩ := hπ P hP
    obtain ⟨h1', -, h3', h4'⟩ := hπ P' hP'
    rw [h4, h4'] at e
    have : π P ∈ sector x A (π P') := by
      have e2 : sector x A (π P) = sector x A (π P') := congrArg Prod.snd e
      rw [← e2]; exact island_sector hU h3 (mem_island h1)
    have := this _ (axA (i + 1)) _ (axA (i + 2))
    simp only [sn, decide_eq_decide]
    exact ⟨fun k => (mul_pos_iff_of_pos_right k).1 this, fun k => (mul_pos_iff_of_pos_left k).1 this⟩
  have inK : ∀ P ∈ S, ∀ i, β P i ∈ K (i, sn P i) := fun P hP i =>
    Finset.mem_image.2 ⟨P, Finset.mem_filter.2 ⟨hP, rfl⟩, rfl⟩
  -- one sector
  have one : ∀ σ ∈ S.image κ, sh (⋃ P ∈ S.filter fun P => κ P = σ, P) ≤
      third (K (0, (code σ).1 == (code σ).2)).card + third (K (1, (code σ).1)).card + third (K (2, (code σ).2)).card := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := hρ σ hσ
    have ts := third_sign _ h1
    set r := π (ρ σ)
    have im : ∀ j, ((K j).image x).card ≤ (K j).card := fun a => Finset.card_image_le
    have hKx : ∀ j, ∀ u ∈ (K j).image x, u ≠ 0 ∧ ⟪u, x (ax j.1)⟫_ℝ = 0 := by
      intro j u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨P, hP, -, rfl⟩ := hK j v hv
      exact ⟨hU.ne_zero _, (hβ P j.1 hP).2.2.2⟩
    have L := localBound (x (ax 0)) (x (ax 1)) (x (ax 2)) r ((K (0, sn (ρ σ) 0)).image x) ((K (1, sn (ρ σ) 1)).image x)
      ((K (2, sn (ρ σ) 2)).image x) (hU.ne_zero _) (hU.ne_zero _) (hU.ne_zero _)
      (o _ (axA 0) _ (axA 1) (axi _ _ (by decide))).2 (o _ (axA 0) _ (axA 2) (axi _ _ (by decide))).2
      (o _ (axA 1) _ (axA 2) (axi _ _ (by decide))).2 (hKx _) (hKx _) (hKx _)
    refine (StarBases.sh_mono ?_).trans (L.trans ?_)
    · intro p hp
      obtain ⟨P, hP, hpP⟩ := mem_iUnion₂.1 hp
      obtain ⟨hP, hPσ⟩ := Finset.mem_filter.1 hP
      obtain ⟨g1, g2, g3, g4⟩ := hπ P hP
      rw [g2] at hpP
      obtain ⟨k1, k2⟩ := island_same hU g1 hpP
      rw [g3] at k1
      have f := (fails_all k1).2
      have s : p ∈ sector x A r := by
        have e := congrArg Prod.snd ((g4.symm.trans (hPσ.trans h2.symm)).trans (hπ _ h1).2.2.2)
        rw [← show sector x A (π P) = sector x A r from e]; exact island_sector hU g3 hpP
      have bl : ∀ i, ∃ u ∈ (K (i, sn (ρ σ) i)).image x, StarBases.Near p u := by
        intro i
        obtain ⟨tA, hv, h5, -⟩ := hβ P i hP
        refine ⟨_, Finset.mem_image_of_mem x ?_, (k2 _ ⟨_, (Finset.mem_filter.1 tA).1, hv⟩).2 h5⟩
        rw [← same_sn P hP _ h1 (hPσ.trans h2.symm) i]; exact inK P hP i
      exact ⟨⟨f _ (axA 0), f _ (axA 1), f _ (axA 2)⟩, s _ (axA 0) _ (axA 1), s _ (axA 0) _ (axA 2), bl 0, bl 1, bl 2⟩
    · rw [ts]
      have m1 := third_mono (im (0, sn (ρ σ) 1 == sn (ρ σ) 2))
      have m2 := third_mono (im (1, sn (ρ σ) 1))
      have m3 := third_mono (im (2, sn (ρ σ) 2))
      exact add_le_add (add_le_add m1 m2) m3
  refine (Finset.sum_le_sum one).trans ?_
  have re : ∑ σ ∈ S.image κ, (third (K (0, (code σ).1 == (code σ).2)).card + third (K (1, (code σ).1)).card +
      third (K (2, (code σ).2)).card) = ∑ q ∈ (S.image κ).image code, (third (K (0, q.1 == q.2)).card + third (K (1, q.1)).card +
      third (K (2, q.2)).card) := (Finset.sum_image (f := fun q : Bool × Bool => third (K (0, q.1 == q.2)).card + third (K (1, q.1)).card +
      third (K (2, q.2)).card) inj).symm
  rw [re, ← Finset.card_image_of_injOn inj]
  refine hc (fun j => (K j).card) _ _ ?_ count cap10
  intro q hq
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨h1, h2⟩ := hρ σ hσ
  have ts := third_sign _ h1
  refine ⟨Finset.card_pos.2 ⟨β (ρ σ) 0, ?_⟩, Finset.card_pos.2 ⟨β (ρ σ) 1, inK _ h1 1⟩, Finset.card_pos.2 ⟨β (ρ σ) 2, inK _ h1 2⟩⟩
  have := inK _ h1 0
  rwa [ts] at this

/-- **All bases**: the number of pairs of disjoint bases. -/
lemma apart_sum (hd : Distinct x T) : (∑ A ∈ T, ((apart T A).card : ℝ)) ≤ (T.card : ℝ) ^ 2 + 2 * T.card - (same T).card := by
  have s1 : ((same T).card : ℝ) = ∑ A ∈ T, ∑ B ∈ T, ((A ∩ B).card : ℝ) := by
    have : (same T).card = ∑ A ∈ T, ∑ B ∈ T, (A ∩ B).card := by
      simp only [← Finset.card_sigma]
      refine Finset.card_bij (fun q _ => ⟨q.1.1, q.2.1, q.1.2⟩) ?_ ?_ ?_
      · rintro ⟨⟨A, v⟩, ⟨B, w⟩⟩ h
        simp only [same, inc, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma, Finset.mem_inter] at h ⊢
        obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := h; exact ⟨h1, h3, h2, h5 ▸ h4⟩
      · rintro ⟨⟨A, v⟩, ⟨B, w⟩⟩ h ⟨⟨A', v'⟩, ⟨B', w'⟩⟩ h' e
        simp only [same, Finset.mem_filter] at h h'
        obtain ⟨-, rfl⟩ := h; obtain ⟨-, rfl⟩ := h'
        simp only [Sigma.mk.injEq, heq_eq_eq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e; rfl
      · rintro ⟨A, B, v⟩ h
        simp only [Finset.mem_sigma, Finset.mem_inter] at h
        exact ⟨(⟨A, v⟩, ⟨B, v⟩), by simp [same, inc, h], rfl⟩
    rw [this]; push_cast; rfl
  have two : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1 := by
    intro A hA B hB hne
    by_contra hc
    obtain ⟨u, hu, v, hv, uv⟩ := Finset.one_lt_card.1 (not_le.1 hc)
    obtain ⟨u1, u2⟩ := Finset.mem_inter.1 hu
    obtain ⟨v1, v2⟩ := Finset.mem_inter.1 hv
    refine hne ?_
    have th : ∀ A ∈ T, ∀ B ∈ T, u ∈ A → v ∈ A → u ∈ B → v ∈ B → A ⊆ B := by
      intro A hA B hB u1 v1 u2 v2 z hz
      by_cases zu : z = u
      · exact zu ▸ u2
      by_cases zv : z = v
      · exact zv ▸ v2
      obtain ⟨w, hw, hwuv⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {u, v}) (t := B) (by
        rw [(hU.triples B hB).card_eq]; exact Finset.card_le_two.trans_lt (by norm_num))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwuv
      by_contra hzB
      have zw : z ≠ w := by rintro rfl; exact hzB hw
      have oA := cliques hU A hA
      have oB := cliques hU B hB
      exact no_ring hU hd ⟨A, hA, hz⟩ ⟨A, hA, u1⟩ ⟨B, hB, hw⟩ ⟨A, hA, v1⟩ zw uv (oA z hz u u1 zu).2 (oB u u2 w hw (Ne.symm hwuv.1)).2
        (oB w hw v v2 hwuv.2).2 (oA v v1 z hz (Ne.symm zv)).2
    exact (th A hA B hB u1 v1 u2 v2).antisymm (th B hB A hA u2 v2 u1 v1)
  have pt : ∀ A ∈ T, ((apart T A).card : ℝ) + ∑ B ∈ T, ((A ∩ B).card : ℝ) ≤ T.card + 2 := by
    intro A hA
    have e : ((apart T A).card : ℝ) = ∑ B ∈ T, if Disjoint A B then (1:ℝ) else 0 := by
      unfold apart; rw [Finset.card_filter]; push_cast; rfl
    rw [e, ← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ hA]
    have cA := (hU.triples A hA).card_eq
    have h1 : (if Disjoint A A then (1:ℝ) else 0) + ((A ∩ A).card : ℝ) = 3 := by
      rw [ite_eq_right (by rw [disjoint_self]; rintro h; rw [h] at cA; simp at cA), Finset.inter_self, cA]; norm_num
    have h2 : ∑ B ∈ T.erase A, ((if Disjoint A B then (1:ℝ) else 0) + ((A ∩ B).card : ℝ)) ≤ ∑ B ∈ T.erase A, (1:ℝ) := by
      refine Finset.sum_le_sum fun B hB => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hB
      by_cases h : Disjoint A B
      · rw [ite_eq_left h, Finset.disjoint_iff_inter_eq_empty.1 h]; simp
      · rw [ite_eq_right h, zero_add]; exact_mod_cast two A hA B h2 (Ne.symm h1)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hA, Nat.cast_sub (Finset.card_pos.2 ⟨A, hA⟩)] at h2
    push_cast at h2; linarith
  have := Finset.sum_le_sum pt
  rw [Finset.sum_add_distrib, ← s1, Finset.sum_const, nsmul_eq_mul] at this
  linarith

/-- **The area with one failure, paid by occupied sectors and by pairs of disjoint bases.** -/
theorem occupied_charge (hd : Distinct x T) {N : ℕ} {α β' : ℝ} (hc : Cost N α β') (hT : T.card ≤ N + 1) (hβ : 0 ≤ β') :
    sh (single x T) ≤ α * (occupied x T).ncard + β' * ((T.card : ℝ) ^ 2 + 2 * T.card - (same T).card) := by
  obtain ⟨I, κ, h1, h2, h3, -, -, -, -⟩ := summary hU
  have n2 : (occupied x T).ncard = (I.image κ).card := by rw [← h3, ncard_coe_finset]
  have memT : ∀ P ∈ I, (κ P).1 ∈ T := fun P hP => by
    obtain ⟨p, -, -, h, -⟩ := (h2 P (κ P)).2 ⟨hP, rfl⟩
    exact (fails_all h).1
  have cov : single x T ⊆ ⋃ σ ∈ I.image κ, ⋃ P ∈ I.filter (fun P => κ P = σ), P := by
    intro p hp
    have hP' : island x T p ∈ I := by rw [← Finset.mem_coe, h1]; exact ⟨p, hp, rfl⟩
    exact mem_iUnion₂.2 ⟨κ _, Finset.mem_image_of_mem κ hP', mem_iUnion₂.2 ⟨_, Finset.mem_filter.2 ⟨hP', rfl⟩, mem_island hp⟩⟩
  refine ((StarBases.sh_mono cov).trans (StarBases.sh_biUnion_le _ _)).trans ?_
  have fib : ∀ (f : Finset V × Set E → ℝ), ∑ σ ∈ I.image κ, f σ = ∑ A ∈ T, ∑ σ ∈ (I.filter fun P => (κ P).1 = A).image κ, f σ := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := T) (s := I.image κ) (f := f) (fun σ hσ => by
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hσ; exact memT P hP)]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext σ; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨P, hP, rfl⟩, h⟩; exact ⟨P, ⟨hP, h⟩, rfl⟩
    · rintro ⟨P, ⟨hP, h⟩, rfl⟩; exact ⟨⟨P, hP, rfl⟩, h⟩
  rw [fib]
  have each : ∀ A ∈ T, ∑ σ ∈ (I.filter fun P => (κ P).1 = A).image κ, sh (⋃ P ∈ I.filter (fun P => κ P = σ), P) ≤
      α * ((I.filter fun P => (κ P).1 = A).image κ).card + β' * (apart T A).card := by
    intro A hA
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun σ hσ => ?_)) (base_charge hU hd hc hT hA (I.filter fun P => (κ P).1 = A) κ
      fun P hP => by obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hP; exact ⟨(h2 P (κ P)).2 ⟨h4, rfl⟩, h5⟩)
    obtain ⟨P0, hP0, rfl⟩ := Finset.mem_image.1 hσ
    have : I.filter (fun P => κ P = κ P0) = (I.filter fun P => (κ P).1 = A).filter fun P => κ P = κ P0 := by
      ext P; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, by rw [h.2]; exact (Finset.mem_filter.1 hP0).2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [this]
  refine (Finset.sum_le_sum each).trans ?_
  have c := fib fun _ => (1:ℝ)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at c
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← c, n2]
  have := mul_le_mul_of_nonneg_left (apart_sum hU hd) hβ
  linarith

/-- The area with one failure and the number of islands. -/
theorem island_charge : sh (single x T) ≤ (islands x T).ncard * F 1 ∧
    (¬AllApart x T → 2 ≤ (islands x T).ncard ∧ sh (single x T) ≤ ((islands x T).ncard - 2) * F 1 + F 2) := by
  obtain ⟨I, κ, h1, h2, h3, -, -, -, h7⟩ := summary hU
  have n1 : (islands x T).ncard = I.card := by rw [← h1, ncard_coe_finset]
  have cov : single x T ⊆ ⋃ σ ∈ I.image κ, ⋃ P ∈ I.filter (fun P => κ P = σ), P := by
    intro p hp
    have hP' : island x T p ∈ I := by rw [← Finset.mem_coe, h1]; exact ⟨p, hp, rfl⟩
    exact mem_iUnion₂.2 ⟨κ _, Finset.mem_image_of_mem κ hP', mem_iUnion₂.2 ⟨_, Finset.mem_filter.2 ⟨hP', rfl⟩, mem_island hp⟩⟩
  have h5 : sh (single x T) ≤ ∑ σ ∈ I.image κ, F (I.filter fun P => κ P = σ).card :=
    ((StarBases.sh_mono cov).trans (StarBases.sh_biUnion_le _ _)).trans (Finset.sum_le_sum fun σ _ =>
      (sector_bound hU (I.filter fun P => κ P = σ) (σ := σ) fun P hP => (h2 P σ).2 (Finset.mem_filter.1 hP)).1)
  have h7' : ∑ σ ∈ I.image κ, ((I.filter fun P => κ P = σ).card : ℝ) = I.card := by exact_mod_cast h7
  rw [n1]
  refine ⟨h5.trans ((Finset.sum_le_sum fun σ _ => F_le_mul _).trans (le_of_eq (by rw [← Finset.sum_mul, h7']))), fun h => ?_⟩
  unfold AllApart at h
  push Not at h
  obtain ⟨P, Q, σ, hP, hQ, hne⟩ := h
  rw [h2] at hP hQ
  have two : 2 ≤ (I.filter fun P => κ P = σ).card := by
    rw [← Finset.card_pair hne]
    exact Finset.card_le_card (by
      intro R hR
      rcases Finset.mem_insert.1 hR with rfl | hR
      · exact Finset.mem_filter.2 hP
      · rw [Finset.mem_singleton.1 hR]; exact Finset.mem_filter.2 hQ)
  have m : σ ∈ I.image κ := by rw [← hP.2]; exact Finset.mem_image_of_mem κ hP.1
  refine ⟨two.trans (Finset.card_le_card (Finset.filter_subset _ _)), h5.trans ?_⟩
  rw [← Finset.add_sum_erase _ _ m] at h7' ⊢
  have s1 := Finset.sum_le_sum fun τ (_ : τ ∈ (I.image κ).erase σ) => F_le_mul (I.filter fun P => κ P = τ).card
  rw [← Finset.sum_mul] at s1
  have s2 := F_tangent (I.filter fun P => κ P = σ).card 1
  have s3 := F_le_mul 2
  have two' : (2:ℝ) ≤ (I.filter fun P => κ P = σ).card := by exact_mod_cast two
  push_cast at s2 s3
  rw [← h7']
  nlinarith [mul_nonneg (sub_nonneg.2 two') (sub_nonneg.2 s3)]

end

end OverlapIslands
