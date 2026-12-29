import OneMistake.Main

/-!
# Repair rules: Theorems 1 to 7 of `outside/RECIPE/PROOF.md`, section 2 and 3

`G` a graph (finite or not), `T` a finite list of bases, no colouring.  `D` is any set without a
right angle; in a system `D` = the rays within 45 degrees of a direction (`ks_star`).
A rule gives each failing base a charge; every theorem says that the charges add up to at least 1.
Definitions: `Statement.lean`.  Proofs of the common parts come first.
-/

open scoped InnerProductSpace symmDiff
open Classical TriangleRules

namespace OneMistake

variable {V : Type*} {G : SimpleGraph V} {T : Finset (Finset V)} {D : Set V}

/-! ### Tools -/

theorem one_le_of_one {F : Finset (Finset V)} {φ : Finset V → ℝ} (h0 : ∀ t ∈ F, 0 ≤ φ t)
    {t : Finset V} (ht : t ∈ F) (h : 1 ≤ φ t) : 1 ≤ ∑ t ∈ F, φ t :=
  h.trans (Finset.single_le_sum h0 ht)

theorem one_le_of_two {F : Finset (Finset V)} {φ : Finset V → ℝ} (h0 : ∀ t ∈ F, 0 ≤ φ t)
    {t t' : Finset V} (ht : t ∈ F) (ht' : t' ∈ F) (hne : t ≠ t') (h : 1 ≤ φ t + φ t') :
    1 ≤ ∑ t ∈ F, φ t := by
  have h1 : ({t, t'} : Finset (Finset V)) ⊆ F := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ht
    · rwa [Finset.mem_singleton.1 hs]
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg h1 fun s hs _ => h0 s hs
  rw [Finset.sum_pair hne] at h2
  exact h.trans h2

/-- **Common form of Theorems 5 and 6 and of chains with a coin** (generalisation).  `P` is a set of
rays that contains all free ones, and `found t` says that some search has found a repair of `t` that
only adds rays of `P`, each of them in `t` or in a base that `D` meets.  Charge 1 if no repair is found, 0 if
a repair is found and `t` has a free member without an opponent in `P`, 1/2 otherwise. -/
theorem repair_and_coin (h : GraphUncolourable G T) (hD : Indep G D) {P : Set V}
    (hP : ∀ v, Free G D v → v ∈ P) (found : Finset V → Prop)
    (hf : ∀ t ∈ failing T D, found t → ∃ R Z, IsRepair G T D t R Z ∧ Z ⊆ P ∧
      ∀ z ∈ Z, z ∈ t ∨ ∃ s ∈ T, z ∈ s ∧ ∃ v ∈ s, v ∈ D) :
    1 ≤ ∑ t ∈ failing T D, if ¬found t then (1 : ℝ) else
      if ∃ a ∈ t, Free G D a ∧ ¬HasOpponent G T P t a then 0 else 1 / 2 := by
  set φ : Finset V → ℝ := fun t => if ¬found t then (1 : ℝ) else
      if ∃ a ∈ t, Free G D a ∧ ¬HasOpponent G T P t a then 0 else 1 / 2
  have h0 : ∀ t ∈ failing T D, 0 ≤ φ t := by
    intro t _; simp only [φ]; split_ifs <;> norm_num
  by_cases hall : ∀ t ∈ failing T D, found t
  swap
  · push Not at hall
    obtain ⟨t, ht, hn⟩ := hall
    exact one_le_of_one h0 ht (by simp [hn])
  let good : Finset V → Prop := fun t => ∃ a ∈ t, Free G D a ∧ ¬HasOpponent G T P t a
  have half : ∀ t ∈ failing T D, ¬good t → φ t = 1 / 2 := by
    intro t ht hg
    have : ¬∃ a ∈ t, Free G D a ∧ ¬HasOpponent G T P t a := hg
    simp only [φ, hall t ht, not_true, ite_false, this]
  -- one special base `t₀`; all others are good, or we are done
  obtain ⟨t₀, ht₀, hrest⟩ | h2 : (∃ t₀ ∈ failing T D, ∀ t ∈ failing T D, t ≠ t₀ → good t) ∨
      ∃ t ∈ failing T D, ∃ t' ∈ failing T D, t ≠ t' ∧ ¬good t ∧ ¬good t' := by
    by_cases hg : ∃ t ∈ failing T D, ¬good t
    · obtain ⟨t₀, ht₀, hb⟩ := hg
      by_cases hr : ∀ t ∈ failing T D, t ≠ t₀ → good t
      · exact Or.inl ⟨t₀, ht₀, hr⟩
      · push Not at hr
        obtain ⟨t, ht, hne, hb'⟩ := hr
        exact Or.inr ⟨t, ht, t₀, ht₀, hne, hb', hb⟩
    · push Not at hg
      obtain ⟨t₀, ht₀⟩ := failing_nonempty h hD
      exact Or.inl ⟨t₀, ht₀, fun t ht _ => hg t ht⟩
  swap
  · obtain ⟨t, ht, t', ht', hne, b, b'⟩ := h2
    exact one_le_of_two h0 ht ht' hne (by
      have e : φ t + φ t' = 1 := by rw [half t ht b, half t' ht' b']; norm_num
      exact e.ge)
  exfalso
  obtain ⟨R, Z, hR, hZP, hZ⟩ := hf t₀ ht₀ (hall t₀ ht₀)
  -- no added ray is joined to a selected one
  have sep : ∀ t ∈ failing T D, ∀ a ∈ t, ¬HasOpponent G T P t a → ∀ z ∈ P,
      (z ∈ t → InSecond T t z) → ¬G.Adj a z := by
    intro t ht a _ hno z hz hzt e
    by_cases hin : z ∈ t
    · exact hno ⟨z, hz, e, Or.inr (hzt hin)⟩
    · exact hno ⟨z, hz, e, Or.inl hin⟩
  choose sel hsel using hrest
  let S : Set V := {a | ∃ t ht hne, a = sel t ht hne}
  have SZ : ∀ a ∈ S, ∀ z ∈ Z, ¬G.Adj a z := by
    rintro a ⟨t, ht, hne, rfl⟩ z hz
    obtain ⟨hat, -, hno⟩ := hsel t ht hne
    refine sep t ht _ hat hno z (hZP hz) fun _ => ?_
    rcases hZ z hz with h1 | ⟨s, hs, hzs, v, hv, hvD⟩
    · exact ⟨t₀, (mem_failing.1 ht₀).1, hne.symm, h1⟩
    · exact ⟨s, hs, fun e => (mem_failing.1 ht).2 v (e ▸ hv) hvD, hzs⟩
  have SS : ∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b := by
    rintro a ⟨t, ht, hne, rfl⟩ b ⟨t', ht', hne', rfl⟩ e
    obtain ⟨hat, -, hno⟩ := hsel t ht hne
    obtain ⟨hbt, hb, -⟩ := hsel t' ht' hne'
    by_cases htt : t' = t
    · subst htt; exact G.loopless.irrefl _ e
    · exact sep t ht _ hat hno _ (hP _ hb) (fun _ => ⟨t', (mem_failing.1 ht').1, htt, hbt⟩) e
  have SD : ∀ a ∈ S, ∀ y ∈ D, ¬G.Adj a y := by
    rintro a ⟨t, ht, hne, rfl⟩ y hy
    exact (hsel t ht hne).2.1.2 y hy
  obtain ⟨t, ht, hm⟩ := h (((D \ R) ∪ Z) ∪ S) (by
    rintro v (hv | hv) w (hw | hw) e
    · exact hR.indep v hv w hw e
    · rcases hv with hv | hv
      · exact SD w hw v hv.1 e.symm
      · exact SZ w hw v hv e.symm
    · rcases hw with hw | hw
      · exact SD v hv w hw.1 e
      · exact SZ v hv w hw e
    · exact SS v hv w hw e)
  by_cases hmt : ∃ v ∈ t, v ∈ D
  · obtain ⟨v, hv, hvD⟩ := hR.keeps t ht hmt
    exact hm v hv (Or.inl hvD)
  · push Not at hmt
    have htf := mem_failing.2 ⟨ht, hmt⟩
    by_cases hne : t = t₀
    · subst hne
      obtain ⟨v, hv, hvD⟩ := hR.meets
      exact hm v hv (Or.inl hvD)
    · exact hm _ (hsel t htf hne).1 (Or.inr ⟨t, htf, hne, rfl⟩)

/-- One failing base with a repair is impossible. -/
theorem no_single_repair (h : GraphUncolourable G T) {t : Finset V}
    (hu : ∀ t' ∈ failing T D, t' = t) {R Z : Set V} (hR : IsRepair G T D t R Z) : False := by
  obtain ⟨s, hs, hm⟩ := h _ hR.indep
  by_cases hms : ∃ v ∈ s, v ∈ D
  · obtain ⟨v, hv, hvD⟩ := hR.keeps s hs hms
    exact hm v hv hvD
  · push Not at hms
    obtain ⟨v, hv, hvD⟩ := hR.meets
    exact hm v (hu s (mem_failing.2 ⟨hs, hms⟩) ▸ hv) hvD

theorem repair_of_free (hD : Indep G D) {t : Finset V} {a : V} (ha : a ∈ t) (hf : Free G D a) :
    IsRepair G T D t ∅ {a} where
  out := Set.empty_subset _
  new := by rintro z rfl; exact hf.1
  indep := by
    rw [Set.sdiff_empty]
    exact indep_union hD (by rintro v rfl; exact hf) (by rintro v rfl w rfl; exact G.loopless.irrefl _)
  meets := ⟨a, ha, Or.inr rfl⟩
  keeps := fun s _ ⟨v, hv, hvD⟩ => ⟨v, hv, Or.inl ⟨hvD, id⟩⟩

theorem IsSwapChain.sub {t : Finset V} {k : ℕ} {S : ℕ → Set V} (hS : IsSwapChain G T D t k S) {i : ℕ} :
    ∀ d, i + d ≤ k → S i ⊆ S (i + d)
  | 0, _ => subset_rfl
  | d + 1, h => (IsSwapChain.sub hS d (by omega)).trans (hS.mono (i + d) (by omega))

theorem IsSwapChain.sub_last {t : Finset V} {k : ℕ} {S : ℕ → Set V} (hS : IsSwapChain G T D t k S)
    {i : ℕ} (hi : i ≤ k) : S i ⊆ S k := by
  have := hS.sub (i := i) (k - i) (by omega)
  rwa [Nat.add_sub_cancel' hi] at this

/-- A chain of swaps is a repair: the rays joined to a new 1 give up theirs. -/
theorem chain_repair (hD : Indep G D) {t : Finset V} {k : ℕ} {S : ℕ → Set V}
    (hS : IsSwapChain G T D t k S) :
    IsRepair G T D t {y | y ∈ D ∧ ∃ z ∈ S k, G.Adj z y} (S k) where
  out := fun _ h => h.1
  new := hS.new
  indep := by
    rintro v (hv | hv) w (hw | hw) e
    · exact hD v hv.1 w hw.1 e
    · exact hv.2 ⟨hv.1, w, hw, e.symm⟩
    · exact hw.2 ⟨hw.1, v, hv, e⟩
    · exact hS.indep v hv w hw e
  meets := by
    obtain ⟨a, ha, h0⟩ := hS.start
    exact ⟨a, ha, Or.inr (hS.sub_last (Nat.zero_le k) (by rw [h0]; rfl))⟩
  keeps := by
    rintro s hs ⟨v, hv, hvD⟩
    by_cases hR : ∃ z ∈ S k, G.Adj z v
    · obtain ⟨z, hz, e⟩ := hR
      obtain ⟨i, hi, z', hz', e'⟩ := hS.stop z hz v hvD e
      obtain ⟨w, hw, hwS⟩ := hS.refill i hi z' hz' v hvD e' s hs hv
      exact ⟨w, hw, Or.inr (hS.sub_last hi hwS)⟩
    · exact ⟨v, hv, Or.inl ⟨hvD, fun h => hR h.2⟩⟩

/-- Every ray a chain adds lies in `t` or in a base that `D` meets. -/
theorem chain_added {t : Finset V} {k : ℕ} {S : ℕ → Set V} (hS : IsSwapChain G T D t k S) :
    ∀ i ≤ k, ∀ z ∈ S i, z ∈ t ∨ ∃ s ∈ T, z ∈ s ∧ ∃ v ∈ s, v ∈ D := by
  intro i
  induction i with
  | zero =>
    intro _ z hz
    obtain ⟨a, ha, h0⟩ := hS.start
    rw [h0] at hz
    exact Or.inl (hz ▸ ha)
  | succ i ih =>
    intro hi z hz
    rcases hS.reason i hi z hz with h | ⟨-, -, y, hy, -, s, hs, hys, hzs⟩
    · exact ih (by omega) z h
    · exact Or.inr ⟨s, hs, hzs, y, hys, hy⟩

/-- Two members of a base have no common neighbour outside it, if there is no ring of four. -/
theorem closed_of_noRing (hr : NoRing G) {s : Finset V} (hs : G.IsNClique 3 s) {y z a : V}
    (hy : y ∈ s) (hz : z ∈ s) (hyz : y ≠ z) (ay : G.Adj a y) (az : G.Adj a z) : a ∈ s := by
  by_contra ha
  have : ∃ w ∈ s, w ≠ y ∧ w ≠ z := by
    have h1 : 0 < ((s.erase y).erase z).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hyz.symm, hz⟩), Finset.card_erase_of_mem hy,
        hs.card_eq]
      norm_num
    obtain ⟨w, hw⟩ := Finset.card_pos.1 h1
    simp only [Finset.mem_erase] at hw
    exact ⟨w, hw.2.2, hw.2.1, hw.1⟩
  obtain ⟨w, hw, wy, wz⟩ := this
  exact hr a y w z (by rintro rfl; exact ha hw) hyz ay (hs.isClique hy hw wy.symm)
    (hs.isClique hw hz wz) az.symm

/-- **The swap of Theorem 3 is a chain of one swap**; the added rays are joined to at most one
member of `D`. -/
theorem chain_of_repairable (hr : NoRing G) (h3 : ∀ t ∈ T, G.IsNClique 3 t) {t : Finset V}
    (h : Repairable G T D t) (hD : Indep G D) :
    ∃ S, IsSwapChain G T D t 1 S ∧ S 1 ⊆ AtMostOne G D := by
  rcases h with ⟨a, ha, hf⟩ | ⟨a, y, ha, hy, ay, hu, hz⟩
  · refine ⟨fun _ => {a}, ⟨⟨a, ha, rfl⟩, fun _ _ => subset_rfl, by rintro z rfl; exact hf.1,
      by rintro v rfl w rfl; exact G.loopless.irrefl _, ?_, fun _ _ v hv => Or.inl hv, ?_⟩, ?_⟩
    · rintro i - z rfl y hy e; exact absurd e (hf.2 y hy)
    · rintro z rfl y hy e; exact absurd e (hf.2 y hy)
    · rintro v rfl; exact ⟨hf.1, fun y hy _ _ e _ => absurd e (hf.2 y hy)⟩
  · choose z hzs hzy hzu using hz
    let Z : Set V := {v | ∃ s hs hys has, v = z s hs hys has}
    have notD : ∀ v, G.Adj v y → v ∉ D := fun v e hv => hD v hv y hy e
    -- every added ray has `y` as its only neighbour in `D`
    have only : ∀ v ∈ insert a Z, G.Adj v y ∧ ∀ y' ∈ D, G.Adj v y' → y' = y := by
      rintro v (rfl | ⟨s, hs, hys, has, rfl⟩)
      · exact ⟨ay, hu⟩
      · exact ⟨hzy s hs hys has, hzu s hs hys has⟩
    have aZ : ∀ v ∈ Z, ¬G.Adj a v := by
      rintro v ⟨s, hs, hys, has, rfl⟩ e
      exact has (closed_of_noRing hr (h3 s hs) hys (hzs s hs hys has) (hzy s hs hys has).ne' ay e)
    have ZZ : ∀ v ∈ Z, ∀ w ∈ Z, ¬G.Adj v w := by
      rintro v ⟨s, hs, hys, has, rfl⟩ w ⟨s', hs', hys', has', rfl⟩ e
      have m1 := closed_of_noRing hr (h3 s hs) hys (hzs s hs hys has) (hzy s hs hys has).ne'
        (hzy s' hs' hys' has') e.symm
      have key : s' ⊆ s := by
        intro w hw
        by_cases h1 : w = y
        · rwa [h1]
        by_cases h2 : w = z s' hs' hys' has'
        · rwa [h2]
        exact closed_of_noRing hr (h3 s hs) hys m1 (hzy s' hs' hys' has').ne'
          ((h3 s' hs').isClique hw hys' h1) ((h3 s' hs').isClique hw (hzs s' hs' hys' has') h2)
      have : s' = s := Finset.eq_of_subset_of_card_le key
        (by rw [(h3 s hs).card_eq, (h3 s' hs').card_eq])
      subst this
      exact G.loopless.irrefl _ e
    refine ⟨fun i => if i = 0 then {a} else insert a Z, ⟨⟨a, ha, by simp⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp
    · intro v hv
      exact notD v (only v (by simpa using hv)).1
    · simp only [one_ne_zero, ite_false]
      rintro v (rfl | hv) w (rfl | hw) e
      · exact G.loopless.irrefl _ e
      · exact aZ w hw e
      · exact aZ v hv e.symm
      · exact ZZ v hv w hw e
    · intro i hi v hv y' hy' e s hs hys
      obtain rfl : i = 0 := by omega
      obtain rfl : v = a := by simpa using hv
      obtain rfl := hu y' hy' e
      by_cases has : v ∈ s
      · exact ⟨v, has, by simp⟩
      · refine ⟨_, hzs s hs hys has, ?_⟩
        simp only [zero_add, one_ne_zero, ite_false]
        exact Or.inr ⟨s, hs, hys, has, rfl⟩
    · intro i hi v hv
      obtain rfl : i = 0 := by omega
      simp only [zero_add, one_ne_zero, ite_false, ite_true] at hv ⊢
      rcases hv with rfl | ⟨s, hs, hys, has, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, rfl, y, hy, ay, s, hs, hys, hzs s hs hys has⟩
    · intro v hv y' hy' e
      obtain rfl := (only v (by simpa using hv)).2 y' hy' e
      exact ⟨0, one_pos, a, by simp, ay⟩
    · intro v hv
      obtain ⟨h1, h2⟩ := only v (by simpa using hv)
      exact ⟨notD v h1, fun y1 hy1 y2 hy2 e1 e2 => (h2 y1 hy1 e1).trans (h2 y2 hy2 e2).symm⟩

/-! ### Theorems 1 and 4: the greedy order -/

/-- The greedy choice from a finite list `F`: in the order of decreasing `key`, take a vertex if no
earlier one is joined to it. -/
theorem greedy_choice (G : SimpleGraph V) (key : V → ℝ) (F : Finset V) :
    ∃ M ⊆ F, Indep G (M : Set V) ∧ ∀ a ∈ F, a ∉ M → ∃ y ∈ M, G.Adj a y ∧ key a ≤ key y := by
  induction F using Finset.induction_on_min_value key with
  | empty => exact ⟨∅, subset_rfl, by simp [Indep], by simp⟩
  | insert a F ha hmin ih =>
    obtain ⟨M, h1, h2, h3⟩ := ih
    by_cases hb : ∃ y ∈ M, G.Adj a y
    · obtain ⟨y, hy, e⟩ := hb
      refine ⟨M, h1.trans (Finset.subset_insert _ _), h2, fun b hb hbM => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact ⟨y, hy, e, hmin y (h1 hy)⟩
      · exact h3 b hb hbM
    · push Not at hb
      refine ⟨insert a M, Finset.insert_subset_insert _ h1, ?_, fun b hb hbM => ?_⟩
      · intro v hv w hw e
        rw [Finset.coe_insert] at hv hw
        rcases hv with rfl | hv <;> rcases hw with rfl | hw
        · exact G.loopless.irrefl _ e
        · exact hb w hw e
        · exact hb v hv e.symm
        · exact h2 v hv w hw e
      · rw [Finset.mem_insert, not_or] at hbM
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact absurd rfl hbM.1
        · obtain ⟨y, hy, e⟩ := h3 b hb hbM.2
          exact ⟨y, Finset.mem_insert_of_mem hy, e⟩

/-- **Theorem 4** (sharper form of Theorem 1).  `D` has no right angle, `key` is any function.  Some
failing base `t` has for each of its rays `a` a neighbour `y` outside `t` that is in `D`, or is free,
comes no later than `a` in the greedy order (`key a ≤ key y`) and lies in a base. -/
theorem greedy_free (h : GraphUncolourable G T) (hD : Indep G D) (key : V → ℝ) :
    ∃ t ∈ failing T D, ∀ a ∈ t, ∃ y ∉ t, G.Adj a y ∧
      (y ∈ D ∨ (Free G D y ∧ key a ≤ key y ∧ ∃ s ∈ T, y ∈ s)) := by
  obtain ⟨M, h1, h2, h3⟩ := greedy_choice G key ((T.biUnion id).filter fun v => Free G D v)
  have hMf : ∀ v ∈ (M : Set V), Free G D v := fun v hv => (Finset.mem_filter.1 (h1 hv)).2
  obtain ⟨t, ht, hm⟩ := h _ (indep_union hD hMf h2)
  refine ⟨t, mem_failing.2 ⟨ht, fun v hv hvD => hm v hv (Or.inl hvD)⟩, fun a ha => ?_⟩
  by_cases hf : Free G D a
  · have haF : a ∈ (T.biUnion id).filter fun v => Free G D v :=
      Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t, ht, ha⟩, hf⟩
    obtain ⟨y, hy, e, hk⟩ := h3 a haF fun haM => hm a ha (Or.inr haM)
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 (h1 hy)
    obtain ⟨s, hs, hys⟩ := Finset.mem_biUnion.1 hy1
    exact ⟨y, fun hyt => hm y hyt (Or.inr hy), e, Or.inr ⟨hy2, hk, s, hs, hys⟩⟩
  · unfold Free at hf
    push Not at hf
    obtain ⟨y, hy, e⟩ := hf fun haD => hm a ha (Or.inl haD)
    exact ⟨y, fun hyt => hm y hyt (Or.inl hy), e, Or.inl hy⟩

/-- **Theorem 1** (greedy, any order), as a sum of charges: charge 1 to every failing base in which each
ray `a` has a neighbour `y` outside the base with `y ∈ D` or `key a ≤ key y`, and 0 to the others. -/
theorem greedy_sum (h : GraphUncolourable G T) (hD : Indep G D) (key : V → ℝ) :
    1 ≤ ∑ t ∈ failing T D,
      if ∀ a ∈ t, ∃ y ∉ t, G.Adj a y ∧ (y ∈ D ∨ key a ≤ key y) then (1 : ℝ) else 0 := by
  obtain ⟨t, ht, hg⟩ := greedy_free h hD key
  refine one_le_of_one (fun t _ => by split_ifs <;> norm_num) ht (le_of_eq ?_)
  rw [ite_eq_left]
  intro a ha
  obtain ⟨y, hy, e, hc⟩ := hg a ha
  exact ⟨y, hy, e, hc.imp id fun k => k.2.1⟩

/-! ### Theorem 2: select and split -/

/-- **Theorem 2** (select and split).  Every failing base `t` with a free ray selects one,
`sel t`, by any rule.  `α u v ≥ 0` with `α u v + α v u ≥ 1` for joined `u`, `v` (in the text a function of
their squared cosines).  `φ t` is at least 1 if all rays of `t` are blocked, and at least `α (sel t) y`
for every opponent `y` of `sel t`: a neighbour outside `t`, or a free one that lies in a second base.  Then
the charges add up to at least 1.  (The text takes the least such `φ`.) -/
theorem select_and_split (h : GraphUncolourable G T) (hD : Indep G D) (sel : Finset V → V)
    (hsel : ∀ t ∈ failing T D, ¬AllBlocked G D t → sel t ∈ t ∧ Free G D (sel t)) (α : V → V → ℝ)
    (hα : ∀ u v, G.Adj u v → 1 ≤ α u v + α v u) (φ : Finset V → ℝ) (h0 : ∀ t ∈ failing T D, 0 ≤ φ t)
    (h1 : ∀ t ∈ failing T D, AllBlocked G D t → 1 ≤ φ t)
    (h2 : ∀ t ∈ failing T D, ¬AllBlocked G D t → ∀ y, G.Adj (sel t) y →
      (y ∉ t ∨ (Free G D y ∧ InSecond T t y)) → α (sel t) y ≤ φ t) :
    1 ≤ ∑ t ∈ failing T D, φ t := by
  by_cases hb : ∃ t ∈ failing T D, AllBlocked G D t
  · obtain ⟨t, ht, hb⟩ := hb
    exact one_le_of_one h0 ht (h1 t ht hb)
  push Not at hb
  let S : Set V := {a | ∃ t ∈ failing T D, a = sel t}
  have hS : ¬Indep G S := by
    intro hS
    obtain ⟨t, ht, hm⟩ := h (D ∪ S) (indep_union hD
      (by rintro v ⟨t, ht, rfl⟩; exact (hsel t ht (hb t ht)).2) hS)
    have htf := mem_failing.2 ⟨ht, fun v hv hvD => hm v hv (Or.inl hvD)⟩
    exact hm _ (hsel t htf (hb t htf)).1 (Or.inr ⟨t, htf, rfl⟩)
  unfold Indep at hS
  push Not at hS
  obtain ⟨_, ⟨t, ht, rfl⟩, _, ⟨t', ht', rfl⟩, e⟩ := hS
  have hne : t ≠ t' := by rintro rfl; exact G.loopless.irrefl _ e
  have op : ∀ s ∈ failing T D, ∀ s' ∈ failing T D, s ≠ s' → G.Adj (sel s) (sel s') →
      α (sel s) (sel s') ≤ φ s := by
    intro s hs s' hs' hss e
    obtain ⟨m1, m2⟩ := hsel s' hs' (hb s' hs')
    refine h2 s hs (hb s hs) _ e ?_
    by_cases hin : sel s' ∈ s
    · exact Or.inr ⟨m2, s', (mem_failing.1 hs').1, hss.symm, m1⟩
    · exact Or.inl hin
  exact one_le_of_two h0 ht ht' hne
    ((hα _ _ e).trans (add_le_add (op t ht t' ht' hne e) (op t' ht' t ht hne.symm e.symm)))

/-! ### The coin; Theorems 3, 5, 6, 7 -/

/-- **Theorem 7** (any search for repairs).  `found t D` implies that a repair of `t` exists.  Charge 1/2
if a repair is found, 1 if not. -/
theorem repair_star (h : GraphUncolourable G T) (found : Finset V → Set V → Prop)
    (hf : ∀ D, Indep G D → ∀ t ∈ failing T D, found t D → ∃ R Z, IsRepair G T D t R Z) :
    Star G T fun t D => if found t D then 1 / 2 else 1 := by
  refine ⟨fun t D => by dsimp only; split_ifs <;> norm_num, fun D hD => ?_⟩
  have h0 : ∀ t ∈ failing T D, (0 : ℝ) ≤ if found t D then 1 / 2 else 1 := fun t _ => by
    split_ifs <;> norm_num
  have hh : ∀ t, (1 / 2 : ℝ) ≤ if found t D then 1 / 2 else 1 := fun t => by split_ifs <;> norm_num
  obtain ⟨t, ht⟩ := failing_nonempty h hD
  by_cases hu : ∀ t' ∈ failing T D, t' = t
  · by_cases hft : found t D
    · obtain ⟨R, Z, hR⟩ := hf D hD t ht hft
      exact (no_single_repair h hu hR).elim
    · exact one_le_of_one h0 ht (by simp [hft])
  · push Not at hu
    obtain ⟨t', ht', hne⟩ := hu
    exact one_le_of_two h0 ht' ht hne (by linarith [hh t, hh t'])

/-- **The coin** (Theorem 2 with `α = 1/2`, Theorem 7 with no swaps): charge 1 if all rays of the base are
blocked, else 1/2. -/
theorem coin_star (h : GraphUncolourable G T) :
    Star G T fun t D => if AllBlocked G D t then 1 else 1 / 2 := by
  have := repair_star h (fun t D => ¬AllBlocked G D t) fun D hD t _ hb => by
    unfold AllBlocked at hb
    push Not at hb
    obtain ⟨a, ha, hf⟩ := hb
    exact ⟨∅, {a}, repair_of_free hD ha hf⟩
  refine ⟨fun t D => by dsimp only; split_ifs <;> norm_num, fun D hD => (this.2 D hD).trans (le_of_eq ?_)⟩
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hb : AllBlocked G D t <;> simp [hb]

/-- For a failing base, "all blocked" can be read off from the neighbours of the base outside it: the
coin is a weight in the narrow sense of `notebook/33`, section 4. -/
theorem allBlocked_local {D D' : Set V} {t : Finset V} (ht : ∀ v ∈ t, v ∉ D) (ht' : ∀ v ∈ t, v ∉ D')
    (he : ∀ y ∉ t, (∃ a ∈ t, G.Adj a y) → (y ∈ D ↔ y ∈ D')) : AllBlocked G D t ↔ AllBlocked G D' t := by
  refine forall₂_congr fun a ha => not_congr ?_
  have key : ∀ y, G.Adj a y → (y ∈ D ↔ y ∈ D') := by
    intro y e
    by_cases hy : y ∈ t
    · exact iff_of_false (ht y hy) (ht' y hy)
    · exact he y hy ⟨a, ha, e⟩
  exact and_congr (iff_of_true (ht a ha) (ht' a ha))
    ⟨fun h y hy e => h y ((key y e).2 hy) e, fun h y hy e => h y ((key y e).1 hy) e⟩

/-- **Theorem 5** (coin at depth two).  A free ray is exposed if it has an opponent that is free.
Charge 1 if all rays are blocked, 0 if some free ray is not exposed, 1/2 if all free rays are exposed. -/
theorem coin_two_star (h : GraphUncolourable G T) :
    Star G T fun t D => if AllBlocked G D t then 1 else
      if ∃ a ∈ t, Free G D a ∧ ¬HasOpponent G T {v | Free G D v} t a then 0 else 1 / 2 := by
  refine ⟨fun t D => by dsimp only; split_ifs <;> norm_num, fun D hD => ?_⟩
  have := repair_and_coin h hD (P := {v | Free G D v}) (fun _ hv => hv) (fun t => ¬AllBlocked G D t)
    fun t _ hb => by
      unfold AllBlocked at hb
      push Not at hb
      obtain ⟨a, ha, hf⟩ := hb
      exact ⟨∅, {a}, repair_of_free hD ha hf, by rintro z rfl; exact hf,
        by rintro z rfl; exact Or.inl ha⟩
  simpa only [not_not] using this

/-- **Theorem 6** (swap and coin together).  No ring of four; bases are triangles.  Charge 1 if `t` is stuck,
0 if `t` has a free ray without an opponent among the rays outside `D` with at most one neighbour in `D`,
1/2 otherwise. -/
theorem swap_and_coin_star (h : GraphUncolourable G T) (hr : NoRing G)
    (h3 : ∀ t ∈ T, G.IsNClique 3 t) :
    Star G T fun t D => if ¬Repairable G T D t then 1 else
      if ∃ a ∈ t, Free G D a ∧ ¬HasOpponent G T (AtMostOne G D) t a then 0 else 1 / 2 := by
  refine ⟨fun t D => by dsimp only; split_ifs <;> norm_num, fun D hD => ?_⟩
  refine repair_and_coin h hD (P := AtMostOne G D)
    (fun v hv => ⟨hv.1, fun y hy _ _ e _ => absurd e (hv.2 y hy)⟩) (fun t => Repairable G T D t) ?_
  intro t ht hrep
  obtain ⟨S, hS, hS'⟩ := chain_of_repairable hr h3 hrep hD
  exact ⟨_, S 1, chain_repair hD hS, hS', chain_added hS 1 le_rfl⟩

/-- **Theorem 3** (one swap).  No ring of four; bases are triangles.  Charge 1/2 if `t` is repairable, 1 if it is
stuck. -/
theorem swap_star (h : GraphUncolourable G T) (hr : NoRing G) (h3 : ∀ t ∈ T, G.IsNClique 3 t) :
    Star G T fun t D => if Repairable G T D t then 1 / 2 else 1 :=
  repair_star h (fun t D => Repairable G T D t) fun D hD t ht hrep => by
    obtain ⟨S, hS, -⟩ := chain_of_repairable hr h3 hrep hD
    exact ⟨_, _, chain_repair hD hS⟩

/-- Consequence of Theorem 3: at every `D` the failing and the stuck bases, counted together, are at least
two.  (Averaged over directions: the areas where a base is stuck add up to at least `2 - g T`.) -/
theorem failing_add_stuck (h : GraphUncolourable G T) (hr : NoRing G) (h3 : ∀ t ∈ T, G.IsNClique 3 t)
    (hD : Indep G D) :
    2 ≤ (failing T D).card + {t ∈ failing T D | ¬Repairable G T D t}.card := by
  have h1 := (swap_star h hr h3).2 D hD
  have e : ∀ t, (if Repairable G T D t then (1 / 2 : ℝ) else 1) =
      1 / 2 + (if ¬Repairable G T D t then 1 else 0) / 2 := by
    intro t; split_ifs <;> norm_num
  simp only [e] at h1
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_div, Finset.sum_boole, nsmul_eq_mul] at h1
  have h2 : (2 : ℝ) ≤ (failing T D).card + {t ∈ failing T D | ¬Repairable G T D t}.card := by
    linarith
  exact_mod_cast h2

/-! ### Chains of `k` swaps -/

/-- **Rule K_k**: charge 1/2 if some chain of `k` swaps repairs `t`, else 1.  No condition on rings or
on the size of the bases. -/
theorem chain_star (h : GraphUncolourable G T) (k : ℕ) :
    Star G T fun t D => if ∃ S, IsSwapChain G T D t k S then 1 / 2 else 1 :=
  repair_star h (fun t D => ∃ S, IsSwapChain G T D t k S) fun _ hD _ _ ⟨_, hS⟩ =>
    ⟨_, _, chain_repair hD hS⟩

/-- **Rule K_k with a coin** (generalisation of the idea of Theorems 5 and 6): charge 1 if no chain of `k` swaps repairs
`t`; 0 if one does and `t` has a free ray without an opponent among the rays that chains of `k` swaps,
started anywhere, can add; 1/2 otherwise. -/
theorem chain_and_coin_star (h : GraphUncolourable G T) (k : ℕ) :
    Star G T fun t D => if ¬∃ S, IsSwapChain G T D t k S then 1 else
      if ∃ a ∈ t, Free G D a ∧
        ¬HasOpponent G T {z | ∃ t' S, IsSwapChain G T D t' k S ∧ z ∈ S k} t a then 0 else 1 / 2 := by
  refine ⟨fun t D => by dsimp only; split_ifs <;> norm_num, fun D hD => ?_⟩
  refine repair_and_coin h hD (P := {z | ∃ t' S, IsSwapChain G T D t' k S ∧ z ∈ S k}) ?_
    (fun t => ∃ S, IsSwapChain G T D t k S) ?_
  · intro a hf
    refine ⟨{a}, fun _ => {a}, ⟨⟨a, by simp, rfl⟩, fun _ _ => subset_rfl, by rintro z rfl; exact hf.1,
      by rintro v rfl w rfl; exact G.loopless.irrefl _, ?_, fun _ _ v hv => Or.inl hv, ?_⟩, rfl⟩
    · rintro i - z rfl y hy e; exact absurd e (hf.2 y hy)
    · rintro z rfl y hy e; exact absurd e (hf.2 y hy)
  · rintro t _ ⟨S, hS⟩
    exact ⟨_, S k, chain_repair hD hS, fun z hz => ⟨t, S, hS, hz⟩, chain_added hS k le_rfl⟩

/-- `k = 0` is the coin. -/
theorem chain_zero {t : Finset V} : (∃ S, IsSwapChain G T D t 0 S) ↔ ∃ a ∈ t, Free G D a := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨a, ha, h0⟩ := hS.start
    have haS : a ∈ S 0 := by rw [h0]; rfl
    refine ⟨a, ha, hS.new a haS, fun y hy e => ?_⟩
    obtain ⟨i, hi, -⟩ := hS.stop a haS y hy e
    exact absurd hi (Nat.not_lt_zero i)
  · rintro ⟨a, ha, hf⟩
    exact ⟨fun _ => {a}, ⟨a, ha, rfl⟩, fun _ _ => subset_rfl, by rintro z rfl; exact hf.1,
      by rintro v rfl w rfl; exact G.loopless.irrefl _, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i hi => absurd hi (Nat.not_lt_zero i), by rintro z rfl y hy e; exact absurd e (hf.2 y hy)⟩

/-- Longer chains repair more. -/
theorem chain_succ {t : Finset V} {k : ℕ} (h : ∃ S, IsSwapChain G T D t k S) :
    ∃ S, IsSwapChain G T D t (k + 1) S := by
  obtain ⟨S, hS⟩ := h
  refine ⟨fun i => S (min i k), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hS.start
  · intro i hi
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | rfl
    · simpa [h.le, Nat.succ_le_of_lt h] using hS.mono i h
    · simp
  · simpa using hS.new
  · simpa using hS.indep
  · intro i hi z hz y hy e s hs hys
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | rfl
    · rw [min_eq_left h.le] at hz
      simpa [Nat.succ_le_of_lt h] using hS.refill i h z hz y hy e s hs hys
    · rw [min_self] at hz
      obtain ⟨i', hi', z', hz', e'⟩ := hS.stop z hz y hy e
      obtain ⟨v, hv, hvS⟩ := hS.refill i' hi' z' hz' y hy e' s hs hys
      exact ⟨v, hv, by simpa using hS.sub_last hi' hvS⟩
  · intro i hi v hv
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | rfl
    · simp only [min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)] at hv ⊢
      exact hS.reason i h v hv
    · left; simpa using hv
  · intro z hz y hy e
    simp only [min_eq_right (Nat.le_succ k)] at hz
    obtain ⟨i, hi, z', hz', e'⟩ := hS.stop z hz y hy e
    exact ⟨i, by omega, z', by simpa [hi.le] using hz', e'⟩

/-- `k = 1` contains the swap of Theorem 3. -/
theorem chain_one_of_repairable (hr : NoRing G) (h3 : ∀ t ∈ T, G.IsNClique 3 t) (hD : Indep G D)
    {t : Finset V} (h : Repairable G T D t) : ∃ S, IsSwapChain G T D t 1 S := by
  obtain ⟨S, hS, -⟩ := chain_of_repairable hr h3 h hD
  exact ⟨S, hS⟩

/-- **Chains find every repair**: on finitely many vertices a failing base has a repair iff some chain of
swaps, of some length, repairs it. -/
theorem repair_iff_chain [Finite V] (hT : Cliques G T) (hD : Indep G D) {t : Finset V}
    (ht : t ∈ failing T D) :
    (∃ R Z, IsRepair G T D t R Z) ↔ ∃ k S, IsSwapChain G T D t k S := by
  constructor
  swap
  · rintro ⟨k, S, hS⟩; exact ⟨_, _, chain_repair hD hS⟩
  rintro ⟨R, Z, hR⟩
  set D' := (D \ R) ∪ Z
  obtain ⟨a, ha, haD'⟩ := hR.meets
  let step : Set V → Set V := fun S => S ∪ {v | v ∈ D' ∧ ∃ z ∈ S, ∃ y ∈ D, G.Adj z y ∧ ∃ s ∈ T, y ∈ s ∧ v ∈ s}
  let S : ℕ → Set V := fun i => step^[i] {a}
  have hs : ∀ i, S (i + 1) = step (S i) := fun i => Function.iterate_succ_apply' _ _ _
  have hmono : Monotone S := monotone_nat_of_le_succ fun i => by
    rw [hs]; exact Set.subset_union_left
  have hin : ∀ i, ∀ z ∈ S i, z ∈ D' ∧ z ∉ D := by
    intro i
    induction i with
    | zero =>
      intro z hz
      have e : z = a := hz
      rw [e]; exact ⟨haD', (mem_failing.1 ht).2 _ ha⟩
    | succ i ih =>
      intro z hz
      rw [hs] at hz
      rcases hz with hz | ⟨hz, u, hu, y, hy, e, s, hsT, hys, hzs⟩
      · exact ih z hz
      · refine ⟨hz, fun hzD => ?_⟩
        by_cases hzy : z = y
        · exact hR.indep u (ih u hu).1 z hz (hzy ▸ e)
        · exact hD z hzD y hy (hT s hsT z hzs y hys hzy)
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition ⟨S, hmono⟩
  refine ⟨N + 1, S, ⟨a, ha, rfl⟩, fun i _ => hmono (Nat.le_succ i), fun z hz => (hin _ z hz).2,
    fun v hv w hw => hR.indep v (hin _ v hv).1 w (hin _ w hw).1, ?_, ?_, ?_⟩
  · intro i _ z hz y hy e s hsT hys
    obtain ⟨v, hv, hvD'⟩ := hR.keeps s hsT ⟨y, hys, hy⟩
    exact ⟨v, hv, by rw [hs]; exact Or.inr ⟨hvD', z, hz, y, hy, e, s, hsT, hys, hv⟩⟩
  · intro i _ v hv
    rw [hs] at hv
    exact hv.imp id fun h => h.2
  · intro z hz y _ e
    exact ⟨N, Nat.lt_succ_self N, z, by
      have : S N = S (N + 1) := hN (N + 1) (Nat.le_succ N)
      rw [this]; exact hz, e⟩

/-! ### In a system -/

section Space
variable {V : Type} [Fintype V] {x : V → E}

/-- For a Kochen-Specker system and any charges with (∗): for **every** direction `p` the charges of the
bases with `p` in their gap, with `D` = the rays less than 45 degrees from `p`, add up to at least 1.  The
other hypotheses of the rules hold too: `ks_uncol`, `ks_noRing`, `bases_three`. -/
theorem ks_star {φ : Finset V → Set V → ℝ} (hφ : Star (orthGraph x) (bases x) φ) (p : E) :
    1 ≤ ∑ t ∈ failing (bases x) (cap x p), φ t (cap x p) := hφ.2 _ (cap_indep x p)

theorem bases_three (x : V → E) : ∀ t ∈ bases x, (orthGraph x).IsNClique 3 t :=
  fun _ ht => SimpleGraph.mem_cliqueFinset_iff.1 ht

end Space

end OneMistake
