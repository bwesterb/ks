import SevenAndThree.Repair

/-!
# Section 2 of 056bp24, second part: when a colour can fail (three new bases)

READ THIS.  `fail_cases`: for three new bases there is one base `i` and one ray `a`, the same for all old selections, such that a selection without a choice has a base without available ray, or two bases
with only one available ray (not an old one), or `a` is the only available ray of the base `i` and not an old one.  "Not old" is "not selected": an available ray of an old base is selected.
-/

namespace SevenAndThree

variable {V : Type*} {G : SimpleGraph V}

/-- Two disjoint bases have at most one contact. -/
theorem one_contact (sq : NoSquare G) {T T' : Finset V} (h : G.IsNClique 3 T) (h' : G.IsNClique 3 T') (d : Disjoint T T') {u v u' v' : V} (hu : u ∈ T) (hv : v ∈ T') (hu' : u' ∈ T) (hv' : v' ∈ T')
    (a : G.Adj u v) (a' : G.Adj u' v') : u = u' ∧ v = v' := by
  have no : ∀ w ∈ T, w ∈ T' → False := fun w h1 h2 => Finset.disjoint_left.1 d h1 h2
  by_cases e : u = u'
  · subst e; refine ⟨rfl, ?_⟩
    by_contra e
    exact no u hu (third sq h' hv hv' e a.symm a'.symm)
  · exfalso
    by_cases e' : v = v'
    · subst e'; exact no v (third sq h hu hu' e a a') hv
    · have := sq u v' v u' (fun k => no u hu (k ▸ hv')) a (h'.isClique hv' hv (Ne.symm e')) (h.isClique hu hu' e) a'.symm
      exact no v (this ▸ hu') hv

theorem fin3_cov : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ l, l = i ∨ l = j ∨ l = k := by decide
theorem fin3_two : ∀ i : Fin 3, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4000 in
/-- Two options at each of three bases, at most one conflict between two bases: a choice exists. -/
theorem two_two_two : ∀ R S T : Bool → Bool → Bool, (∀ a b a' b', R a b = true → R a' b' = true → a = a' ∧ b = b') → (∀ a b a' b', S a b = true → S a' b' = true → a = a' ∧ b = b') →
    (∀ a b a' b', T a b = true → T a' b' = true → a = a' ∧ b = b') → ∃ a b c, R a b = false ∧ S a c = false ∧ T b c = false := by decide +kernel

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4000 in
/-- One option at the first base: without a choice each of the other two has a conflict with it, and the two other options conflict. -/
theorem one_two_two : ∀ (R S : Bool → Bool) (T : Bool → Bool → Bool), (∀ a a', R a = true → R a' = true → a = a') → (∀ a a', S a = true → S a' = true → a = a') →
    (∀ a b a' b', T a b = true → T a' b' = true → a = a' ∧ b = b') → (∃ b c, R b = false ∧ S c = false ∧ T b c = false) ∨ ∃ b c, R b = true ∧ S c = true ∧ T (!b) (!c) = true := by decide +kernel

/-- **The pattern of a failure with one forced ray**: `a` has a contact to both other bases, and these two have a contact in other slots. -/
def Pattern (G : SimpleGraph V) (F : Fin 3 → Finset V) (i : Fin 3) (a : V) : Prop :=
  a ∈ F i ∧ ∀ j, j ≠ i → Disjoint (F i) (F j) ∧ ∃ b ∈ F j, G.Adj a b ∧ ∀ k, k ≠ i → k ≠ j → Disjoint (F j) (F k) ∧ ∃ b' ∈ F j, ∃ d ∈ F k, b' ≠ b ∧ G.Adj b' d

/-- The pattern determines the base and the ray. -/
theorem Pattern.unique (sq : NoSquare G) {F : Fin 3 → Finset V} (hF : ∀ i, G.IsNClique 3 (F i)) {i j : Fin 3} {a b : V} (h : Pattern G F i a) (h' : Pattern G F j b) : i = j ∧ a = b := by
  have thr : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j := by decide
  by_cases e : i = j
  · subst e; refine ⟨rfl, ?_⟩
    obtain ⟨k, -, ki, -⟩ := fin3_two i
    replace ki := ki.symm
    obtain ⟨d, u, hu, au, -⟩ := h.2 k ki; obtain ⟨-, v, hv, bv, -⟩ := h'.2 k ki
    exact (one_contact sq (hF i) (hF k) d h.1 hu h'.1 hv au bv).1
  · exfalso
    obtain ⟨k, ki, kj⟩ := thr i j e
    obtain ⟨d, u, hu, au, m⟩ := h.2 j (Ne.symm e)
    obtain ⟨-, v, hv, bv, -⟩ := h'.2 i e
    have e1 := (one_contact sq (hF i) (hF j) d h.1 hu hv h'.1 au bv.symm).2
    obtain ⟨d', b', hb', w, hw, ne, a'⟩ := m k ki kj
    obtain ⟨-, w', hw', a'', -⟩ := h'.2 k kj
    exact ne ((one_contact sq (hF j) (hF k) d' hb' hw h'.1 hw' a' a'').1.trans e1.symm)

/-- Two options (perhaps equal) at a base with an available ray. -/
theorem options (c : Set V) (T : Finset V) (h : ∃ a ∈ T, Available G c a) : ∃ e : Bool → V, (∀ s, e s ∈ T ∧ Available G c (e s)) ∧ (e false ≠ e true ∨ e false = e true ∧ Only G c T (e true)) := by
  by_cases k : ∃ a, Only G c T a
  · obtain ⟨a, ha⟩ := k; exact ⟨fun _ => a, fun _ => ⟨ha.1, ha.2.1⟩, Or.inr ⟨rfl, ha⟩⟩
  · obtain ⟨a, ha, av⟩ := h
    have : ∃ b ∈ T, Available G c b ∧ b ≠ a := by
      by_contra m; push Not at m; exact k ⟨a, ha, av, m⟩
    obtain ⟨b, hb, bv, ne⟩ := this
    exact ⟨fun s => if s then a else b, fun s => by cases s <;> simp [ha, av, hb, bv], Or.inl (by simpa using ne)⟩

/-- Three different indices give a choice. -/
theorem choice_of {F : Fin 3 → Finset V} {c : Set V} {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {a b d : V} (ha : a ∈ F i ∧ Available G c a) (hb : b ∈ F j ∧ Available G c b)
    (hd : d ∈ F k ∧ Available G c d) (h1 : ¬(Disjoint (F i) (F j) ∧ G.Adj a b)) (h2 : ¬(Disjoint (F i) (F k) ∧ G.Adj a d)) (h3 : ¬(Disjoint (F j) (F k) ∧ G.Adj b d)) : ∃ x, Choice G F c x := by
  have cov := fin3_cov i j k ij ik jk
  let x : Fin 3 → V := fun l => if l = i then a else if l = j then b else d
  have xi : x i = a := by simp [x]
  have xj : x j = b := by simp [x, ij.symm]
  have xk : x k = d := by simp [x, ik.symm, jk.symm]
  have m : ∀ l, x l ∈ F l ∧ Available G c (x l) := fun l => by
    rcases cov l with rfl | rfl | rfl
    · rw [xi]; exact ha
    · rw [xj]; exact hb
    · rw [xk]; exact hd
  refine ⟨x, fun l => (m l).1, fun l => (m l).2, fun l n d' e => ?_⟩
  rcases cov l with rfl | rfl | rfl <;> rcases cov n with rfl | rfl | rfl <;> simp only [xi, xj, xk] at e
  · exact G.loopless.irrefl _ e
  · exact h1 ⟨d', e⟩
  · exact h2 ⟨d', e⟩
  · exact h1 ⟨d'.symm, e.symm⟩
  · exact G.loopless.irrefl _ e
  · exact h3 ⟨d', e⟩
  · exact h2 ⟨d'.symm, e.symm⟩
  · exact h3 ⟨d'.symm, e.symm⟩
  · exact G.loopless.irrefl _ e

/-- **When a colour can fail** (056bp24, section 2). -/
theorem fail_cases (sq : NoSquare G) {F : Fin 3 → Finset V} (hF : ∀ i, G.IsNClique 3 (F i)) : ∃ i a, ∀ c : Set V, (¬∃ x, Choice G F c x) →
    (∃ j, ∀ b ∈ F j, ¬Available G c b) ∨ Forced G c (F i) a ∨ ∃ j k, j ≠ k ∧ (∃ b, Forced G c (F j) b) ∧ ∃ b, Forced G c (F k) b := by
  classical
  obtain ⟨a0⟩ : Nonempty V := by
    obtain ⟨v, -⟩ : (F 0).Nonempty := Finset.card_pos.1 (by rw [(hF 0).card_eq]; norm_num)
    exact ⟨v⟩
  -- a failure with one forced ray has the pattern
  have key : ∀ c : Set V, (¬∃ x, Choice G F c x) → (∀ j, ∃ b ∈ F j, Available G c b) → (∀ j k, j ≠ k → (∃ b, Forced G c (F j) b) → ¬∃ b, Forced G c (F k) b) →
      ∃ i a, Forced G c (F i) a ∧ Pattern G F i a := by
    intro c no ne one
    choose e he alt using fun j => options (G := G) c (F j) (ne j)
    let C : Fin 3 → Fin 3 → Bool → Bool → Bool := fun i j s t => decide (Disjoint (F i) (F j) ∧ G.Adj (e i s) (e j t))
    have Ct : ∀ {i j s t}, C i j s t = true → Disjoint (F i) (F j) ∧ G.Adj (e i s) (e j t) := fun h => of_decide_eq_true h
    have Cf : ∀ {i j s t}, C i j s t = false → ¬(Disjoint (F i) (F j) ∧ G.Adj (e i s) (e j t)) := fun h => of_decide_eq_false h
    have diff : ∀ i, e i false ≠ e i true → ∀ s t, e i s = e i t → s = t := fun i h s t k => by
      cases s <;> cases t <;> first | rfl | exact absurd k h | exact absurd k.symm h
    -- a base that is not forced has two options, or is resolved and without conflicts
    have slot : ∀ i, (¬∃ b, Forced G c (F i) b) → ∀ j s t s' t', C i j s t = true → C i j s' t' = true → s = s' := fun i nf j s t s' t' h h' => by
      rcases alt i with k | ⟨k, o⟩
      · exact diff i k _ _ (one_contact sq (hF i) (hF j) (Ct h).1 (he i s).1 (he j t).1 (he i s').1 (he j t').1 (Ct h).2 (Ct h').2).1
      · have m : e i true ∈ c := by_contra fun m => nf ⟨_, o, m⟩
        have : e i s = e i true := by cases s; exacts [k, rfl]
        exact absurd (Ct h).2 fun a => (he j t).2 _ m (this ▸ a.symm)
    have slot' : ∀ j, (¬∃ b, Forced G c (F j) b) → ∀ i s t s' t', C i j s t = true → C i j s' t' = true → t = t' := fun j nf i s t s' t' h h' => by
      refine slot j nf i t s t' s' ?_ ?_
      · exact decide_eq_true ⟨(Ct h).1.symm, (Ct h).2.symm⟩
      · exact decide_eq_true ⟨(Ct h').1.symm, (Ct h').2.symm⟩
    by_cases f : ∃ i b, Forced G c (F i) b
    · obtain ⟨i, a, hi⟩ := f
      obtain ⟨j, k, ij, ik, jk⟩ := fin3_two i
      have nj := one i j ij ⟨a, hi⟩; have nk := one i k ik ⟨a, hi⟩
      have ei : ∀ s, e i s = a := fun s => hi.1.2.2 _ (he i s).1 (he i s).2
      rcases one_two_two (C i j true) (C i k true) (C j k) (fun s s' => slot' j nj i _ s _ s') (fun s s' => slot' k nk i _ s _ s')
        (fun s t s' t' h h' => ⟨slot j nj k _ _ _ _ h h', slot' k nk j _ _ _ _ h h'⟩) with ⟨s, t, h1, h2, h3⟩ | ⟨s, t, h1, h2, h3⟩
      · exact absurd (choice_of ij ik jk (he i true) (he j s) (he k t) (Cf h1) (Cf h2) (Cf h3)) no
      · have h1 := Ct h1; have h2 := Ct h2; have h3 := Ct h3
        rw [ei] at h1 h2
        have two : ∀ l, (¬∃ b, Forced G c (F l) b) → ∀ s, G.Adj a (e l s) → e l (!s) ≠ e l s := fun l nl s h k => by
          rcases alt l with m | ⟨m, o⟩
          · cases s
            · exact m k.symm
            · exact m k
          · have mem : e l true ∈ c := by_contra fun q => nl ⟨_, o, q⟩
            have : e l s = e l true := by cases s; exacts [m, rfl]
            exact hi.1.2.1 _ mem (this ▸ h)
        have cov : ∀ l, l ≠ i → l = j ∨ l = k := fun l li => (fin3_cov i j k ij ik jk l).resolve_left li
        refine ⟨i, a, hi, hi.1.1, fun l li => ?_⟩
        rcases cov l li with rfl | rfl
        · refine ⟨h1.1, _, (he l s).1, h1.2, fun n ni nl => ?_⟩
          obtain rfl := (cov n ni).resolve_left nl
          exact ⟨h3.1, _, (he l _).1, _, (he n _).1, two l nj s h1.2, h3.2⟩
        · refine ⟨h2.1, _, (he l t).1, h2.2, fun n ni nl => ?_⟩
          obtain rfl := (cov n ni).resolve_right nl
          exact ⟨h3.1.symm, _, (he l _).1, _, (he n _).1, two l nk t h2.2, h3.2.symm⟩
    · have nf : ∀ i, ¬∃ b, Forced G c (F i) b := fun i h => f ⟨i, h⟩
      obtain ⟨s, t, u, h1, h2, h3⟩ := two_two_two (C 0 1) (C 0 2) (C 1 2) (fun _ _ _ _ h h' => ⟨slot _ (nf _) _ _ _ _ _ h h', slot' _ (nf _) _ _ _ _ _ h h'⟩)
        (fun _ _ _ _ h h' => ⟨slot _ (nf _) _ _ _ _ _ h h', slot' _ (nf _) _ _ _ _ _ h h'⟩) (fun _ _ _ _ h h' => ⟨slot _ (nf _) _ _ _ _ _ h h', slot' _ (nf _) _ _ _ _ _ h h'⟩)
      exact absurd (choice_of (by decide) (by decide) (by decide) (he 0 s) (he 1 t) (he 2 u) (Cf h1) (Cf h2) (Cf h3)) no
  by_cases P : ∃ i a, Pattern G F i a
  · obtain ⟨i, a, hP⟩ := P
    refine ⟨i, a, fun c no => ?_⟩
    by_contra k; push Not at k
    obtain ⟨k1, k2, k3⟩ := k
    obtain ⟨i', a', f, p⟩ := key c no k1 fun j k jk ⟨b, hb⟩ ⟨b', hb'⟩ => k3 j k jk ⟨b, hb⟩ b' hb'
    obtain ⟨rfl, rfl⟩ := p.unique sq hF hP
    exact k2 f
  · refine ⟨0, a0, fun c no => ?_⟩
    by_contra k; push Not at k
    obtain ⟨k1, k2, k3⟩ := k
    obtain ⟨i', a', f, p⟩ := key c no k1 fun j k jk ⟨b, hb⟩ ⟨b', hb'⟩ => k3 j k jk ⟨b, hb⟩ b' hb'
    exact P ⟨i', a', p⟩

end SevenAndThree
