import OneSide.Combine

/-! # Five or six horizontal rays: the fifteen active rays and what they allow (math-model 051b, section 3) -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut FifteenActive SeventeenActive

namespace OneSide

variable {V : Type} {x : V → E} {v : V} {A R : Set V}

/-- The label of the mate of a completion. -/
def mateL : ℕ → ℕ
  | 8 => 37 | 10 => 40 | 15 => 41 | _ => 46

theorem table5 : ∀ d ∈ hors, mateL d ∈ labM ∧ o (mateL d) d = true ∧ o (mateL d) 19 = true ∧
    ∀ i ∈ actives, o (mateL d) i = false := by decide +kernel
theorem table6 : ∀ i ∈ actives, ∃ m ∈ horC, m < 53 ∧ o m i = true ∧ o m 19 = true := by decide +kernel
theorem table7 : ∀ m ∈ horC, ∀ i ∈ actives, o m i = true → ∀ m' ∈ horC, o m m' = true → ∀ j ∈ actives, o m' j = false := by
  decide +kernel
theorem table8 : ∀ m ∈ horC, ∀ i ∈ actives, o m i = true → ∀ j ∈ actives, i ≠ j → o m j = true → m ∈ hors := by
  decide +kernel
theorem others : ∀ d ∈ hors, ∀ e ∈ hors, e ≠ d → ∃ r ∈ hors, ∃ s ∈ hors, r ≠ s ∧ r ≠ d ∧ s ≠ d ∧ r ≠ e ∧ s ≠ e ∧
    ∀ k ∈ hors, k = d ∨ k = e ∨ k = r ∨ k = s := by decide +kernel
theorem sub_labM : ∀ d ∈ hors, d ∈ labM := by decide

/-- The fifteen with the third rays `g k` of the four pairs. -/
structure Placed (x : V → E) (v : V) (A : Set V) (L : E ≃ₗᵢ[ℝ] E) (l g : ℕ → V) : Prop where
  fif : IsFifteen x v A L l
  hor : ∀ k ∈ hors, Orth x v (g k)
  dir : ∀ k ∈ hors, Dir (x (g k)) (L (cl k))

section
variable {L : E ≃ₗᵢ[ℝ] E} {l g : ℕ → V}

theorem hors_lt' {k : ℕ} (h : k ∈ hors) : k < 53 := by have := hors_lt h; omega

theorem Placed.apart (P : Placed x v A L l g) {d e : ℕ} (hd : d ∈ hors) (he : e ∈ hors) : ¬Orth x (g d) (g e) := by
  rw [orth_iff (hors_lt' hd) (hors_lt' he) (P.dir d hd) (P.dir e he), (table4 d hd).2 e he]; decide

theorem Placed.inj (P : Placed x v A L l g) {d e : ℕ} (hd : d ∈ hors) (he : e ∈ hors) (h : d ≠ e) : g d ≠ g e := by
  intro k
  -- the two directions have different right angles
  have : ∀ d ∈ hors, ∀ e ∈ hors, d ≠ e → o d (mateL d) = true ∧ o e (mateL d) = false := by decide +kernel
  obtain ⟨h1, h2⟩ := this d hd e he h
  have hm := labM_lt (table5 d hd).1
  have a := cl_zero (hors_lt' hd) hm |>.2 h1
  have b := (cl_zero (hors_lt' he) hm).not.2 (by rw [show bit rowsC e (mateL d) = false from h2]; decide)
  have d1 := (P.dir d hd).inner (Dir.refl (L (cl (mateL d))))
  have d2 := (P.dir e he).inner (Dir.refl (L (cl (mateL d))))
  rw [L.inner_map_map] at d1 d2
  exact b (d2.1 (k ▸ d1.2 a))

/-- **What the fifteen allow**: the completions with labels in `T`, and further horizontal rays `X`. -/
theorem Placed.extends (P : Placed x v A L l g) {T I : Finset ℕ} (hT : T ⊆ hors) (hs : Sol T I) {X : Set V}
    (hX : ∀ h ∈ X, Orth x v h ∧ ∀ i ∈ I, ¬Orth x (l i) h)
    (hw : (∃ w ∈ A, ∀ i ∈ actives, w ≠ l i) → (3 ∈ I ∨ 17 ∈ I ∨ 6 ∉ I) ∧
      ∀ h, Orth x v h → ∃ m ∈ labM, Dir (x h) (L (cl m))) {S : Set V} (hS : ∀ h, h ∈ S ↔ (∃ d ∈ T, h = g d) ∨ h ∈ X) :
    Extends x v A S := by
  refine P.fif.extends hs (fun k hk h vh hd => ?_) (fun h hh => ?_) hw
  · refine (hS h).2 (Or.inl ⟨k, hk, ?_⟩)
    exact (not_dir P.fif.rays.not_parallel (Dir.trans hd (Dir.symm (P.dir k (hT hk))))).symm
  · rcases (hS h).1 hh with ⟨d, hd, rfl⟩ | h'
    · refine ⟨P.hor d (hT hd), fun i hi k => ?_⟩
      have := (orth_iff (hors_lt' (hT hd)) (act_lt (hs.sub hi)) (P.dir d (hT hd)) (P.fif.dir i (hs.sub hi))).1 (orth_symm k)
      rw [hs.free d hd i hi] at this; exact absurd this (by decide)
    · exact hX h h'

/-- The mate of a completion has its label, and is at a right angle to none of the fifteen. -/
theorem Placed.mate (P : Placed x v A L l g) {d : ℕ} (hd : d ∈ hors) {e : V} (ve : Orth x v e) (de : Orth x (g d) e) :
    Dir (x e) (L (cl (mateL d))) ∧ ∀ i ∈ actives, ¬Orth x (l i) e := by
  have h5 := table5 d hd
  have hD := third_dir P.fif.rays (i := d) (j := 19) (hors_lt' hd) (by norm_num) (labM_lt h5.1) (P.dir d hd) P.fif.state
    (orth_symm (P.hor d hd)) h5.2.1 h5.2.2.1 (orth_symm de) (orth_symm ve)
  refine ⟨hD, fun i hi h => ?_⟩
  have := (orth_iff (labM_lt h5.1) (act_lt hi) hD (P.fif.dir i hi)).1 (orth_symm h)
  rw [h5.2.2.2 i hi] at this; exact absurd this (by decide)

/-! ### Five -/

theorem Placed.five [Finite V] (P : Placed x v A L l g) (H : Counter x v A R) (hs : SmallSides) {e : V}
    (ve : Orth x v e) (hne : ∀ k ∈ hors, e ≠ g k) (all : ∀ h, Orth x v h → (∃ k ∈ hors, h = g k) ∨ h = e) {d : ℕ}
    (hd : d ∈ hors) (de : Orth x (g d) e) (hN : R.ncard ≤ 10) : False := by
  have hx := H.rays
  obtain ⟨f, hf, fd, I2, s2, e2⟩ := sol_two d hd
  obtain ⟨r, hr, s, hs', rs, rd, sd, rf, sf, cov⟩ := others d hd f hf fd
  obtain ⟨De, no⟩ := P.mate hd ve de
  have uniq : ∀ k ∈ hors, k ≠ d → ¬Orth x e (g k) := fun k hk hkd h =>
    P.inj hd hk hkd.symm (mate_unique hx ve (P.hor d hd) (P.hor k hk) (orth_symm de) h)
  have hw : ∀ h, Orth x v h → ∃ m ∈ labM, Dir (x h) (L (cl m)) := by
    intro h vh
    rcases all h vh with ⟨k, hk, rfl⟩ | rfl
    exacts [⟨k, sub_labM k hk, P.dir k hk⟩, ⟨_, (table5 d hd).1, De⟩]
  -- a choice has exactly one of `g d`, `e`
  have choice : ∀ S : Set V, S ⊆ horizontal x v → (g d ∈ S ∧ e ∉ S ∨ g d ∉ S ∧ e ∈ S) → Choice x v S := by
    intro S sub h1
    have edge : ∀ h k, Orth x v h → Orth x v k → Orth x h k → h = g d ∧ k = e ∨ h = e ∧ k = g d := by
      intro h k vh vk hk
      rcases all h vh with ⟨i, hi, rfl⟩ | rfl <;> rcases all k vk with ⟨j, hj, rfl⟩ | rfl
      · exact absurd hk (P.apart hi hj)
      · by_cases hi' : i = d
        · subst hi'; exact Or.inl ⟨rfl, rfl⟩
        · exact absurd (orth_symm hk) (uniq i hi hi')
      · by_cases hj' : j = d
        · subst hj'; exact Or.inr ⟨rfl, rfl⟩
        · exact absurd hk (uniq j hj hj')
      · exact absurd hk (orth_irr hx _)
    refine ⟨sub, fun h hh k hk o => ?_, fun h k vh vk o => ?_⟩
    · rcases edge h k (sub hh) (sub hk) o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · rcases edge h k vh vk o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have ned : g d ≠ e := (hne d hd).symm
  have sig1 : Sigma x v A {g d} := by
    obtain ⟨I, sI, eI⟩ := sol_one d hd
    refine ⟨choice _ (by rintro _ rfl; exact P.hor d hd) (Or.inl ⟨rfl, ned.symm⟩), ?_⟩
    exact P.extends (X := ∅) (by simpa using hd) sI (fun _ h => h.elim) (fun _ => ⟨eI, hw⟩) (by simp)
  have sig2 : ∀ k ∈ hors, k ≠ d → Sigma x v A {e, g k} := by
    intro k hk hkd
    obtain ⟨I, sI, eI⟩ := sol_one k hk
    refine ⟨choice _ (by rintro _ (rfl | rfl); exacts [ve, P.hor k hk]) (Or.inr ⟨?_, Or.inl rfl⟩), ?_⟩
    · rintro (h | h); exacts [ned h, P.inj hd hk hkd.symm h]
    · refine P.extends (X := {e}) (by simpa using hk) sI (by rintro _ rfl; exact ⟨ve, fun i hi => no i (sI.sub hi)⟩)
        (fun _ => ⟨eI, hw⟩) (by intro h; simp [or_comm])
  have sig3 : Sigma x v A {g d, g f} := by
    refine ⟨choice _ (by rintro _ (rfl | rfl); exacts [P.hor d hd, P.hor f hf]) (Or.inl ⟨Or.inl rfl, ?_⟩), ?_⟩
    · rintro (h | h); exacts [ned h.symm, hne f hf h]
    · refine P.extends (X := ∅) (by intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with rfl | rfl <;> assumption)
        s2 (fun _ h => h.elim) (fun _ => ⟨e2, hw⟩) (by intro h; simp)
  have p1 := P.hor d hd; have p3 := P.hor f hf; have p4 := P.hor r hr; have p5 := P.hor s hs'
  have q1 := P.inj hd hf fd.symm; have q2 := P.inj hd hr rd.symm; have q3 := P.inj hd hs' sd.symm
  have q4 := P.inj hf hr rf.symm; have q5 := P.inj hf hs' sf.symm; have q6 := P.inj hr hs' rs
  have e3 := hne f hf; have e4 := hne r hr; have e5 := hne s hs'
  have a1 := P.apart hd hf; have a2 := P.apart hd hr; have a3 := P.apart hd hs'; have a4 := P.apart hf hr
  have a5 := P.apart hf hs'; have a6 := P.apart hr hs'
  have u3 := uniq f hf fd; have u4 := uniq r hr rd; have u5 := uniq s hs' sd
  refine H.family (c := c5) (f := six (g d) e (g f) (g r) (g s) (g s)) ⟨?_, ?_, ?_, ?_⟩ (by unfold Cfg.Ok; decide) hs.h5
    hN ?_
  · intro i i1 i2; simp only [c5] at i2; interval_cases i <;> assumption
  · intro h vh
    rcases all h vh with ⟨k, hk, rfl⟩ | rfl
    · rcases cov k hk with rfl | rfl | rfl | rfl
      exacts [⟨1, by simp, by simp [c5], rfl⟩, ⟨3, by simp, by simp [c5], rfl⟩, ⟨4, by simp, by simp [c5], rfl⟩,
        ⟨5, by simp, by simp [c5], rfl⟩]
    · exact ⟨2, by simp, by simp [c5], rfl⟩
  · intro i j i1 ij j2
    simp only [c5] at j2
    interval_cases j <;> interval_cases i <;> assumption
  · intro i j i1 ij j2
    simp only [c5] at j2 ⊢
    interval_cases j <;> interval_cases i <;> simp [six, de, a1, a2, a3, a4, a5, a6, u3, u4, u5]
  · intro L hL
    simp only [c5, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl
    · convert sig1 using 1; ext h; simp [im, six]
    · convert sig2 f hf fd using 1; ext h; simp [im, six]
    · convert sig2 r hr rd using 1; ext h; simp [im, six]
    · convert sig2 s hs' sd using 1; ext h; simp [im, six]
    · convert sig3 using 1; ext h; simp [im, six]

/-! ### Six -/

/-- What is common to the three cases with six horizontal rays: exactly fifteen active rays, and `e`, `f`. -/
structure Six (P : Placed x v A L l g) (e f : V) : Prop where
  ve : Orth x v e
  vf : Orth x v f
  ne : ∀ k ∈ hors, e ≠ g k
  nf : ∀ k ∈ hors, f ≠ g k
  ef : e ≠ f
  all : ∀ h, Orth x v h → (∃ k ∈ hors, h = g k) ∨ h = e ∨ h = f
  lab : ∀ w ∈ A, ∃ i ∈ actives, w = l i

theorem Six.symm {P : Placed x v A L l g} {e f : V} (S : Six P e f) : Six P f e :=
  ⟨S.vf, S.ve, S.nf, S.ne, S.ef.symm, fun h vh => (S.all h vh).imp_right Or.symm, S.lab⟩

theorem Six.noExtra {P : Placed x v A L l g} {e f : V} (S : Six P e f) {Q : Prop} :
    (∃ w ∈ A, ∀ i ∈ actives, w ≠ l i) → Q := fun ⟨w, wA, wn⟩ => by
  obtain ⟨i, hi, e⟩ := S.lab w wA; exact absurd e (wn i hi)

/-- `e` is the mate of a completion, `f` is the mate of none. -/
theorem Placed.six_one [Finite V] (P : Placed x v A L l g) (H : Counter x v A R) (hs : SmallSides) {e f : V}
    (S : Six P e f) {d : ℕ} (hd : d ∈ hors) (de : Orth x (g d) e) (fn : ∀ k ∈ hors, ¬Orth x (g k) f)
    (nef : ¬Orth x e f) (hN : R.ncard ≤ 9) : False := by
  have hx := H.rays
  obtain ⟨f', hf, fd, -⟩ := sol_two d hd
  obtain ⟨r, hr, s, hs', rs, rd, sd, rf, sf, cov⟩ := others d hd f' hf fd
  obtain ⟨-, no⟩ := P.mate hd S.ve de
  have uniq : ∀ k ∈ hors, k ≠ d → ¬Orth x e (g k) := fun k hk hkd h =>
    P.inj hd hk hkd.symm (mate_unique hx S.ve (P.hor d hd) (P.hor k hk) (orth_symm de) h)
  have choice : ∀ T : Set V, T ⊆ horizontal x v → f ∉ T → (g d ∈ T ∧ e ∉ T ∨ g d ∉ T ∧ e ∈ T) → Choice x v T := by
    intro T sub nf h1
    have edge : ∀ h k, Orth x v h → Orth x v k → Orth x h k → h = g d ∧ k = e ∨ h = e ∧ k = g d := by
      intro h k vh vk hk
      rcases S.all h vh with ⟨i, hi, rfl⟩ | rfl | rfl <;> rcases S.all k vk with ⟨j, hj, rfl⟩ | rfl | rfl
      · exact absurd hk (P.apart hi hj)
      · by_cases hi' : i = d
        · subst hi'; exact Or.inl ⟨rfl, rfl⟩
        · exact absurd (orth_symm hk) (uniq i hi hi')
      · exact absurd hk (fn i hi)
      · by_cases hj' : j = d
        · subst hj'; exact Or.inr ⟨rfl, rfl⟩
        · exact absurd hk (uniq j hj hj')
      · exact absurd hk (orth_irr hx _)
      · exact absurd hk nef
      · exact absurd (orth_symm hk) (fn j hj)
      · exact absurd (orth_symm hk) nef
      · exact absurd hk (orth_irr hx _)
    refine ⟨sub, fun h hh k hk o => ?_, fun h k vh vk o => ?_⟩
    · rcases edge h k (sub hh) (sub hk) o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · rcases edge h k vh vk o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have ned : g d ≠ e := (S.ne d hd).symm
  have sig1 : Sigma x v A {g d} := by
    obtain ⟨I, sI, eI⟩ := sol_one d hd
    refine ⟨choice _ (by rintro _ rfl; exact P.hor d hd) (S.nf d hd) (Or.inl ⟨rfl, ned.symm⟩), ?_⟩
    exact P.extends (X := ∅) (by simpa using hd) sI (fun _ h => h.elim) S.noExtra (by simp)
  have sig2 : Sigma x v A {e, g f'} := by
    obtain ⟨I, sI, eI⟩ := sol_one f' hf
    refine ⟨choice _ (by rintro _ (rfl | rfl); exacts [S.ve, P.hor f' hf]) ?_ (Or.inr ⟨?_, Or.inl rfl⟩), ?_⟩
    · rintro (h | h); exacts [S.ef h.symm, S.nf f' hf h]
    · rintro (h | h); exacts [ned h, P.inj hd hf fd.symm h]
    · exact P.extends (X := {e}) (by simpa using hf) sI (by rintro _ rfl; exact ⟨S.ve, fun i hi => no i (sI.sub hi)⟩)
        S.noExtra (by intro h; simp [or_comm])
  have p1 := P.hor d hd; have p3 := P.hor f' hf; have p4 := P.hor r hr; have p5 := P.hor s hs'
  have p2 := S.ve; have p6 := S.vf
  have q1 := P.inj hd hf fd.symm; have q2 := P.inj hd hr rd.symm; have q3 := P.inj hd hs' sd.symm
  have q4 := P.inj hf hr rf.symm; have q5 := P.inj hf hs' sf.symm; have q6 := P.inj hr hs' rs
  have e3 := S.ne f' hf; have e4 := S.ne r hr; have e5 := S.ne s hs'; have e6 := S.ef
  have f1 := (S.nf d hd).symm; have f3 := (S.nf f' hf).symm; have f4 := (S.nf r hr).symm; have f5 := (S.nf s hs').symm
  have a1 := P.apart hd hf; have a2 := P.apart hd hr; have a3 := P.apart hd hs'; have a4 := P.apart hf hr
  have a5 := P.apart hf hs'; have a6 := P.apart hr hs'
  have u3 := uniq f' hf fd; have u4 := uniq r hr rd; have u5 := uniq s hs' sd
  have b1 := fn d hd; have b3 := fn f' hf; have b4 := fn r hr; have b5 := fn s hs'
  refine H.family (c := c6z) (f := six (g d) e (g f') (g r) (g s) f) ⟨?_, ?_, ?_, ?_⟩ (by unfold Cfg.Ok; decide) hs.h6z
    hN ?_
  · intro i i1 i2; simp only [c6z] at i2; interval_cases i <;> assumption
  · intro h vh
    rcases S.all h vh with ⟨k, hk, rfl⟩ | rfl | rfl
    · rcases cov k hk with rfl | rfl | rfl | rfl
      exacts [⟨1, by simp, by simp [c6z], rfl⟩, ⟨3, by simp, by simp [c6z], rfl⟩, ⟨4, by simp, by simp [c6z], rfl⟩,
        ⟨5, by simp, by simp [c6z], rfl⟩]
    · exact ⟨2, by simp, by simp [c6z], rfl⟩
    · exact ⟨6, by simp, by simp [c6z], rfl⟩
  · intro i j i1 ij j2
    simp only [c6z] at j2
    interval_cases j <;> interval_cases i <;> assumption
  · intro i j i1 ij j2
    simp only [c6z] at j2 ⊢
    interval_cases j <;> interval_cases i <;>
      simp [six, de, a1, a2, a3, a4, a5, a6, u3, u4, u5, b1, b3, b4, b5, nef]
  · intro L hL
    simp only [c6z, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · convert sig1 using 1; ext h; simp [im, six]
    · convert sig2 using 1; ext h; simp [im, six]

/-- `e` and `f` are the mates of two completions. -/
theorem Placed.six_two [Finite V] (P : Placed x v A L l g) (H : Counter x v A R) (hs : SmallSides) {e f : V}
    (S : Six P e f) {d d' : ℕ} (hd : d ∈ hors) (hd' : d' ∈ hors) (de : Orth x (g d) e) (df : Orth x (g d') f)
    (hN : R.ncard ≤ 9) : False := by
  have hx := H.rays
  have dd : d' ≠ d := by
    rintro rfl; exact S.ef (mate_unique hx (P.hor d' hd) S.ve S.vf de df)
  obtain ⟨r, hr, s, hs', rs, rd, sd, rf, sf, cov⟩ := others d hd d' hd' dd
  obtain ⟨-, no⟩ := P.mate hd S.ve de
  obtain ⟨-, no'⟩ := P.mate hd' S.vf df
  have uniq : ∀ k ∈ hors, k ≠ d → ¬Orth x e (g k) := fun k hk hkd h =>
    P.inj hd hk hkd.symm (mate_unique hx S.ve (P.hor d hd) (P.hor k hk) (orth_symm de) h)
  have uniq' : ∀ k ∈ hors, k ≠ d' → ¬Orth x f (g k) := fun k hk hkd h =>
    P.inj hd' hk hkd.symm (mate_unique hx S.vf (P.hor d' hd') (P.hor k hk) (orth_symm df) h)
  have nef : ¬Orth x e f := fun h => S.nf d hd (mate_unique hx S.ve S.vf (P.hor d hd) h (orth_symm de))
  have choice : ∀ T : Set V, T ⊆ horizontal x v → (g d ∈ T ∧ e ∉ T ∨ g d ∉ T ∧ e ∈ T) →
      (g d' ∈ T ∧ f ∉ T ∨ g d' ∉ T ∧ f ∈ T) → Choice x v T := by
    intro T sub h1 h2
    have edge : ∀ h k, Orth x v h → Orth x v k → Orth x h k → (h = g d ∧ k = e ∨ h = e ∧ k = g d) ∨
        h = g d' ∧ k = f ∨ h = f ∧ k = g d' := by
      intro h k vh vk hk
      rcases S.all h vh with ⟨i, hi, rfl⟩ | rfl | rfl <;> rcases S.all k vk with ⟨j, hj, rfl⟩ | rfl | rfl
      · exact absurd hk (P.apart hi hj)
      · by_cases hi' : i = d
        · subst hi'; exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact absurd (orth_symm hk) (uniq i hi hi')
      · by_cases hi' : i = d'
        · subst hi'; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact absurd (orth_symm hk) (uniq' i hi hi')
      · by_cases hj' : j = d
        · subst hj'; exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact absurd hk (uniq j hj hj')
      · exact absurd hk (orth_irr hx _)
      · exact absurd hk nef
      · by_cases hj' : j = d'
        · subst hj'; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact absurd hk (uniq' j hj hj')
      · exact absurd (orth_symm hk) nef
      · exact absurd hk (orth_irr hx _)
    refine ⟨sub, fun h hh k hk o => ?_, fun h k vh vk o => ?_⟩
    · rcases edge h k (sub hh) (sub hk) o with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · rcases edge h k vh vk o with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have q0 := P.inj hd hd' dd.symm
  have e1 := S.ne d hd; have e3 := S.ne d' hd'; have e4 := S.ne r hr; have e5 := S.ne s hs'; have e6 := S.ef
  have f1 := S.nf d hd; have f3 := S.nf d' hd'; have f4 := S.nf r hr; have f5 := S.nf s hs'
  have sig1 : Sigma x v A {g d, f} := by
    obtain ⟨I, sI, -⟩ := sol_one d hd
    refine ⟨choice _ (by rintro _ (rfl | rfl); exacts [P.hor d hd, S.vf])
      (Or.inl ⟨by simp, by simp [e1, e6]⟩) (Or.inr ⟨by simp [q0.symm, f3.symm], by simp⟩), ?_⟩
    exact P.extends (X := {f}) (by simpa using hd) sI (by rintro _ rfl; exact ⟨S.vf, fun i hi => no' i (sI.sub hi)⟩)
      S.noExtra (by intro h; simp)
  have sig2 : Sigma x v A {e, g d'} := by
    obtain ⟨I, sI, -⟩ := sol_one d' hd'
    refine ⟨choice _ (by rintro _ (rfl | rfl); exacts [S.ve, P.hor d' hd'])
      (Or.inr ⟨by simp [q0, e1.symm], by simp⟩) (Or.inl ⟨by simp, by simp [f3, e6.symm]⟩), ?_⟩
    exact P.extends (X := {e}) (by simpa using hd') sI (by rintro _ rfl; exact ⟨S.ve, fun i hi => no i (sI.sub hi)⟩)
      S.noExtra (by intro h; simp [or_comm])
  have sig3 : ∀ k ∈ hors, k ≠ d → k ≠ d' → Sigma x v A {e, f, g k} := by
    intro k hk k1 k2
    obtain ⟨I, sI, -⟩ := sol_one k hk
    refine ⟨choice _ (by rintro _ (rfl | rfl | rfl); exacts [S.ve, S.vf, P.hor k hk])
      (Or.inr ⟨by simp [e1.symm, f1.symm, P.inj hd hk k1.symm], by simp⟩)
      (Or.inr ⟨by simp [e3.symm, f3.symm, P.inj hd' hk k2.symm], by simp⟩), ?_⟩
    refine P.extends (X := {e, f}) (by simpa using hk) sI ?_ S.noExtra (by intro h; simp; tauto)
    rintro _ (rfl | rfl)
    exacts [⟨S.ve, fun i hi => no i (sI.sub hi)⟩, ⟨S.vf, fun i hi => no' i (sI.sub hi)⟩]
  have p1 := P.hor d hd; have p3 := P.hor d' hd'; have p4 := P.hor r hr; have p5 := P.hor s hs'
  have p2 := S.ve; have p6 := S.vf
  have q2 := P.inj hd hr rd.symm; have q3 := P.inj hd hs' sd.symm
  have q4 := P.inj hd' hr rf.symm; have q5 := P.inj hd' hs' sf.symm; have q6 := P.inj hr hs' rs
  have a1 := P.apart hd hd'; have a2 := P.apart hd hr; have a3 := P.apart hd hs'; have a4 := P.apart hd' hr
  have a5 := P.apart hd' hs'; have a6 := P.apart hr hs'
  have u3 := uniq d' hd' dd; have u4 := uniq r hr rd; have u5 := uniq s hs' sd
  have w1 := uniq' d hd dd.symm; have w4 := uniq' r hr rf; have w5 := uniq' s hs' sf
  have w1' : ¬Orth x (g d) f := fun h => w1 (orth_symm h)
  have e1' := e1.symm; have f1' := f1.symm; have f3' := f3.symm
  refine H.family (c := c6t) (f := six (g d) e (g d') f (g r) (g s)) ⟨?_, ?_, ?_, ?_⟩ (by unfold Cfg.Ok; decide) hs.h6t
    hN ?_
  · intro i i1 i2; simp only [c6t] at i2; interval_cases i <;> assumption
  · intro h vh
    rcases S.all h vh with ⟨k, hk, rfl⟩ | rfl | rfl
    · rcases cov k hk with rfl | rfl | rfl | rfl
      exacts [⟨1, by simp, by simp [c6t], rfl⟩, ⟨3, by simp, by simp [c6t], rfl⟩, ⟨5, by simp, by simp [c6t], rfl⟩,
        ⟨6, by simp, by simp [c6t], rfl⟩]
    · exact ⟨2, by simp, by simp [c6t], rfl⟩
    · exact ⟨4, by simp, by simp [c6t], rfl⟩
  · intro i j i1 ij j2
    simp only [c6t] at j2
    interval_cases j <;> interval_cases i <;> assumption
  · intro i j i1 ij j2
    simp only [c6t] at j2 ⊢
    interval_cases j <;> interval_cases i <;>
      simp [six, de, df, a1, a2, a3, a4, a5, a6, u3, u4, u5, w1', w4, w5, nef]
  · intro L hL
    simp only [c6t, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl
    · convert sig1 using 1; ext h; simp [im, six]
    · convert sig2 using 1; ext h; simp [im, six]
    · convert sig3 r hr rd rf using 1; ext h; simp [im, six]
    · convert sig3 s hs' sd sf using 1; ext h; simp [im, six]

/-- `e` and `f` are at a right angle; `e` is at a right angle to none of the fifteen. -/
theorem Placed.six_out [Finite V] (P : Placed x v A L l g) (H : Counter x v A R) (hs : SmallSides) {e f : V}
    (S : Six P e f) (ef : Orth x e f) (no : ∀ i ∈ actives, ¬Orth x (l i) e) (hN : R.ncard ≤ 9) : False := by
  have hx := H.rays
  have en : ∀ k ∈ hors, ¬Orth x e (g k) := fun k hk h => S.nf k hk (mate_unique hx S.ve S.vf (P.hor k hk) ef h)
  have fn : ∀ k ∈ hors, ¬Orth x f (g k) := fun k hk h =>
    S.ne k hk (mate_unique hx S.vf S.ve (P.hor k hk) (orth_symm ef) h)
  -- `f` is at a right angle to at most one of the fifteen
  have one : ∃ i, ∀ j ∈ actives, Orth x (l j) f → j = i := by
    by_cases h : ∃ i ∈ actives, Orth x (l i) f
    · obtain ⟨i, hi, h1⟩ := h
      refine ⟨i, fun j hj h2 => ?_⟩
      by_contra hij
      obtain ⟨m, hm, m53, mi, m19⟩ := table6 i hi
      -- both rays and `v` are at a right angle to `f`: the direction is the common one
      have key : Dir (x f) (L (cl m)) := by
        have hv := P.fif.state
        have z1 : ⟪L (cl m), x (l i)⟫_ℝ = 0 := by
          rw [(Dir.refl _).inner (P.fif.dir i hi), L.inner_map_map]; exact (cl_zero m53 (act_lt hi)).2 mi
        have z2 : ⟪L (cl m), x v⟫_ℝ = 0 := by
          rw [(Dir.refl _).inner hv, L.inner_map_map]; exact (cl_zero m53 (by norm_num)).2 m19
        have na := (P.fif.sub (P.fif.mem i hi)).1
        exact dir_perp' (hx.ne_zero v) (hx.not_parallel v _ na.symm) (hx.ne_zero f)
          ((map_ne_zero_iff L L.injective).2 (cl_ne m53)) (orth_symm h1) (orth_symm S.vf) z1 z2
      have mj := (orth_iff m53 (act_lt hj) key (P.fif.dir j hj)).1 (orth_symm h2)
      have mh := table8 m hm i hi mi j hj (Ne.symm hij) mj
      exact S.nf m mh (not_dir hx.not_parallel (Dir.trans key (Dir.symm (P.dir m mh)))).symm
    · push Not at h
      exact ⟨0, fun j hj h2 => absurd h2 (h j hj)⟩
  obtain ⟨i0, hi0⟩ := one
  have h8 : 8 ∈ hors := by decide
  have h10 : 10 ∈ hors := by decide
  have h15 : 15 ∈ hors := by decide
  have h18 : 18 ∈ hors := by decide
  have choice : ∀ T : Set V, T ⊆ horizontal x v → (e ∈ T ∧ f ∉ T ∨ e ∉ T ∧ f ∈ T) → Choice x v T := by
    intro T sub h1
    have edge : ∀ h k, Orth x v h → Orth x v k → Orth x h k → h = e ∧ k = f ∨ h = f ∧ k = e := by
      intro h k vh vk hk
      rcases S.all h vh with ⟨i, hi, rfl⟩ | rfl | rfl <;> rcases S.all k vk with ⟨j, hj, rfl⟩ | rfl | rfl
      · exact absurd hk (P.apart hi hj)
      · exact absurd (orth_symm hk) (en i hi)
      · exact absurd (orth_symm hk) (fn i hi)
      · exact absurd hk (en j hj)
      · exact absurd hk (orth_irr hx _)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd hk (fn j hj)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd hk (orth_irr hx _)
    refine ⟨sub, fun h hh k hk o => ?_, fun h k vh vk o => ?_⟩
    · rcases edge h k (sub hh) (sub hk) o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · rcases edge h k vh vk o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have sig1 : ∀ k ∈ hors, Sigma x v A {e, g k} := by
    intro k hk
    obtain ⟨I, sI, -⟩ := sol_one k hk
    refine ⟨choice _ (by rintro _ (rfl | rfl); exacts [S.ve, P.hor k hk])
      (Or.inl ⟨by simp, by simp [S.ef.symm, S.nf k hk]⟩), ?_⟩
    exact P.extends (X := {e}) (by simpa using hk) sI (by rintro _ rfl; exact ⟨S.ve, fun i hi => no i (sI.sub hi)⟩)
      S.noExtra (by intro h; simp [or_comm])
  have sig2 : Sigma x v A {f, g 8} := by
    obtain ⟨I, sI, hI⟩ := sol_avoid i0
    refine ⟨choice _ (by rintro _ (rfl | rfl); exacts [S.vf, P.hor 8 h8])
      (Or.inr ⟨by simp [S.ef, S.ne 8 h8], by simp⟩), ?_⟩
    refine P.extends (X := {f}) (by simp [hors]) sI ?_ S.noExtra (by intro h; simp [or_comm])
    rintro _ rfl
    exact ⟨S.vf, fun i hi h => hI (hi0 i (sI.sub hi) h ▸ hi)⟩
  have p1 := S.ve; have p2 := S.vf; have p3 := P.hor 8 h8; have p4 := P.hor 10 h10; have p5 := P.hor 15 h15
  have p6 := P.hor 18 h18
  have q1 := S.ef; have q2 := S.ne 8 h8; have q3 := S.ne 10 h10; have q4 := S.ne 15 h15; have q5 := S.ne 18 h18
  have r2 := S.nf 8 h8; have r3 := S.nf 10 h10; have r4 := S.nf 15 h15; have r5 := S.nf 18 h18
  have t1 := P.inj h8 h10 (by norm_num); have t2 := P.inj h8 h15 (by norm_num); have t3 := P.inj h8 h18 (by norm_num)
  have t4 := P.inj h10 h15 (by norm_num); have t5 := P.inj h10 h18 (by norm_num); have t6 := P.inj h15 h18 (by norm_num)
  have a1 := P.apart h8 h10; have a2 := P.apart h8 h15; have a3 := P.apart h8 h18; have a4 := P.apart h10 h15
  have a5 := P.apart h10 h18; have a6 := P.apart h15 h18
  refine H.family (c := c6o) (f := six e f (g 8) (g 10) (g 15) (g 18)) ⟨?_, ?_, ?_, ?_⟩ (by unfold Cfg.Ok; decide)
    hs.h6o hN ?_
  · intro i i1 i2; simp only [c6o] at i2; interval_cases i <;> assumption
  · intro h vh
    rcases S.all h vh with ⟨k, hk, rfl⟩ | rfl | rfl
    · simp only [hors, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      exacts [⟨3, by simp, by simp [c6o], rfl⟩, ⟨4, by simp, by simp [c6o], rfl⟩, ⟨5, by simp, by simp [c6o], rfl⟩,
        ⟨6, by simp, by simp [c6o], rfl⟩]
    · exact ⟨1, by simp, by simp [c6o], rfl⟩
    · exact ⟨2, by simp, by simp [c6o], rfl⟩
  · intro i j i1 ij j2
    simp only [c6o] at j2
    interval_cases j <;> interval_cases i <;> assumption
  · intro i j i1 ij j2
    simp only [c6o] at j2 ⊢
    interval_cases j <;> interval_cases i <;>
      simp [six, ef, a1, a2, a3, a4, a5, a6, en 8 h8, en 10 h10, en 15 h15, en 18 h18, fn 8 h8, fn 10 h10, fn 15 h15,
        fn 18 h18]
  · intro L hL
    simp only [c6o, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · convert sig1 8 h8 using 1; ext h; simp [im, six]
    · convert sig1 10 h10 using 1; ext h; simp [im, six]
    · convert sig2 using 1; ext h; simp [im, six]

/-- **Six horizontal rays.** -/
theorem Placed.six [Finite V] (P : Placed x v A L l g) (H : Counter x v A R) (hs : SmallSides) {e f : V}
    (S : Six P e f) (hN : R.ncard ≤ 9) : False := by
  have hx := H.rays
  by_cases ef : Orth x e f
  · -- one of the two is at a right angle to none of the fifteen
    by_cases h1 : ∀ i ∈ actives, ¬Orth x (l i) e
    · exact P.six_out H hs S ef h1 hN
    by_cases h2 : ∀ i ∈ actives, ¬Orth x (l i) f
    · exact P.six_out H hs S.symm (orth_symm ef) h2 hN
    push Not at h1 h2
    obtain ⟨i, hi, h1⟩ := h1
    obtain ⟨j, hj, h2⟩ := h2
    have key : ∀ {i} {e : V}, i ∈ actives → Orth x v e → Orth x (l i) e → ∃ m ∈ horC, m < 53 ∧ o m i = true ∧
        Dir (x e) (L (cl m)) := by
      intro i e hi ve h1
      obtain ⟨m, hm, m53, mi, m19⟩ := table6 i hi
      refine ⟨m, hm, m53, mi, ?_⟩
      have z1 : ⟪L (cl m), x (l i)⟫_ℝ = 0 := by
        rw [(Dir.refl _).inner (P.fif.dir i hi), L.inner_map_map]; exact (cl_zero m53 (act_lt hi)).2 mi
      have z2 : ⟪L (cl m), x v⟫_ℝ = 0 := by
        rw [(Dir.refl _).inner P.fif.state, L.inner_map_map]; exact (cl_zero m53 (by norm_num)).2 m19
      have na := (P.fif.sub (P.fif.mem i hi)).1
      exact dir_perp' (hx.ne_zero v) (hx.not_parallel v _ na.symm) (hx.ne_zero e)
        ((map_ne_zero_iff L L.injective).2 (cl_ne m53)) (orth_symm h1) (orth_symm ve) z1 z2
    obtain ⟨m, hm, m53, mi, dm⟩ := key hi S.ve h1
    obtain ⟨m', hm', m53', mj, dm'⟩ := key hj S.vf h2
    have := table7 m hm i hi mi m' hm' ((orth_iff m53 m53' dm dm').1 ef) j hj
    rw [mj] at this; exact absurd this (by decide)
  · by_cases h1 : ∃ d ∈ hors, Orth x (g d) e
    · obtain ⟨d, hd, de⟩ := h1
      by_cases h2 : ∃ d ∈ hors, Orth x (g d) f
      · obtain ⟨d', hd', df⟩ := h2
        exact P.six_two H hs S hd hd' de df hN
      · push Not at h2
        exact P.six_one H hs S hd de h2 ef hN
    · push Not at h1
      by_cases h2 : ∃ d ∈ hors, Orth x (g d) f
      · obtain ⟨d', hd', df⟩ := h2
        exact P.six_one H hs S.symm hd' df h1 (fun h => ef (orth_symm h)) hN
      · -- no right angle at all
        push Not at h2
        obtain ⟨a, b, va, vb, ab⟩ := H.edge
        rcases S.all a va with ⟨i, hi, rfl⟩ | rfl | rfl <;> rcases S.all b vb with ⟨j, hj, rfl⟩ | rfl | rfl
        exacts [P.apart hi hj ab, h1 i hi ab, h2 i hi ab, h1 j hj (orth_symm ab), orth_irr hx _ ab, ef ab,
          h2 j hj (orth_symm ab), ef (orth_symm ab), orth_irr hx _ ab]

end

end OneSide
