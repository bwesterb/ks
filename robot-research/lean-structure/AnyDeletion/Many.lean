import AnyDeletion.Overlap

/-!
# Two missed bases or more give twelve rays (064j sections 1 and 2)
-/

open scoped InnerProductSpace
open TriangleRules CosineField OneFailure SignField

namespace AnyDeletion

variable {V : Type} {x : V → E} {T : Set V} {v : V}

theorem Inside.sq (h : Inside x T v) : OneCut.NoSquare (orthGraph x) := OneCut.noSquare_orthGraph h.rays

/-- Two common neighbours of two joined points are equal. -/
theorem apex {G : SimpleGraph V} (sq : OneCut.NoSquare G) {a b s t : V} (ab : G.Adj a b) (sa : G.Adj s a) (sb : G.Adj s b) (ta : G.Adj t a) (tb : G.Adj t b) : s = t := by
  by_contra n
  exact sq s a t b n ab.ne sa ta.symm tb sb.symm

/-- `S` misses some base. -/
theorem Inside.missed (h : Inside x T v) : ∃ a b, Base (orthGraph x) v a b ∧ a ∉ T ∧ b ∉ T := by
  obtain ⟨p, p0, hp, -⟩ := exists_perp (x v) (x v)
  obtain ⟨a, b, d, hb, ha, hb', hd⟩ := h.hard T h.colouring.indep p p0 fun n hn nT => by
    rcases hn with hn | rfl
    exacts [absurd hn nT, by rw [real_inner_comm]; exact hp]
  by_cases av : a = v
  · subst av; exact ⟨b, d, hb, hb', hd⟩
  by_cases bv : b = v
  · subst bv; exact ⟨a, d, Base.rot hb, ha, hd⟩
  by_cases dv : d = v
  · subst dv; exact ⟨a, b, ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩, ha, hb'⟩
  rcases h.colouring.met a b d hb av bv dv with m | m | m
  exacts [absurd m ha, absurd m hb', absurd m hd]

/-- A base avoiding `v` with no ray in `c` contains a ray of `T`, and its two other rays are not in `T`. -/
theorem centre_of (hi : ∀ a ∈ T, ∀ b ∈ T, ¬(orthGraph x).Adj a b) {c : Set V} {a b d : V} (hb : Base (orthGraph x) a b d) (ha : a ∉ c) (hb' : b ∉ c) (hd : d ∉ c)
    (m : a ∈ T ∨ b ∈ T ∨ d ∈ T) : ∃ s y z, s ∈ T ∧ Base (orthGraph x) s y z ∧ s ∉ c ∧ y ∉ c ∧ z ∉ c ∧ y ∉ T ∧ z ∉ T := by
  rcases m with m | m | m
  · exact ⟨a, b, d, m, hb, ha, hb', hd, fun k => hi a m b k hb.1, fun k => hi a m d k hb.2.1⟩
  · exact ⟨b, a, d, m, Base.rot hb, hb', ha, hd, fun k => hi b m a k hb.1.symm, fun k => hi b m d k hb.2.2⟩
  · exact ⟨d, a, b, m, ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩, hd, ha, hb', fun k => hi d m a k hb.2.1.symm, fun k => hi d m b k hb.2.2.symm⟩

/-- Section 2: a base at a blocker of `v` whose two leaves are not at a right angle to `v`. -/
theorem Inside.select (h : Inside x T v) : ∃ y z, y ≠ z ∧ y ∉ T ∧ z ∉ T ∧ y ≠ v ∧ z ≠ v ∧ ¬(orthGraph x).Adj v y ∧ ¬(orthGraph x).Adj v z := by
  have d := h.colouring
  obtain ⟨a, b, e, hb, ha, hb', he⟩ := h.hard {t | t = v ∨ t ∈ T ∧ ¬(orthGraph x).Adj v t} (by
    rintro a (rfl | ⟨ha, na⟩) b (rfl | ⟨hb, nb⟩) k
    exacts [k.ne rfl, nb k, na k.symm, d.indep a ha b hb k]) (x v) (h.rays.ne_zero v) (fun n hn nc => by
    rcases hn with hn | rfl
    · by_contra o
      exact nc (Or.inr ⟨hn, fun k => o (by rw [real_inner_comm]; exact k.2)⟩)
    · exact absurd (Or.inl rfl) nc)
  have nv : ∀ {w}, w ∉ {t | t = v ∨ t ∈ T ∧ ¬(orthGraph x).Adj v t} → w ≠ v := fun hw e => hw (Or.inl e)
  obtain ⟨s, y, z, sT, hb, hs, hy, hz, yT, zT⟩ := centre_of d.indep hb ha hb' he (d.met a b e hb (nv ha) (nv hb') (nv he))
  have vs : (orthGraph x).Adj v s := by by_contra k; exact hs (Or.inr ⟨sT, k⟩)
  exact ⟨y, z, hb.2.2.ne, yT, zT, nv hy, nv hz, fun k => h.sq v s z y (nv hz).symm hb.1.ne vs hb.2.1 hb.2.2.symm k.symm,
    fun k => h.sq v s y z (nv hy).symm hb.2.1.ne vs hb.1 hb.2.2 k.symm⟩

/-- Every axis has a blocker, and no ray of `T` blocks two axes. -/
theorem Inside.axis (h : Inside x T v) {p : V} (hp : p = v ∨ Mate x T v p) : p ∉ T ∧ (∃ t ∈ T, (orthGraph x).Adj p t) ∧ (p = v ∨ (orthGraph x).Adj v p) := by
  rcases hp with rfl | ⟨b, hb, pT, -⟩
  · exact ⟨h.colouring.out, h.blocked, Or.inl rfl⟩
  · exact ⟨pT, h.maximal p pT hb.1.ne.symm, Or.inr hb.1⟩

theorem Inside.one_axis (h : Inside x T v) {p q s : V} (hp : p = v ∨ Mate x T v p) (hq : q = v ∨ Mate x T v q) (sT : s ∈ T) (ps : (orthGraph x).Adj p s) (qs : (orthGraph x).Adj q s) : p = q := by
  have sv : s ≠ v := fun e => h.colouring.out (e ▸ sT)
  have go : ∀ {q}, Mate x T v q → (orthGraph x).Adj q s → ¬(orthGraph x).Adj v s := fun {q} ⟨b, hb, _, bT⟩ qs vs =>
    bT (apex h.sq hb.1 vs.symm qs.symm hb.2.1.symm hb.2.2.symm ▸ sT)
  rcases hp with rfl | hp <;> rcases hq with rfl | hq
  · rfl
  · exact absurd ps (go hq qs)
  · exact absurd qs (go hp ps)
  · by_contra n
    obtain ⟨b, hb, -⟩ := hp
    obtain ⟨b', hb', -⟩ := hq
    exact h.sq p s q v n sv ps qs.symm hb'.1.symm hb.1

/-- **The count of section 2**: `k` axes need `k` blockers, and there are two more rays. -/
theorem Inside.count [Fintype V] (h : Inside x T v) (A : Finset V) (hA : ∀ p ∈ A, p = v ∨ Mate x T v p) : 2 * A.card + 2 ≤ Fintype.card V := by
  classical
  have ex : ∀ p : A, ∃ t ∈ T, (orthGraph x).Adj p.1 t := fun p => (h.axis (hA p.1 p.2)).2.1
  choose u uT hu using ex
  have inj : Function.Injective u := fun p q e => Subtype.ext (h.one_axis (hA p.1 p.2) (hA q.1 q.2) (uT p) (hu p) (e ▸ hu q))
  obtain ⟨y, z, yz, yT, zT, yv, zv, ny, nz⟩ := h.select
  have nA : ∀ w, w ≠ v → ¬(orthGraph x).Adj v w → w ∉ A := fun w wv n hw => (h.axis (hA w hw)).2.2.elim wv n
  let B := Finset.univ.image u
  have hB : ∀ t ∈ B, t ∈ T := fun t ht => by obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 ht; exact uT p
  have cB : B.card = A.card := by rw [Finset.card_image_of_injective _ inj]; simp
  have d1 : Disjoint A B := Finset.disjoint_left.2 fun p hp hb => (h.axis (hA p hp)).1 (hB p hb)
  have d2 : Disjoint (A ∪ B) {y, z} := Finset.disjoint_right.2 fun p hp hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases Finset.mem_union.1 hb with k | k <;> rcases hp with rfl | rfl
    exacts [nA _ yv ny k, nA _ zv nz k, yT (hB _ k), zT (hB _ k)]
  have := Finset.card_le_univ ((A ∪ B) ∪ {y, z})
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, cB, Finset.card_pair yz] at this
  omega

/-- **Two missed bases: at least twelve rays.** -/
theorem Inside.twelve_of_two [Fintype V] (h : Inside x T v) {a b a' b' : V} (hb : Base (orthGraph x) v a b) (ha : a ∉ T) (hb' : b ∉ T) (hc : Base (orthGraph x) v a' b')
    (ha' : a' ∉ T) (hc' : b' ∉ T) (n1 : a' ≠ a) (n2 : a' ≠ b) : 12 ≤ Fintype.card V := by
  classical
  obtain ⟨m1, m2, m3, m4⟩ := (⟨fun e => n1 e.symm, fun e => n2 (apex h.sq hb.1 hb.2.1.symm hb.2.2.symm hc.1.symm (e ▸ hc.2.2)).symm,
    fun e => n2 e.symm, fun e => n1 (apex h.sq hb.2.1 hb.1.symm hb.2.2 hc.1.symm (e ▸ hc.2.2)).symm⟩ : a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b')
  have c := h.count {v, a, b, a', b'} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr ⟨_, hb, ha, hb'⟩, Or.inr ⟨_, Base.swap hb, hb', ha⟩, Or.inr ⟨_, hc, ha', hc'⟩, Or.inr ⟨_, Base.swap hc, hc', ha'⟩])
  have : ({v, a, b, a', b'} : Finset V).card = 5 := by
    have k1 := hb.1.ne; have k2 := hb.2.1.ne; have k3 := hb.2.2.ne; have k4 := hc.1.ne; have k5 := hc.2.1.ne; have k6 := hc.2.2.ne
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] <;> tauto
  omega

/-- **Otherwise `T` misses one base**, and `v` is its axis 0. -/
theorem Inside.one_or_twelve [Fintype V] (h : Inside x T v) : 12 ≤ Fintype.card V ∨ ∃ F : Fin 3 → V, F 0 = v ∧ IsOneFailure (orthGraph x) T F := by
  obtain ⟨a, b, hb, ha, hb'⟩ := h.missed
  by_cases k : ∃ a' b', Base (orthGraph x) v a' b' ∧ a' ∉ T ∧ b' ∉ T ∧ a' ≠ a ∧ a' ≠ b
  · obtain ⟨a', b', hc, h1, h2, h3, h4⟩ := k
    exact Or.inl (h.twelve_of_two hb ha hb' hc h1 h2 h3 h4)
  push Not at k
  refine Or.inr ⟨![v, a, b], rfl, ?_, h.colouring.indep, ?_, fun p q r hc => ?_⟩
  · intro i j ij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | exact hb.1 | exact hb.2.1 | exact hb.2.2 | exact hb.1.symm | exact hb.2.1.symm | exact hb.2.2.symm
  · intro i; fin_cases i; exacts [h.colouring.out, ha, hb']
  · by_contra m
    push Not at m
    obtain ⟨p', q', r', m⟩ := m
    have key : ∀ q r, Base (orthGraph x) v q r → q ∉ T → r ∉ T → ∀ i, ![v, a, b] i = v ∨ ![v, a, b] i = q ∨ ![v, a, b] i = r := fun q r hc hq hr i => by
      have e1 : q = a ∨ q = b := by by_contra n; push Not at n; exact n.2 (k q r hc hq hr n.1)
      have e2 : r = a ∨ r = b := by by_contra n; push Not at n; exact n.2 (k r q (Base.swap hc) hr hq n.1)
      have ne := hc.2.2.ne
      fin_cases i
      · exact Or.inl rfl
      · change a = v ∨ a = q ∨ a = r
        rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> tauto
      · change b = v ∨ b = q ∨ b = r
        rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> tauto
    obtain ⟨i, m⟩ := m
    by_cases pv : p = v; · subst pv; have := key q r hc q' r' i; tauto
    by_cases qv : q = v; · subst qv; have := key p r (Base.rot hc) p' r' i; tauto
    by_cases rv : r = v; · subst rv; have := key p q ⟨hc.2.1.symm, hc.2.2.symm, hc.1⟩ p' q' i; tauto
    rcases h.colouring.met p q r hc pv qv rv with m | m | m <;> contradiction

end AnyDeletion
