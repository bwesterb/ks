import ForcedZeroBound.Example

/-! # From a selection to a colouring (091m, section 3)

`no_ks`: a selection of active rays without the four conflicts extends to a colouring with the pole `X` at zero, so the family is colourable.  `choice_ks`: a choice extends to a
colouring with `X` at one. -/

open scoped InnerProductSpace
open Classical
open TriangleRules (E IsKS orthGraph)
open TwoThreefold (bases mul mem_bases base_eq noSquare unc)
open BowTies (IsRays)
open NineOff (numB)

namespace ForcedZeroBound

variable {V : Type} [Fintype V] {x : V → E} {A : Finset V} {P : Finset (Finset V)} {X : V}

/-- The neighbours of `X` are horizontal. -/
theorem third_eq (h : IsKS x) {t : Finset V} (ht : t ∈ bases (orthGraph x)) {u v w : V} (ut : u ∈ t) (vt : v ∈ t) (uv : (orthGraph x).Adj u v) (wu : (orthGraph x).Adj u w)
    (wv : (orthGraph x).Adj v w) : w ∈ t := by
  have b : ({u, v, w} : Finset V) ∈ bases (orthGraph x) := by
    refine mem_bases.2 ⟨fun a ha b hb n => ?_, Finset.card_eq_three.2 ⟨u, v, w, uv.ne, wu.ne, wv.ne, rfl⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first
      | exact absurd rfl n
      | exact uv | exact wu | exact wv | exact uv.symm | exact wu.symm | exact wv.symm
  rw [base_eq (noSquare h) ht b uv.ne ut vt (by simp) (by simp)]; simp

theorem adj_of {t : Finset V} (ht : t ∈ bases (orthGraph x)) {u v : V} (ut : u ∈ t) (vt : v ∈ t) (n : u ≠ v) : (orthGraph x).Adj u v := (mem_bases.1 ht).1 u ut v vt n

/-- **The completion.** -/
theorem no_ks (h : IsKS x) {S : Finset V} (act : ∀ a ∈ A, a ≠ X ∧ ¬(orthGraph x).Adj X a) (T : Selection x (x X) A P S)
    (b0 : ∀ t ∈ bases (orthGraph x), X ∉ t → (∀ a ∈ t, ¬(orthGraph x).Adj X a) → t ⊆ A)
    (b1 : ∀ t ∈ bases (orthGraph x), X ∉ t → ∀ k ∈ t, (orthGraph x).Adj X k → t.erase k ∈ P) : False := by
  set G := orthGraph x with hG
  -- forced to one, not forced to zero, and the free choice in a base with `X`
  let F : V → Prop := fun k => ∃ t ∈ bases G, X ∉ t ∧ k ∈ t ∧ ∀ b ∈ t.erase k, b ∉ S
  let Z : V → Prop := fun k => ∀ a ∈ S, ¬G.Adj k a
  let r : V → Fin (Fintype.card V) := Fintype.equivFin V
  let Q : V → Prop := fun k => Z k ∧ ∃ m, G.Adj X m ∧ G.Adj k m ∧ ¬F m ∧ (¬Z m ∨ r k < r m)
  have nor : ∀ {t k}, t ∈ bases G → k ∈ t → Normal x (t.erase k) (x k) := fun {t k} ht kt =>
    ⟨h.ne_zero k, fun a ha => (adj_of ht kt (Finset.mem_erase.1 ha).2 (Finset.mem_erase.1 ha).1.symm).2⟩
  have partner : ∀ {k m m'}, G.Adj X k → G.Adj X m → G.Adj k m → G.Adj X m' → G.Adj k m' → m = m' := fun {k m m'} a1 a2 a3 a4 a5 => by
    have b : ({X, k, m} : Finset V) ∈ bases G := by
      refine mem_bases.2 ⟨fun a ha b hb n => ?_, Finset.card_eq_three.2 ⟨X, k, m, a1.ne, a2.ne, a3.ne, rfl⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first
        | exact absurd rfl n
        | assumption
        | exact a1.symm | exact a2.symm | exact a3.symm
    have m1 := third_eq h b (u := X) (v := k) (w := m') (by simp) (by simp) a1 a4 a5
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1
    rcases m1 with e | e | e
    exacts [absurd e.symm a4.ne, absurd e.symm a5.ne, e.symm]
  have FS : ∀ {k a}, G.Adj X k → F k → a ∈ S → ¬G.Adj k a := fun {k a} xk ⟨t, t1, t2, t3, t4⟩ ha e =>
    T.three _ (b1 t t1 t2 k t3 xk) t4 (x k) (nor t1 t3) a ha e.2
  have FF : ∀ {k m}, G.Adj X k → G.Adj X m → F k → F m → ¬G.Adj k m := by
    rintro k m xk xm ⟨t, t1, t2, t3, t4⟩ ⟨s, s1, s2, s3, s4⟩ e
    by_cases q : t.erase k = s.erase m
    · have c := Finset.card_erase_of_mem t3
      rw [(mem_bases.1 t1).2] at c
      obtain ⟨a, b, ab, e2⟩ := Finset.card_eq_two.1 c
      have at' : a ∈ t.erase k := by rw [e2]; simp
      have bt : b ∈ t.erase k := by rw [e2]; simp
      have ma := adj_of s1 (Finset.mem_erase.1 (q ▸ at')).2 s3 (Finset.mem_erase.1 (q ▸ at')).1
      have mb := adj_of s1 (Finset.mem_erase.1 (q ▸ bt)).2 s3 (Finset.mem_erase.1 (q ▸ bt)).1
      have mt := third_eq h t1 (Finset.mem_erase.1 at').2 (Finset.mem_erase.1 bt).2 (adj_of t1 (Finset.mem_erase.1 at').2 (Finset.mem_erase.1 bt).2 ab) ma mb
      have : m ∈ t.erase k := Finset.mem_erase.2 ⟨e.ne', mt⟩
      rw [q] at this; exact (Finset.mem_erase.1 this).1 rfl
    · exact T.four _ (b1 t t1 t2 k t3 xk) _ (b1 s s1 s2 m s3 xm) q t4 s4 _ _ (nor t1 t3) (nor s1 s3) e.2
  have QF : ∀ {k m}, G.Adj X k → G.Adj X m → Q k → F m → ¬G.Adj k m := fun {k m} xk xm ⟨_, m', a, b, c, _⟩ fm e =>
    c (partner xk xm e a b ▸ fm)
  have QQ : ∀ {k m}, G.Adj X k → G.Adj X m → Q k → Q m → ¬G.Adj k m := by
    rintro k m xk xm ⟨z1, m', a, b, -, c⟩ ⟨z2, k', a', b', -, c'⟩ e
    obtain rfl := partner xk xm e a b
    obtain rfl := partner xm xk e.symm a' b'
    rcases c with c | c
    · exact c z2
    · rcases c' with c' | c'
      · exact c' z1
      · exact lt_asymm c c'
  obtain ⟨t, ht, miss⟩ := unc h ({a | a ∈ S} ∪ {k | G.Adj X k ∧ (F k ∨ Q k)}) (by
    rintro u (hu | ⟨xu, hu⟩) v (hv | ⟨xv, hv⟩) e
    · exact T.one u hu v hv e.1 e.2
    · rcases hv with hv | hv
      · exact FS xv hv hu e.symm
      · exact hv.1 u hu e.symm
    · rcases hu with hu | hu
      · exact FS xu hu hv e
      · exact hu.1 v hv e
    · rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact FF xu xv hu hv e
      · exact QF xv xu hv hu e.symm
      · exact QF xu xv hu hv e
      · exact QQ xu xv hu hv e)
  have mS : ∀ v ∈ t, v ∉ S := fun v hv k => miss v hv (Or.inl k)
  have mH : ∀ v ∈ t, G.Adj X v → ¬F v ∧ ¬Q v := fun v hv a => ⟨fun k => miss v hv (Or.inr ⟨a, Or.inl k⟩), fun k => miss v hv (Or.inr ⟨a, Or.inr k⟩)⟩
  by_cases Xt : X ∈ t
  · obtain ⟨k, kt, kX, -⟩ := TwoThreefold.third ht X X
    obtain ⟨m, mt, mX, mk⟩ := TwoThreefold.third ht X k
    have xk := adj_of ht Xt kt kX.symm
    have xm := adj_of ht Xt mt mX.symm
    have km := adj_of ht kt mt mk.symm
    obtain ⟨fk, qk⟩ := mH k kt xk
    obtain ⟨fm, qm⟩ := mH m mt xm
    have one : Z k ∨ Z m := by
      by_contra n
      push Not at n
      obtain ⟨zk, zm⟩ := n
      simp only [Z] at zk zm
      push Not at zk zm
      obtain ⟨a, ha, ka⟩ := zk
      obtain ⟨b, hb, mb⟩ := zm
      by_cases ab : a = b
      · subst ab
        exact mS a (third_eq h ht kt mt km ka mb) ha
      · exact T.two a ha b hb ab (x k) (x m) (h.ne_zero _) (h.ne_zero _) xk.symm.2 xm.symm.2 ka.2 mb.2 km.2
    by_cases zk : Z k
    · by_cases zm : Z m
      · rcases lt_trichotomy (r k) (r m) with l | l | l
        · exact qk ⟨zk, m, xm, km, fm, Or.inr l⟩
        · exact km.ne ((Fintype.equivFin V).injective l)
        · exact qm ⟨zm, k, xk, km.symm, fk, Or.inr l⟩
      · exact qk ⟨zk, m, xm, km, fm, Or.inl zm⟩
    · exact qm ⟨one.resolve_left zk, k, xk, km.symm, fk, Or.inl zk⟩
  · by_cases hh : ∃ k ∈ t, G.Adj X k
    · obtain ⟨k, kt, xk⟩ := hh
      exact (mH k kt xk).1 ⟨t, ht, Xt, kt, fun b hb => mS b (Finset.mem_erase.1 hb).2⟩
    · push Not at hh
      obtain ⟨a, a1, a2⟩ := T.hits t (Finset.mem_filter.2 ⟨ht, b0 t ht Xt hh⟩)
      exact mS a a1 a2

/-- **Select `X`**: a choice together with `X` is a colouring. -/
theorem choice_ks (h : IsKS x) {c : Finset V} (act : ∀ a ∈ A, a ≠ X ∧ ¬(orthGraph x).Adj X a) (C : Choice x A P c)
    (b0 : ∀ t ∈ bases (orthGraph x), X ∉ t → (∀ a ∈ t, ¬(orthGraph x).Adj X a) → t ⊆ A)
    (b1 : ∀ t ∈ bases (orthGraph x), X ∉ t → ∀ k ∈ t, (orthGraph x).Adj X k → t.erase k ∈ P) : False := by
  obtain ⟨t, ht, miss⟩ := unc h ({X} ∪ {a | a ∈ c}) (by
    rintro u (rfl | hu) v (rfl | hv) e
    · exact e.ne rfl
    · exact (act v (C.sub hv)).2 e
    · exact (act u (C.sub hu)).2 e.symm
    · exact C.indep u hu v hv e)
  have Xt : X ∉ t := fun k => miss X k (Or.inl rfl)
  by_cases hh : ∃ k ∈ t, (orthGraph x).Adj X k
  · obtain ⟨k, kt, xk⟩ := hh
    obtain ⟨a, a1, a2⟩ := C.pairs _ (b1 t ht Xt k kt xk)
    exact miss a (Finset.mem_erase.1 a1).2 (Or.inr a2)
  · push Not at hh
    obtain ⟨a, a1, a2⟩ := C.bases t (Finset.mem_filter.2 ⟨ht, b0 t ht Xt hh⟩)
    exact miss a a1 (Or.inr a2)

end ForcedZeroBound
