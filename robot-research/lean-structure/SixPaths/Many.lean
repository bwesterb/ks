import SixPaths.Path
import Mathlib.Combinatorics.Hall.Basic

/-! # Section 2: many paths with disjoint lists of bases

`T` is a finite list of cliques, `A`, `B` are independent and meet every member of `T`.  If every independent set inside `A ∪ B` misses at
least `D` members of `T`, there are `D` paths with disjoint lists of bases.  The maximum matching of the text is obtained from Hall's
theorem with `s - D` extra points (`s` = number of bases without points of `B`). -/

open Classical Finset

namespace SixPaths

variable {V : Type*} {G : SimpleGraph V} {T : Finset (Finset V)} {A B : Set V}

/-! ### Following an injective partial map -/

section follow
variable {W : Type*} (f : W → Option W)

/-- `m` steps along `f`, as long as possible. -/
def follow (s : W) : ℕ → Option W
  | 0 => some s
  | m + 1 => (follow s m).bind f

variable {f}

theorem follow_add {s u : W} {m : ℕ} (h : follow f s m = some u) (j : ℕ) : follow f s (m + j) = follow f u j := by
  induction j with
  | zero => simpa [follow] using h
  | succ j ih => rw [← add_assoc, follow, ih, follow]

theorem follow_some {s u : W} {m : ℕ} (h : follow f s (m + 1) = some u) : ∃ w, follow f s m = some w ∧ f w = some u := by
  rw [follow, Option.bind_eq_some_iff] at h; exact h

/-- From two points that are no values of `f`, the same point is only reached from the same start in the same number of steps. -/
theorem follow_inj (hf : ∀ u u' w, f u = some w → f u' = some w → u = u') {s s' : W} (hs : ∀ u, f u ≠ some s) (hs' : ∀ u, f u ≠ some s') :
    ∀ m m' u, follow f s m = some u → follow f s' m' = some u → s = s' ∧ m = m' := by
  intro m
  induction m with
  | zero =>
    intro m' u h h'
    obtain rfl : s = u := by simpa [follow] using h
    cases m' with
    | zero => exact ⟨by simpa [follow] using h'.symm, rfl⟩
    | succ m' => obtain ⟨w, -, e⟩ := follow_some h'; exact (hs w e).elim
  | succ m ih =>
    intro m' u h h'
    obtain ⟨w, h1, e⟩ := follow_some h
    cases m' with
    | zero =>
      obtain rfl : s' = u := by simpa [follow] using h'
      exact (hs' w e).elim
    | succ m' =>
      obtain ⟨w', h1', e'⟩ := follow_some h'
      obtain rfl := hf _ _ _ e e'
      obtain ⟨p, q⟩ := ih m' w h1 h1'
      exact ⟨p, by rw [q]⟩

/-- The walk from a point that is no value ends: at a point `u` where `f` is not defined. -/
theorem follow_ends [Fintype W] (hf : ∀ u u' w, f u = some w → f u' = some w → u = u') {s : W} (hs : ∀ u, f u ≠ some s) :
    ∃ m u, follow f s m = some u ∧ f u = none := by
  by_contra! hn
  have all : ∀ m, ∃ u, follow f s m = some u := by
    intro m
    induction m with
    | zero => exact ⟨s, rfl⟩
    | succ m ih =>
      obtain ⟨u, h⟩ := ih
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hn m u h)
      exact ⟨w, by rw [follow, h]; exact hw⟩
  choose g hg using all
  obtain ⟨m, m', hne, e⟩ := Finite.exists_ne_map_eq_of_infinite g
  exact hne (follow_inj hf hs hs m m' (g m) (hg m) (e ▸ hg m')).2

end follow

/-! ### The matching -/

theorem met_le (T : Finset (Finset V)) (c : Set V) : met T c ≤ T.card := card_le_card (filter_subset _ _)

theorem le_met {S T : Finset (Finset V)} {c : Set V} (h : ∀ t ∈ S, t ∈ T ∧ ∃ u ∈ t, u ∈ c) : S.card ≤ met T c := by
  unfold met
  refine card_le_card fun t ht => ?_
  rw [mem_filter]; exact h t ht

/-- **At least `D` paths with disjoint lists of bases**, if every independent set inside `A ∪ B` misses at least `D` bases. -/
theorem many_paths (hT : Cliques G (T : Set (Finset V))) (hA : Independent G A) (hB : Independent G B) (hAB : Disjoint A B)
    (hm : ∀ t ∈ T, ∃ u ∈ t, u ∈ A ∨ u ∈ B) {D : ℕ} (hD : ∀ c, c ⊆ A ∪ B → Independent G c → met T c + D ≤ T.card) :
    ∃ (k : Fin D → ℕ) (a b : Fin D → ℕ → V) (F : Fin D → ℕ → Finset V), (∀ m, IsPath G (T : Set (Finset V)) A B (k m) (a m) (b m) (F m)) ∧
      ∀ m m', m ≠ m' → ∀ i ≤ k m, ∀ j ≤ k m', F m i ≠ F m' j := by
  -- the bases with a point of `A`, those with a point of `B`, the points themselves
  let P : {t // t ∈ T} → Prop := fun t => ∃ u ∈ t.1, u ∈ A
  let Q : {t // t ∈ T} → Prop := fun t => ∃ u ∈ t.1, u ∈ B
  have ex : ∀ t : {t // t ∈ T}, ∃ p : V × V, (P t → p.1 ∈ t.1 ∧ p.1 ∈ A) ∧ (Q t → p.2 ∈ t.1 ∧ p.2 ∈ B) := by
    intro t
    obtain ⟨z, -⟩ := hm t.1 t.2
    by_cases p : P t <;> by_cases q : Q t
    · obtain ⟨u, hu⟩ := p; obtain ⟨w, hw⟩ := q; exact ⟨(u, w), fun _ => hu, fun _ => hw⟩
    · obtain ⟨u, hu⟩ := p; exact ⟨(u, u), fun _ => hu, fun h => (q h).elim⟩
    · obtain ⟨w, hw⟩ := q; exact ⟨(w, w), fun h => (p h).elim, fun _ => hw⟩
    · exact ⟨(z, z), fun h => (p h).elim, fun h => (q h).elim⟩
  choose r hr using ex
  have PQ : ∀ t, ¬P t → Q t := fun t h => by
    obtain ⟨u, hu, h1 | h1⟩ := hm t.1 t.2
    · exact (h ⟨u, hu, h1⟩).elim
    · exact ⟨u, hu, h1⟩
  set sA := (univ.filter fun t => ¬Q t).card with hsA
  have cardT : Fintype.card {t // t ∈ T} = T.card := Fintype.card_coe T
  -- Hall's condition
  let N : {t // P t} → Finset ({t // t ∈ T} ⊕ Fin (sA - D)) := fun t =>
    (univ.filter fun q => match q with | .inl t' => Q t' ∧ G.Adj (r t.1).1 (r t').2 | .inr _ => True)
  have key : ∀ S : Finset {t // P t}, S.card + D ≤ (univ.filter fun t' => Q t' ∧ ∃ t ∈ S, G.Adj (r t.1).1 (r t').2).card + sA := by
    intro S
    let c : Set V := {u | ∃ t ∈ S, u = (r t.1).1} ∪ {w | ∃ t', Q t' ∧ (∀ t ∈ S, ¬G.Adj (r t.1).1 (r t').2) ∧ w = (r t').2}
    have h1 := hD c (by
      rintro u (⟨t, -, rfl⟩ | ⟨t', q, -, rfl⟩)
      · exact Or.inl ((hr t.1).1 t.2).2
      · exact Or.inr ((hr t').2 q).2) (by
      rintro u (⟨t, ht, rfl⟩ | ⟨t', q, h, rfl⟩) w (⟨t2, ht2, rfl⟩ | ⟨t2, q2, h2, rfl⟩) o
      · exact hA _ ((hr t.1).1 t.2).2 _ ((hr t2.1).1 t2.2).2 o
      · exact h2 t ht o
      · exact h t2 ht2 o.symm
      · exact hB _ ((hr t').2 q).2 _ ((hr t2).2 q2).2 o)
    -- the bases met: those of `S`, and those with a point of `B` not joined to `S`
    let M := (univ.filter fun t' => Q t' ∧ ¬∃ t ∈ S, G.Adj (r t.1).1 (r t').2)
    have h2 : (S.map (Function.Embedding.subtype _) ∪ M).card ≤ met T c := by
      rw [← card_map (Function.Embedding.subtype _)]
      refine le_met fun t0 ht0 => ?_
      obtain ⟨t, ht, rfl⟩ := mem_map.1 ht0
      clear ht0
      refine ⟨t.2, ?_⟩
      rcases mem_union.1 ht with ht | ht
      · obtain ⟨t, h, rfl⟩ := mem_map.1 ht
        exact ⟨_, ((hr t.1).1 t.2).1, Or.inl ⟨t, h, rfl⟩⟩
      · obtain ⟨-, q, h⟩ := mem_filter.1 ht
        push Not at h
        exact ⟨_, ((hr t).2 q).1, Or.inr ⟨t, q, h, rfl⟩⟩
    have h3 : Disjoint (S.map (Function.Embedding.subtype _)) M := by
      rw [disjoint_left]
      intro t ht hM
      obtain ⟨t, h, rfl⟩ := mem_map.1 ht
      obtain ⟨-, q, h'⟩ := mem_filter.1 hM
      -- a base with both: its two points are joined
      refine h' ⟨t, h, hT _ t.1.2 ((hr t.1).1 t.2).1 ((hr t.1).2 q).1 fun e => ?_⟩
      exact Set.disjoint_left.1 hAB ((hr t.1).1 t.2).2 (e ▸ ((hr t.1).2 q).2)
    rw [card_union_of_disjoint h3, card_map] at h2
    have h4 : (univ.filter fun t' => Q t' ∧ ∃ t ∈ S, G.Adj (r t.1).1 (r t').2).card + M.card = (univ.filter Q).card := by
      change _ + (univ.filter fun t' => Q t' ∧ ¬∃ t ∈ S, G.Adj (r t.1).1 (r t').2).card = _
      rw [← filter_filter, ← filter_filter]; exact card_filter_add_card_filter_not _
    have h5 : (univ.filter Q).card + sA = T.card := by rw [← cardT, ← card_univ]; exact card_filter_add_card_filter_not _
    omega
  have hDs : D ≤ sA := by simpa using key ∅
  obtain ⟨h, h1, h2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).1 fun S => by
    rcases S.eq_empty_or_nonempty with rfl | ⟨t0, ht0⟩
    · simp
    have k := key S
    set J := univ.filter fun t' => Q t' ∧ ∃ t ∈ S, G.Adj (r t.1).1 (r t').2
    have sub : J.disjSum (univ : Finset (Fin (sA - D))) ⊆ S.biUnion N := by
      rintro (t' | i) hi
      · obtain ⟨-, q, t, ht, o⟩ := mem_filter.1 (inl_mem_disjSum.1 hi)
        exact mem_biUnion.2 ⟨t, ht, mem_filter.2 ⟨mem_univ _, q, o⟩⟩
      · exact mem_biUnion.2 ⟨t0, ht0, mem_filter.2 ⟨mem_univ _, trivial⟩⟩
    have := card_le_card sub
    rw [card_disjSum, card_univ, Fintype.card_fin] at this
    omega
  -- the partial map
  let f : {t // t ∈ T} → Option {t // t ∈ T} := fun t => if p : P t then (h ⟨t, p⟩).getLeft? else none
  have f_some : ∀ u w, f u = some w → ∃ p : P u, h ⟨u, p⟩ = .inl w := fun u w e => by
    by_cases p : P u
    · exact ⟨p, by simpa [f, p] using e⟩
    · simp [f, p] at e
  have f_inj : ∀ u u' w, f u = some w → f u' = some w → u = u' := fun u u' w e e' => by
    obtain ⟨p, q⟩ := f_some u w e
    obtain ⟨p', q'⟩ := f_some u' w e'
    exact congrArg Subtype.val (h1 (q.trans q'.symm))
  have f_step : ∀ u w, f u = some w → P u ∧ Q w ∧ G.Adj (r u).1 (r w).2 := fun u w e => by
    obtain ⟨p, q⟩ := f_some u w e
    have := h2 ⟨u, p⟩
    rw [q] at this
    exact ⟨p, (mem_filter.1 this).2⟩
  have st : ∀ s, ¬Q s → ∀ u, f u ≠ some s := fun s hs u e => hs (f_step u s e).2.1
  have en : ∀ s, ∃ m u, ¬Q s → follow f s m = some u ∧ f u = none := fun s => by
    by_cases c : Q s
    · exact ⟨0, s, fun h => (h c).elim⟩
    · obtain ⟨m, u, h⟩ := follow_ends f_inj (st s c); exact ⟨m, u, fun _ => h⟩
  choose m e he using en
  -- few starts end at a base with a point of `A`
  have bad : (univ.filter fun s => ¬Q s ∧ P (e s)).card ≤ sA - D := by
    have : ∀ s : {s // s ∈ univ.filter fun s => ¬Q s ∧ P (e s)}, ∃ i, h ⟨e s.1, (mem_filter.1 s.2).2.2⟩ = .inr i := by
      rintro ⟨s, hs⟩
      obtain ⟨-, q, p⟩ := mem_filter.1 hs
      have := (he s q).2
      simp only [f, p, dite_true, Sum.getLeft?_eq_none_iff] at this
      exact Sum.isRight_iff.1 this
    choose i hi using this
    have inj : Function.Injective i := by
      rintro ⟨s, hs⟩ ⟨s', hs'⟩ q
      have q1 := congrArg Subtype.val (h1 ((hi _).trans ((congrArg Sum.inr q).trans (hi _).symm)))
      obtain ⟨-, qs, -⟩ := mem_filter.1 hs
      obtain ⟨-, qs', -⟩ := mem_filter.1 hs'
      have k1 := (he s qs).1
      have k2 := (he s' qs').1
      dsimp only at q1
      rw [← q1] at k2
      exact Subtype.ext (follow_inj f_inj (st s qs) (st s' qs') _ _ _ k1 k2).1
    have := Fintype.card_le_of_injective i inj
    rwa [Fintype.card_coe, Fintype.card_fin] at this
  have good : D ≤ (univ.filter fun s => ¬Q s ∧ ¬P (e s)).card := by
    have : (univ.filter fun s => ¬Q s ∧ P (e s)).card + (univ.filter fun s => ¬Q s ∧ ¬P (e s)).card = sA := by
      rw [← filter_filter, ← filter_filter]; exact card_filter_add_card_filter_not _
    omega
  -- a walk from each good start
  have walk : ∀ s, ¬Q s → ¬P (e s) → ∃ k a b F, IsPath G (T : Set (Finset V)) A B k a b F ∧
      ∀ i ≤ k, ∃ j w, follow f s j = some w ∧ F i = w.1 := by
    intro s q p
    obtain ⟨h3, h4⟩ := he s q
    have pre : ∀ i, ∃ w, i ≤ m s → follow f s i = some w := fun i => by
      by_cases c : i ≤ m s
      · by_contra! hn
        have hn : follow f s i = none := by
          by_contra q; obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 q; exact (hn w).2 hw
        have all : ∀ j, follow f s (i + j) = none := fun j => by
          induction j with
          | zero => exact hn
          | succ j ih => rw [← add_assoc, follow, ih]; rfl
        have := all (m s - i)
        rw [show i + (m s - i) = m s by omega, h3] at this
        simp at this
      · exact ⟨s, fun h => (c h).elim⟩
    choose g hg using pre
    have g0 : g 0 = s := by have := hg 0 (Nat.zero_le _); simpa [follow] using this.symm
    have ge : g (m s) = e s := by have := hg (m s) le_rfl; rw [h3] at this; simpa using this.symm
    have gs : ∀ i < m s, f (g i) = some (g (i + 1)) := fun i hi => by
      have := hg (i + 1) hi
      rwa [follow, hg i hi.le] at this
    have W : IsWalk G (T : Set (Finset V)) A B (m s) (fun i => (r (g i)).1) (fun i => (r (g (i + 1))).2) fun i => (g i).1 := by
      refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, fun i _ => (g i).2, fun i hi => ((hr _).1 (f_step _ _ (gs i hi)).1).symm,
        fun i hi => ((hr _).2 (f_step _ _ (gs i hi)).2.1).symm, fun u hu hB => ?_, fun u hu hA => ?_, fun i hi => (f_step _ _ (gs i hi)).2.2⟩
      · rw [h0, g0] at ge
        exact q (PQ s (ge ▸ p))
      · rw [g0] at hu; exact q ⟨u, hu, hB⟩
      · rw [ge] at hu; exact p ⟨u, hu, hA⟩
    obtain ⟨k, -, a, b, F, h5, h6⟩ := W.exists_path
    exact ⟨k, a, b, F, h5, fun i hi => by obtain ⟨j, hj, e⟩ := h6 i hi; exact ⟨j, g j, hg j hj, e⟩⟩
  obtain ⟨φ⟩ : Nonempty (Fin D ↪ {s // s ∈ univ.filter fun s => ¬Q s ∧ ¬P (e s)}) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_fin]; exact good)
  have hφ := fun x => (mem_filter.1 (φ x).2).2
  choose k a b F h3 h4 using fun x => walk (φ x).1 (hφ x).1 (hφ x).2
  refine ⟨k, a, b, F, h3, fun x x' hne i hi j hj q => hne (φ.injective (Subtype.ext ?_))⟩
  obtain ⟨n, w, e1, e2⟩ := h4 x i hi
  obtain ⟨n', w', e1', e2'⟩ := h4 x' j hj
  obtain rfl : w = w' := Subtype.ext (by rw [← e2, ← e2', q])
  exact (follow_inj f_inj (st _ (hφ x).1) (st _ (hφ x').1) _ _ _ e1 e1').1

end SixPaths
