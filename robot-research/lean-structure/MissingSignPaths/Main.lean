import MissingSignPaths.Statement
import MissingSignPaths.Three

/-!
# A missing sign forces alternating paths (math-model 107p): main theorems

READ THIS.  No hypothesis.  The field results of 064i and the second placement of 049d are theorems of `SignField`, `RealEmbeddings`, `EveryDeletion`; `exists_two` is the beginning of
`FieldRecovered.exists_second`, without an interior.
-/

open scoped InnerProductSpace Classical
open TriangleRules OneFailure FieldRecovered
open TwoThreefold (bases mul)

namespace MissingSignPaths

variable {V : Type} {x y : V → E} {S : Set V} {F : Fin 3 → V}

/-- **Two placements** if `K ≠ L`; not yet: that the squared coordinates of the blockers are kept. -/
theorem exists_two [Fintype V] (hc : OneCut.RayCritical x) (h : IsOneFailure (orthGraph x) S F) (hr : SevenPairs.reached x S = Set.univ)
    (hF : CosineField.cosField x ≠ LinearRelations.partField x S) : ∃ (f : Fin 3 → E) (b : V → Fin 3 → ℝ), Orthonormal ℝ f ∧ (∀ i, ∃ r : ℝ, r ≠ 0 ∧ x (F i) = r • f i) ∧
      Two (orthGraph x) F S (co f x) b ∧ ¬Same S (co f x) b := by
  have hx := hc.ks
  obtain ⟨y, hy, sq, -, mv⟩ := EveryDeletion.second_placement hx hr hF (SignField.field_of_alone hx h hr).2
  have ad : ∀ v w, v ≠ w → ((orthGraph x).Adj v w ↔ ⟪x v, x w⟫_ℝ = 0) := fun v w vw => by rw [orthGraph_adj]; exact ⟨fun k => k.2, fun k => ⟨vw, k⟩⟩
  have ad' : ∀ v w, v ≠ w → ((orthGraph x).Adj v w ↔ ⟪y v, y w⟫_ℝ = 0) := fun v w vw => (ad v w vw).trans (hy.orth v w).symm
  obtain ⟨f, hf, af⟩ := exists_axes (F := F) hx.ne_zero fun i j ij => (ad _ _ (h.base i j ij).ne).1 (h.base i j ij)
  obtain ⟨g, hg, ag⟩ := exists_axes (F := F) hy.ne_zero fun i j ij => (ad' _ _ (h.base i j ij).ne).1 (h.base i j ij)
  have two : ∀ i, ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ (orthGraph x).Adj (F i) s ∧ (orthGraph x).Adj (F i) t := fun i => by
    obtain ⟨s, hs, hs'⟩ := blockers_nonempty (square_of_ks hx) h (noColouring_of_ks hx) i
    by_contra k
    push Not at k
    refine hF (SignField.field_eq_of_single hx h hr (i := i) (s := s) fun a => ⟨fun ⟨ha, ha'⟩ => ?_, fun e => e ▸ ⟨hs, hs'⟩⟩)
    by_contra n; exact k a ha s hs n ha' hs'
  have T : Two (orthGraph x) F S (co f x) (co g y) := ⟨co_of hf hx.ne_zero hx.not_parallel ad af, co_of hg hy.ne_zero hy.not_parallel ad' ag, noColouring_of_ks hx, h,
    fun v hv w hw => by rw [cosSq_co hf, cosSq_co hg]; exact sq v hv w hw, two⟩
  -- the two placements of `S` do not differ by an isometry
  have mov : ¬Same S (co f x) (co g y) := by
    rintro ⟨d, d2, hd⟩
    have sp : ∀ {e : Fin 3 → E}, Orthonormal ℝ e → ∃ b : OrthonormalBasis (Fin 3) ℝ E, ⇑b = e := fun {e} he => by
      obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin 3) ℝ E, ⇑b = e := ⟨basisOfLinearIndependentOfCardEqFinrank he.linearIndependent (by simp), by simp⟩
      exact ⟨b.toOrthonormalBasis (by rw [hb]; exact he), by rw [Module.Basis.coe_toOrthonormalBasis, hb]⟩
    have hg' : Orthonormal ℝ fun i => d i • g i := by
      refine ⟨fun i => by rw [norm_smul, hg.1 i, mul_one, Real.norm_eq_abs, sg_abs (d2 i)], fun i j ij => ?_⟩
      show ⟪_, _⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right, hg.2 ij]; ring
    obtain ⟨bf, hbf⟩ := sp hf; obtain ⟨bg, hbg⟩ := sp hg'
    refine mv ⟨bf.equiv bg (Equiv.refl _), fun s hs => ?_⟩
    obtain ⟨r, hr⟩ := hd s hs
    have ns := norm_ne_zero_iff.2 (hx.ne_zero s); have ns' := norm_ne_zero_iff.2 (hy.ne_zero s)
    have e : y s = (r * ‖y s‖ / ‖x s‖) • bf.equiv bg (Equiv.refl _) (x s) := by
      refine bg.repr.injective (PiLp.ext fun i => ?_)
      rw [map_smul, PiLp.smul_apply, bg.repr_apply_apply, bg.repr_apply_apply]
      have e1 : ⟪bg i, bf.equiv bg (Equiv.refl _) (x s)⟫_ℝ = ⟪bf i, x s⟫_ℝ := by
        rw [← (bf.equiv bg (Equiv.refl _)).inner_map_map (bf i) (x s), OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
      rw [e1, hbg, hbf, real_inner_smul_left, smul_eq_mul]
      have := hr i
      simp only [co] at this
      field_simp at this ⊢
      linear_combination (d i) * this + (r * ‖y s‖ * ⟪f i, x s⟫_ℝ) * d2 i
    refine ⟨_, fun k => hy.ne_zero s (by rw [e, k, zero_smul]), e⟩
  exact ⟨f, co g y, hf, af, T, mov⟩

theorem covered [Fintype V] (hc : OneCut.RayCritical x) : ∀ v, ∃ p q, Base (orthGraph x) v p q := fun v => by
  obtain ⟨C, hC⟩ := AnyDeletion.exists_deletion hc v
  obtain ⟨p, q, r, hb, hp, hq, hr⟩ := noColouring_of_ks hc.ks C hC.indep
  by_cases h1 : p = v
  · exact ⟨q, r, h1 ▸ hb⟩
  by_cases h2 : q = v
  · exact ⟨p, r, h2 ▸ ⟨hb.1.symm, hb.2.2, hb.2.1⟩⟩
  by_cases h3 : r = v
  · exact ⟨p, q, h3 ▸ ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩⟩
  rcases hC.met p q r hb h1 h2 h3 with k | k | k
  exacts [absurd k hp, absurd k hq, absurd k hr]

/-- **With seven rays in the planes the squared coordinates are kept**: some plane has three, and three rays of a plane cannot have equal squares. -/
theorem kept_of_seven [Fintype V] {G : SimpleGraph V} {a b : V → Fin 3 → ℝ} (T : Two G F S a b) (pl : ∀ s ∈ S, ∃ i, a s i = 0) (s7 : 7 ≤ S.ncard) : Kept S a b := by
  by_contra K
  obtain ⟨p, p0, p1, -, D⟩ := exists_turn T K
  obtain ⟨i, hi⟩ : ∃ i, 2 < (S.toFinset.filter fun s => a s i = 0).card := by
    by_contra q
    push Not at q
    have sub : S.toFinset ⊆ (S.toFinset.filter fun s => a s 0 = 0) ∪ (S.toFinset.filter fun s => a s 1 = 0) ∪ S.toFinset.filter fun s => a s 2 = 0 := fun s hs => by
      obtain ⟨i, h⟩ := pl s (Set.mem_toFinset.1 hs)
      simp only [Finset.mem_union, Finset.mem_filter]
      fin_cases i; exacts [Or.inl (Or.inl ⟨hs, h⟩), Or.inl (Or.inr ⟨hs, h⟩), Or.inr ⟨hs, h⟩]
    have c := Finset.card_le_card sub
    have c1 := Finset.card_union_le ((S.toFinset.filter fun s => a s 0 = 0) ∪ (S.toFinset.filter fun s => a s 1 = 0)) (S.toFinset.filter fun s => a s 2 = 0)
    have c2 := Finset.card_union_le (S.toFinset.filter fun s => a s 0 = 0) (S.toFinset.filter fun s => a s 1 = 0)
    rw [← Set.ncard_eq_toFinset_card'] at c
    have := q 0; have := q 1; have := q 2; omega
  obtain ⟨s, hs, t, ht, u, hu, st, su, tu⟩ := Finset.two_lt_card.1 hi
  have m : ∀ {s}, s ∈ (S.toFinset.filter fun s => a s i = 0) → s ∈ S ∧ a s i = 0 := fun h => ⟨Set.mem_toFinset.1 (Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2⟩
  have i1 := (by decide : ∀ i : Fin 3, i ≠ i + 1) i; have i2 := (by decide : ∀ i : Fin 3, i ≠ i + 2) i; have i3 := (by decide : ∀ i : Fin 3, i + 1 ≠ i + 2) i
  -- equal squares and equal signs give the same ray
  have key : ∀ {s t}, s ∈ S ∧ a s i = 0 → t ∈ S ∧ a t i = 0 → s ≠ t → (0 < a s (i + 1) * a s (i + 2) ↔ ¬0 < a t (i + 1) * a t (i + 2)) := fun {s t} hs ht n => by
    obtain ⟨s1, s2, -⟩ := D i s hs.1 hs.2; obtain ⟨t1, t2, -⟩ := D i t ht.1 ht.2
    have n1 := mul_ne_zero (T.side hs.1 i1 hs.2) (T.side hs.1 i2 hs.2); have n2 := mul_ne_zero (T.side ht.1 i1 ht.2) (T.side ht.1 i2 ht.2)
    have sq : (a s (i + 1) * a s (i + 2)) ^ 2 = (a t (i + 1) * a t (i + 2)) ^ 2 := by rw [mul_pow, mul_pow, s1, s2, t1, t2]
    have no : a s (i + 1) * a s (i + 2) ≠ a t (i + 1) * a t (i + 2) := fun e => n (T.A.para i1 i2 i3 hs.2 ht.2 (by
      refine mul_left_cancel₀ (mul_ne_zero (T.side hs.1 i1 hs.2) (T.side ht.1 i1 ht.2)) ?_
      linear_combination (a t (i + 1) * a t (i + 2)) * s1 - (a t (i + 1) * a t (i + 2)) * t1 - (a t (i + 1)) ^ 2 * e))
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 sq with e | e
    · exact absurd e no
    · rw [e]
      constructor
      · intro h; linarith
      · intro h; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) n2)
  have k1 := key (m hs) (m ht) st; have k2 := key (m hs) (m hu) su; have k3 := key (m ht) (m hu) tu
  tauto

/-- **From the placements**: everything but the numbers three and four. -/
theorem paths_of [Fintype V] {f : Fin 3 → E} {b : V → Fin 3 → ℝ} (hc : OneCut.RayCritical x) (af : ∀ i, ∃ r : ℝ, r ≠ 0 ∧ x (F i) = r • f i) (P : Pl (orthGraph x) F S (co f x) b) :
    IsPaths x S F ∧ numPaths x S F = Fintype.card (H (orthGraph x) S (co f x)).ConnectedComponent := by
  have e : Interior x F = Int (co f x) := by
    funext v; refine propext (forall_congr' fun i => not_congr ?_)
    obtain ⟨r, r0, e⟩ := af i
    rw [e, real_inner_smul_left, mul_eq_zero, or_iff_right r0]
    show _ ↔ _ / _ = _
    rw [div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.2 (hc.ks.ne_zero v))]
  -- the graph with the vertices as in the statement
  have key : ∀ I : V → Prop, I = Int (co f x) → ∀ Γ : SimpleGraph {v // I v}, (∀ y z, Γ.Adj y z ↔ ∃ s ∈ S, Base (orthGraph x) s y.1 z.1) →
      (Γ.IsAcyclic ∧ (∀ y, Γ.degree y ≤ 2) ∧ (∀ y z, Γ.Reachable y z → (orthGraph x).Adj y.1 z.1 → Γ.Adj y z) ∧
        (∀ y z z' : {v // I v}, ∀ s ∈ S, ∀ s' ∈ S, Base (orthGraph x) s y.1 z.1 → Base (orthGraph x) s' y.1 z'.1 → z ≠ z' → ∀ i, ¬((orthGraph x).Adj (F i) s ∧ (orthGraph x).Adj (F i) s')) ∧
        ∀ y z z', Γ.Adj y z → Γ.Adj y z' → z ≠ z' → ∃ m, ∀ w w' : {v // I v}, Γ.Reachable y w → ∀ s ∈ S, Base (orthGraph x) s w.1 w'.1 → ¬(orthGraph x).Adj (F m) s) ∧
      Fintype.card Γ.ConnectedComponent = Fintype.card (H (orthGraph x) S (co f x)).ConnectedComponent := by
    rintro _ rfl Γ hΓ
    obtain rfl : Γ = H (orthGraph x) S (co f x) := by
      ext y z; rw [hΓ]
      exact ⟨fun ⟨s, hs, h⟩ => (P.plane s hs).elim fun i hi => ⟨i, s, hs, hi, h⟩, fun ⟨i, s, hs, _, h⟩ => ⟨s, hs, h⟩⟩
    refine ⟨⟨P.acyclic, P.degree_le, fun y z r h => P.induced r h, fun y z z' s hs s' hs' h h' n i ⟨k, k'⟩ => ?_, fun y z z' h h' n => ?_⟩, rfl⟩
    · exact n (Subtype.ext (P.lab_unique (i := i) y.2 ⟨s, hs, P.T.A.zero_of k, h⟩ ⟨s', hs', P.T.A.zero_of k', h'⟩))
    · obtain ⟨m, t⟩ := P.two_nbrs h h' n
      exact ⟨m, fun w w' r s hs hb k => (P.lab_ty w.2 ⟨s, hs, P.T.A.zero_of k, hb⟩ (P.reach_ty r t)).1 rfl⟩
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, k6⟩ := key _ e (sideGraph x S F) fun _ _ => Iff.rfl
  exact ⟨⟨k1, k2, k3, k4, k5⟩, k6⟩

/-- An axis in an old pair is in two bases. -/
theorem two_bases_of_old [Fintype V] {G : SimpleGraph V} {a b : V → Fin 3 → ℝ} (P : Pl G F S a b) {l : Fin 3} {s z : V} (h : Old G F S a l s z) : 2 ≤ mul G (F l) := by
  have m : ∀ t, t ∈ (bases G).filter (fun t => F l ∈ t) ↔ t ∈ bases G ∧ F l ∈ t := fun t => Finset.mem_filter
  have e : mul G (F l) = ((bases G).filter fun t => F l ∈ t).card := rfl
  rw [e]
  refine Finset.one_lt_card.2 ⟨frameSet F, (m _).2 ⟨P.frame_mem, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, {F l, s, z}, (m _).2 ⟨mem_bases.2 ⟨_, _, _, h.2.2.2.2, rfl⟩, by simp⟩, fun q => ?_⟩
  have : s ∈ frameSet F := by rw [q]; simp
  obtain ⟨j, -, k⟩ := Finset.mem_image.1 this
  exact P.T.out h.1 j k

/-- **The theorem of 107p.** -/
theorem theorem107p : Theorem107p := by
  intro V _ x S F h s7
  obtain ⟨f, b, hf, af, T, mov⟩ := exists_two h.crit h.fail h.generates h.fields
  have pl : ∀ s ∈ S, ∃ i, co f x s i = 0 := fun s hs => (h.planes s hs).imp fun i k => T.A.zero_of k
  obtain ⟨b', P⟩ := exists_pl T (kept_of_seven T pl s7) mov pl (covered h.crit)
  obtain ⟨Q, e⟩ := paths_of h.crit af P
  have c := P.count.2.2
  have three := P.three (deg_of_critical h.crit)
  rw [← e] at c three
  refine ⟨Q, c, three, ?_, by omega⟩
  by_contra no
  rw [not_or] at no
  obtain ⟨n4, n2⟩ := no
  push Not at n2
  -- all old pairs are in one plane
  obtain ⟨i, hi⟩ : ∃ i, ∀ l s z, Old (orthGraph x) F S (co f x) l s z → l = i := by
    by_cases ex : ∃ l s z, Old (orthGraph x) F S (co f x) l s z
    · obtain ⟨i, s, z, o⟩ := ex
      refine ⟨i, fun l s' z' o' => ?_⟩
      by_contra n
      exact absurd (two_bases_of_old P o') (not_le.2 (n2 i l (Ne.symm n) (two_bases_of_old P o)))
    · push Not at ex; exact ⟨0, fun l s z o => absurd o (ex l s z)⟩
  have := P.four_of_one i hi
  rw [← e] at this; exact n4 this

end MissingSignPaths
