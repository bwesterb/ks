import AnyDeletion.Twelve

/-!
# A deletion colouring and the deleted ray generate at least twelve rays: main theorems (math-model 064j)

READ THIS.  `x` a ray-critical system, any number of rays; `v` any ray; `S` the ones of any colouring after deleting `v`.  No hypothesis in `twelve`, `outside_normals`; 059c and 059d are named
hypotheses in the consequences for 30 and 31 rays.
-/

open scoped InnerProductSpace
open TriangleRules CosineField OneFailure SignField SevenPairs

namespace AnyDeletion

variable {V : Type} {x : V → E} {S : Set V} {v : V}

/-! ### Inside and outside -/

/-- All bases meet `S ∪ {v}`. -/
theorem meets (d : DeletionColouring (orthGraph x) S v) : LinearRelations.MeetsBases x (insert v S) := fun a b c h1 h2 h3 => by
  by_cases av : a = v; · exact Or.inl (Or.inl av)
  by_cases bv : b = v; · exact Or.inr (Or.inl (Or.inl bv))
  by_cases cv : c = v; · exact Or.inr (Or.inr (Or.inl cv))
  rcases d.met a b c ⟨h1, h2, h3⟩ av bv cv with m | m | m
  exacts [Or.inl (Or.inr m), Or.inr (Or.inl (Or.inr m)), Or.inr (Or.inr (Or.inr m))]

/-- **An outside normal**: a ray of a base whose two other rays are not in `R`. -/
def Normal (x : V → E) (R : Set V) (n : V) : Prop := ∃ y z, Base (orthGraph x) n y z ∧ y ∉ R ∧ z ∉ R

section
variable [Fintype V] (hc : OneCut.RayCritical x) (d : DeletionColouring (orthGraph x) S v)

include hc in
theorem critical_of : Critical (orthGraph x) := ⟨hc.ks.uncol, hc.needed⟩

include hc d in
/-- A ray outside the closure has exactly one neighbour in it, in `S ∪ {v}`. -/
theorem outside_one {w : V} (hw : w ∉ reached x (insert v S)) : ∃ n ∈ insert v S, (orthGraph x).Adj w n ∧ ∀ a ∈ reached x (insert v S), (orthGraph x).Adj w a → a = n := by
  obtain ⟨a, b, wa, wb, ab⟩ := (critical_of hc).in_triangle w
  have one := fun p hp q hq => reached_oneInside (x := x) (Y := insert v S) w hw p hp q hq
  rcases meets d w a b wa wb ab with m | m | m
  · exact absurd (.start w m) hw
  · exact ⟨a, m, wa, fun p hp wp => one p hp a (.start a m) wp wa⟩
  · exact ⟨b, m, wb, fun p hp wp => one p hp b (.start b m) wp wb⟩

include hc d in
theorem normal_mem {n : V} (hn : Normal x (reached x (insert v S)) n) : n ∈ insert v S := by
  obtain ⟨y, z, hb, hy, hz⟩ := hn
  rcases meets d n y z hb.1 hb.2.1 hb.2.2 with m | m | m
  exacts [m, absurd (.start y m) hy, absurd (.start z m) hz]

include hc d in
/-- **The observation of section 1, sharper**: a colouring of the closure cannot leave unselected only outside normals at a right angle to one direction `p`. -/
theorem no_plane {c : Set V} (sub : c ⊆ reached x (insert v S)) (hi : ∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) {p : E} (p0 : p ≠ 0)
    (hp : ∀ n, Normal x (reached x (insert v S)) n → n ∉ c → ⟪x n, p⟫_ℝ = 0) :
    ∃ a b e, a ∈ reached x (insert v S) ∧ b ∈ reached x (insert v S) ∧ e ∈ reached x (insert v S) ∧ Base (orthGraph x) a b e ∧ a ∉ c ∧ b ∉ c ∧ e ∉ c := by
  set R := reached x (insert v S) with hR
  by_contra k
  have rays : BowTies.IsRays x := ⟨hc.ks.ne_zero, hc.ks.not_parallel⟩
  obtain ⟨M, h1, h2, h3⟩ := overlap rays p0 (U := fun n y z => Base (orthGraph x) n y z ∧ y ∉ R ∧ z ∉ R ∧ n ∉ c) fun n y z h => ⟨h.1, hp n ⟨y, z, h.1, h.2.1, h.2.2.1⟩ h.2.2.2⟩
  have cM : ∀ a ∈ c, ∀ m ∈ M, ¬(orthGraph x).Adj m a := fun a ha m hm ma => by
    obtain ⟨n, y, z, ⟨hb, hy, hz, hn⟩, e⟩ := h3 m hm
    have mR : m ∉ R ∧ (orthGraph x).Adj m n := by rcases e with rfl | rfl; exacts [⟨hy, hb.1.symm⟩, ⟨hz, hb.2.1.symm⟩]
    have nR : n ∈ R := .start n (normal_mem hc d ⟨y, z, hb, hy, hz⟩)
    exact hn (reached_oneInside m mR.1 a (sub ha) n nR ma mR.2 ▸ ha)
  obtain ⟨a, b, e, hb, ha, hb', he⟩ := noColouring_of_ks hc.ks (c ∪ M) (by
    rintro a (ha | ha) b (hb | hb) k
    exacts [hi a ha b hb k, cM a ha b hb k.symm, cM b hb a ha k, h2 a ha b hb k])
  have key : ∀ {n y z}, Base (orthGraph x) n y z → n ∉ c ∪ M → y ∉ c ∪ M → z ∉ c ∪ M → n ∉ insert v S := fun {n y z} hb hn hy hz nY => by
    have nR : n ∈ R := .start n nY
    have two : ∀ {y z}, Base (orthGraph x) n y z → y ∈ R → z ∈ R := fun {y z} hb hy => .perp z n y nR hy hb.1.ne hb.2.1.symm hb.2.2.symm
    by_cases yR : y ∈ R
    · exact k ⟨n, y, z, nR, yR, two hb yR, hb, fun m => hn (Or.inl m), fun m => hy (Or.inl m), fun m => hz (Or.inl m)⟩
    · have zR : z ∉ R := fun m => yR (two (Base.swap hb) m)
      rcases h1 n y z ⟨hb, yR, zR, fun m => hn (Or.inl m)⟩ with m | m
      exacts [hy (Or.inr m), hz (Or.inr m)]
  rcases meets d a b e hb.1 hb.2.1 hb.2.2 with m | m | m
  · exact key hb ha hb' he m
  · exact key (Base.rot hb) hb' ha he m
  · exact key (⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩ : Base (orthGraph x) e a b) he ha hb' m

include hc d in
/-- **Section 1**: a colouring `c` of the closure leaves at least three different outside normals unselected (no two rays `a`, `b` are all of them). -/
theorem outside_normals {c : Set V} (sub : c ⊆ reached x (insert v S)) (hi : ∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b)
    (hm : ∀ a ∈ reached x (insert v S), ∀ b ∈ reached x (insert v S), ∀ e ∈ reached x (insert v S), Base (orthGraph x) a b e → a ∈ c ∨ b ∈ c ∨ e ∈ c) (a b : V) :
    ∃ n, Normal x (reached x (insert v S)) n ∧ n ∉ c ∧ n ≠ a ∧ n ≠ b := by
  by_contra k
  push Not at k
  obtain ⟨p, p0, pa, pb⟩ := exists_perp (x a) (x b)
  obtain ⟨q, r, s, hq, hr, hs, hb, nq, nr, ns⟩ := no_plane hc d sub hi p0 fun n hn nc => by
    rw [real_inner_comm]
    by_cases e : n = a
    · rw [e]; exact pa
    · rw [k n hn nc e]; exact pb
  rcases hm q hq r hr s hs hb with m | m | m <;> contradiction

/-! ### The theorem -/

include hc d in
/-- The rays of the closure with a maximal extension of `S` have the property `Inside`. -/
theorem exists_inside :
    ∃ T : Set (reached x (insert v S)), Inside (fun r : reached x (insert v S) => x r.1) T ⟨v, .start v (Set.mem_insert _ _)⟩ ∧ ∀ r : reached x (insert v S), r.1 ∈ S → r ∈ T := by
  classical
  set R := reached x (insert v S) with hR
  have SR : ∀ s ∈ S, s ∈ R := fun s hs => .start s (Set.mem_insert_of_mem _ hs)
  have vR : v ∈ R := .start v (Set.mem_insert _ _)
  let P : Set V → Prop := fun T => S ⊆ T ∧ T ⊆ R ∧ v ∉ T ∧ ∀ a ∈ T, ∀ b ∈ T, ¬(orthGraph x).Adj a b
  obtain ⟨T, ⟨ST, TR, vT, iT⟩, max⟩ := (Set.toFinite {T | P T}).exists_maximal ⟨S, le_rfl, SR, d.out, d.indep⟩
  have adj : ∀ {a b : R}, (orthGraph fun r : R => x r.1).Adj a b ↔ (orthGraph x).Adj a.1 b.1 := fun {a b} => by
    rw [orthGraph_adj, orthGraph_adj, ne_eq, Subtype.ext_iff]
  have bas : ∀ {a b e : R}, Base (orthGraph fun r : R => x r.1) a b e ↔ Base (orthGraph x) a.1 b.1 e.1 := fun {a b e} => by simp only [Base, adj]
  refine ⟨{r | r.1 ∈ T}, ⟨⟨fun r => hc.ks.ne_zero _, fun r s n => hc.ks.not_parallel _ _ fun e => n (Subtype.ext e)⟩, ⟨vT, fun a ha b hb k => iT _ ha _ hb (adj.1 k), ?_⟩, ?_, ?_, ?_, ?_⟩, fun r h => ST h⟩
  · intro a b e hb av bv ev
    rcases d.met a.1 b.1 e.1 (bas.1 hb) (fun k => av (Subtype.ext k)) (fun k => bv (Subtype.ext k)) (fun k => ev (Subtype.ext k)) with m | m | m
    exacts [Or.inl (ST m), Or.inr (Or.inl (ST m)), Or.inr (Or.inr (ST m))]
  · intro w wT wv
    by_contra k
    push Not at k
    have wT' : w.1 ∉ T := wT
    have k' : ∀ t ∈ T, ¬(orthGraph x).Adj w.1 t := fun t ht a => k ⟨t, TR ht⟩ ht (adj.2 a)
    have := max (show P (insert w.1 T) from ⟨ST.trans (Set.subset_insert _ _), Set.insert_subset w.2 TR, by
      rintro (e | m)
      exacts [wv (Subtype.ext e.symm), vT m], by
      rintro a (rfl | ha) b (rfl | hb) m
      exacts [m.ne rfl, k' b hb m, k' a ha m.symm, iT a ha b hb m]⟩) (Set.subset_insert _ _) (Set.mem_insert _ _)
    exact wT' this
  · -- `v` cannot be restored
    by_contra k
    push Not at k
    have k' : ∀ s ∈ S, ¬(orthGraph x).Adj v s := fun s hs a => k ⟨s, SR s hs⟩ (ST hs) (adj.2 a)
    obtain ⟨a, b, e, hb, ha, hb', he⟩ := noColouring_of_ks hc.ks (insert v S) (by
      rintro a (rfl | ha) b (rfl | hb) m
      exacts [m.ne rfl, k' b hb m, k' a ha m.symm, d.indep a ha b hb m])
    rcases meets d a b e hb.1 hb.2.1 hb.2.2 with m | m | m <;> contradiction
  · intro y yT yv a b
    obtain ⟨p, q, yp, yq, pq⟩ := (critical_of hc).in_triangle y.1
    -- a third neighbour, and all neighbours are inside
    have ins : ∀ w, (orthGraph x).Adj y.1 w → w ∈ R := fun w yw => by
      by_contra n
      obtain ⟨n', hn, -, only⟩ := outside_one hc d n
      rcases only y.1 y.2 yw.symm ▸ hn with e | m
      exacts [yv (Subtype.ext e), yT (ST m)]
    obtain ⟨r, yr, rp, rq⟩ := (critical_of hc).third yp yq pq
    by_cases h1 : p ≠ a.1 ∧ p ≠ b.1
    · exact ⟨⟨p, ins p yp⟩, adj.2 yp, fun e => h1.1 (congrArg Subtype.val e), fun e => h1.2 (congrArg Subtype.val e)⟩
    by_cases h2 : q ≠ a.1 ∧ q ≠ b.1
    · exact ⟨⟨q, ins q yq⟩, adj.2 yq, fun e => h2.1 (congrArg Subtype.val e), fun e => h2.2 (congrArg Subtype.val e)⟩
    have pq' := pq.ne
    have h3 : r ≠ a.1 ∧ r ≠ b.1 := by
      constructor <;> intro e <;> rw [e] at rp rq <;> rcases not_and_or.1 h1 with c | c <;> rcases not_and_or.1 h2 with c' | c' <;> push Not at c c' <;>
        first | exact rp c.symm | exact rq c'.symm | exact pq' (c.trans c'.symm)
    exact ⟨⟨r, ins r yr⟩, adj.2 yr, fun e => h3.1 (congrArg Subtype.val e), fun e => h3.2 (congrArg Subtype.val e)⟩
  · intro c hi p p0 hp
    obtain ⟨a, b, e, ha, hb, he, hB, na, nb, ne⟩ := no_plane hc d (c := Subtype.val '' c) (by rintro _ ⟨r, -, rfl⟩; exact r.2)
      (by rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩ k; exact hi r hr s hs (adj.2 k)) p0 (fun n hn nc => by
        have m := normal_mem hc d hn
        have nR : n ∈ R := .start n m
        refine hp ⟨n, nR⟩ ?_ fun k => nc ⟨_, k, rfl⟩
        rcases m with e | m
        exacts [Or.inr (Subtype.ext e), Or.inl (ST m)])
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨e, he⟩, bas.2 hB, fun k => na ⟨_, k, rfl⟩, fun k => nb ⟨_, k, rfl⟩, fun k => ne ⟨_, k, rfl⟩⟩

include hc d in
/-- **Theorem of 064j.**  Any ray-critical system, any deleted ray `v`, any colouring `S` of the rest: the closure of `S` and `v` has at least twelve rays. -/
theorem twelve : 12 ≤ (reached x (insert v S)).ncard := by
  classical
  obtain ⟨T, h, -⟩ := exists_inside hc d
  have : Fintype (reached x (insert v S)) := Fintype.ofFinite _
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact h.twelve

/-! ### Consequences through 31 rays -/

theorem card_compl (R : Set V) : R.ncard + Rᶜ.ncard = Fintype.card V := by
  rw [Set.ncard_add_ncard_compl R (Set.toFinite _) (Set.toFinite _), Nat.card_eq_fintype_card]

include hc d in
/-- **At most 30 rays: `S` and `v` generate every ray** (hypothesis: 059c). -/
theorem through_thirty (h9 : LeavesTwenty) (n : Fintype.card V ≤ 30) : reached x (insert v S) = Set.univ := by
  rcases h9 V x hc n _ (meets d) with k | k
  · exact k
  · have := twelve hc d; have := card_compl (reached x (insert v S)); omega

include hc d in
/-- The rays left out are even in number: they are matched in pairs. -/
theorem even_left : Even (reached x (insert v S))ᶜ.ncard := by
  by_cases k : (reached x (insert v S))ᶜ.Nonempty
  · exact (LinearRelations.piece_ten hc (reached_meets (meets d)) reached_oneInside ⟨fun _ h => h, k, fun _ _ _ h _ => h⟩).2
  · rw [Set.not_nonempty_iff_eq_empty.1 k]; simp

omit [Fintype V] in
/-- 059c from its four computer searches, as proved in `TenDetermine`. -/
theorem leavesTwenty_of_searches (hR : LinearRelations.ForcedZeroRule) (h7 : NoPlacement) (h8 : EightPairs.NoSigns 14) (h9 : TenDetermine.NineSearch) : LeavesTwenty :=
  fun _ _ _ hx n _ hY => (TenDetermine.recover hR h7 h8 h9 hx n hY).imp_right fun h => h.2.1

include hc d in
/-- **At most 31 rays: `S` and `v` generate every ray, or there are 31, the closure has exactly 13 and 18 are left out** (hypotheses: 059c and 059d). -/
theorem through_thirtyone (h9 : LeavesTwenty) (h9d : LeavesEighteen) (n : Fintype.card V ≤ 31) :
    reached x (insert v S) = Set.univ ∨ Fintype.card V = 31 ∧ (reached x (insert v S)).ncard = 13 ∧ (reached x (insert v S))ᶜ.ncard = 18 := by
  by_cases n' : Fintype.card V ≤ 30
  · exact Or.inl (through_thirty hc d h9 n')
  rcases h9d V x hc n _ (meets d) with k | k
  · exact Or.inl k
  · right
    have := twelve hc d; have := card_compl (reached x (insert v S))
    obtain ⟨m, e⟩ := even_left hc d
    omega

end

/-- Every ray of a ray-critical system has a deletion colouring, so the theorem applies to each of them. -/
theorem exists_deletion [Fintype V] (hc : OneCut.RayCritical x) (v : V) : ∃ S, DeletionColouring (orthGraph x) S v := by
  classical
  obtain ⟨c, h1, h2, h3⟩ := hc.needed v
  refine ⟨c, h1, h2, fun a b e hb av bv ev => ?_⟩
  obtain ⟨w, hw, wc⟩ := h3 {a, b, e} (tri_of_adj hb.1 hb.2.1 hb.2.2) (by simp [Ne.symm av, Ne.symm bv, Ne.symm ev])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl <;> tauto

end AnyDeletion
