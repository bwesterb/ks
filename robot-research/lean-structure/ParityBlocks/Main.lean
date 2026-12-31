import ParityBlocks.Lists
import ParityBlocks.Separate
import ParityBlocks.Final18
import ParityBlocks.Example25
import ListedSigns.Main

/-!
# The smallest numbers of rays (057zzay, 057zzaz)

READ THIS.  `noPair24`, `independent24` (057zzay) and `fourAt17`, `threeAt18` (057zzaz).  Assumed: only `PairLists` and `PrismLists` (lists of graphs are complete), and `EvenBases.OnePattern` for `independent24`
(the search of 057zzam, as the text cites it).  The placements and colourings (`prismPlacements`, `prismColourings`, `eighteen`, `twentyFive`) assume nothing.
-/

open scoped InnerProductSpace
open TriangleRules Finset PathSigns ListedSigns
open SevenAndThree (RealRays NoSquare third same noSquare)
open EvenBases (mult used mem_used row OnePattern)

namespace ParityBlocks

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)} {S : Finset V}

/-- A complete list of refuted graphs excludes a kind of family. -/
theorem excluded (hx : RealRays x) (h : Bases x T) {t b p n m : ℕ} {L : List (List ℕ)} (hn : n ≤ 62) (no : ∀ l ∈ L, Part n m l) (c : Complete t b p n m L) : ¬Family t b p T := fun F =>
  found_refutes hn (fun l hl => (no l hl).small) (fun l hl => (no l hl).no) hx (frame_le h) (c V T F)

theorem no_nil {n m : ℕ} : ∀ l ∈ ([] : List (List ℕ)), Part n m l := fun _ h => absurd h List.not_mem_nil

/-- **057zzay, the theorem.** -/
theorem noPair24 (L : PairLists) : NoPair24 := fun V _ x T hx h n => by
  rw [← not_or]
  intro b
  obtain ⟨T₀, sub, b2, s⟩ := minimal_pair hx h b
  have h0 := h.sub sub
  have n0 : (used T₀).card ≤ 24 := (card_le_card fun v hv => by obtain ⟨t, ht, k⟩ := mem_used.1 hv; exact mem_used.2 ⟨t, sub ht, k⟩).trans n
  rcases pair_rows hx h0 s b2 n0 with (F | F | F | F) | F | F
  · exact excluded hx h0 (by decide) no_nil L.eight F
  · exact excluded hx h0 (by decide) no_pair16 L.ten F
  · exact excluded hx h0 (by decide) no_pair19 L.twelve F
  · exact excluded hx h0 (by decide) no_pair22 L.fourteen F
  · exact excluded hx h0 (by decide) no_pair24 L.one F
  · exact excluded hx h0 (by decide) no_pair23 L.zero F

/-! ### Independent rows -/

/-- **057zzay, the consequences.** -/
theorem independent24 (one : OnePattern) (L : PairLists) : Independent24 := fun V _ _ x T v w n hx h vw => by
  have li : LinearIndependent (ZMod 2) (Sum.elim (fun t : T => row t.1) ![Pi.single v (1 : ZMod 2), Pi.single w 1]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have eq : ∀ u, ((mult (EvenBases.support fun t => g (Sum.inl t)) u : ℕ) : ZMod 2) + (g (Sum.inr 0) * (if u = v then 1 else 0) + g (Sum.inr 1) * (if u = w then 1 else 0)) = 0 := fun u => by
      rw [EvenBases.mult_support, Fintype.linearCombination_apply]
      have := congrFun hg u
      rw [Fintype.sum_sum_type] at this
      simpa [Fin.sum_univ_two, Pi.single_apply] using this
    have z2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    set T' := EvenBases.support fun t => g (Sum.inl t) with hT'
    have sub : T' ⊆ T := fun t ht => by obtain ⟨s, -, rfl⟩ := mem_image.1 ht; exact s.2
    have b0 : boundary T' = ∅ := by
      have inc : boundary T' ⊆ {v, w} := fun u hu => by
        by_contra k; rw [mem_insert, mem_singleton, not_or] at k
        have e := eq u
        rw [ite_eq_right k.1, ite_eq_right k.2, mul_zero, mul_zero, add_zero, add_zero, ZMod.natCast_eq_zero_iff_even] at e
        exact Nat.not_odd_iff_even.2 e (mem_boundary.1 hu)
      have c2 := card_le_card inc; rw [card_pair vw] at c2
      have := noPair24 L V x T' hx (h.sub sub) ((card_le_univ _).trans n)
      exact card_eq_zero.1 (by omega)
    have t0 : T' = ∅ := by
      by_contra k
      have ev : EvenBases.EvenFamily x T' := ⟨nonempty_iff_ne_empty.2 k, h.sub sub, fun u => Nat.not_odd_iff_even.1 fun o => notMem_empty u (b0 ▸ mem_boundary.2 o)⟩
      obtain ⟨f, fi, e⟩ := EvenBases.pattern29 one hx ((card_le_univ _).trans (by omega)) ev
      have := EvenBases.card_used_pattern fi
      rw [← e] at this
      have := card_le_univ (used T'); omega
    have m0 : ∀ u, mult T' u = 0 := fun u => by rw [t0]; rfl
    have gv := eq v; have gw := eq w
    rw [m0, ite_eq_left rfl, ite_eq_right vw] at gv; rw [m0, ite_eq_right vw.symm, ite_eq_left rfl] at gw
    rintro (t | i)
    · refine (z2 _).resolve_right fun k => ?_
      have : t.1 ∈ T' := (EvenBases.mem_support _ t).2 k
      rw [t0] at this; exact notMem_empty _ this
    · fin_cases i
      · simpa using gv
      · simpa using gw
  refine ⟨li, fun c α β => ?_⟩
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Module.Basis.span li).constr (ZMod 2) (Sum.elim c ![α, β]))
  have val : ∀ i, φ (Sum.elim (fun t : T => row t.1) ![Pi.single v (1 : ZMod 2), Pi.single w 1] i) = Sum.elim c ![α, β] i := fun i => by
    have := LinearMap.congr_fun hφ (Module.Basis.span li i)
    rw [Module.Basis.constr_basis] at this
    rw [← this, LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply]
  refine ⟨fun u => φ (Pi.single u 1), fun t => ?_, by simpa using val (Sum.inr 0), by simpa using val (Sum.inr 1)⟩
  rw [← map_sum, ← show φ (row t.1) = c t from val (Sum.inl t)]
  congr 1; ext u; simp [EvenBases.row, Finset.sum_apply, Pi.single_apply]

/-! ### Copies of the lists of bases -/

theorem placed_copy {n : ℕ} {l : List (List (Fin n))} {f : Fin n → V} (hx : RealRays x) (h : Bases x T) (c : IsCopy l f T) : Placed l fun v => x (f v) := by
  refine ⟨⟨fun v => hx.1 _, fun v w vw => hx.2 _ _ (c.1.ne vw)⟩, fun v w n => ?_⟩
  have vw := near_ne n
  rw [near, Bool.and_eq_true, List.any_eq_true] at n
  obtain ⟨-, t, ht, k⟩ := n
  rw [Bool.and_eq_true] at k
  have m : t.toFinset.image f ∈ T := by rw [c.2]; exact mem_image_of_mem _ (mem_fam.2 ⟨t, ht, rfl⟩)
  exact ((h _ m).isClique (mem_coe.2 (mem_image_of_mem f (List.mem_toFinset.2 (by simpa using k.1)))) (mem_coe.2 (mem_image_of_mem f (List.mem_toFinset.2 (by simpa using k.2)))) (c.1.ne vw)).2

theorem mult_copy {n : ℕ} {l : List (List (Fin n))} {f : Fin n → V} (c : IsCopy l f T) (v : Fin n) : mult T (f v) = mult (fam l) v := by
  rw [mult, c.2, filter_image, card_image_of_injective _ (image_injective c.1)]
  congr 1; ext t; simp [c.1.eq_iff]

theorem used_copy {n : ℕ} {l : List (List (Fin n))} {f : Fin n → V} (c : IsCopy l f T) (cover : ∀ v, ∃ t ∈ l, v ∈ t) : used T = univ.image f := by
  ext v; rw [mem_used, mem_image]
  constructor
  · rintro ⟨t, ht, hv⟩; rw [c.2] at ht; obtain ⟨s, -, rfl⟩ := mem_image.1 ht; obtain ⟨i, -, e⟩ := mem_image.1 hv; exact ⟨i, mem_univ i, e⟩
  · rintro ⟨i, -, rfl⟩; obtain ⟨t, ht, hi⟩ := cover i
    exact ⟨_, by rw [c.2]; exact mem_image_of_mem _ (mem_fam.2 ⟨t, ht, rfl⟩), mem_image_of_mem f (List.mem_toFinset.2 hi)⟩

theorem boundary_copy {n : ℕ} {l : List (List (Fin n))} {f : Fin n → V} (c : IsCopy l f T) : boundary T = (boundary (fam l)).image f := by
  ext v; rw [mem_boundary, mem_image]
  constructor
  · intro o
    obtain ⟨t, ht, hv⟩ := mem_used.1 (boundary_used (mem_boundary.2 o))
    rw [c.2] at ht; obtain ⟨s, -, rfl⟩ := mem_image.1 ht; obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    exact ⟨i, mem_boundary.2 (by rwa [mult_copy c] at o), rfl⟩
  · rintro ⟨i, hi, rfl⟩; rw [mult_copy c]; exact mem_boundary.1 hi

/-- **Every basis among the rays of a copy is in the copy**, if this is so for the list. -/
theorem inside_copy {n : ℕ} {l : List (List (Fin n))} {f : Fin n → V} (c : IsCopy l f T) (cl : ∀ t, (orthGraph fun v => x (f v)).IsNClique 3 t → t ∈ fam l) {t : Finset V} (ht : (orthGraph x).IsNClique 3 t)
    (s : t ⊆ univ.image f) : t ∈ T := by
  have e : (univ.filter fun i => f i ∈ t).image f = t := by
    ext v; simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hv; obtain ⟨i, -, rfl⟩ := mem_image.1 (s hv); exact ⟨i, hv, rfl⟩
  rw [c.2, ← e]
  refine mem_image_of_mem _ (cl _ ⟨fun i hi j hj ij => ?_, by rw [← card_image_of_injective _ c.1, e]; exact ht.card_eq⟩)
  rw [mem_coe, mem_filter] at hi hj
  exact ⟨ij, (ht.isClique hi.2 hj.2 (c.1.ne ij)).2⟩

theorem used_inside (h : ∀ t ∈ T, t ⊆ S) : used T ⊆ S := fun v hv => by obtain ⟨t, ht, k⟩ := mem_used.1 hv; exact h t ht k

/-! ### Seventeen rays -/

/-- **Any nongeometric boundary of size three or four on at most 17 rays is that of the prism.** -/
theorem at17 (L : PairLists) (M : PrismLists) (hx : RealRays x) (n : S.card ≤ 17) {b : ℕ} (b34 : b = 3 ∨ b = 4) (h : Exceptional x S b T) :
    ∃ f, IsCopy ten f T ∧ S = univ.image f ∧ boundary T = {f 0, f 1, f 2, f 3} ∧ Placed ten fun v => x (f v) := by
  obtain ⟨T₀, sub, ⟨b', b1, b2, h0⟩, min⟩ := least (p := fun T => ∃ b, 3 ≤ b ∧ b ≤ 4 ∧ Exceptional x S b T) ⟨b, by omega, by omega, h⟩
  have uS := used_inside h0.inside
  have cu := card_le_card uS
  have small : ∀ T' ⊆ T₀, (boundary T').card ≠ 1 ∧ (boundary T').card ≠ 2 := fun T' s =>
    noPair24 L V x T' hx (h0.base.sub s) ((card_le_card (used_inside fun t ht => h0.inside t (s ht))).trans (by omega))
  have sep := separated hx (by omega) h0 small fun T' s l c c3 cb k => min T' (s.trans sub) l ⟨c, c3, by omega, k⟩
  obtain ⟨r3, r4, e⟩ := quad_rows hx h0.base sep (by omega)
  have sz := h0.size
  have ne : (boundary T₀).Nonempty := card_pos.1 (by omega)
  have cp : ∃ f, IsCopy ten f T₀ := by
    rcases (by omega : b' = 3 ∨ b' = 4) with rfl | rfl
    · rcases r3 sz with F | F | F
      · exact absurd F (excluded hx h0.base (by decide) no_nil M.seven)
      · exact absurd F (excluded hx h0.base (by decide) no_prism15 M.nine)
      · have := e ne; have := F.card; omega
    · rcases r4 sz with F | F | F
      · exact absurd F (excluded hx h0.base (by decide) no_nil M.six)
      · exact absurd F (excluded hx h0.base (by decide) no_prism14 M.eight)
      · refine (M.ten V T₀ F).resolve_left ?_
        exact found_refutes (by decide) (fun l hl => (no_prism17 l hl).small) (fun l hl => (no_prism17 l hl).no) hx (frame_le h0.base)
  obtain ⟨f, c⟩ := cp
  have pl := placed_copy hx h0.base c
  have u := used_copy c table10.cover
  have Sf : S = univ.image f := by
    rw [← u]; refine (eq_of_subset_of_card_le uS ?_).symm
    rw [u, card_image_of_injective _ c.1, card_univ, Fintype.card_fin]; exact n
  have TT : T = T₀ := Subset.antisymm (fun t ht => inside_copy c (fun t k => (clique10 pl t).1 k) (h.base t ht) (Sf ▸ h.inside t ht)) sub
  subst TT
  refine ⟨f, c, Sf, ?_, pl⟩
  rw [boundary_copy c, boundary_ten]; simp [image_insert]

/-- Two bases with one common ray, whose symmetric difference is separated in a list of bases, do not exist. -/
theorem not_geometric {n : ℕ} {l : List (List (Fin n))} {y : Fin n → E} (cl : ∀ t, (orthGraph y).IsNClique 3 t ↔ t ∈ fam l) (one : ∀ t ∈ l, (t.toFinset ∩ boundary (fam l)).card ≤ 1) : ¬Geometric y univ (boundary (fam l)) := by
  replace one : ∀ t ∈ fam l, (t ∩ boundary (fam l)).card ≤ 1 := fun t ht => by obtain ⟨s, hs, rfl⟩ := mem_fam.1 ht; exact one s hs
  rintro (⟨g, -⟩ | ⟨C, D, hC, hD, -, -, i, e⟩)
  · have := one _ ((cl _).1 g); rw [inter_self, g.card_eq] at this; omega
  · have := one C ((cl C).1 hC)
    have k : C ∩ boundary (fam l) = C \ (C ∩ D) := by rw [e]; ext v; simp only [mem_inter, mem_symmDiff, mem_sdiff]; tauto
    rw [k, card_sdiff_of_subset inter_subset_left, hC.card_eq, i] at this; omega

section
set_option maxRecDepth 100000
theorem one10 : ∀ t ∈ ten, (t.toFinset ∩ {0, 1, 2, 3}).card ≤ 1 := by decide +kernel
theorem one11 : ∀ t ∈ eleven, (t.toFinset ∩ ends3).card ≤ 1 := by decide +kernel
theorem eleven_eq : eleven = ten.map (List.map Fin.castSucc) ++ [[0, 3, 17]] := by decide +kernel
end

/-- The prism has a nongeometric boundary, in every placement.  Nothing is assumed. -/
theorem ten_exceptional {x : Fin 17 → E} (hx : Placed ten x) : Exceptional x univ 4 (fam ten) :=
  ⟨fun t ht => (clique10 hx t).2 ht, fun t _ => subset_univ t, by rw [boundary_ten]; decide, not_geometric (clique10 hx) (by rw [boundary_ten]; exact one10)⟩
/-- So have the eleven bases.  Nothing is assumed. -/
theorem eleven_exceptional {x : Fin 18 → E} (hx : Placed eleven x) : Exceptional x univ 3 (fam eleven) :=
  ⟨fun t ht => (clique18 hx t).2 ht, fun t _ => subset_univ t, by rw [boundary_eleven]; decide, not_geometric (clique18 hx) (by rw [boundary_eleven]; exact one11)⟩

/-- The eleven bases: the ten, and `0, 3, 17`. -/
theorem fam_eleven : fam eleven = insert {0, 3, 17} ((fam ten).image (image Fin.castSucc)) := by
  ext t
  rw [mem_insert, mem_image, mem_fam, eleven_eq]
  simp only [List.mem_append, List.mem_map, List.mem_singleton]
  constructor
  · rintro ⟨s, ⟨r, hr, rfl⟩ | rfl, rfl⟩
    · exact Or.inr ⟨_, mem_fam.2 ⟨r, hr, rfl⟩, by ext; simp⟩
    · exact Or.inl (by simp)
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact ⟨_, Or.inr rfl, by simp⟩
    · obtain ⟨s, hs, rfl⟩ := mem_fam.1 hr
      exact ⟨_, Or.inl ⟨s, hs, rfl⟩, by ext; simp⟩

/-- **057zzaz, the theorem for size four.** -/
theorem fourAt17 (L : PairLists) (M : PrismLists) : FourAt17 :=
  ⟨fun V _ x S T hx n h => at17 L M hx n (Or.inr rfl) h, fun _ hx => ten_exceptional hx⟩

/-! ### Eighteen rays -/

set_option maxHeartbeats 1000000 in
/-- **057zzaz, the theorem for size three.** -/
theorem threeAt18 (L : PairLists) (M : PrismLists) : ThreeAt18 := by
  have none : ∀ (V : Type) [DecidableEq V] (x : V → E) (S : Finset V) (T : Finset (Finset V)), RealRays x → S.card ≤ 17 → ¬Exceptional x S 3 T := fun V _ x S T hx n h => by
    obtain ⟨f, c, -, e, -⟩ := at17 L M hx n (Or.inl rfl) h
    have := h.size
    rw [boundary_copy c, card_image_of_injective _ c.1, boundary_ten] at this; exact absurd this (by decide)
  refine ⟨none, fun V _ x S T hx n h => ?_, fun _ hx => eleven_exceptional hx⟩
  obtain ⟨T₀, sub, h0, min⟩ := least (p := fun T => Exceptional x S 3 T) h
  have uS := used_inside h0.inside
  have cu := card_le_card uS
  have small : ∀ T' ⊆ T₀, (boundary T').card ≠ 1 ∧ (boundary T').card ≠ 2 := fun T' s =>
    noPair24 L V x T' hx (h0.base.sub s) ((card_le_card (used_inside fun t ht => h0.inside t (s ht))).trans (by omega))
  have sep := separated hx (Or.inl rfl) h0 small fun T' s l c c3 cb k => min T' (s.trans sub) l (by rwa [show c = 3 by omega] at k)
  obtain ⟨r3, -, e⟩ := quad_rows hx h0.base sep (by omega)
  have ne : (boundary T₀).Nonempty := card_pos.1 (by have := h0.size; omega)
  have sq := noSquare hx.1 hx.2
  have F : Family 11 3 3 T₀ := by
    rcases r3 h0.size with F | F | F
    · exact absurd F (excluded hx h0.base (by decide) no_nil M.seven)
    · exact absurd F (excluded hx h0.base (by decide) no_prism15 M.nine)
    · exact F
  have c18 : (used T₀).card = 18 := by have := e ne; have := F.card; have := h0.size; omega
  have US : used T₀ = S := eq_of_subset_of_card_le uS (by omega)
  -- take the basis of a private ray away
  obtain ⟨v, hv⟩ := ne
  obtain ⟨t, ht, vt⟩ := mem_used.1 (boundary_used hv)
  obtain ⟨p, q, pq, pv, qv, et⟩ := split3 (h0.base t ht).card_eq vt
  have pt : p ∈ t := by rw [et]; simp
  have qt : q ∈ t := by rw [et]; simp
  have pb : p ∉ boundary T₀ := fun k => sep.apart v hv p k (frame_adj ht vt pt pv.symm)
  have qb : q ∉ boundary T₀ := fun k => sep.apart v hv q k (frame_adj ht vt qt qv.symm)
  have v1 : mult T₀ v = 1 := by
    have : (boundary T₀).filter (fun v => mult T₀ v = 1) = boundary T₀ := eq_of_subset_of_card_le (filter_subset _ _) (by rw [F.single, h0.size])
    have k := hv; rw [← this] at k; exact (mem_filter.1 k).2
  have only : ∀ s ∈ T₀.erase t, v ∉ s := fun s hs k => by
    rw [mem_erase] at hs
    exact hs.1 (card_le_one.1 (by rw [mult] at v1; exact v1.le) s (mem_filter.2 ⟨hs.2, k⟩) t (mem_filter.2 ⟨ht, vt⟩))
  have be : boundary (T₀.erase t) = insert p (insert q ((boundary T₀).erase v)) := by
    rw [boundary_erase ht, et]; ext z
    simp only [mem_symmDiff, mem_insert, mem_singleton, mem_erase]
    by_cases z1 : z = v
    · subst z1; simp [hv, pv.symm, qv.symm]
    by_cases z2 : z = p
    · subst z2; simp [pb]
    by_cases z3 : z = q
    · subst z3; simp [qb]
    simp [z1, z2, z3]
  have opq : (orthGraph x).Adj p q := (h0.base t ht).isClique pt qt pq
  have opv : (orthGraph x).Adj p v := (h0.base t ht).isClique pt vt pv
  have oqv : (orthGraph x).Adj q v := (h0.base t ht).isClique qt vt qv
  have E' : Exceptional x (S.erase v) 4 (T₀.erase t) := by
    refine ⟨h0.base.sub (erase_subset _ _), fun s hs => subset_erase.2 ⟨h0.inside s (mem_of_mem_erase hs), only s hs⟩, ?_, ?_⟩
    · have := card_erase_add_one hv; have := h0.size
      rw [be, card_insert_of_notMem, card_insert_of_notMem]
      · omega
      · exact fun k => qb (mem_of_mem_erase k)
      · rw [mem_insert, not_or]; exact ⟨pq, fun k => pb (mem_of_mem_erase k)⟩
    · -- the only common normal `v` of `p` and `q` is missing
      have pB : p ∈ boundary (T₀.erase t) := by rw [be]; simp
      have qB : q ∈ boundary (T₀.erase t) := by rw [be]; simp
      have key : ∀ C D : Finset V, (orthGraph x).IsNClique 3 C → (orthGraph x).IsNClique 3 D → C ⊆ S.erase v → (C ∩ D).card = 1 → boundary (T₀.erase t) = symmDiff C D → p ∈ C → p ∉ D → False :=
        fun C D hC hD CS i e pC pD => by
          rcases mem_symmDiff.1 (e ▸ qB) with ⟨qC, -⟩ | ⟨qD, qC⟩
          · exact notMem_erase v S (CS (third sq hC pC qC pq opv oqv))
          · obtain ⟨c, hc⟩ := card_eq_one.1 i
            obtain ⟨cC, cD⟩ := mem_inter.1 (hc ▸ mem_singleton_self c : c ∈ C ∩ D)
            have : c = v := sq p q c v pq (hC.isClique pC cC fun k => pD (k ▸ cD)) (hD.isClique qD cD fun k => qC (k ▸ cC)) opv oqv
            exact notMem_erase v S (this ▸ CS cC)
      rintro (⟨g, g'⟩ | ⟨C, D, hC, hD, CS, DS, i, e⟩)
      · exact notMem_erase v S (g' (third sq g pB qB pq opv oqv))
      · rcases mem_symmDiff.1 (e ▸ pB) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact key C D hC hD CS i e h1 h2
        · exact key D C hD hC DS (by rwa [inter_comm]) (by rwa [symmDiff_comm]) h1 h2
  have vS : v ∈ S := US ▸ boundary_used hv
  obtain ⟨f, c, Sf, bf, pl⟩ := at17 L M hx (by have := card_erase_add_one vS; omega) (Or.inr rfl) E'
  -- `p, q` are the rays 0 and 3
  have p03 : ({p, q} : Finset V) = {f 0, f 3} := by
    have mem : ∀ z ∈ boundary (T₀.erase t), ∃ i : Fin 17, i ∈ ({0, 1, 2, 3} : Finset (Fin 17)) ∧ f i = z := fun z hz => by
      rw [boundary_copy c, boundary_ten] at hz; obtain ⟨i, hi, e⟩ := mem_image.1 hz; exact ⟨i, hi, e⟩
    obtain ⟨i, hi, rfl⟩ := mem p (by rw [be]; simp); obtain ⟨j, hj, rfl⟩ := mem q (by rw [be]; simp)
    have a := (placed_iff pl i j).1 ⟨fun k => pq (by rw [k]), opq.2⟩
    have far : ∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 17)), ∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 17)), near ten i j = false := by decide +kernel
    rw [far i hi j hj] at a
    rcases a with a | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact absurd a (by decide)
    · rfl
    · exact pair_comm _ _
  let g : Fin 18 → V := Fin.lastCases v f
  have gc : ∀ i : Fin 17, g i.castSucc = f i := fun i => Fin.lastCases_castSucc ..
  have gl : g 17 = v := Fin.lastCases_last ..
  have fv : ∀ i, f i ≠ v := fun i k => notMem_erase v S (by rw [Sf]; exact mem_image.2 ⟨i, mem_univ i, k⟩)
  have gi : Function.Injective g := fun i j e => by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;> rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
    · rw [gc, gc] at e; rw [c.1 e]
    · rw [gc] at e; exact absurd (e.trans gl) (fv i)
    · rw [gc] at e; exact absurd (e.symm.trans gl) (fv j)
    · rfl
  have cg : IsCopy eleven g T₀ := by
    refine ⟨gi, ?_⟩
    have e1 := fam_eleven
    have e2 : image g {0, 3, 17} = t := by
      rw [image_insert, image_insert, image_singleton, gl, show g 0 = f 0 from gc 0, show g 3 = f 3 from gc 3, et]
      ext z
      have := Finset.ext_iff.1 p03 z
      simp only [mem_insert, mem_singleton] at this ⊢; tauto
    rw [e1, image_insert, e2, image_image, ← insert_erase ht, c.2]
    congr 1
  have pg := placed_copy hx h0.base cg
  have Sg : S = univ.image g := by rw [← US]; exact used_copy cg table11.cover
  have TT : T = T₀ := Subset.antisymm (fun t ht => inside_copy cg (fun t k => (clique18 pg t).1 k) (h.base t ht) (Sg ▸ h.inside t ht)) sub
  refine ⟨g, TT ▸ cg, Sg, ?_, pg⟩
  rw [TT, boundary_copy cg, boundary_eleven]; simp [ends3, image_insert]

end ParityBlocks
