import SingleBit.Lists
import SingleBit.Minimal
import ParityBlocks.Main

/-!
# No single bit through 28 rays, and one column can be deleted through 30 (057zzba, 057zzbb)

READ THIS.  `profiles` assumes only `ParityBlocks.PairLists` (057zzay).  `only19`, `noSingle28`, `noUnitVector28`, `oneBit28`, `odd28` assume also `SingleSearch` (section 2 of 057zzba).  `deleteOne30`, `oneBit30` assume
also `ExtensionSearch` (057zzbb) and `IntegralRank.FullBinary` (057zzaq).  `eighteenLeft` and `extensionLemma` (the lemma from the search) assume nothing more than they say.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used mem_used mult_pos row)
open ParityBlocks
open ModularRank (Indep rel)

namespace SingleBit

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)} {v : V}

/-- **Section 1.** -/
theorem profiles (L : PairLists) : Profiles := fun V _ x T v hx h n b => by
  obtain ⟨T₀, sub, m⟩ := exists_minimal b
  have h0 := h.sub sub
  have n0 : (used T₀).card ≤ 30 := (card_le_card fun v hv => by obtain ⟨t, ht, k⟩ := mem_used.1 hv; exact mem_used.2 ⟨t, sub ht, k⟩).trans n
  have n25 : 25 ≤ (used T₀).card := by
    by_contra k
    exact (noPair24 L V x T₀ hx h0 (by omega)).1 (by rw [m.1, card_singleton])
  obtain ⟨rest, e | e⟩ := rows hx h0 m n25 n0
  · exact ⟨T₀, sub, m.1, Or.inl ⟨nineteen rest e, shape hx h0 (nineteen rest e) m.connected⟩⟩
  · exact ⟨T₀, sub, m.1, Or.inr e⟩

theorem only19 (L : PairLists) (S : SingleSearch) : Only19 := fun V _ x T v hx h n b => by
  obtain ⟨T₀, sub, -, N | ⟨p, hp, l⟩⟩ := profiles L V x T v hx h n b
  · exact ⟨T₀, sub, N⟩
  · exfalso
    rcases List.mem_append.1 hp with k | k
    · exact S.real k hx (h.sub sub) l
    · exact S.none p k V T₀ l

/-- **057zzba, the theorem.** -/
theorem noSingle28 (L : PairLists) (S : SingleSearch) : NoSingle28 := fun V _ x T hx h n b => by
  obtain ⟨v, e⟩ := card_eq_one.1 b
  obtain ⟨T₀, sub, N, -⟩ := only19 L S V x T v hx h (by omega) e
  have := card_le_card (show used T₀ ⊆ used T from fun v hv => by obtain ⟨t, ht, k⟩ := mem_used.1 hv; exact mem_used.2 ⟨t, sub ht, k⟩)
  rw [N.rays] at this; omega

/-- One ray as a sum of rows of a list. -/
theorem boundary_of_span (h : Pi.single v (1 : ZMod 2) ∈ Submodule.span (ZMod 2) (Set.range fun t : T => row t.1)) : ∃ S ⊆ T, boundary S = {v} := by
  rw [← Fintype.range_linearCombination] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨EvenBases.support c, fun t ht => by obtain ⟨s, -, rfl⟩ := mem_image.1 ht; exact s.2, ?_⟩
  ext w
  have := EvenBases.mult_support c w
  rw [hc] at this
  rw [mem_boundary, ← ZMod.natCast_eq_one_iff_odd, this, mem_singleton, Pi.single_apply]
  split_ifs with k <;> simp [k]

open scoped Classical in
/-- All bases. -/
noncomputable def allBases [Fintype V] (x : V → E) : Finset (Finset V) := univ.filter fun t => (orthGraph x).IsNClique 3 t

theorem mem_all [Fintype V] {t : Finset V} : t ∈ allBases x ↔ (orthGraph x).IsNClique 3 t := by simp [allBases]

theorem noUnitVector28 (L : PairLists) (S : SingleSearch) : NoUnitVector28 := fun V _ _ x n hx v k => by
  have e : row '' {t | (orthGraph x).IsNClique 3 t} = Set.range fun t : allBases x => row t.1 := by
    ext r; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, mem_all.2 ht⟩, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨t.1, mem_all.1 t.2, rfl⟩
  rw [e] at k
  obtain ⟨R, sub, b⟩ := boundary_of_span k
  exact noSingle28 L S V x R hx (fun t ht => mem_all.1 (sub ht)) ((card_le_univ _).trans n) (by rw [b, card_singleton])

theorem apply_row [Fintype V] (φ : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2) (t : Finset V) : ∑ w ∈ t, φ (Pi.single w 1) = φ (row t) := by
  rw [← map_sum]; congr 1; ext u; simp [EvenBases.row, Finset.sum_apply, Pi.single_apply]

theorem oneBit28 (L : PairLists) (S : SingleSearch) : OneBit28 := fun V _ _ x T n hx h c ⟨g, hg⟩ v α => by
  have no : Pi.single v (1 : ZMod 2) ∉ Submodule.span (ZMod 2) (Set.range fun t : T => row t.1) := fun k => by
    obtain ⟨R, sub, b⟩ := boundary_of_span k
    exact noSingle28 L S V x R hx (h.sub sub) ((card_le_univ _).trans n) (by rw [b, card_singleton])
  obtain ⟨φ, f1, f2⟩ := Submodule.exists_le_ker_of_notMem no
  have two : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have f1 := two _ f1
  have z : ∀ t : T, ∑ w ∈ t.1, φ (Pi.single w 1) = 0 := fun t => by rw [apply_row]; exact f2 (Submodule.subset_span ⟨t, rfl⟩)
  refine ⟨fun w => g w + (α - g v) * φ (Pi.single w 1), fun t => ?_, by simp only [f1]; ring⟩
  rw [sum_add_distrib, ← mul_sum, z, mul_zero, add_zero, hg]

theorem odd28 (L : PairLists) (S : SingleSearch) : Odd28 := fun V _ _ x n hx v α => by
  obtain ⟨g, h1, h2⟩ := oneBit28 L S V x (allBases x) n hx (fun t ht => mem_all.1 ht) (fun _ => 1) ⟨fun _ => 1, fun t => by rw [sum_const, (mem_all.1 t.2).card_eq]; decide⟩ v α
  exact ⟨g, fun t ht => h1 ⟨t, mem_all.2 ht⟩, h2⟩

/-- **The set-aside profile without the basis at `v`.** -/
theorem eighteenLeft : EighteenLeft := fun V _ x T v h N => by
  have hv : v ∈ used T := mult_pos.2 (by rw [N.once]; decide)
  obtain ⟨t, ht, vt⟩ := mem_used.1 hv
  obtain ⟨p, q, pq, pv, qv, e⟩ := split3 (h t ht).card_eq vt
  have pt : p ∈ t := by rw [e]; simp
  have qt : q ∈ t := by rw [e]; simp
  have m : ∀ w, mult (T.erase t) w = if w = v then 0 else if w = p ∨ w = q then 1 else mult T w := fun w => by
    have k := mult_erase ht w
    split_ifs with k1 k2
    · rw [k1, N.once, ite_eq_left vt] at k; rw [k1]; omega
    · have wt : w ∈ t := by rcases k2 with rfl | rfl <;> assumption
      rw [ite_eq_left wt, N.twice w (mem_used.2 ⟨t, ht, wt⟩) k1] at k; omega
    · have : w ∉ t := by rw [e]; simp only [mem_insert, mem_singleton]; tauto
      rw [ite_eq_right this, add_zero] at k; exact k.symm
  have u : used (T.erase t) = (used T).erase v := by
    ext w; rw [mult_pos, m, mem_erase]
    split_ifs with k1 k2
    · simp [k1]
    · have wt : w ∈ t := by rcases k2 with rfl | rfl <;> assumption
      simp [k1, mem_used.2 ⟨t, ht, wt⟩]
    · rw [mult_pos]; exact ⟨fun h => ⟨k1, h⟩, fun h => h.2⟩
  refine ⟨t, ht, p, q, e, (h t ht).isClique pt qt pq, by rw [card_erase_of_mem ht, N.card], by rw [u, card_erase_of_mem hv, N.rays], ?_, fun w hw => ?_⟩
  · ext w; rw [mem_boundary, m, mem_insert, mem_singleton]
    split_ifs with k1 k2
    · subst k1; simp [pv.symm, qv.symm]
    · simp [k2]
    · refine ⟨fun o => ?_, fun k => absurd k k2⟩
      by_cases hw : w ∈ used T
      · rw [N.twice w hw k1] at o; exact absurd o (by decide)
      · rw [not_not.1 (mt mult_pos.2 hw)] at o; exact absurd o (by decide)
  · rw [u, mem_erase] at hw; rw [m, ite_eq_right hw.1, N.twice w hw.2 hw.1]

/-! ### 057zzbb -/

/-- **The extension lemma** from the search. -/
theorem extensionLemma (X : ExtensionSearch) : ExtensionLemma := fun V _ _ x T v n hx h N => by
  have one : ∀ y z, y ∉ used T → z ∉ used T → y = z := fun y z hy hz => by
    by_contra yz
    have := card_le_univ (insert y (insert z (used T)))
    rw [card_insert_of_notMem (by simp [yz, hy]), card_insert_of_notMem hz, N.rays] at this; omega
  obtain ⟨c, sub, c1, c2, c3, c4⟩ := X V x T v hx h N one
  refine ⟨c, sub, c2, fun t ht => ?_⟩
  by_cases k : t ⊆ used T
  · by_cases m : t ∈ T
    · obtain ⟨a, ha⟩ := card_pos.1 (by rw [c1 t m]; norm_num : 0 < (c ∩ t).card)
      rw [mem_inter] at ha; exact ⟨a, ha.2, ha.1⟩
    · exact c3 t k m ht
  · obtain ⟨y, yt, yn⟩ := not_subset.1 k
    obtain ⟨a, b, -, ay, by', e⟩ := split3 ht.card_eq yt
    have ua : a ∈ used T := by_contra fun k => ay (one a y k yn)
    have ub : b ∈ used T := by_contra fun k => by' (one b y k yn)
    rcases c4 y yn a ua b ub (e ▸ ht) with k | k
    · exact ⟨a, by rw [e]; simp, k⟩
    · exact ⟨b, by rw [e]; simp, k⟩

/-- **057zzbb, the theorem.** -/
theorem deleteOne30 (L : PairLists) (S : SingleSearch) (X : ExtensionSearch) (F : IntegralRank.FullBinary) : DeleteOne30 := fun V _ _ x T n ks h v => by
  have hx : RealRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  have un : ∀ c : Set V, (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) → ∃ t ∈ allBases x, ∀ v ∈ t, v ∉ c := fun c hc => by
    obtain ⟨p, q, r, pq, pr, qr, o1, o2, o3, n1, n2, n3⟩ := ks.uncolourable c fun a ha b hb ab k => hc a ha b hb ⟨ab, k⟩
    refine ⟨{p, q, r}, mem_all.2 (SimpleGraph.is3Clique_iff.2 ⟨p, q, r, ⟨pq, o1⟩, ⟨pr, o2⟩, ⟨qr, o3⟩, rfl⟩), fun w hw => ?_⟩
    simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> assumption
  have ind : Indep (ZMod 2) T := (F V x (allBases x) (by omega) hx (fun t ht => mem_all.1 ht) un).mono fun t ht => mem_all.2 (h t ht)
  refine Fintype.linearIndependent_iff.2 fun c hc t => ?_
  have two : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  set R := EvenBases.support c with hR
  have sub : R ⊆ T := fun t ht => by obtain ⟨s, -, rfl⟩ := mem_image.1 ht; exact s.2
  have even : ∀ w, w ≠ v → w ∉ boundary R := fun w wv k => by
    rw [mem_boundary, ← ZMod.natCast_eq_one_iff_odd, EvenBases.mult_support, Fintype.linearCombination_apply, Finset.sum_apply] at k
    have := congrFun hc ⟨w, wv⟩
    rw [Finset.sum_apply] at this
    exact one_ne_zero (k.symm.trans this)
  by_cases k : v ∈ boundary R
  · exfalso
    have b : boundary R = {v} := by
      ext w; rw [mem_singleton]; exact ⟨fun h => by_contra fun k => even w k h, fun h => h ▸ k⟩
    obtain ⟨T₀, s, N, -⟩ := only19 L S V x R v hx (h.sub sub) ((card_le_univ _).trans n) b
    obtain ⟨d, -, d1, d2⟩ := extensionLemma X V x T₀ v n hx (h.sub (s.trans sub)) N
    obtain ⟨t, ht, no⟩ := un (d : Set V) d1
    obtain ⟨a, ha, ad⟩ := d2 t (mem_all.1 ht)
    exact no a ha ad
  · by_contra ct
    have ev : ∀ w, rel T (fun t => if t ∈ R then (1 : ZMod 2) else 0) w = 0 := fun w => by
      have o : ¬Odd (mult R w) := by
        rw [← mem_boundary]; by_cases wv : w = v
        · rw [wv]; exact k
        · exact even w wv
      rw [← mult_filter]
      have : (T.filter fun t => (if t ∈ R then (1 : ZMod 2) else 0) = 1) = R := by
        ext t; rw [mem_filter]; by_cases h : t ∈ R
        · simp [h, sub h]
        · simp [h]
      rw [this, ZMod.natCast_eq_zero_iff_even]; exact Nat.not_odd_iff_even.1 o
    have := ind _ ev t.1 t.2
    rw [ite_eq_left ((EvenBases.mem_support c t).2 (two _ ct))] at this
    exact one_ne_zero this

/-- **All parities and one ray bit.** -/
theorem oneBit30 (L : PairLists) (S : SingleSearch) (X : ExtensionSearch) (F : IntegralRank.FullBinary) : OneBit30 := fun V _ _ x n ks c v α => by
  have li := deleteOne30 L S X F V x (allBases x) n ks (fun t ht => mem_all.1 ht) v
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Module.Basis.span li).constr (ZMod 2) fun t : allBases x => c t.1 - if v ∈ t.1 then α else 0)
  have val : ∀ t : allBases x, φ (rowOff v t.1) = c t.1 - if v ∈ t.1 then α else 0 := fun t => by
    have := LinearMap.congr_fun hφ (Module.Basis.span li t)
    rw [Module.Basis.constr_basis] at this
    rw [← this, LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply]
  let g : V → ZMod 2 := fun w => if k : w ≠ v then φ (Pi.single ⟨w, k⟩ 1) else α
  have gv : g v = α := by simp [g]
  refine ⟨g, fun t ht => ?_, gv⟩
  have e : ∑ w ∈ t.erase v, g w = φ (rowOff v t) := by
    have r : rowOff v t = ∑ w ∈ (t.erase v).subtype (· ≠ v), Pi.single w (1 : ZMod 2) := by
      ext u; rw [Finset.sum_apply]
      simp only [rowOff, row, Pi.single_apply, sum_ite_eq, mem_subtype, mem_erase]
      simp [u.2]
    rw [r, map_sum, ← sum_subtype_of_mem g (p := (· ≠ v)) fun w hw => (mem_erase.1 hw).1]
    refine sum_congr rfl fun w _ => ?_
    have := w.2; simp [g, this]
  have := val ⟨t, mem_all.2 ht⟩
  by_cases vt : v ∈ t
  · rw [← add_sum_erase _ _ vt, e, this, ite_eq_left vt, gv]; ring
  · rw [← erase_eq_of_notMem vt, e, this, ite_eq_right vt, sub_zero, erase_eq_of_notMem vt]

end SingleBit
