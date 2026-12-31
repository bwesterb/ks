import SmallCuts.Statement
import SmallCuts.Small
import OneCut.Main

/-! # Gluing colourings of two pieces; what small pieces allow; cuts and one ray -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut

namespace SmallCuts

variable {V : Type} {x : V → E} {A B S : Set V}

theorem adj_iff (hx : IsRays x) {a b : V} : (orthGraph x).Adj a b ↔ Orth x a b := ⟨fun h => h.2, fun h => ⟨hx.ne_of_orth h, h⟩⟩

/-- **Gluing.**  In a Kochen-Specker system two pieces that contain all bases have no colourings that agree on the common
rays and have no 1s at a right angle across. -/
theorem glue (hx : IsKS x) {c d : Set V} (hc : IsColouring x A c) (hd : IsColouring x B d)
    (agree : ∀ w ∈ A, w ∈ B → (w ∈ c ↔ w ∈ d)) (cross : ∀ a ∈ c, ∀ b ∈ d, a ∉ B → b ∉ A → ¬Orth x a b)
    (bases : ∀ T, IsBase x T → (∀ i, T i ∈ A) ∨ ∀ i, T i ∈ B) : False := by
  refine (isKS_iff.1 hx).2 ⟨c ∪ d, fun _ _ => trivial, ?_, ?_⟩
  · have key : ∀ a ∈ c, ∀ b ∈ d, a ≠ b → ¬Orth x a b := by
      intro a ha b hb hab
      by_cases a0 : a ∈ B
      · exact hd.not_orth a ((agree a (hc.subset ha) a0).1 ha) b hb hab
      by_cases b0 : b ∈ A
      · exact hc.not_orth a ha b ((agree b b0 (hd.subset hb)).2 hb) hab
      exact cross a ha b hb a0 b0
    rintro a (ha | ha) b (hb | hb) hab
    · exact hc.not_orth a ha b hb hab
    · exact key a ha b hb hab
    · exact fun o => key b hb a ha hab.symm (sym0 o)
    · exact hd.not_orth a ha b hb hab
  · intro T hT _
    rcases bases T hT with h | h
    · obtain ⟨i, hi⟩ := hc.meets T hT h; exact ⟨i, Or.inl hi⟩
    · obtain ⟨i, hi⟩ := hd.meets T hT h; exact ⟨i, Or.inr hi⟩

/-- Two adjacent rays of a base have only the third in common. -/
theorem base_unique (hx : IsRays x) {a b c d : V} (ab : Orth x a b) (ac : Orth x a c) (bc : Orth x b c) (ad : Orth x a d)
    (bd : Orth x b d) : c = d := by
  by_contra n
  exact no_ring_of_four hx (hx.ne_of_orth ab) n ac (sym0 bc) bd (sym0 ad)

section finite
variable [Fintype V]

/-- In a critical system every piece that is not everything has a colouring. -/
theorem col (hx : RayCritical x) {q : V} (hq : q ∉ A) : ∃ c, IsColouring x A c := colouring_of_needed hx.ks.isRays (hx.needed q) hq

/-- A piece without a colouring is everything. -/
theorem full_of_uncol (hx : RayCritical x) (h : ∀ c, ¬IsColouring x A c) (w : V) : w ∈ A := by
  by_contra hw
  obtain ⟨c, hc⟩ := col hx hw
  exact h c hc

/-! ### The values that small pieces allow -/

theorem one_zero {O : ℕ} (hx : IsRays x) (hO : ForcedOne.OneNeeds O) (hA : A.ncard < O) {a : V} (ha : a ∈ A) :
    ∃ c, IsColouring x A c ∧ a ∉ c := by
  by_contra h
  push Not at h
  exact absurd (AllOne.card h hx hO ha) (by omega)

theorem one_one {Z : ℕ} (hx : IsRays x) (hZ : ThreeLoose.ZeroNeeds Z) (hA : A.ncard < Z) {a : V} (ha : a ∈ A) :
    ∃ c, IsColouring x A c ∧ a ∈ c := by
  by_contra h
  push Not at h
  exact absurd (AllZero.card h hx hZ ha) (by omega)

/-- Any two rays, equal or not, can be 0 together in a piece of at most 18 rays. -/
theorem two_zeros (hx : IsRays x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) (hA : A.ncard ≤ 18) {a b : V}
    (ha : a ∈ A) (hb : b ∈ A) : ∃ c, IsColouring x A c ∧ a ∉ c ∧ b ∉ c := by
  by_cases e : a = b
  · subst e
    obtain ⟨c, h1, h2⟩ := one_zero hx h23 (show A.ncard < 23 by omega) ha
    exact ⟨c, h1, h2, h2⟩
  · by_contra h
    push Not at h
    have : No00 x A a b := fun c hc => by
      by_cases k : a ∈ c
      exacts [Or.inl k, Or.inr (h c hc k)]
    exact absurd (No00.card this hx (zeroZeroNeeds_of (N := 19) h20) ha hb e) (by omega)

/-- 10 is possible on any two rays of a piece of at most nine rays. -/
theorem one_then_zero (hx : IsRays x) (hA : A.ncard ≤ 9) {a b : V} (ha : a ∈ A) (hb : b ∈ A) (e : a ≠ b) :
    ∃ c, IsColouring x A c ∧ a ∈ c ∧ b ∉ c := by
  by_contra h
  push Not at h
  exact absurd (No10.card h hx oneZeroNeeds_ten ha hb e) (by omega)

/-- **A piece of at most eight rays**: any rays `Z` can be 0 together, or one of the three obstructions is there. -/
theorem leave_out_col (hx : IsRays x) (hB : B.ncard ≤ 8) (Z : Set V) : (∃ d, IsColouring x B d ∧ ∀ z ∈ Z, z ∉ d) ∨
    TriOb (orthGraph x) B Z ∨ JoinedOb (orthGraph x) B Z ∨ ForkOb (orthGraph x) B Z := by
  classical
  have h := leave_out (D := B.toFinset) (noSquare_orthGraph hx) (by rwa [← Set.ncard_eq_toFinset_card']) Z
  rw [Set.coe_toFinset] at h
  rcases h with ⟨S, h1, h2, h3, h4⟩ | h
  · refine Or.inl ⟨S, ⟨h1, fun v hv w hw hvw o => h2 v hv w hw ⟨hvw, o⟩, fun T hT hTB => ?_⟩, fun z hz hzS => h4 z hzS hz⟩
    have adj : ∀ i j, i ≠ j → (orthGraph x).Adj (T i) (T j) := fun i j hij => ⟨hx.ne_of_orth (hT i j hij), hT i j hij⟩
    rcases h3 _ (hTB 0) _ (hTB 1) _ (hTB 2) ⟨adj 0 1 (by decide), adj 0 2 (by decide), adj 1 2 (by decide)⟩ with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  · exact Or.inr h

/-! ### Cuts -/

omit [Fintype V] in
theorem across_compl : across x Sᶜ = Prod.swap '' across x S := by
  ext ⟨a, b⟩
  simp only [across, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨b, a, ⟨h2, h1, sym0 h3⟩, rfl, rfl⟩
  · rintro ⟨_, _, ⟨h1, h2, h3⟩, rfl, rfl⟩; exact ⟨h2, h1, sym0 h3⟩

omit [Fintype V] in
theorem across_compl_ncard : (across x Sᶜ).ncard = (across x S).ncard := by
  rw [across_compl, Set.ncard_image_of_injective _ Prod.swap_injective]

/-- **After deleting a ray and a further right angle something is still across.** -/
theorem still_across (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) (hn : Fintype.card V ≤ 31) (v : V)
    (e : V × V) (hS : ∃ a ∈ S, a ≠ v) (hS' : ∃ b ∉ S, b ≠ v) : ∃ f ∈ across x S, f ≠ e ∧ f.1 ≠ v ∧ f.2 ≠ v := by
  obtain ⟨a, aS, av⟩ := hS
  obtain ⟨b, bS, bv⟩ := hS'
  by_contra hno
  push Not at hno
  by_cases he : e.1 ≠ v ∧ e.2 ≠ v
  · obtain ⟨w⟩ := (connected_31 hx h20 h23 hn v s(⟨e.1, he.1⟩, ⟨e.2, he.2⟩)).preconnected ⟨a, av⟩ ⟨b, bv⟩
    obtain ⟨d, -, h1, h2⟩ := w.exists_boundary_dart (Subtype.val ⁻¹' S) aS bS
    have h3 := d.adj
    rw [SimpleGraph.deleteEdges_adj] at h3
    have : ((d.fst : V), (d.snd : V)) = e := by
      by_contra hne
      exact d.snd.2 (hno ((d.fst : V), (d.snd : V)) ⟨h1, h2, h3.1.2⟩ hne d.fst.2)
    apply h3.2
    rw [Set.mem_singleton_iff]
    have e1 : d.fst = ⟨e.1, he.1⟩ := Subtype.ext (congrArg Prod.fst this)
    have e2 : d.snd = ⟨e.2, he.2⟩ := Subtype.ext (congrArg Prod.snd this)
    exact congrArg₂ (fun p q => s(p, q)) e1 e2
  · obtain ⟨w⟩ := (connected_41 hx h20 h23 (by omega) v).preconnected ⟨a, av⟩ ⟨b, bv⟩
    obtain ⟨d, -, h1, h2⟩ := w.exists_boundary_dart (Subtype.val ⁻¹' S) aS bS
    exact d.snd.2 (hno ((d.fst : V), (d.snd : V)) ⟨h1, h2, d.adj.2⟩ (fun e' => he (e' ▸ ⟨d.fst.2, d.snd.2⟩)) d.fst.2)

/-- **At most `k - 2` of `k` right angles across are at one ray**, if both parts have another ray (054c, section 1, first item). -/
theorem at_ray (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) (hn : Fintype.card V ≤ 31) (v : V)
    (hS : ∃ a ∈ S, a ≠ v) (hS' : ∃ b ∉ S, b ≠ v) :
    (across x S ∩ {e | e.1 = v ∨ e.2 = v}).ncard + 2 ≤ (across x S).ncard := by
  obtain ⟨f, hf, -, f1, f2⟩ := still_across hx h20 h23 hn v (v, v) hS hS'
  obtain ⟨g, hg, gf, g1, g2⟩ := still_across hx h20 h23 hn v f hS hS'
  have h1 : (across x S ∩ {e | e.1 = v ∨ e.2 = v}) ∪ {f, g} ⊆ across x S := by
    rintro e (h | rfl | rfl)
    exacts [h.1, hf, hg]
  have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
  rw [Set.ncard_union_eq (by
    rw [Set.disjoint_left]
    rintro e ⟨-, h⟩ (rfl | rfl)
    exacts [h.elim f1 f2, h.elim g1 g2]) (Set.toFinite _) (Set.toFinite _), Set.ncard_pair gf.symm] at h2
  exact h2

/-- Two different right angles across at one ray: at least four are across. -/
theorem four_of_two (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) (hn : Fintype.card V ≤ 31) {v : V}
    (hS : ∃ a ∈ S, a ≠ v) (hS' : ∃ b ∉ S, b ≠ v) {e f : V × V} (he : e ∈ across x S) (hf : f ∈ across x S) (ef : e ≠ f)
    (ev : e.1 = v ∨ e.2 = v) (fv : f.1 = v ∨ f.2 = v) : 4 ≤ (across x S).ncard := by
  have h1 := at_ray hx h20 h23 hn v hS hS'
  have h2 : ({e, f} : Set (V × V)) ⊆ across x S ∩ {e | e.1 = v ∨ e.2 = v} := by
    rintro g (rfl | rfl)
    exacts [⟨he, ev⟩, ⟨hf, fv⟩]
  have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
  rw [Set.ncard_pair ef] at h3
  omega

/-- The degree is at least three. -/
theorem degree_ge (hx : RayCritical x) (v : V) : 3 ≤ (nbrs x v).ncard := by
  classical
  have hc : Critical (orthGraph x) := by
    refine ⟨fun c hc => ?_, hx.needed⟩
    obtain ⟨u, v, w, -, -, -, uv, uw, vw, h1, h2, h3⟩ := hx.ks.uncolourable c fun v hv w hw hvw o => hc v hv w hw ⟨hvw, o⟩
    have hr := hx.ks.isRays
    refine ⟨_, tri_of_adj ⟨hr.ne_of_orth uv, uv⟩ ⟨hr.ne_of_orth uw, uw⟩ ⟨hr.ne_of_orth vw, vw⟩, fun y hy => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have h := hc.three_le_degree v
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
  convert h using 2
  ext w
  exact (adj_iff hx.ks.isRays).symm

end finite

/-- A base that is in neither part: one of its rays, `v`, has both others across. -/
theorem crossing {T : Fin 3 → V} (h1 : ¬∀ i, T i ∈ S) (h2 : ¬∀ i, T i ∉ S) : ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ((T i ∈ S ∧ T j ∉ S ∧ T k ∉ S) ∨ (T i ∉ S ∧ T j ∈ S ∧ T k ∈ S)) := by
  by_cases a : T 0 ∈ S <;> by_cases b : T 1 ∈ S <;> by_cases c : T 2 ∈ S
  · exact absurd (fun i => by fin_cases i <;> assumption) h1
  · exact ⟨2, 0, 1, by decide, by decide, by decide, Or.inr ⟨c, a, b⟩⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, Or.inr ⟨b, a, c⟩⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, Or.inl ⟨a, b, c⟩⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, Or.inr ⟨a, b, c⟩⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, Or.inl ⟨b, a, c⟩⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, Or.inl ⟨c, a, b⟩⟩
  · exact absurd (fun i => by fin_cases i <;> assumption) h2

end SmallCuts
