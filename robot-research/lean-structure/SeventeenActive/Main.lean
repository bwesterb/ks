import SeventeenActive.Sixteen

/-! # Main theorems (math-model 030, the first step of 030b, and the price of a forced 0)

The enumeration enters only as the hypotheses `Enumeration` (fifteen rays) and `OnlyOne16` (sixteen
rays), and only where it is named. -/

open scoped InnerProductSpace
open TriangleRules FifteenActive BowTies

namespace SeventeenActive

/-- **The example with fifteen rays needs two more active rays** (no hypothesis about an
enumeration): in a Kochen-Specker system that contains it, the active rays are not all among the
fifteen and one further ray `w`. -/
theorem never_one_more {V : Type} {x : V → E} (hx : IsKS x) {p : E} {l : ℕ → V}
    (hP : Placement (fun i => x (l i)) p) (w : V)
    (hl : ∀ v, Active x p v → v ≠ w → ∃ i ∈ actives, v = l i) : False := by
  obtain ⟨L, hL, -, v1, v2, hne, a1, a2, n1, n2⟩ := two_outside hx hP
  have : ∀ v, Active x p v → ¬InClosure x L v → v = w := by
    intro v hv hn
    by_contra hvw
    obtain ⟨i, hi, rfl⟩ := hl v hv hvw
    exact hn (inClosure_of hi (hL i hi))
  exact hne ((this v1 a1 n1).trans (this v2 a2 n2).symm)

/-- **The graph with sixteen rays never holds all active rays of a Kochen-Specker system** (no
hypothesis about an enumeration). -/
theorem never_second_graph {V : Type} {x : V → E} (hx : IsKS x) {p : E} {l : ℕ → V}
    (hP : Placement16 (fun i => x (l i)) p) (hact : ∀ i ∈ Finset.range 16, ⟪x (l i), p⟫_ℝ ≠ 0)
    (hl : ∀ v, Active x p v → ∃ i ∈ Finset.range 16, v = l i) : False := by
  obtain ⟨c, hc, hm⟩ := sixteen_colouring hx.ne_zero hx.not_parallel hP hact hl
  obtain ⟨t, ht, hn⟩ := (ghz_of_isKS hx hP.state).no_choice c hc
  obtain ⟨a, ha, hac⟩ := hm t ht
  exact hn a ha hac

/-- **Seventeen active rays.**  Given the two enumerations: in a Kochen-Specker system every direction
`p`, a ray of the system or not, has at least seventeen rays that are neither on the line of `p` nor
at a right angle to `p`. -/
theorem seventeen_active (h : Enumeration) (h16 : OnlyOne16) {V : Type} {x : V → E} (hx : IsKS x)
    {p : E} (hp : p ≠ 0) [Fintype {w // Active x p w}] :
    17 ≤ Fintype.card {w // Active x p w} := by
  have h1 := sixteen_active h hx hp
  by_contra hlt
  rcases two_cases h h16 (ghz_of_isKS hx hp).active (fun w => w.2) (by omega)
    (bases_active subset_rfl) with ⟨w, -, l, hP, hl⟩ | ⟨l, hP, hl⟩
  · refine never_one_more hx (l := fun i => (l i).1) hP w.1 fun v hv hvw => ?_
    obtain ⟨i, hi, e⟩ := hl ⟨v, hv⟩ fun e => hvw (congrArg Subtype.val e)
    exact ⟨i, hi, congrArg Subtype.val e⟩
  · refine never_second_graph hx (l := fun i => (l i).1) hP (fun i _ => (l i).2.1) fun v hv => ?_
    obtain ⟨i, hi, e⟩ := hl ⟨v, hv⟩
    exact ⟨i, hi, congrArg Subtype.val e⟩

open Classical in
/-- **The degree bound** `Δ ≤ n - 18` (math-model 030), given the two enumerations. -/
theorem degree_add_18_le (h : Enumeration) (h16 : OnlyOne16) {V : Type} [Fintype V] {x : V → E}
    (hx : IsKS x) (v : V) : (orthGraph x).degree v + 18 ≤ Fintype.card V := by
  have h1 := seventeen_active h h16 hx (hx.ne_zero v)
  have h2 := card_active_add_degree hx.not_parallel v
  omega

/-! ### The price of a forced 0 -/

/-- If one active ray `w` can be deleted from the proof of a forced 0, then `v` is forced to 0
without the ray `w`. -/
theorem forced_without {Y : Type} {y : Y → E} {v : Y}
    {w : {u // Active y (y v) u}} (hvw : v ≠ w.1)
    (hw : IsGHZ (fun u : {u // u ≠ w} => y u.1.1) (y v)
      (without (activeContexts y (y v) (bases y ∪ {{v}})) w)) :
    Forced (fun u : {u // u ≠ w.1} => y u.1) ⟨v, hvw⟩ := by
  classical
  intro c hc hvc
  obtain ⟨t2, ⟨t1, ⟨t, ht, hnt, hm1⟩, hwt, hm2⟩, hmiss⟩ := hw.no_choice
    {u | (⟨u.1.1, fun e => u.2 (Subtype.ext e)⟩ : {u // u ≠ w.1}) ∈ c}
    (fun a ha b hb hab => hc.not_orth _ ha _ hb fun e => hab (Subtype.ext (Subtype.ext
      (congrArg (fun z : {u // u ≠ w.1} => z.1) e))))
  rcases ht with ht | rfl
  swap
  · exact hnt v (by simp) 1 (one_smul _ _).symm
  have hwt' : w.1 ∉ t := fun h => hwt ((hm1 w).2 h)
  have hb : t.subtype (fun u => u ≠ w.1) ∈ bases (fun u : {u // u ≠ w.1} => y u.1) := by
    refine ⟨?_, fun a ha b hb hab => ht.2 _ (Finset.mem_subtype.1 ha) _ (Finset.mem_subtype.1 hb)
      fun e => hab (Subtype.ext e)⟩
    rw [Finset.card_subtype, Finset.filter_true_of_mem, ht.1]
    rintro u hu rfl; exact hwt' hu
  obtain ⟨a, ha, hac⟩ := IsColouring.hits hc hb
  have hat := Finset.mem_subtype.1 ha
  have hav : a ≠ ⟨v, hvw⟩ := by
    rintro rfl; exact hnt v hat 1 (one_smul _ _).symm
  have haa : Active y (y v) a.1 := ⟨hc.not_orth _ hac _ hvc hav, hnt _ hat⟩
  exact hmiss ⟨⟨a.1, haa⟩, fun e => a.2 (congrArg Subtype.val e)⟩
    ((hm2 _).2 ((hm1 _).2 hat)) hac

/-- **Exactly sixteen active rays: at least four side rays**, so at least 21 rays, for a ray `v` that
is forced to 0 (a side ray is a ray at a right angle to `v`). -/
theorem four_sides16 (h : Enumeration) (h16 : OnlyOne16) {Y : Type} [Fintype Y] {y : Y → E} {v : Y}
    [Fintype {w // Active y (y v) w}] (hy : IsRays y) (hf : Forced y v)
    (hc : Fintype.card {w // Active y (y v) w} = 16) : 4 ≤ (sides y v).card := by
  classical
  rcases two_cases h h16 (ghz_of_forced hy hf).active (fun w => w.2) hc
    (bases_active Set.subset_union_left) with ⟨w, hw, -⟩ | ⟨l, hP, hl⟩
  · have hvw : v ≠ w.1 := fun e => w.2.2 1 (by rw [← e, one_smul])
    have hy' : IsRays (fun u : {u // u ≠ w.1} => y u.1) := ⟨fun u => hy.ne_zero _, fun a b hab r =>
      hy.not_parallel _ _ (fun e => hab (Subtype.ext e)) r⟩
    have hf' := forced_without hvw hw
    let q : {a : {u // u ≠ w.1} // Active (fun u : {u // u ≠ w.1} => y u.1) (y v) a} ≃
        {b : {u // Active y (y v) u} // b ≠ w} :=
      { toFun := fun a => ⟨⟨a.1.1, a.2⟩, fun e => a.1.2 (congrArg Subtype.val e)⟩
        invFun := fun b => ⟨⟨b.1.1, fun e => b.2 (Subtype.ext e)⟩, b.1.2⟩
        left_inv := fun a => rfl
        right_inv := fun b => rfl }
    have hc' : Fintype.card {a : {u // u ≠ w.1} //
        Active (fun u : {u // u ≠ w.1} => y u.1) (y v) a} = 15 := by
      rw [Fintype.card_congr q, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hc]
    have h4 := four_sides h.2 hy' hf' (by convert hc')
    refine h4.trans ?_
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    refine Finset.card_le_card fun u hu => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hu
    simp only [sides, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨fun e => ha.1 (Subtype.ext e), ha.2⟩
  · have := five_sides hy hf (l := fun i => (l i).1) hP (fun i _ => (l i).2.1) fun w hw => by
      obtain ⟨i, hi, e⟩ := hl ⟨w, hw⟩
      exact ⟨i, hi, congrArg Subtype.val e⟩
    omega

/-- The case that was missing in `FifteenActive.Price`: it follows from the two enumerations. -/
theorem noSixteenTwo (h : Enumeration) (h16 : OnlyOne16) : NoSixteenTwo := by
  intro Y _ y v _ hy hf hc h2
  have := four_sides16 h h16 hy hf hc
  omega

/-- **A forced 0 needs twenty rays**, given the two enumerations (`ZeroNeeds 20` is the hypothesis of
`ThreeLoose` and `Partial`). -/
theorem zeroNeeds_twenty (h : Enumeration) (h16 : OnlyOne16) : ThreeLoose.ZeroNeeds 20 :=
  zeroNeeds_20 h (noSixteenTwo h h16)

end SeventeenActive
