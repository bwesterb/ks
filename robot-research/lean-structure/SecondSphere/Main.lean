import SecondSphere.Pairs

/-!
# Main theorems (math-model 052h)

First for graphs, then for rays.  In the graph theorems "every vertex lies in a base" is used only for the bound on the number `T` of bases.
-/

open Classical TriangleRules OddHoles TwoHoles

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace SecondSphere
variable {V : Type} [Fintype V]

section Graph
variable {G : SimpleGraph V} {x : V}

lemma tri_swap (a b c : V) : ({a, b, c} : Finset V) = {a, c, b} := by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
lemma tri_rot (a b c : V) : ({a, b, c} : Finset V) = {b, c, a} := by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- **The numbers of bases in the three groups**, `D ≤ 7`; `y`, `y'` are choices, and `b0` is one too or its group has at least two bases. -/
lemma Sys.numbers (H : Sys G) {B : Finset V} (K : Spec G x B) (hD : (unt G x).card ≤ 7) {y y' b0 : V} (hB : B = {y, y', b0}) (yy : y ≠ y') (yb : y ≠ b0) (yb' : y' ≠ b0)
    (yf : y ∈ fr G x) (yf' : y' ∈ fr G x) (h0 : b0 ∈ fr G x ∨ 2 ≤ (grp G x B b0).card) :
    ((unt G x).card = 6 ∧ b0 ∈ fr G x) ∨ (unt G x).card = 7 ∧ 32 ≤ Fintype.card V ∧ 9 ≤ (nb G x).card + k G x := by
  have yB : y ∈ B := by simp [hB]
  have yB' : y' ∈ B := by simp [hB]
  have m0 : b0 ∈ B := by simp [hB]
  have sp := H.split K hB yy yb yb'
  have g1 := H.grp_card K yB
  have g2 := H.grp_card K yB'
  have g3 := H.grp_card K m0
  have rm : ∀ b ∈ B, b ∈ fr G x → (grp G x B b).card = 1 → 2 ≤ (Rem G x B).card := fun b hb bf e => by
    obtain ⟨t, R, O⟩ := one_of hb bf e; exact H.rem_two K O
  have r1 := rm y yB yf
  have r2 := rm y' yB' yf'
  have r3 : (grp G x B b0).card = 1 → 2 ≤ (Rem G x B).card := fun e => rm b0 m0 (h0.resolve_right (by omega)) e
  by_cases D7 : (unt G x).card = 7
  swap
  · refine .inl ⟨by omega, h0.resolve_right fun h => ?_⟩
    omega
  refine .inr ⟨D7, ?_⟩
  by_cases r0 : (Rem G x B).card = 0
  · refine H.seven_pairs K (fun t _ h => by rw [Finset.card_eq_zero.1 r0] at h; simp at h) (fun b hb => ?_) D7 hB yy yb yb' yf yf'
    rw [hB] at hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> omega
  by_cases a1 : (grp G x B y).card = 1
  · obtain ⟨t1, R1, O1⟩ := one_of yB yf a1
    by_cases a2 : (grp G x B y').card = 1
    · obtain ⟨t2, R2, O2⟩ := one_of yB' yf' a2
      by_cases a3 : (grp G x B b0).card = 1
      · have hf := h0.resolve_right (by omega)
        obtain ⟨t3, R3, O3⟩ := one_of m0 hf a3
        refine And.imp_left (le_trans (by norm_num)) (H.seven_three K (fun b hb => ?_) (fun b hb => ?_) (by omega) D7) <;>
          (rw [hB] at hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with rfl | rfl | rfl)
        exacts [yf, yf', hf, ⟨_, _, O1⟩, ⟨_, _, O2⟩, ⟨_, _, O3⟩]
      · exact H.seven_two K hB yy yb yb' O1 O2 (by omega) (by omega) D7
    · have hf := h0.resolve_right (by omega)
      obtain ⟨t3, R3, O3⟩ := one_of m0 hf (by omega)
      exact H.seven_two K (y1 := y) (y2 := b0) (b0 := y') (hB.trans (tri_swap _ _ _)) yb yy yb'.symm O1 O3 (by omega) (by omega) D7
  · have hf := h0.resolve_right (by omega)
    obtain ⟨t2, R2, O2⟩ := one_of yB' yf' (by omega)
    obtain ⟨t3, R3, O3⟩ := one_of m0 hf (by omega)
    exact H.seven_two K (y1 := y') (y2 := b0) (b0 := y) (hB.trans (tri_rot _ _ _)) yb' yy.symm yb.symm O2 O3 (by omega) (by omega) D7

/-- **What `W ≤ 1` costs**: at least six untouched bases; with six, `d ≥ 9`, `k ≥ 6` and at least 40 vertices; with seven, `d + k ≥ 9` and at least 32 vertices.  (`k G x` counts the bases that avoid
`x` and contain a neighbour of `x`.) -/
theorem price (h4 : NoFourCycle G) (nr : ∀ c, ¬Ring G c) (un : GraphUncolourable G (bases G)) (hW : W G x ≤ 1) :
    6 ≤ (unt G x).card ∧ ((unt G x).card = 6 → 40 ≤ Fintype.card V ∧ 9 ≤ G.degree x ∧ 6 ≤ k G x) ∧ ((unt G x).card = 7 → 32 ≤ Fintype.card V ∧ 9 ≤ G.degree x + k G x) := by
  have H : Sys G := ⟨h4, nr⟩
  have dg : (nb G x).card = G.degree x := by rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext u; simp [nb]
  by_cases hD : 8 ≤ (unt G x).card
  · exact ⟨by omega, fun h => by omega, fun h => by omega⟩
  obtain ⟨B, K, hc⟩ := H.cases un hW
  rcases hc with fB | ⟨h, h', mB, e, sh, ex⟩
  · -- three choices
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < B.card by rw [(mem_bases.1 (mem_unt.1 K.un).1).card_eq]; norm_num)
    obtain ⟨b1, b2, hB, h12, h13, h23⟩ := triple K.un hb
    rcases H.numbers K (by omega) hB h12 h13 h23 (fB _ (by simp [hB])) (fB _ (by simp [hB])) (.inl (fB b hb)) with ⟨d6, -⟩ | ⟨d7, n⟩
    · obtain ⟨a, b, c, -⟩ := H.six_free K fB (by omega)
      exact ⟨by omega, fun _ => ⟨a, dg ▸ b, c⟩, fun h => by omega⟩
    · exact ⟨by omega, fun h => by omega, fun _ => dg ▸ n⟩
  · -- two choices
    obtain ⟨b1, b2, hB, h12, h13, h23⟩ := triple K.un mB.mem
    have f1 := (H.rest mB (show b1 ∈ B by simp [hB]) h13).1
    have f2 := (H.rest mB (show b2 ∈ B by simp [hB]) h23).1
    have τ : 2 ≤ (grp G x B h').card := by
      by_contra hn
      have h1 := H.grp_card K mB.mem
      obtain ⟨B', hB'⟩ := Finset.card_eq_one.1 (show (grp G x B h').card = 1 by omega)
      have g : ∀ t, Mark G x h t → t = B' := fun t ht => by
        rw [← Finset.mem_singleton, ← hB']
        exact mem_grp.2 ⟨ht.un, fun q => by subst q; exact e.ne (H.mark ht mB), h, ht, e⟩
      obtain ⟨-, -, m, hm, a⟩ := mem_grp.1 (show B' ∈ grp G x B h' by rw [hB']; simp)
      obtain rfl := matching H.h4 H.nr mB.s hm.s sh a.symm e.symm
      exact Swap.eight H ⟨K, ex B' hm g, mB, hm, e⟩ (by omega)
    rcases H.numbers K (by omega) hB h12 h13 h23 f1 f2 (.inr τ) with ⟨-, f⟩ | ⟨d7, n⟩
    · exact absurd rfl (sf mB.s f)
    · exact ⟨by omega, fun h => by omega, fun _ => dg ▸ n⟩

/-- **The theorem of 052h for graphs.**  A finite graph without a four-cycle and without a pentagon, in which every set of vertices without edges misses a triangle; `x` a vertex,
`D` the number of triangles that avoid `x` and its neighbours.  Then `W ≥ 2` if `D ≤ 5`; if `D ≤ 6` and there are at most 39 vertices, or every vertex lies in a triangle and there are at
most 13 triangles; if `D ≤ 7` and there are at most 31 vertices. -/
theorem second_sphere_graph (h4 : NoFourCycle G) (nr : ∀ c, ¬Ring G c) (un : GraphUncolourable G (bases G)) (x : V) :
    ((unt G x).card ≤ 5 → 2 ≤ W G x) ∧
    ((unt G x).card ≤ 6 → (((∀ v, ∃ t ∈ bases G, v ∈ t) ∧ (bases G).card ≤ 13) ∨ Fintype.card V ≤ 39) → 2 ≤ W G x) ∧
    ((unt G x).card ≤ 7 → Fintype.card V ≤ 31 → 2 ≤ W G x) := by
  have H : Sys G := ⟨h4, nr⟩
  by_cases hW : W G x ≤ 1
  · obtain ⟨p1, p2, p3⟩ := price h4 nr un hW
    refine ⟨fun h => by omega, fun h h' => ?_, fun h h' => ?_⟩
    · obtain ⟨a, b, c⟩ := p2 (by omega)
      rcases h' with ⟨cov, h'⟩ | h'
      · have := H.degree (x := x) cov
        have dg : (nb G x).card = G.degree x := by rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext u; simp [nb]
        omega
      · omega
    · by_cases e : (unt G x).card = 7
      · have := (p3 e).1; omega
      · obtain ⟨a, -⟩ := p2 (by omega); omega
  · exact ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩

/-- **An addition to the text**: seven untouched bases and at most eleven bases in all, any number of vertices. -/
theorem second_sphere_eleven (h4 : NoFourCycle G) (nr : ∀ c, ¬Ring G c) (un : GraphUncolourable G (bases G)) (cov : ∀ v, ∃ t ∈ bases G, v ∈ t) (hT : (bases G).card ≤ 11) (x : V)
    (hD : (unt G x).card ≤ 7) : 2 ≤ W G x := by
  by_contra hW
  obtain ⟨p1, p2, p3⟩ := price h4 nr un (x := x) (by omega)
  have := (Sys.mk h4 nr).degree (x := x) cov
  have dg : (nb G x).card = G.degree x := by rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext u; simp [nb]
  by_cases e : (unt G x).card = 7
  · have := (p3 e).2; omega
  · have := (p2 (by omega)).2; omega

/-- If every edge of the second sphere has an end in only one base, `W` counts only the bases at distance three or more. -/
lemma W_private (hp : ∀ u ∈ second G x, ∀ v ∈ second G x, G.Adj u v → r G u ≤ 1 ∨ r G v ≤ 1) : W G x = far G x := by
  rw [W_eq, Finset.sum_eq_zero, add_zero]
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨s, s', q⟩ := mem_se.1 he
    simp only [cost, Sym2.lift_mk]
    rcases hp a s b s' q with h | h <;> omega

end Graph

section Rays
variable {x : V → E}

/-- **The theorem of 052h.**  A finite Kochen-Specker system (nonzero vectors on different lines, all orthogonal triples count as bases, no colouring), every ray in a base, without a pentagon.
For every ray `v`, with `D` the number of bases that avoid `v` and all its neighbours: `W ≥ 2` if `D ≤ 5`; if `D ≤ 6` and there are at most 13 bases or at most 39 rays; if `D ≤ 7` and there are
at most 31 rays. -/
theorem second_sphere (h : IsKS x) (cov : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) (nr : ∀ c, ¬Ring (orthGraph x) c) (v : V) :
    ((unt (orthGraph x) v).card ≤ 5 → 2 ≤ W (orthGraph x) v) ∧
    ((unt (orthGraph x) v).card ≤ 6 → ((bases (orthGraph x)).card ≤ 13 ∨ Fintype.card V ≤ 39) → 2 ≤ W (orthGraph x) v) ∧
    ((unt (orthGraph x) v).card ≤ 7 → Fintype.card V ≤ 31 → 2 ≤ W (orthGraph x) v) := by
  obtain ⟨a, b, c⟩ := second_sphere_graph (noFourCycle (ks_rays h)) nr (unc h) v
  exact ⟨a, fun h1 h2 => b h1 (h2.imp_left fun h => ⟨cov, h⟩), c⟩

/-- **The example after the theorem**: on at most 31 rays with at most seven untouched bases, if every edge of the second sphere has a private end, at least two bases lie wholly at distance
three or more. -/
theorem two_far (h : IsKS x) (cov : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) (nr : ∀ c, ¬Ring (orthGraph x) c) (v : V) (hD : (unt (orthGraph x) v).card ≤ 7)
    (hn : Fintype.card V ≤ 31) (hp : ∀ u ∈ second (orthGraph x) v, ∀ w ∈ second (orthGraph x) v, (orthGraph x).Adj u w → r (orthGraph x) u ≤ 1 ∨ r (orthGraph x) w ≤ 1) :
    2 ≤ far (orthGraph x) v := by
  rw [← W_private hp]; exact (second_sphere h cov nr v).2.2 hD hn

end Rays

end SecondSphere
