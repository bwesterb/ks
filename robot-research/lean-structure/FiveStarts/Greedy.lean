import FiveStarts.Claim

/-!
# The greedy choice (math-model 034e, "Greedy steps")

As long as some unknown vertex has no known neighbour (`Deep`), start with such a vertex that gives the most new
vertices; when that is only three, with one that also completes a base.  `run`: the whole procedure.
-/

namespace FiveStarts

open Classical NoFourfold SevenStarts SixStarts

section
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- What the greedy choice guarantees for the step from `S` to `S'`. -/
structure GStep (G : SimpleGraph V) (S S' : Finset V) : Prop where
  closed : Closed G S
  gen : ∃ v, S' = cl G (insert v S)
  three : S.card + 3 ≤ S'.card
  off : ¬OnB G S → ∃ v ∈ S' \ S, ∀ s ∈ S, ¬G.Adj v s
  most : ¬OnB G S → ∀ v, Deep G S v → (cl G (insert v S)).card ≤ S'.card
  base : ¬OnB G S → S'.card = S.card + 3 → (new G S S').Nonempty

lemma GStep.closed' {S S' : Finset V} (h : GStep G S S') : Closed G S' := by
  obtain ⟨v, rfl⟩ := h.gen; exact closed_cl _

lemma GStep.sub {S S' : Finset V} (h : GStep G S S') : S ⊆ S' := by
  obtain ⟨v, rfl⟩ := h.gen; exact sub_cl S v

lemma GStep.small {S S' : Finset V} (h : GStep G S S') (hb : ¬OnB G S) (h3 : S'.card = S.card + 3) : Small G S :=
  fun v hv => h3 ▸ h.most hb v hv

lemma GStep.connected {S S' : Finset V} (h : GStep G S S') : ∀ P ⊆ S' \ S, P.Nonempty →
    (∀ u ∈ P, ∀ w ∈ S' \ S, G.Adj u w → w ∈ P) → P = S' \ S := by
  obtain ⟨v, e⟩ := h.gen
  rw [e]; exact fun P h1 h2 h3 => block_connected h.closed h1 h2 h3

/-- **Some start without known neighbour gives at least three new vertices and a new base.** -/
theorem good (hG : Rich G) {S : Finset V} (hS : Closed G S) (h0 : S.Nonempty) (hb : ¬OnB G S) :
    ∃ v, Deep G S v ∧ S.card + 3 ≤ (cl G (insert v S)).card ∧ (new G S (cl G (insert v S))).Nonempty := by
  obtain ⟨y0, y0S, hy0⟩ : ∃ y, y ∉ S ∧ ∀ s ∈ S, ¬G.Adj y s := by
    unfold OnB at hb; push Not at hb; exact hb
  obtain ⟨b0, hb0⟩ := h0
  obtain ⟨w⟩ := hG.connected.preconnected b0 y0
  obtain ⟨d, -, h1, h2⟩ := w.exists_boundary_dart {v | v ∈ S ∨ ∃ s ∈ S, G.Adj v s} (Or.inl hb0)
    (by rintro (h | ⟨s, hs, h⟩); exacts [y0S h, hy0 s hs h])
  set x := d.fst
  set y := d.snd
  have xy : G.Adj x y := d.adj
  have yS : y ∉ S := fun h => h2 (Or.inl h)
  have hy : ∀ s ∈ S, ¬G.Adj y s := fun s hs h => h2 (Or.inr ⟨s, hs, h⟩)
  have xS : x ∉ S := fun h => hy x h xy.symm
  obtain ⟨z, zS, xz⟩ : ∃ s ∈ S, G.Adj x s := h1.resolve_left xS
  -- the end of all cases: start with `v`, new are `p`, `q`; the base is `x`, `a`, `b`
  have done : ∀ v p q a b, v ∉ S → (∀ s ∈ S, ¬G.Adj v s) → p ∉ S → q ∉ S → p ∈ cl G (insert v S) →
      q ∈ cl G (insert v S) → v ≠ p → v ≠ q → p ≠ q → G.Adj x a → G.Adj x b → G.Adj a b →
      x ∈ cl G (insert v S) → a ∈ cl G (insert v S) → b ∈ cl G (insert v S) →
      ∃ v, Deep G S v ∧ S.card + 3 ≤ (cl G (insert v S)).card ∧ (new G S (cl G (insert v S))).Nonempty := by
    intro v p q a b vS hv pS qS hp hq vp vq pq xa xb ab hx ha hb
    refine ⟨v, ⟨vS, hv⟩, three_new (sub_cl S v) vp vq pq (Finset.mem_sdiff.2 ⟨self_cl S v, vS⟩)
      (Finset.mem_sdiff.2 ⟨hp, pS⟩) (Finset.mem_sdiff.2 ⟨hq, qS⟩), {x, a, b}, Finset.mem_sdiff.2
        ⟨mem_inside.2 ⟨SimpleGraph.is3Clique_triple_iff.2 ⟨xa, xb, ab⟩, ?_⟩, fun h =>
          xS ((mem_inside.1 h).2 (by simp))⟩⟩
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have xn := grow (v := y) zS xz (self_cl S y) yS xy
  have one : ∀ a b, G.Adj x a → G.Adj x b → G.Adj a b → a ∈ S →
      ∃ v, Deep G S v ∧ S.card + 3 ≤ (cl G (insert v S)).card ∧ (new G S (cl G (insert v S))).Nonempty := by
    intro a b xa xb ab aS
    have bS : b ∉ S := fun bS => xS (hS a aS b bS x ab.ne xa xb)
    have bn := grow (v := y) aS ab.symm xn xS xb.symm
    exact done y x b a b yS hy xS bS xn bn xy.ne' (by rintro h; exact hy a aS (h ▸ ab.symm)) xb.ne xa xb ab xn
      (sub_cl S y aS) bn
  obtain ⟨a, b, xa, xb, ab⟩ := hG.in_triangle x
  by_cases aS : a ∈ S
  · exact one a b xa xb ab aS
  by_cases bS : b ∈ S
  · exact one b a xb xa ab.symm bS
  have two : ∀ a b, G.Adj x a → G.Adj x b → G.Adj a b → a ∉ S → b ∉ S → (∀ s ∈ S, ¬G.Adj a s) →
      ∃ v, Deep G S v ∧ S.card + 3 ≤ (cl G (insert v S)).card ∧ (new G S (cl G (insert v S))).Nonempty := by
    intro a b xa xb ab aS bS ha
    have xn := grow (v := a) zS xz (self_cl S a) aS xa
    have bn := closed_cl (G := G) (insert a S) x xn a (self_cl S a) b xa.ne xb.symm ab.symm
    exact done a x b a b aS ha xS bS xn bn xa.ne' ab.ne xb.ne xa xb ab xn (self_cl S a) bn
  by_cases ha : ∃ s ∈ S, G.Adj a s
  swap
  · push Not at ha; exact two a b xa xb ab aS bS ha
  obtain ⟨s, hs, as⟩ := ha
  have an := grow (v := y) hs as xn xS xa.symm
  have bn := closed_cl (G := G) (insert y S) x xn a an b xa.ne xb.symm ab.symm
  exact done y x a a b yS hy xS aS xn an xy.ne' (by rintro h; exact hy s hs (h ▸ as)) xa.ne xa xb ab xn an bn

/-- **The next start.** -/
theorem next (hG : Rich G) (hN : NoSquare G) {B S : Finset V} (hB : G.IsNClique 3 B) (hS : Closed G S)
    (hBS : B ⊆ S) (h1 : S ≠ Finset.univ) :
    ∃ v ∉ S, Interior G B v ∧ GStep G S (cl G (insert v S)) := by
  have h0 : S.Nonempty := (Finset.card_pos.1 (by rw [hB.card_eq]; norm_num : 0 < B.card)).mono hBS
  by_cases hb : OnB G S
  · obtain ⟨v, vS, hv, hc⟩ := one_interior hG hN hB hS hBS h1
    exact ⟨v, vS, hv, hS, ⟨v, rfl⟩, hc, fun h => absurd hb h, fun h => absurd hb h, fun h => absurd hb h⟩
  · obtain ⟨g, hg, g3, gb⟩ := good hG hS h0 hb
    have int : ∀ v, Deep G S v → Interior G B v := fun v h =>
      ⟨fun hb => h.1 (hBS hb), fun b hb => h.2 b (hBS hb)⟩
    have off : ∀ v, Deep G S v → ∃ u ∈ cl G (insert v S) \ S, ∀ s ∈ S, ¬G.Adj u s := fun v hv =>
      ⟨v, Finset.mem_sdiff.2 ⟨self_cl S v, hv.1⟩, hv.2⟩
    obtain ⟨m, hm, mm⟩ := Finset.exists_max_image (Finset.univ.filter (Deep G S))
      (fun v => (cl G (insert v S)).card) ⟨g, by simpa using hg⟩
    have hm : Deep G S m := by simpa using hm
    have mm : ∀ v, Deep G S v → (cl G (insert v S)).card ≤ (cl G (insert m S)).card := fun v hv =>
      mm v (by simpa using hv)
    by_cases h : (cl G (insert m S)).card = S.card + 3
    · refine ⟨g, hg.1, int g hg, hS, ⟨g, rfl⟩, g3, fun _ => off g hg, fun _ v hv => ?_, fun _ _ => gb⟩
      have := mm v hv; omega
    · have := mm g hg
      exact ⟨m, hm.1, int m hm, hS, ⟨m, rfl⟩, by omega, fun _ => off m hm, fun _ v hv => mm v hv,
        fun _ h' => absurd h' h⟩

/-- **The procedure**: closed sets `B = S 0 ⊂ S 1 ⊂ … ⊂ S |D|` = everything. -/
theorem run (hG : Rich G) (hN : NoSquare G) {B : Finset V} (hB : G.IsNClique 3 B) :
    ∃ D : Finset V, (∀ v ∈ D, Interior G B v) ∧ (∀ v, Built G (B ∪ D : Set V) v) ∧
      ∃ S : ℕ → Finset V, S 0 = B ∧ S D.card = Finset.univ ∧ ∀ i < D.card, GStep G (S i) (S (i + 1)) := by
  have key : ∀ m, ∀ S : Finset V, Closed G S → B ⊆ S → Fintype.card V - S.card = m →
      ∃ D : Finset V, (∀ v ∈ D, Interior G B v ∧ v ∉ S) ∧ (∀ v, Built G (S ∪ D : Set V) v) ∧
        ∃ c : ℕ → Finset V, c 0 = S ∧ c D.card = Finset.univ ∧ ∀ i < D.card, GStep G (c i) (c (i + 1)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro S hS hBS hm
      by_cases hu : S = Finset.univ
      · exact ⟨∅, by simp, fun v => .known (Or.inl (by simp [hu])), fun _ => S, rfl, hu, by simp⟩
      obtain ⟨v, vS, hv, st⟩ := next hG hN hB hS hBS hu
      have := st.three
      have := Finset.card_le_univ (cl G (insert v S))
      obtain ⟨D, h1, h2, c, c0, c1, c2⟩ := ih _ (by omega) (cl G (insert v S)) st.closed' (hBS.trans st.sub) rfl
      have vD : v ∉ D := fun h => (h1 v h).2 (mem_cl.2 (.known (Or.inl rfl)))
      refine ⟨insert v D, ?_, fun u => (h2 u).mono ?_, fun i => Nat.casesOn i S c, rfl, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact ⟨hv, vS⟩
        · exact ⟨(h1 u hu).1, fun h => (h1 u hu).2 (st.sub h)⟩
      · rintro w (hw | hw)
        · refine (mem_cl.1 (Finset.mem_coe.1 hw)).mono fun y hy => .known ?_
          rcases hy with rfl | hy
          · exact Or.inr (by simp)
          · exact Or.inl hy
        · exact .known (Or.inr (by simp only [Finset.coe_insert]; exact Or.inr hw))
      · rw [Finset.card_insert_of_notMem vD]; exact c1
      · intro i hi
        rw [Finset.card_insert_of_notMem vD] at hi
        cases i with
        | zero => show GStep G S (c 0); rw [c0]; exact st
        | succ i => exact c2 i (by omega)
  obtain ⟨D, h1, h2, h3⟩ := key _ B (closed_base hN hB) subset_rfl rfl
  exact ⟨D, fun v hv => (h1 v hv).1, h2, h3⟩

end

end FiveStarts
