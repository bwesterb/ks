import OddHoles.Cost

/-!
# Without the strong perfect graph theorem

`recolour`: a Kempe exchange.  In a graph without an odd hole a colouring of the rest extends to `v` (after an exchange) if two colours
`i`, `j` do not occur on a common triangle at `v`.  Hence a graph without an odd hole in which every part has a vertex in at most two
triangles is perfect enough (`holesDecide_slim`), by a proof of one page.  For all graphs without a four-cycle the
statement needed is only `ThreeColour`, a small case of the strong perfect graph theorem (`threeColour_of_spg`).
-/

open Classical

namespace OddHoles
variable {V : Type} {G : SimpleGraph V}

/-- `c` is a proper colouring of the graph on `s`. -/
def ProperOn (G : SimpleGraph V) (s : Set V) {n : ℕ} (c : V → Fin n) : Prop := ∀ u ∈ s, ∀ w ∈ s, G.Adj u w → c u ≠ c w

/-- `p 0, …, p L` is a walk in the vertices of `s` with colours `i`, `j`, from a neighbour of `v` with colour `j` to one with colour `i`. -/
structure Chain (G : SimpleGraph V) (s : Set V) {n : ℕ} (c : V → Fin n) (v : V) (i j : Fin n) (L : ℕ) (p : ℕ → V) : Prop where
  step : ∀ k < L, G.Adj (p k) (p (k + 1))
  mem : ∀ k ≤ L, p k ∈ s ∧ (c (p k) = i ∨ c (p k) = j)
  start : c (p 0) = j ∧ G.Adj v (p 0)
  stop : c (p L) = i ∧ G.Adj v (p L)

/-- A shortest such walk closes to an odd hole through `v`, or it is an edge. -/
theorem chain_hole {s : Set V} {n : ℕ} {c : V → Fin n} (hc : ProperOn G s c) {v : V} (hv : v ∉ s) {i j : Fin n} (hij : i ≠ j)
    {L : ℕ} {p : ℕ → V} (h : Chain G s c v i j L p) (hmin : ∀ M < L, ∀ q, ¬Chain G s c v i j M q) :
    L = 1 ∨ ∃ C, IsOddHole G C ∧ ↑C ⊆ insert v s := by
  -- colours alternate
  have col : ∀ k ≤ L, c (p k) = if Even k then j else i := by
    intro k
    induction k with
    | zero => intro _; simpa using h.start.1
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hc _ (h.mem k (by omega)).1 _ (h.mem (k + 1) hk).1 (h.step k (by omega))
      rw [h1] at h2
      rcases (h.mem (k + 1) hk).2 with e | e
      · rw [e]; by_cases ev : Even k
        · rw [ite_eq_right]; rw [Nat.even_add_one]; exact not_not.2 ev
        · rw [ite_eq_right ev, e] at h2; exact absurd rfl h2
      · rw [e]; by_cases ev : Even k
        · rw [ite_eq_left ev, e] at h2; exact absurd rfl h2
        · rw [ite_eq_left]; rw [Nat.even_add_one]; exact ev
  have oL : Odd L := by
    rw [← Nat.not_even_iff_odd]; intro ev
    have := col L le_rfl
    rw [ite_eq_left ev, h.stop.1] at this; exact hij this
  -- no shortcut
  have short : ∀ a b, a < b → b ≤ L → ∀ d, 0 < d → d ≤ b - a → (d < b - a ∨ p a = p b) → (d = b - a ∨ G.Adj (p a) (p b) ∧ d + 1 = b - a) → False := by
    intro a b hab hb d hd hdb h1 h2
    refine hmin (L - d) (by omega) (fun k => if k ≤ a then p k else p (k + d)) ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      split_ifs with q1 q2 q2
      · exact h.step k (by omega)
      · obtain rfl : k = a := by omega
        rcases h2 with e | ⟨e, e'⟩
        · rcases h1 with q | q
          · omega
          · rw [q, show k + 1 + d = b + 1 by omega]; exact h.step b (by omega)
        · rw [show k + 1 + d = b by omega]; exact e
      · omega
      · rw [show k + 1 + d = (k + d) + 1 by omega]; exact h.step _ (by omega)
    · intro k hk
      split_ifs
      · exact h.mem k (by omega)
      · exact h.mem (k + d) (by omega)
    · simpa using h.start
    · split_ifs with q
      · rcases h2 with e | ⟨e, e'⟩
        · rcases h1 with q' | q'
          · omega
          · rw [show L - d = a by omega, q', show b = L by omega]; exact h.stop
        · omega
      · rw [show L - d + d = L by omega]; exact h.stop
  have inj : ∀ a b, a < b → b ≤ L → p a ≠ p b := fun a b hab hb e => short a b hab hb (b - a) (by omega) le_rfl (.inr e) (.inl rfl)
  have ind : ∀ a b, a < b → b ≤ L → G.Adj (p a) (p b) → b = a + 1 := by
    intro a b hab hb e
    by_contra hn
    exact short a b hab hb (b - a - 1) (by omega) (by omega) (.inl (by omega)) (.inr ⟨e, by omega⟩)
  have nov : ∀ k, 0 < k → k < L → ¬G.Adj v (p k) := by
    intro k h0 hk e
    rcases (h.mem k hk.le).2 with q | q
    · exact hmin k hk p ⟨fun m hm => h.step m (by omega), fun m hm => h.mem m (by omega), h.start, q, e⟩
    · refine hmin (L - k) (by omega) (fun m => p (m + k)) ⟨fun m hm => ?_, fun m hm => h.mem _ (by omega), by simpa using ⟨q, e⟩, ?_⟩
      · rw [show m + 1 + k = m + k + 1 by omega]; exact h.step _ (by omega)
      · rw [show L - k + k = L by omega]; exact h.stop
  by_cases L1 : L = 1
  · exact .inl L1
  right
  have L3 : 3 ≤ L := by obtain ⟨m, rfl⟩ := oL; omega
  let f : Fin (L + 2) → V := fun k => if k.val = 0 then v else p (k.val - 1)
  have pv : ∀ k ≤ L, p k ≠ v := fun k hk e => hv (e ▸ (h.mem k hk).1)
  have fi : Function.Injective f := by
    intro a b hab
    have ha := a.2
    have hb := b.2
    apply Fin.ext
    simp only [f] at hab
    split_ifs at hab with q1 q2 q2
    · omega
    · exact absurd hab.symm (pv _ (by omega))
    · exact absurd hab (pv _ (by omega))
    · rcases lt_trichotomy (a.val - 1) (b.val - 1) with q | q | q
      · exact absurd hab (inj _ _ q (by omega))
      · omega
      · exact absurd hab.symm (inj _ _ q (by omega))
  have vadj : ∀ k ≤ L, (G.Adj v (p k) ↔ k = 0 ∨ k = L) := by
    intro k hk
    constructor
    · intro e; by_contra hn; push Not at hn; exact nov k (by omega) (by omega) e
    · rintro (rfl | rfl)
      · exact h.start.2
      · exact h.stop.2
  have padj : ∀ a ≤ L, ∀ b ≤ L, (G.Adj (p a) (p b) ↔ a + 1 = b ∨ b + 1 = a) := by
    intro a ha b hb
    constructor
    · intro e
      rcases lt_trichotomy a b with q | q | q
      · exact .inl (ind a b q hb e).symm
      · subst q; exact absurd rfl e.ne
      · exact .inr (ind b a q ha e.symm).symm
    · rintro (rfl | rfl)
      · exact h.step a (by omega)
      · exact (h.step b (by omega)).symm
  have fa : ∀ {a b : Fin (L + 2)}, G.Adj (f a) (f b) ↔ (SimpleGraph.cycleGraph (L + 2)).Adj a b := by
    intro a b
    have ha := a.2
    have hb := b.2
    rw [cyc (by omega)]
    simp only [f]
    split_ifs with q1 q2 q2
    · simp only [SimpleGraph.irrefl, false_iff]; omega
    · rw [vadj _ (by omega)]; omega
    · rw [G.adj_comm, vadj _ (by omega)]; omega
    · rw [padj _ (by omega) _ (by omega)]; omega
  refine ⟨Finset.univ.image f, ⟨L + 2, by omega, by rw [Nat.odd_add]; simpa using oL, ⟨⟨f, fi⟩, fa⟩, fun u => by simp⟩, ?_⟩
  intro u hu
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu
  obtain ⟨k, rfl⟩ := hu
  have hk := k.2
  simp only [f]
  split_ifs
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (h.mem _ (by omega)).1

/-- **The exchange.**  `c` colours the graph on `s`, `v` is outside; no odd hole in `s ∪ {v}`; no triangle at `v` with colours `i` and `j`.
Then the graph on `s ∪ {v}` has a colouring with the same number of colours. -/
theorem recolour {s : Set V} {n : ℕ} {c : V → Fin n} (hc : ProperOn G s c) {v : V} (hv : v ∉ s) {i j : Fin n} (hij : i ≠ j)
    (hole : ¬∃ C, IsOddHole G C ∧ ↑C ⊆ insert v s)
    (tri : ∀ a ∈ s, ∀ b ∈ s, G.Adj v a → G.Adj v b → G.Adj a b → ¬(c a = i ∧ c b = j)) : ∃ c' : V → Fin n, ProperOn G (insert v s) c' := by
  -- `R`: reached from the neighbours with colour `j`
  let R : Set V := {u | ∃ (L : ℕ) (p : ℕ → V), (∀ k < L, G.Adj (p k) (p (k + 1))) ∧ (∀ k ≤ L, p k ∈ s ∧ (c (p k) = i ∨ c (p k) = j)) ∧
    (c (p 0) = j ∧ G.Adj v (p 0)) ∧ p L = u}
  have R1 : ∀ u ∈ R, u ∈ s ∧ (c u = i ∨ c u = j) := by rintro u ⟨L, p, -, h, -, rfl⟩; exact h L le_rfl
  have R2 : ∀ u ∈ s, c u = j → G.Adj v u → u ∈ R := fun u h1 h2 h3 =>
    ⟨0, fun _ => u, fun k hk => absurd hk (Nat.not_lt_zero k), fun _ _ => ⟨h1, .inr h2⟩, ⟨h2, h3⟩, rfl⟩
  have R3 : ∀ u ∈ R, ∀ w ∈ s, G.Adj u w → (c w = i ∨ c w = j) → w ∈ R := by
    rintro u ⟨L, p, h1, h2, h3, rfl⟩ w hw e hcw
    refine ⟨L + 1, fun k => if k ≤ L then p k else w, fun k hk => ?_, fun k hk => ?_, by simpa using h3, by simp⟩
    · beta_reduce; split_ifs with q1 q2 q2
      · exact h1 k (by omega)
      · obtain rfl : k = L := by omega
        exact e
      · omega
      · omega
    · beta_reduce; split_ifs with q
      · exact h2 k q
      · exact ⟨hw, hcw⟩
  have R4 : ∀ u ∈ R, G.Adj v u → c u ≠ i := by
    rintro u ⟨L, p, h1, h2, h3, rfl⟩ e hi
    have ex : ∃ L, ∃ p, Chain G s c v i j L p := ⟨L, p, h1, h2, h3, hi, e⟩
    obtain ⟨q, hq⟩ := Nat.find_spec ex
    rcases chain_hole hc hv hij hq (fun M hM r hr => Nat.find_min ex hM ⟨r, hr⟩) with h | h
    · rw [h] at hq
      exact tri _ (hq.mem 1 le_rfl).1 _ (hq.mem 0 (by omega)).1 hq.stop.2 hq.start.2 (hq.step 0 (by omega)).symm ⟨hq.stop.1, hq.start.1⟩
    · exact hole h
  let sw : Fin n → Fin n := Equiv.swap i j
  refine ⟨fun u => if u = v then j else if u ∈ R then sw (c u) else c u, ?_⟩
  have vc : ∀ u ∈ s, G.Adj v u → (if u ∈ R then sw (c u) else c u) ≠ j := by
    intro u hu e
    split_ifs with q
    · rcases (R1 u q).2 with q' | q'
      · exact absurd q' (R4 u q e)
      · rw [q']; simpa [sw] using hij
    · exact fun q' => q (R2 u hu q' e)
  have ne : ∀ u ∈ s, u ≠ v := fun u hu e => hv (e ▸ hu)
  intro a ha b hb hab
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab.ne
  · simp only [ite_true, ite_eq_right (ne b hb)]; exact (vc b hb hab).symm
  · simp only [ite_true, ite_eq_right (ne a ha)]; exact vc a ha hab.symm
  · simp only [ite_eq_right (ne a ha), ite_eq_right (ne b hb)]
    have base := hc a ha b hb hab
    split_ifs with q1 q2 q2
    · exact fun e => base ((Equiv.swap i j).injective e)
    · have : ¬(c b = i ∨ c b = j) := fun h => q2 (R3 a q1 b hb hab h)
      push Not at this
      intro e
      apply base
      rw [← Equiv.swap_apply_of_ne_of_ne this.1 this.2] at e
      exact (Equiv.swap i j).injective e
    · have : ¬(c a = i ∨ c a = j) := fun h => q1 (R3 b q2 a ha hab.symm h)
      push Not at this
      intro e
      apply base
      rw [← Equiv.swap_apply_of_ne_of_ne this.1 this.2] at e
      exact (Equiv.swap i j).injective e
    · exact base

/-! ### Vertex sets on which the odd holes decide -/

lemma colorable_of_proper {s : Set V} {n : ℕ} {c : V → Fin n} (h : ProperOn G s c) : (G.induce s).Colorable n :=
  ⟨SimpleGraph.Coloring.mk (fun u => c u.1) fun {a b} e => h a.1 a.2 b.1 b.2 e⟩

/-- Three colours, where every part has a vertex in at most two triangles. -/
theorem three_colours (sl : Slim G) (s : Finset V) (hole : ¬∃ C, IsOddHole G C ∧ C ⊆ s) : ∃ c : V → Fin 3, ProperOn G ↑s c := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  by_cases ne : s.Nonempty
  · obtain ⟨v, hv, h2⟩ := sl s ne
    obtain ⟨c, hc⟩ := ih (s.erase v).card (by rw [← hn]; exact Finset.card_erase_lt_of_mem hv) (s.erase v)
      (fun ⟨C, h1, h2⟩ => hole ⟨C, h1, h2.trans (Finset.erase_subset _ _)⟩) rfl
    have ins : insert v (↑(s.erase v) : Set V) = ↑s := by rw [← Finset.coe_insert, Finset.insert_erase hv]
    -- a pair of colours that is on no triangle at `v`
    have pair : ∃ i j : Fin 3, i ≠ j ∧ ∀ a ∈ s.erase v, ∀ b ∈ s.erase v, G.Adj v a → G.Adj v b → G.Adj a b → ¬(c a = i ∧ c b = j) := by
      by_contra hno
      push Not at hno
      choose a ha b hb va vb ab ca cb using hno
      let t : ∀ i j : Fin 3, i ≠ j → Finset V := fun i j h => {v, a i j h, b i j h}
      have ht : ∀ i j h, t i j h ∈ ({t ∈ s.powerset | G.IsNClique 3 t ∧ v ∈ t} : Finset _) := by
        intro i j h
        simp only [Finset.mem_filter, Finset.mem_powerset, t]
        refine ⟨?_, SimpleGraph.is3Clique_iff.2 ⟨_, _, _, va i j h, vb i j h, ab i j h, rfl⟩, by simp⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hv
        · exact Finset.mem_of_mem_erase (ha i j h)
        · exact Finset.mem_of_mem_erase (hb i j h)
      have tc : ∀ i j h u, u ∈ t i j h → u ≠ v → c u = i ∨ c u = j := by
        intro i j h u hu hne
        simp only [t, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact .inl (ca i j h)
        · exact .inr (cb i j h)
      have tm : ∀ i j h, (∃ u ∈ t i j h, u ≠ v ∧ c u = i) ∧ ∃ u ∈ t i j h, u ≠ v ∧ c u = j := fun i j h =>
        ⟨⟨a i j h, by simp [t], (va i j h).ne', ca i j h⟩, ⟨b i j h, by simp [t], (vb i j h).ne', cb i j h⟩⟩
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      have d1 : t 0 1 h01 ≠ t 0 2 h02 := by
        intro e
        obtain ⟨u, h1, h2, h3⟩ := (tm 0 2 h02).2
        rcases tc 0 1 h01 u (e ▸ h1) h2 with q | q <;> rw [h3] at q <;> exact absurd q (by decide)
      have d2 : t 0 1 h01 ≠ t 1 2 h12 := by
        intro e
        obtain ⟨u, h1, h2, h3⟩ := (tm 1 2 h12).2
        rcases tc 0 1 h01 u (e ▸ h1) h2 with q | q <;> rw [h3] at q <;> exact absurd q (by decide)
      have d3 : t 0 2 h02 ≠ t 1 2 h12 := by
        intro e
        obtain ⟨u, h1, h2, h3⟩ := (tm 1 2 h12).1
        rcases tc 0 2 h02 u (e ▸ h1) h2 with q | q <;> rw [h3] at q <;> exact absurd q (by decide)
      have := Finset.card_le_card (s := {t 0 1 h01, t 0 2 h02, t 1 2 h12}) (t := {t ∈ s.powerset | G.IsNClique 3 t ∧ v ∈ t}) (by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> exact ht _ _ _)
      rw [Finset.card_insert_of_notMem (by simp [d1, d2]), Finset.card_pair d3] at this
      omega
    obtain ⟨i, j, hij, tri⟩ := pair
    have := recolour hc (v := v) (by simp) hij (by rw [ins]; exact fun ⟨C, h1, h2⟩ => hole ⟨C, h1, by exact_mod_cast h2⟩) tri
    rwa [ins] at this
  · exact ⟨fun _ => 0, fun u hu => absurd ⟨u, hu⟩ ne⟩

/-- Two colours, if there is no triangle at all and no odd hole. -/
theorem two_colours (s : Finset V) (tri : ∀ K ⊆ s, ¬G.IsNClique 3 K) (hole : ¬∃ C, IsOddHole G C ∧ C ⊆ s) : ∃ c : V → Fin 2, ProperOn G ↑s c := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun u hu => absurd hu (by simp)⟩
  | insert v s hv ih =>
    obtain ⟨c, hc⟩ := ih (fun K hK => tri K (hK.trans (Finset.subset_insert _ _))) (fun ⟨C, h1, h2⟩ => hole ⟨C, h1, h2.trans (Finset.subset_insert _ _)⟩)
    have := recolour hc (v := v) (by simpa using hv) (i := 0) (j := 1) (by decide)
      (by rw [← Finset.coe_insert]; exact fun ⟨C, h1, h2⟩ => hole ⟨C, h1, by exact_mod_cast h2⟩)
      (fun a ha b hb va vb ab _ => tri {v, a, b} (by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr ha
        · exact .inr hb) (SimpleGraph.is3Clique_iff.2 ⟨v, a, b, va, vb, ab, rfl⟩))
    rwa [← Finset.coe_insert] at this

/-- Three colours are enough for perfection: one and two colours are elementary. -/
theorem perfectOn_of_three [Finite V] {W : Set V} (hW : ∀ C, IsOddHole G C → ∃ v ∈ C, v ∉ W)
    (three : ∀ s : Finset V, ↑s ⊆ W → ∃ c : V → Fin 3, ProperOn G ↑s c) : PerfectOn G W := by
  have := Fintype.ofFinite V
  intro s hs m hm
  have es : (↑s.toFinset : Set V) = s := by simp
  have hole : ¬∃ C, IsOddHole G C ∧ C ⊆ s.toFinset := by
    rintro ⟨C, h1, h2⟩
    obtain ⟨v, h3, h4⟩ := hW C h1
    exact h4 (hs (by simpa using h2 h3))
  rcases m with _ | _ | _ | m
  · refine (SimpleGraph.colorable_zero_iff).2 ⟨fun u => ?_⟩
    have := hm {u.1} (by simp) (by simp)
    simp at this
  · refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {a b} e => ?_⟩
    have := hm {a.1, b.1} (by intro u hu; simp at hu; rcases hu with rfl | rfl; exacts [a.2, b.2]) (by
      simp only [Finset.coe_insert, Finset.coe_singleton]
      exact SimpleGraph.isClique_pair.2 fun _ => e)
    rw [Finset.card_pair (show a.1 ≠ b.1 from fun h => G.ne_of_adj e h)] at this
    omega
  · obtain ⟨c, hc⟩ := two_colours s.toFinset (fun K hK h => by
      have := hm K (fun u hu => by simpa using hK hu) h.isClique
      rw [h.card_eq] at this; omega) hole
    rw [es] at hc
    exact colorable_of_proper hc
  · obtain ⟨c, hc⟩ := three s.toFinset (by rw [es]; exact hs)
    rw [es] at hc
    exact (colorable_of_proper hc).mono (by omega)

/-- **Without the strong perfect graph theorem**: slim graphs. -/
theorem holesDecide_slim [Finite V] (sl : Slim G) : HolesDecide G := fun _ hW =>
  perfectOn_of_three hW fun s hs => three_colours sl s fun ⟨C, h1, h2⟩ => by
    obtain ⟨v, h3, h4⟩ := hW C h1
    exact h4 (hs (h2 h3))

/-- With three colours for all graphs without a four-cycle. -/
theorem holesDecide_three [Finite V] (h3 : ThreeColour) (h4 : NoFourCycle G) : HolesDecide G := fun W hW =>
  perfectOn_of_three hW fun s hs => by
    obtain ⟨c⟩ := h3 (G.induce (↑s : Set V)) (fun a b hab c d h1 h2 h3 h4' =>
      Subtype.ext (h4 a.1 b.1 (fun e => hab (Subtype.ext e)) c.1 d.1 h1 h2 h3 h4')) (by
        rintro ⟨C, hC⟩
        obtain ⟨v, hv, hn⟩ := hW _ (hole_of_induce hC)
        simp only [Finset.mem_image] at hv
        obtain ⟨a, -, rfl⟩ := hv
        exact hn (hs a.2))
    refine ⟨fun u => if h : u ∈ s then c ⟨u, h⟩ else 0, fun u hu w hw e => ?_⟩
    simp only [Finset.mem_coe] at hu hw
    simp only [hu, hw, dite_true]
    exact c.valid (v := ⟨u, hu⟩) (w := ⟨w, hw⟩) e

/-- The strong perfect graph theorem gives `ThreeColour`. -/
theorem threeColour_of_spg (spg : StrongPerfectGraph) : ThreeColour := by
  intro V _ G h4 hole
  have h := perfectOn spg h4 (W := Set.univ) (fun C hC => absurd ⟨C, hC⟩ hole) Set.univ (Set.subset_univ _) 3 (by
    intro K _ hK
    by_contra hlt
    push Not at hlt
    obtain ⟨K', h1, h2⟩ := Finset.exists_subset_card_eq (show 4 ≤ K.card by omega)
    obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, rfl⟩ := Finset.card_eq_four.1 h2
    have A : ∀ v w, v ∈ ({a, b, c, d} : Finset V) → w ∈ ({a, b, c, d} : Finset V) → v ≠ w → G.Adj v w := fun v w hv hw => hK (h1 hv) (h1 hw)
    exact cd (h4 a b ab c d (A _ _ (by simp) (by simp) ac) (A _ _ (by simp) (by simp) bc) (A _ _ (by simp) (by simp) ad) (A _ _ (by simp) (by simp) bd)))
  exact h.of_hom (⟨fun v => ⟨v, trivial⟩, fun h => h⟩ : G →g G.induce Set.univ)

/-- No vertex in more than two triangles: slim. -/
theorem slim_of_flat [Fintype V] (h : ∀ v, {t ∈ G.cliqueFinset 3 | v ∈ t}.card ≤ 2) : Slim G := by
  rintro s ⟨v, hv⟩
  refine ⟨v, hv, (Finset.card_le_card fun t ht => ?_).trans (h v)⟩
  simp only [Finset.mem_filter] at ht
  simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
  exact ht.2

end OddHoles
