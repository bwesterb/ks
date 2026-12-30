import SixStarts.Block

/-!
# The choice of the next ray (math-model 034b, "Choosing the next ray")

As long as some unknown vertex has no known neighbour, such a vertex is the next start (`Step`, second part);
priority have the members of a *loose* base (three vertices with one neighbour each outside the base) of which
one or two have a known neighbour (third part).  `run`: the whole procedure as a chain of closed sets.
-/

namespace SixStarts

open Classical NoFourfold SevenStarts

section
variable {V : Type} {G : SimpleGraph V}

/-- A base whose three vertices have at most one neighbour each outside it. -/
def Loose (G : SimpleGraph V) (Q : Finset V) : Prop :=
  G.IsNClique 3 Q ∧ ∀ v ∈ Q, ∃ c, ∀ w, G.Adj v w → w ∈ Q ∨ w = c

/-- The vertices of `Q` with a neighbour in `S`. -/
noncomputable def touch (G : SimpleGraph V) (S Q : Finset V) : Finset V := Q.filter fun v => ∃ s ∈ S, G.Adj v s

/-- What the choice of the start guarantees for the step from `S` to `S'`. -/
structure Step (G : SimpleGraph V) (S S' : Finset V) : Prop where
  closed : Closed G S
  closed' : Closed G S'
  sub : S ⊆ S'
  three : S.card + 3 ≤ S'.card
  off : ¬OnB G S → ∃ v ∈ S' \ S, ∀ s ∈ S, ¬G.Adj v s
  loose : ∀ Q, Loose G Q → Disjoint Q S → 0 < (touch G S Q).card → (touch G S Q).card < 3 →
    ∃ Q', Loose G Q' ∧ Q' ⊆ S' \ S ∧ 0 < (touch G S Q').card

variable [Fintype V]

/-- **The next start.** -/
theorem next (hG : Rich G) (hN : NoSquare G) {B S : Finset V} (hB : G.IsNClique 3 B) (hS : Closed G S)
    (hBS : B ⊆ S) (h1 : S ≠ Finset.univ) :
    ∃ v ∉ S, Interior G B v ∧ Step G S (cl G (insert v S)) := by
  have sub : ∀ v, S ⊆ cl G (insert v S) := fun v u hu => mem_cl.2 (.known (Or.inr hu))
  have self : ∀ v, v ∈ cl G (insert v S) := fun v => mem_cl.2 (.known (Or.inl rfl))
  have int : ∀ v, v ∉ S → (∀ s ∈ S, ¬G.Adj v s) → Interior G B v := fun v h h' =>
    ⟨fun hb => h (hBS hb), fun b hb => h' b (hBS hb)⟩
  -- a vertex with a known neighbour, joined to a known vertex of the new set, is new
  have grow : ∀ {v x s w}, x ∉ S → s ∈ S → G.Adj x s → w ∈ cl G (insert v S) → w ∉ S → G.Adj x w →
      x ∈ cl G (insert v S) := fun {v x s w} _ hs xs hw wS xw =>
    closed_cl (G := G) (insert v S) s (sub v hs) w hw x (by rintro rfl; exact wS hs) xs xw
  by_cases hp : ∃ Q, Loose G Q ∧ Disjoint Q S ∧ 0 < (touch G S Q).card ∧ (touch G S Q).card < 3
  · -- a loose base with priority
    obtain ⟨Q, hQ, hd, h0, h3⟩ := hp
    obtain ⟨p, hp⟩ := Finset.card_pos.1 h0
    obtain ⟨pQ, s, hs, ps⟩ := Finset.mem_filter.1 hp
    obtain ⟨q, qQ, hq⟩ : ∃ q ∈ Q, q ∉ touch G S Q := by
      by_contra h; push Not at h
      have := Finset.card_le_card (fun q hq => h q hq : Q ⊆ touch G S Q)
      rw [hQ.1.card_eq] at this; omega
    have hq' : ∀ s ∈ S, ¬G.Adj q s := fun s hs h => hq (Finset.mem_filter.2 ⟨qQ, s, hs, h⟩)
    have nS : ∀ v ∈ Q, v ∉ S := fun v hv => Finset.disjoint_left.1 hd hv
    have pq : p ≠ q := by rintro rfl; exact hq hp
    have pq' := hQ.1.isClique pQ qQ pq
    have pn := grow (v := q) (nS p pQ) hs ps (self q) (nS q qQ) pq'
    have all : Q ⊆ cl G (insert q S) \ S := by
      intro r hr
      refine Finset.mem_sdiff.2 ⟨?_, nS r hr⟩
      by_cases rp : r = p
      · exact rp ▸ pn
      by_cases rq : r = q
      · exact rq ▸ self q
      exact closed_cl (G := G) (insert q S) p pn q (self q) r pq (hQ.1.isClique hr pQ rp) (hQ.1.isClique hr qQ rq)
    have c := Finset.card_le_card all
    rw [hQ.1.card_eq, Finset.card_sdiff_of_subset (sub q)] at c
    exact ⟨q, nS q qQ, int q (nS q qQ) hq', hS, closed_cl _, sub q, by omega,
      fun _ => ⟨q, all qQ, hq'⟩, fun _ _ _ _ _ => ⟨Q, hQ, all, h0⟩⟩
  have np : ∀ S', ∀ Q, Loose G Q → Disjoint Q S → 0 < (touch G S Q).card → (touch G S Q).card < 3 →
      ∃ Q', Loose G Q' ∧ Q' ⊆ S' \ S ∧ 0 < (touch G S Q').card := fun S' Q h1 h2 h3 h4 =>
    absurd ⟨Q, h1, h2, h3, h4⟩ hp
  by_cases hb : OnB G S
  · -- the last phase
    obtain ⟨v, vS, hv, hc⟩ := one_interior hG hN hB hS hBS h1
    exact ⟨v, vS, hv, hS, closed_cl _, sub v, hc, fun h => absurd hb h, np _⟩
  · -- some vertex without known neighbour is joined to one with a known neighbour
    obtain ⟨y0, y0S, hy0⟩ : ∃ y, y ∉ S ∧ ∀ s ∈ S, ¬G.Adj y s := by
      unfold OnB at hb; push Not at hb; exact hb
    obtain ⟨b0, hb0⟩ := Finset.card_pos.1 (by rw [hB.card_eq]; norm_num : 0 < B.card)
    obtain ⟨w⟩ := hG.connected.preconnected b0 y0
    obtain ⟨d, -, h1, h2⟩ := w.exists_boundary_dart {v | v ∈ S ∨ ∃ s ∈ S, G.Adj v s} (Or.inl (hBS hb0))
      (by rintro (h | ⟨s, hs, h⟩); exacts [y0S h, hy0 s hs h])
    set x := d.fst
    set y := d.snd
    have xy : G.Adj x y := d.adj
    have yS : y ∉ S := fun h => h2 (Or.inl h)
    have hy : ∀ s ∈ S, ¬G.Adj y s := fun s hs h => h2 (Or.inr ⟨s, hs, h⟩)
    have xS : x ∉ S := fun h => hy x h xy.symm
    obtain ⟨z, zS, xz⟩ : ∃ s ∈ S, G.Adj x s := h1.resolve_left xS
    -- the end of all cases: start with `v`
    have done : ∀ v p q, v ∉ S → (∀ s ∈ S, ¬G.Adj v s) → p ∉ S → q ∉ S → p ∈ cl G (insert v S) →
        q ∈ cl G (insert v S) → v ≠ p → v ≠ q → p ≠ q →
        ∃ v ∉ S, Interior G B v ∧ Step G S (cl G (insert v S)) := by
      intro v p q vS hv pS qS hp hq vp vq pq
      exact ⟨v, vS, int v vS hv, hS, closed_cl _, sub v,
        three_new (sub v) vp vq pq (Finset.mem_sdiff.2 ⟨self v, vS⟩) (Finset.mem_sdiff.2 ⟨hp, pS⟩)
          (Finset.mem_sdiff.2 ⟨hq, qS⟩), fun _ => ⟨v, Finset.mem_sdiff.2 ⟨self v, vS⟩, hv⟩, np _⟩
    have xn := grow (v := y) xS zS xz (self y) yS xy
    -- a base at `x` with a known vertex
    have one : ∀ a b, G.Adj x a → G.Adj x b → G.Adj a b → a ∈ S →
        ∃ v ∉ S, Interior G B v ∧ Step G S (cl G (insert v S)) := by
      intro a b xa xb ab aS
      have bS : b ∉ S := fun bS => xS (hS a aS b bS x ab.ne xa xb)
      have bn := grow (v := y) bS aS ab.symm xn xS xb.symm
      exact done y x b yS hy xS bS xn bn xy.ne' (by rintro h; exact hy a aS (h ▸ ab.symm)) xb.ne
    obtain ⟨a, b, xa, xb, ab⟩ := hG.in_triangle x
    by_cases aS : a ∈ S
    · exact one a b xa xb ab aS
    by_cases bS : b ∈ S
    · exact one b a xb xa ab.symm bS
    -- a mate of `x` without known neighbour
    have two : ∀ a b, G.Adj x a → G.Adj x b → G.Adj a b → a ∉ S → b ∉ S → (∀ s ∈ S, ¬G.Adj a s) →
        ∃ v ∉ S, Interior G B v ∧ Step G S (cl G (insert v S)) := by
      intro a b xa xb ab aS bS ha
      have xn := grow (v := a) xS zS xz (self a) aS xa
      have bn := closed_cl (G := G) (insert a S) x xn a (self a) b xa.ne xb.symm ab.symm
      exact done a x b aS ha xS bS xn bn xa.ne' ab.ne xb.ne
    by_cases ha : ∃ s ∈ S, G.Adj a s
    swap
    · push Not at ha; exact two a b xa xb ab aS bS ha
    obtain ⟨s, hs, as⟩ := ha
    have an := grow (v := y) aS hs as xn xS xa.symm
    exact done y x a yS hy xS aS xn an xy.ne' (by rintro h; exact hy s hs (h ▸ as)) xa.ne

/-- **The procedure**: closed sets `B = S 0 ⊂ S 1 ⊂ … ⊂ S |D|` = everything. -/
theorem run (hG : Rich G) (hN : NoSquare G) {B : Finset V} (hB : G.IsNClique 3 B) :
    ∃ D : Finset V, (∀ v ∈ D, Interior G B v) ∧ (∀ v, Built G (B ∪ D : Set V) v) ∧
      ∃ S : ℕ → Finset V, S 0 = B ∧ S D.card = Finset.univ ∧ ∀ i < D.card, Step G (S i) (S (i + 1)) := by
  have key : ∀ m, ∀ S : Finset V, Closed G S → B ⊆ S → Fintype.card V - S.card = m →
      ∃ D : Finset V, (∀ v ∈ D, Interior G B v ∧ v ∉ S) ∧ (∀ v, Built G (S ∪ D : Set V) v) ∧
        ∃ c : ℕ → Finset V, c 0 = S ∧ c D.card = Finset.univ ∧ ∀ i < D.card, Step G (c i) (c (i + 1)) := by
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
        | zero => show Step G S (c 0); rw [c0]; exact st
        | succ i => exact c2 i (by omega)
  obtain ⟨D, h1, h2, h3⟩ := key _ B (closed_base hN hB) subset_rfl rfl
  exact ⟨D, fun v hv => (h1 v hv).1, h2, h3⟩

end

end SixStarts
