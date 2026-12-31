import EightOutsiders.Statement
import EightOutsiders.Trees

/-!
# From a graph with outsiders to a graph on `0, ..., 7`

The outsiders are numbered, with the vertices of one or two triangles (or of matched edges) first.  `mrel` is the matching `M` of the text.
-/

open Classical

namespace EightOutsiders

/-- A numbering of a finite type that starts with a given list. -/
lemma numbering {H : Type} [Fintype H] {n : ℕ} (hn : Fintype.card H ≤ n) (l : List H) (hl : l.Nodup) :
    ∃ e : H → ℕ, Function.Injective e ∧ (∀ v, e v < n) ∧ ∀ i (h : i < l.length), e l[i] = i := by
  set L := l ++ (Finset.univ \ l.toFinset).toList with hL
  have hm : ∀ v, v ∈ L := by intro v; by_cases h : v ∈ l <;> simp [hL, h]
  have hN : L.Nodup := by
    rw [hL, List.nodup_append]
    refine ⟨hl, Finset.nodup_toList _, ?_⟩
    rintro a ha b hb rfl
    simp [ha] at hb
  refine ⟨fun v => L.idxOf v, fun v w h => (List.idxOf_inj (hm v)).1 h, fun v => ?_, fun i h => ?_⟩
  · refine lt_of_lt_of_le (List.idxOf_lt_length_iff.2 (hm v)) (le_trans ?_ hn)
    rw [← List.toFinset_card_of_nodup hN]; exact Finset.card_le_univ _
  · have h1 : l[i] ∈ l := List.getElem_mem h
    simp only [hL, List.idxOf_append_of_mem h1]
    exact hl.idxOf_getElem i h

section
variable {V : Type} {G : SimpleGraph V} {Q : Set V}

/-- The matched pairs: outsiders `u`, `w` that form a triangle with a member of `Q`. -/
def mrel (G : SimpleGraph V) (Q : Set V) (u w : ↥Qᶜ) : Prop := G.Adj u w ∧ ∃ q ∈ Q, G.Adj u q ∧ G.Adj w q

/-- A relation on the outsiders, as a relation on numbers. -/
def push {H : Type} (e : H → ℕ) (r : H → H → Prop) (i j : ℕ) : Prop := ∃ u w, e u = i ∧ e w = j ∧ r u w

lemma push_iff {H : Type} {e : H → ℕ} (he : Function.Injective e) {r : H → H → Prop} {u w : H} : push e r (e u) (e w) ↔ r u w := by
  constructor
  · rintro ⟨u', w', h1, h2, h⟩; rw [← he h1, ← he h2]; exact h
  · exact fun h => ⟨u, w, rfl, rfl, h⟩

/-- Adjacency of outsiders. -/
def oadj (G : SimpleGraph V) (Q : Set V) (u w : ↥Qᶜ) : Prop := G.Adj u w

lemma mrel_symm {u w : ↥Qᶜ} (h : mrel G Q u w) : mrel G Q w u := ⟨h.1.symm, h.2.elim fun q hq => ⟨q, hq.1, hq.2.2, hq.2.1⟩⟩

lemma mrel_fun (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) {u v w : ↥Qᶜ} (h : mrel G Q u v) (h' : mrel G Q u w) : v = w := by
  obtain ⟨a, q, hq, uq, vq⟩ := h
  obtain ⟨b, q', hq', uq', wq⟩ := h'
  obtain rfl := h1 u u.2 q hq q' hq' uq uq'
  by_contra hne
  exact h4 u v q w uq.ne (fun h => hne (Subtype.ext h)) a vq wq.symm b.symm

lemma mrel_no (h4 : NoFourCycle G) {u v w : ↥Qᶜ} (h : mrel G Q u v) (a : oadj G Q u w) (b : oadj G Q v w) : False := by
  obtain ⟨uv, q, hq, uq, vq⟩ := h
  exact h4 u w v q uv.ne (fun h : (w : V) = q => w.2 (h ▸ hq)) a b.symm vq uq.symm

/-- The graph on numbers satisfies the assumptions of the checker. -/
lemma sem (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) {e : ↥Qᶜ → ℕ} (he : Function.Injective e) (h8 : ∀ v, e v < 8) {st : ℕ}
    (hst : ∀ u v w, oadj G Q u v → oadj G Q u w → oadj G Q v w → e u < st) : Sem st (push e (oadj G Q)) (push e (mrel G Q)) where
  symm := by rintro _ _ ⟨u, w, rfl, rfl, h⟩; exact ⟨w, u, rfl, rfl, SimpleGraph.Adj.symm h⟩
  irr := by rintro _ ⟨u, w, rfl, h, h'⟩; rw [he h] at h'; exact G.loopless.irrefl _ h'
  lt := by rintro _ _ ⟨u, w, rfl, rfl, h⟩; exact h8 u
  c4 := by
    rintro _ _ _ _ ac bd ⟨a, b, rfl, rfl, ab⟩ ⟨b', c, hb, rfl, bc⟩ ⟨c', d, hc, rfl, cd⟩ ⟨d', a', hd, ha, da⟩
    obtain rfl := he hb; obtain rfl := he hc; obtain rfl := he hd; obtain rfl := he ha
    exact h4 a' b' c' d' (fun h => ac (congrArg e (Subtype.ext h))) (fun h => bd (congrArg e (Subtype.ext h))) ab bc cd da
  msymm := by rintro _ _ ⟨u, w, rfl, rfl, h⟩; exact ⟨w, u, rfl, rfl, mrel_symm h⟩
  madj := by rintro _ _ ⟨u, w, rfl, rfl, h⟩; exact ⟨u, w, rfl, rfl, h.1⟩
  mfun := by
    rintro _ _ _ ⟨u, v, rfl, rfl, h⟩ ⟨u', w, hu, rfl, h'⟩
    obtain rfl := he hu; rw [mrel_fun h4 h1 h h']
  mno := by
    rintro _ _ _ ⟨u, v, rfl, rfl, h⟩ ⟨u', w, hu, rfl, h'⟩ ⟨v', w', hv, hw, h''⟩
    obtain rfl := he hu; obtain rfl := he hv; obtain rfl := he hw
    exact mrel_no h4 h h' h''
  str := by
    rintro _ _ _ ⟨a, b, rfl, rfl, ab⟩ ⟨a', c, ha, rfl, ac⟩ ⟨b', c', hb, hc, bc⟩
    obtain rfl := he ha; obtain rfl := he hb; obtain rfl := he hc
    exact hst _ _ _ ab ac bc

/-- **The extension**: if at most `s` omissions suffice for the graph on numbers, then for `G`. -/
theorem suffice_of_good (h1 : OneNeighbour G Q) {e : ↥Qᶜ → ℕ} (he : Function.Injective e) (h8 : ∀ v, e v < 8) {s : ℕ}
    (hg : Good s (push e (oadj G Q)) (push e (mrel G Q))) : Suffice G Q s := by
  obtain ⟨S, hS, hg⟩ := hg
  let f : ↥Qᶜ → V := fun u => if h : ∃ q ∈ Q, G.Adj u q then h.choose else u
  let S' : Set V := {q | q ∈ Q ∧ ∃ u : ↥Qᶜ, S.testBit (e u) = true ∧ G.Adj u q}
  have hcard : S'.encard ≤ s := by
    have a1 : S' ⊆ f '' {u | S.testBit (e u) = true} := by
      rintro q ⟨hq, u, hu, huq⟩
      have h : ∃ q ∈ Q, G.Adj u q := ⟨q, hq, huq⟩
      refine ⟨u, hu, ?_⟩
      simp only [f, dite_eq_left h]
      exact h1 u u.2 _ h.choose_spec.1 _ hq h.choose_spec.2 huq
    have a2 : e '' {u | S.testBit (e u) = true} ⊆ ((eight.filter (tb S)).toFinset : Set ℕ) := by
      rintro _ ⟨u, hu, rfl⟩
      simp only [List.coe_toFinset, List.mem_filter, Set.mem_ofPred_eq, mem_eight, tb_eq]
      exact ⟨h8 u, hu⟩
    calc S'.encard ≤ (f '' {u | S.testBit (e u) = true}).encard := Set.encard_le_encard a1
      _ ≤ {u | S.testBit (e u) = true}.encard := Set.encard_image_le _ _
      _ = (e '' {u | S.testBit (e u) = true}).encard := (he.encard_image _).symm
      _ ≤ _ := Set.encard_le_encard a2
      _ = ((eight.filter (tb S)).toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ s := by exact_mod_cast le_trans (List.toFinset_card_le _) hS
  refine ⟨S', fun q hq => hq.1, hcard, fun c hc hd => ?_⟩
  obtain ⟨I, i1, i2, i3, i4⟩ := hg (fun i => ∃ u : ↥Qᶜ, e u = i ∧ ∃ q ∈ c, G.Adj u q) (by
      rintro _ _ ⟨u, w, rfl, rfl, uw, q, hq, uq, wq⟩ ⟨u', hu, q', hq', uq'⟩
      obtain rfl := he hu
      obtain rfl := h1 u' u'.2 q hq q' (hc.subset hq') uq uq'
      exact ⟨w, rfl, q, hq', wq⟩) (by
      rintro _ _ hv ⟨u, rfl, q, hq, uq⟩
      exact Set.disjoint_left.1 hd hq ⟨hc.subset hq, u, hv, uq⟩)
  let d : Set V := c ∪ {v | ∃ h : v ∉ Q, I (e ⟨v, h⟩)}
  have dQ : ∀ {v}, v ∈ Q → (v ∈ d ↔ v ∈ c) := fun {v} hv => ⟨fun h => h.elim id fun h => absurd hv h.1, .inl⟩
  have dO : ∀ {v} (h : v ∉ Q), v ∈ d ↔ I (e ⟨v, h⟩) := fun {v} hv =>
    ⟨fun h => h.elim (fun h => absurd (hc.subset h) hv) fun h => h.2, fun h => .inr ⟨hv, h⟩⟩
  have edge : ∀ v w, G.Adj v w → v ∈ d → w ∈ d → False := by
    intro v w vw hv hw
    by_cases qv : v ∈ Q <;> by_cases qw : w ∈ Q
    · exact hc.edge v qv w qw vw ⟨(dQ qv).1 hv, (dQ qw).1 hw⟩
    · exact i1 _ ((dO qw).1 hw) ⟨_, rfl, v, (dQ qv).1 hv, vw.symm⟩
    · exact i1 _ ((dO qv).1 hv) ⟨_, rfl, w, (dQ qw).1 hw, vw⟩
    · exact i2 _ _ ((dO qv).1 hv) ((dO qw).1 hw) ((push_iff he).2 vw)
  -- a triangle with exactly one vertex in `Q`
  have one : ∀ q u w, q ∈ Q → u ∉ Q → w ∉ Q → G.Adj q u → G.Adj q w → G.Adj u w → q ∈ d ∨ u ∈ d ∨ w ∈ d := by
    intro q u w hq hu hw qu qw uw
    by_cases h : q ∈ c
    · exact .inl (.inl h)
    · right
      rw [dO hu, dO hw]
      refine i4 _ _ ((push_iff he (u := ⟨u, hu⟩) (w := ⟨w, hw⟩)).2 ⟨uw, q, hq, qu.symm, qw.symm⟩) ?_
      rintro ⟨u', hu', q', hq', uq'⟩
      obtain rfl := he hu'
      exact h (h1 u hu q hq q' (hc.subset hq') qu.symm uq' ▸ hq')
  have tri : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w → u ∈ d ∨ v ∈ d ∨ w ∈ d := by
    intro u v w uv uw vw
    by_cases qu : u ∈ Q <;> by_cases qv : v ∈ Q <;> by_cases qw : w ∈ Q
    · obtain ⟨z, ⟨hz, hzc⟩, _⟩ := hc.triangle u qu v qv w qw uv uw vw
      rcases hz with rfl | rfl | rfl
      · exact .inl (.inl hzc)
      · exact .inr (.inl (.inl hzc))
      · exact .inr (.inr (.inl hzc))
    · exact absurd (h1 w qw u qu v qv uw.symm vw.symm) uv.ne
    · exact absurd (h1 v qv u qu w qw uv.symm vw) uw.ne
    · exact one u v w qu qv qw uv uw vw
    · exact absurd (h1 u qu v qv w qw uv uw) vw.ne
    · have := one v u w qv qu qw uv.symm vw uw; tauto
    · have := one w u v qw qu qv uw.symm vw.symm uv; tauto
    · rw [dO qu, dO qv, dO qw]
      exact i3 _ _ _ ((push_iff he).2 uv) ((push_iff he).2 uw) ((push_iff he).2 vw)
  refine ⟨d, ⟨Set.subset_univ _, fun v _ w _ vw h => edge v w vw h.1 h.2, fun u _ v _ w _ uv uw vw => ?_⟩, ?_⟩
  · have huv := edge u v uv
    have huw := edge u w uw
    have hvw := edge v w vw
    rcases tri u v w uv uw vw with h | h | h
    · refine ⟨u, ⟨.inl rfl, h⟩, ?_⟩
      rintro z ⟨rfl | rfl | rfl, hz⟩ <;> tauto
    · refine ⟨v, ⟨.inr (.inl rfl), h⟩, ?_⟩
      rintro z ⟨rfl | rfl | rfl, hz⟩ <;> tauto
    · refine ⟨w, ⟨.inr (.inr rfl), h⟩, ?_⟩
      rintro z ⟨rfl | rfl | rfl, hz⟩ <;> tauto
  · ext v
    constructor
    · rintro ⟨h, hv⟩; exact (dQ hv).1 h
    · exact fun h => ⟨.inl h, hc.subset h⟩

end

end EightOutsiders
