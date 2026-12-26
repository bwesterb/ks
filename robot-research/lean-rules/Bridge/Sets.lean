import Smallest.System

/-!
# Theorem M' for sets (`loc.h`, option `-mc`)

`Z` a set of rays, `q` a ray of `Z` or a loose ray of a base that meets `Z`.  If every colouring
of the bases meeting `Z`, without `q`, can be repaired (`Repairable`) by changing only rays of
`Z` and turning other rays from 1 to 0, never a ray outside `Z` that is in two or more bases,
then some ray of `Z` has a partner.  Any graph, no geometry; any size of `Z`.
-/

open Classical

namespace TriangleRules

variable {V : Type}

/-- `v` and `w` are mates: joined, with a common neighbour (in a common triangle). -/
def Mates (G : SimpleGraph V) (v w : V) : Prop := G.Adj v w ∧ ∃ u, G.Adj v u ∧ G.Adj w u

/-- The triangle `t` meets `Z`. -/
def Meets (Z : Set V) (t : Finset V) : Prop := ∃ z ∈ Z, z ∈ t

/-- `v` lies in a base that meets `Z` (the set `R` of `loc.h`). -/
def Around [Fintype V] (G : SimpleGraph V) (Z : Set V) (v : V) : Prop :=
  ∃ t ∈ G.cliqueFinset 3, Meets Z t ∧ v ∈ t

/-- `on` is a colouring of the bases that meet `Z`, without `q` (the sets `on` listed by
`Loc::forbidden`): rays around `Z`, not `q`, no two of them mates, one in every base that meets
`Z` and does not contain `q`. -/
structure LocalColouring [Fintype V] (G : SimpleGraph V) (Z : Set V) (q : V) (on : Set V) : Prop where
  around : ∀ v ∈ on, Around G Z v
  notq : q ∉ on
  indep : ∀ v ∈ on, ∀ w ∈ on, ¬Mates G v w
  hit : ∀ t ∈ G.cliqueFinset 3, Meets Z t → q ∉ t → ∃ v ∈ t, v ∈ on

/-- `on'` repairs `on` (`Loc::ext`): new 1s only in `Z`; a 1 outside `Z` stays 1 unless the ray
is loose; no two mates; one in every base that meets `Z` (those through `q` too). -/
structure Repairs [Fintype V] (G : SimpleGraph V) (Z : Set V) (on on' : Set V) : Prop where
  new : ∀ v ∈ on', v ∈ Z ∨ v ∈ on
  keep : ∀ v ∈ on, v ∉ Z → ¬Loose G v → v ∈ on'
  indep : ∀ v ∈ on', ∀ w ∈ on', ¬Mates G v w
  hit : ∀ t ∈ G.cliqueFinset 3, Meets Z t → ∃ v ∈ t, v ∈ on'

/-- `q` can be left out at `Z` (what `Loc::forbidden` tests for one `q`): `q` is in `Z` or is a
loose ray of a base that meets `Z`, and every local colouring without `q` can be repaired. -/
def Removable [Fintype V] (G : SimpleGraph V) (Z : Set V) (q : V) : Prop :=
  (q ∈ Z ∨ (Loose G q ∧ Around G Z q)) ∧
  ∀ on, LocalColouring G Z q on → ∃ on', Repairs G Z on on'

/-- `Z` is forbidden (`Loc::forbidden`). -/
def Forbidden [Fintype V] (G : SimpleGraph V) (Z : Set V) : Prop := ∃ q, Removable G Z q

/-- **Theorem M' for sets, the form that is proved.**  `G` without colouring, `q` needed and
removable at `Z`.  Then some ray of `Z` has a partner. -/
theorem theoremM_sets_core [Fintype V] {G : SimpleGraph V}
    (hU : GraphUncolourable G (G.cliqueFinset 3)) {Z : Set V} {q : V} (hN : Needed G q)
    (hR : Removable G Z q) : ∃ z ∈ Z, ∃ y, Partner G z y := by
  by_contra hH
  -- every neighbour of a ray of `Z` is a mate
  have nop : ∀ z ∈ Z, ∀ y, G.Adj z y → Mates G z y := by
    intro z hz y zy
    by_contra hm
    exact hH ⟨z, hz, y, zy, fun ⟨u, zu, yu⟩ => hm ⟨zy, u, zu, yu⟩⟩
  obtain ⟨hq, hrep⟩ := hR
  obtain ⟨c, hqc, hc, ht⟩ := hN
  -- a base through `q` meets `Z`
  have hqZ : ∀ t ∈ G.cliqueFinset 3, q ∈ t → Meets Z t := by
    intro t htT hqt
    rcases hq with hqz | ⟨⟨t0, -, huniq⟩, t1, ht1, hm1, hq1⟩
    · exact ⟨q, hqz, hqt⟩
    · rw [huniq t ⟨htT, hqt⟩, ← huniq t1 ⟨ht1, hq1⟩]; exact hm1
  have hloc : LocalColouring G Z q {v | v ∈ c ∧ Around G Z v} :=
    ⟨fun v hv => hv.2, fun h => hqc h.1, fun v hv w hw hm => hc v hv.1 w hw.1 hm.1,
      fun t htT hm hqt => by
        obtain ⟨v, hv, hvc⟩ := ht t htT hqt
        exact ⟨v, hv, hvc, t, htT, hm, hv⟩⟩
  obtain ⟨on', hnew, hkeep, hind, hhit⟩ := hrep _ hloc
  let c' : Set V := {v | v ∈ on' ∨ (v ∈ c ∧ ¬Around G Z v)}
  -- a ray of `Z` in `on'` is joined to no ray of `c'`
  have hz : ∀ v ∈ on', v ∈ Z → ∀ w ∈ c', ¬G.Adj v w := by
    intro v hv hvZ w hw vw
    have hm := nop v hvZ w vw
    rcases hw with hw | hw
    · exact hind v hv w hw hm
    · obtain ⟨u, vu, wu⟩ := hm.2
      exact hw.2 ⟨{v, w, u}, tri_of_adj vw vu wu, ⟨v, hvZ, by simp⟩, by simp⟩
  have hinc : ∀ v ∈ c', v ∈ c ∨ (v ∈ on' ∧ v ∈ Z) := by
    intro v hv
    rcases hv with hv | hv
    · rcases hnew v hv with h | h
      · exact Or.inr ⟨hv, h⟩
      · exact Or.inl h.1
    · exact Or.inl hv.1
  have hc' : ∀ v ∈ c', ∀ w ∈ c', ¬G.Adj v w := by
    intro v hv w hw vw
    rcases hinc v hv with h1 | h1
    · rcases hinc w hw with h2 | h2
      · exact hc v h1 w h2 vw
      · exact hz w h2.1 h2.2 v hv vw.symm
    · exact hz v h1.1 h1.2 w hw vw
  obtain ⟨t, htT, hnot⟩ := hU c' hc'
  by_cases hm : Meets Z t
  · obtain ⟨v, hv, hv'⟩ := hhit t htT hm
    exact hnot v hv (Or.inl hv')
  · have hqt : q ∉ t := fun e => hm (hqZ t htT e)
    obtain ⟨v, hv, hvc⟩ := ht t htT hqt
    by_cases hva : Around G Z v
    · have hvZ : v ∉ Z := fun e => hm ⟨v, e, hv⟩
      have hvl : ¬Loose G v := by
        rintro ⟨t0, -, huniq⟩
        obtain ⟨t1, ht1, hm1, hv1⟩ := hva
        apply hm
        rw [huniq t ⟨htT, hv⟩, ← huniq t1 ⟨ht1, hv1⟩]; exact hm1
      exact hnot v hv (Or.inl (hkeep v ⟨hvc, hva⟩ hvZ hvl))
    · exact hnot v hv (Or.inr ⟨hvc, hva⟩)

/-- **Theorem M' for sets** (theory/D2/PROOF.md): in a vertex-critical graph some ray of a
forbidden set has a partner.  This is the clause of `kbH.cpp` for each set of `Loc::sets`. -/
theorem theoremM_sets [Fintype V] {G : SimpleGraph V} (h : Critical G) {Z : Set V}
    (hZ : Forbidden G Z) : ∃ z ∈ Z, ∃ y, Partner G z y := by
  obtain ⟨q, hq⟩ := hZ
  exact theoremM_sets_core h.uncol (h.needed q) hq

/-- Theorem M' for a `SmallestSystem`. -/
theorem SmallestSystem.theoremM_sets [Fintype V] {n : ℕ} {G : SimpleGraph V} {x : V → E}
    (S : SmallestSystem n V G x) {Z : Set V} (hZ : Forbidden G Z) :
    ∃ z ∈ Z, ∃ y, Partner G z y := TriangleRules.theoremM_sets S.critical hZ

/-- Theorem M (one ray) is the case `Z = {a}`: with `{a, p, q}` a base, every mate `w ≠ p` of
`a` loose, the ray `q` is removable at `{a}`. -/
theorem removable_single [Fintype V] {G : SimpleGraph V} {a p q : V}
    (ap : G.Adj a p) (aq : G.Adj a q) (pq : G.Adj p q)
    (hl : ∀ w z, G.Adj a w → G.Adj a z → G.Adj w z → w ≠ p → Loose G w) :
    Removable G {a} q := by
  have hqa : Around G {a} q := ⟨{a, p, q}, tri_of_adj ap aq pq, ⟨a, rfl, by simp⟩, by simp⟩
  refine ⟨Or.inr ⟨hl q p aq ap pq.symm pq.ne', hqa⟩, ?_⟩
  intro on hon
  -- a triangle through a loose mate `w ≠ p` of `a` contains `a`
  have key : ∀ w z, G.Adj a w → G.Adj a z → G.Adj w z → w ≠ p →
      ∀ t ∈ G.cliqueFinset 3, w ∈ t → a ∈ t := by
    intro w z aw az wz wp t ht wt
    obtain ⟨t0, -, huniq⟩ := hl w z aw az wz wp
    rw [huniq t ⟨ht, wt⟩, ← huniq {a, w, z} ⟨tri_of_adj aw az wz, by simp⟩]; simp
  have meets : ∀ t ∈ G.cliqueFinset 3, Meets {a} t → a ∈ t := by
    rintro t - ⟨z, rfl, h⟩; exact h
  by_cases h1 : a ∈ on ∨ p ∈ on
  · -- nothing to change
    refine ⟨on, fun v hv => Or.inr hv, fun v hv _ _ => hv, hon.indep, ?_⟩
    intro t ht hm
    by_cases hqt : q ∈ t
    · have hat := meets t ht hm
      have hpt : p ∈ t := by
        have := key q p aq ap pq.symm pq.ne' t ht hqt
        obtain ⟨t0, -, huniq⟩ := hl q p aq ap pq.symm pq.ne'
        rw [huniq t ⟨ht, hqt⟩, ← huniq {a, p, q} ⟨tri_of_adj ap aq pq, by simp⟩]; simp
      rcases h1 with e | e
      · exact ⟨a, hat, e⟩
      · exact ⟨p, hpt, e⟩
    · exact hon.hit t ht hm hqt
  · -- `a` to 1, its mates to 0
    refine ⟨{a}, fun v hv => Or.inl hv, ?_, ?_, ?_⟩
    · intro v hv hva hvl
      exfalso
      obtain ⟨t, ht, hm, hvt⟩ := hon.around v hv
      have hat := meets t ht hm
      obtain ⟨b, d, h1', h2', h3', rfl⟩ := tri_mem (SimpleGraph.mem_cliqueFinset_iff.1 ht) hat
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
      rcases hvt with e | e | e
      · exact hva e
      · subst e
        by_cases e : v = p
        · exact h1 (Or.inr (e ▸ hv))
        · exact hvl (hl v d h1' h2' h3' e)
      · subst e
        by_cases e : v = p
        · exact h1 (Or.inr (e ▸ hv))
        · exact hvl (hl v b h2' h1' h3'.symm e)
    · rintro v rfl w rfl hm
      exact hm.1.ne rfl
    · intro t ht hm
      exact ⟨a, meets t ht hm, rfl⟩

end TriangleRules
