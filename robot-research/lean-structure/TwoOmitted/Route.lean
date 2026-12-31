import TwoOmitted.Move
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Section 4: a path or an odd cycle through the hole
-/

set_option linter.unusedSectionVars false

namespace TwoOmitted

lemma first_only : ∀ a b a1 b1 a2 b2 : Fin 3, a ≠ b → a1 ≠ b1 → a2 ≠ b2 →
    (∀ i, (i ≠ a ∧ i ≠ b) ∨ (i ≠ a1 ∧ i ≠ b1) ∨ (i ≠ a2 ∧ i ≠ b2)) →
    ∀ i, (i ≠ a ∧ i ≠ b) → ¬(i ≠ a1 ∧ i ≠ b1) ∧ ¬(i ≠ a2 ∧ i ≠ b2) := by decide +kernel

lemma two_values : ∀ a i j k : Fin 3, i ≠ a → j ≠ a → k ≠ a → i ≠ j → (i = k ↔ ¬j = k) := by decide

open Classical
open TriangleRules (GraphUncolourable)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : Finset (Finset V)} {c : V → Fin 3} {p h : V} {K : Set V} {a : Fin 3}

/-- Every basis has exactly two rays in `K`. -/
def Two (B : Finset (Finset V)) (K : Set V) : Prop := ∀ t ∈ B, ∃ u v, u ≠ v ∧ ∀ w, w ∈ t ∧ w ∈ K ↔ w = u ∨ w = v

/-- A labelling off `p`, `h`, where `K` consists of `h` and of the rays without the label `a`. -/
structure Config (G : SimpleGraph V) (p : V) (K : Set V) (a : Fin 3) (c : V → Fin 3) (h : V) : Prop where
  proper : Proper G c p h
  hole : h ∈ K
  priv : p ∉ K
  lab : ∀ v, v ≠ p → v ≠ h → (v ∈ K ↔ c v ≠ a)

lemma Two.other (hK : Two B K) {t : Finset V} (ht : t ∈ B) {u : V} (ut : u ∈ t) (uK : u ∈ K) :
    ∃ v ∈ t, v ∈ K ∧ v ≠ u ∧ ∀ w ∈ t, w ∈ K → w = u ∨ w = v := by
  obtain ⟨x, y, n, m⟩ := hK t ht
  rcases (m u).1 ⟨ut, uK⟩ with rfl | rfl
  · exact ⟨y, ((m y).2 (Or.inr rfl)).1, ((m y).2 (Or.inr rfl)).2, n.symm, fun w h1 h2 => (m w).1 ⟨h1, h2⟩⟩
  · exact ⟨x, ((m x).2 (Or.inl rfl)).1, ((m x).2 (Or.inl rfl)).2, n, fun w h1 h2 => ((m w).1 ⟨h1, h2⟩).symm⟩

/-- The two neighbours of the hole in `K` have different labels. -/
lemma mates_differ (hF : Family G B) (hU : GraphUncolourable G B) (hK : Two B K) (hc : Config G p K a c h) {t1 t2 : Finset V}
    (all : ∀ t ∈ B, h ∈ t → t = t1 ∨ t = t2) {g u : V} (g1 : g ∈ t1) (gK : g ∈ K) (gh : g ≠ h) (u2 : u ∈ t2) (uK : u ∈ K) (uh : u ≠ h) : c g ≠ c u := by
  intro e
  have np : ∀ {v}, v ∈ K → v ≠ p := fun k m => hc.priv (m ▸ k)
  obtain ⟨t, ht, f⟩ := all_fail hU hc.proper (c u)
  by_cases k : h ∈ t
  · rcases all t ht k with rfl | rfl
    · exact f g g1 ⟨np gK, gh, e⟩
    · exact f u u2 ⟨np uK, uh, rfl⟩
  · obtain ⟨x, y, n, m⟩ := hK t ht
    have hx := (m x).2 (Or.inl rfl)
    have hy := (m y).2 (Or.inr rfl)
    have xh : x ≠ h := fun e => k (e ▸ hx.1)
    have yh : y ≠ h := fun e => k (e ▸ hy.1)
    have d := hc.proper x y (np hx.2) xh (np hy.2) yh (hF.adj ht hx.1 hy.1 n)
    have ax := (hc.lab x (np hx.2) xh).1 hx.2
    have ay := (hc.lab y (np hy.2) yh).1 hy.2
    have au := (hc.lab u (np uK) uh).1 uK
    rcases fin3 d ax ay (c u) with r | r | r
    exacts [f x hx.1 ⟨np hx.2, xh, r.symm⟩, f y hy.1 ⟨np hy.2, yh, r.symm⟩, au r]

lemma no_extra (h0 : extra G B p h = 0) {v : V} (hv : G.Adj h v) (vp : v ≠ p) : Common B h v := by
  by_contra k
  exact Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h0) (Finset.mem_univ v) ⟨hv, vp, k⟩

/-- **The shift**: a hole without extra neighbours moves to its neighbour in `K`. -/
lemma Config.shift (hF : Family G B) (hU : GraphUncolourable G B) (hK : Two B K) (hc : Config G p K a c h) (h0 : extra G B p h = 0)
    {t1 t2 : Finset V} (b1 : t1 ∈ B) (b2 : t2 ∈ B) (h1 : h ∈ t1) (h2 : h ∈ t2) (all : ∀ t ∈ B, h ∈ t → t = t1 ∨ t = t2)
    {u : V} (u2 : u ∈ t2) (uK : u ∈ K) (uh : u ≠ h) : Config G p K a (Function.update c h (c u)) u := by
  have np : ∀ {v}, v ∈ K → v ≠ p := fun k m => hc.priv (m ▸ k)
  obtain ⟨g, g1, gK, gh, gu⟩ := hK.other b1 h1 hc.hole
  have d := mates_differ hF hU hK hc all g1 gK gh u2 uK uh
  have au := (hc.lab u (np uK) uh).1 uK
  refine ⟨hc.proper.move uh fun v hv vp vu e => ?_, uK, hc.priv, fun v vp vu => ?_⟩
  · have vK : v ∈ K := (hc.lab v vp hv.ne').2 (by rw [e]; exact au)
    obtain ⟨t, ht, x, y⟩ := no_extra h0 hv vp
    rcases all t ht x with rfl | rfl
    · rcases gu v y vK with r | r
      · exact hv.ne' r
      · subst r; exact d e
    · obtain ⟨u', u1, u3, u4, u5⟩ := hK.other b2 h2 hc.hole
      have r1 := (u5 u u2 uK).resolve_left uh
      have r2 := (u5 v y vK).resolve_left hv.ne'
      exact vu (r2.trans r1.symm)
  · by_cases k : v = h
    · subst k; rw [Function.update_self]; exact ⟨fun _ => au, fun _ => hc.hole⟩
    · rw [Function.update_of_ne k]; exact hc.lab v vp k

/-- The basis graph with the edges of the rays of `K` other than `h`. -/
def QQ (B : Finset (Finset V)) (K : Set V) (h : V) : SimpleGraph (Finset V) where
  Adj s t := s ≠ t ∧ s ∈ B ∧ t ∈ B ∧ ∃ u, (u ∈ K ∧ u ≠ h) ∧ u ∈ s ∧ u ∈ t
  symm := ⟨fun _ _ ⟨h, a, b, u, k, c, d⟩ => ⟨h.symm, b, a, u, k, d, c⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma QQ_adj {s t : Finset V} (e : (QQ B K h).Adj s t) : s ≠ t ∧ s ∈ B ∧ t ∈ B ∧ ∃ u, (u ∈ K ∧ u ≠ h) ∧ u ∈ s ∧ u ∈ t := e

lemma QQ_le : QQ B K h ≤ basisGraph B := fun _ _ ⟨n, a, b, u, _, c, d⟩ => ⟨n, a, b, u, c, d⟩

lemma support_mem {s t : Finset V} (w : (QQ B K h).Walk s t) (hs : s ∈ B) : ∀ b ∈ w.support, b ∈ B := by
  induction w with
  | nil => intro b hb; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hb; exact hb ▸ hs
  | cons e w ih => intro b hb; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hb; rcases hb with rfl | hb; exacts [hs, ih e.2.2.1 b hb]

/-- The two bases of a ray in at most two bases. -/
lemma at_most_two (flat : ∀ v, mult B v ≤ 2) {u : V} {s t : Finset V} (n : s ≠ t) (hs : s ∈ B) (ht : t ∈ B) (us : u ∈ s) (ut : u ∈ t) :
    ∀ b ∈ B, u ∈ b → b = s ∨ b = t := by
  intro b hb ub
  by_contra k; push Not at k
  have : ({b, s, t} : Finset (Finset V)) ⊆ B.filter fun t => u ∈ t := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [mem_filter_mult]
    rcases hx with rfl | rfl | rfl
    exacts [⟨hb, ub⟩, ⟨hs, us⟩, ⟨ht, ut⟩]
  have c := (Finset.card_le_card this).trans (flat u)
  rw [Finset.card_eq_three.2 ⟨b, s, t, k.1, k.2, n, rfl⟩] at c
  omega

lemma edgeOf (flat : ∀ v, mult B v ≤ 2) {u : V} {s t : Finset V} (n : s ≠ t) (hs : s ∈ B) (ht : t ∈ B) (us : u ∈ s) (ut : u ∈ t) : EdgeOf B u s(s, t) := by
  intro b; rw [Sym2.mem_iff]
  refine ⟨?_, fun k => at_most_two flat n hs ht us ut b k.1 k.2⟩
  rintro (rfl | rfl)
  exacts [⟨hs, us⟩, ⟨ht, ut⟩]

/-- What a walk away from the hole finds: a path starting at `t1` whose last edge is a stop. -/
def Out (G : SimpleGraph V) (B : Finset (Finset V)) (K : Set V) (p h : V) (t1 : Finset V) : Prop :=
  ∃ (s : Finset V) (w : (QQ B K h).Walk t1 s) (u : V) (es : List (Sym2 (Finset V))) (e : Sym2 (Finset V)), w.IsPath ∧
    u ∈ CC G B p ∧ 0 < extra G B p u ∧ EdgeOf B u e ∧ w.edges = es ++ [e] ∧ ∀ t ∈ B, u ∈ t → t ∈ w.support

lemma walk_out (hF : Family G B) (hU : GraphUncolourable G B) (rp : mult B p = 1) (flat : ∀ v, mult B v ≤ 2) (hK : Two B K)
    {t0 t1 : Finset V} (b1 : t1 ∈ B) (all : ∀ t ∈ B, h ∈ t → t = t0 ∨ t = t1) (nr : ¬(QQ B K h).Reachable t1 t0) :
    ∀ (n : ℕ) (s : Finset V) (w : (QQ B K h).Walk t1 s) (u : V), w.IsPath → B.card ≤ n + w.length → u ∈ s → u ∈ K → u ≠ h →
      (∃ c, Config G p K a c u) → (∀ t ∈ w.support, u ∈ t → t = s) →
      (∀ t ∈ w.support, ∀ g ∈ t, g ∈ K → g = h ∨ g = u ∨ ∀ t' ∈ B, g ∈ t' → t' ∈ w.support) → Out G B K p h t1 := by
  have len : ∀ {s} (w : (QQ B K h).Walk t1 s), w.IsPath → w.length + 1 ≤ B.card := fun w hw => by
    rw [← SimpleGraph.Walk.length_support, ← List.toFinset_card_of_nodup hw.support_nodup]
    exact Finset.card_le_card fun b hb => support_mem w b1 b (List.mem_toFinset.1 hb)
  intro n
  induction n with
  | zero => intro s w u hw k; have := len w hw; omega
  | succ n ih =>
    rintro s w u hw k us uK uh ⟨c, hc⟩ I J
    have sB : s ∈ B := support_mem w b1 s w.end_mem_support
    have pu : p ≠ u := fun e => hc.priv (e ▸ uK)
    have r2 : mult B u = 2 := by have := three_le hF hU hc.proper pu; have := flat u; omega
    obtain ⟨s', ne, b', us', all'⟩ : ∃ s', s ≠ s' ∧ s' ∈ B ∧ u ∈ s' ∧ ∀ t ∈ B, u ∈ t → t = s ∨ t = s' := by
      obtain ⟨x, y, n, bx, by', ux, uy, m⟩ := mult_two r2
      rcases m s sB us with rfl | rfl
      · exact ⟨y, n, by', uy, m⟩
      · exact ⟨x, n.symm, bx, ux, fun t a b => (m t a b).symm⟩
    have new : s' ∉ w.support := fun k => ne (I s' k us').symm
    have ad : (QQ B K h).Adj s s' := ⟨ne, sB, b', u, ⟨uK, uh⟩, us, us'⟩
    have path : (w.concat ad).IsPath := hw.concat new ad
    have sup : ∀ t, t ∈ (w.concat ad).support ↔ t ∈ w.support ∨ t = s' := fun t => by
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
    by_cases ex : 0 < extra G B p u
    · refine ⟨s', w.concat ad, u, w.edges, s(s, s'), path, ?_, ex, edgeOf flat ne sB b' us us', ?_, fun t ht ut => ?_⟩
      · simp only [CC, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨r2, c, hc.proper⟩
      · rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append]
      · rw [sup]; rcases all' t ht ut with rfl | rfl
        exacts [Or.inl w.end_mem_support, Or.inr rfl]
    · obtain ⟨u', v1, v2, v3, v4⟩ := hK.other b' us' uK
      have uh' : u' ≠ h := by
        rintro rfl
        rcases all s' b' v1 with rfl | rfl
        · exact nr ⟨w.concat ad⟩
        · exact new w.start_mem_support
      refine ih s' (w.concat ad) u' path (by rw [SimpleGraph.Walk.length_concat]; omega) v1 v2 uh'
        ⟨_, hc.shift hF hU hK (by omega) sB b' us us' all' v1 v2 v3⟩ (fun t ht ut => ?_) fun t ht g gt gK => ?_
      · rcases (sup t).1 ht with k | k
        · rcases J t k u' ut v2 with r | r | r
          exacts [absurd r uh', absurd r v3, absurd (r s' b' v1) new]
        · exact k
      · rcases (sup t).1 ht with k | rfl
        · rcases J t k g gt gK with r | rfl | r
          · exact Or.inl r
          · refine Or.inr (Or.inr fun t' h1 h2 => (sup t').2 ?_)
            rcases all' t' h1 h2 with rfl | rfl
            exacts [Or.inl w.end_mem_support, Or.inr rfl]
          · exact Or.inr (Or.inr fun t' h1 h2 => (sup t').2 (Or.inl (r t' h1 h2)))
        · rcases v4 g gt gK with rfl | rfl
          · refine Or.inr (Or.inr fun t' h1 h2 => (sup t').2 ?_)
            rcases all' t' h1 h2 with rfl | rfl
            exacts [Or.inl w.end_mem_support, Or.inr rfl]
          · exact Or.inr (Or.inl rfl)

lemma start_out (hF : Family G B) (hU : GraphUncolourable G B) (rp : mult B p = 1) (flat : ∀ v, mult B v ≤ 2) (hK : Two B K) (hc : Config G p K a c h)
    (h0 : extra G B p h = 0) {t0 t1 : Finset V} (b0 : t0 ∈ B) (b1 : t1 ∈ B) (h0' : h ∈ t0) (h1 : h ∈ t1)
    (all : ∀ t ∈ B, h ∈ t → t = t0 ∨ t = t1) (nr : ¬(QQ B K h).Reachable t1 t0) : Out G B K p h t1 := by
  obtain ⟨u, u1, u2, u3, u4⟩ := hK.other b1 h1 hc.hole
  refine walk_out (a := a) hF hU rp flat hK b1 all nr B.card t1 .nil u .nil (by simp) u1 u2 u3
    ⟨_, hc.shift hF hU hK h0 b0 b1 h0' h1 all u1 u2 u3⟩ (fun t ht _ => by simpa using ht) fun t ht g gt gK => ?_
  have : t = t1 := by simpa using ht
  subst this
  rcases u4 g gt gK with r | r
  exacts [Or.inl r, Or.inr (Or.inl r)]

/-- The first edge of a walk that starts at a basis of `h` is that of the mate of `h` in `K`. -/
lemma first_edge (flat : ∀ v, mult B v ≤ 2) (hK : Two B K) (hh : h ∈ K) {t1 s : Finset V} (h1 : h ∈ t1) {g : V} (g1 : g ∈ t1) (gK : g ∈ K) (gh : g ≠ h)
    (w : (QQ B K h).Walk t1 s) (hw : w.edges ≠ []) : ∃ e ∈ w.edges, EdgeOf B g e := by
  cases w with
  | nil => exact absurd rfl hw
  | cons e w =>
    obtain ⟨n, a, b, u, ⟨uK, uh⟩, us, ut⟩ := QQ_adj e
    obtain ⟨v, -, -, -, m⟩ := hK.other a h1 hh
    have : u = g := ((m u us uK).resolve_left uh).trans ((m g g1 gK).resolve_left gh).symm
    subst this
    exact ⟨_, by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self, edgeOf flat n a b us ut⟩

/-- **Alternation** along a path that ends at a basis of `h`. -/
lemma alternate (hF : Family G B) (flat : ∀ v, mult B v ≤ 2) (hK : Two B K) (hc : Config G p K a c h) {g' b : _} (hb : h ∈ b) (g1 : g' ∈ b) (gK' : g' ∈ K) (gh' : g' ≠ h) :
    ∀ {s : Finset V} (w : (QQ B K h).Walk s b) (r : Finset V) (g : V), r ∈ B → s ∈ B → g ∈ K → g ≠ h → g ∈ r → g ∈ s → r ∉ w.support → w.IsPath →
      (∀ t ∈ w.support, h ∈ t → t = b) → (c g = c g' ↔ Even w.length) := by
  have np : ∀ {v}, v ∈ K → v ≠ p := fun k m => hc.priv (m ▸ k)
  intro s w
  induction w with
  | nil =>
    intro r g _ sB gK gh _ gs _ _ _
    obtain ⟨v, -, -, -, m⟩ := hK.other sB hb hc.hole
    have : g = g' := ((m g gs gK).resolve_left gh).trans ((m g' g1 gK').resolve_left gh').symm
    simp [this]
  | @cons s s' b e w ih =>
    intro r g rB sB gK gh gr gs nr hw H
    obtain ⟨n, a1, b1, u, ⟨uK, uh⟩, us, ut⟩ := QQ_adj e
    rw [SimpleGraph.Walk.cons_isPath_iff] at hw
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at nr
    have ug : g ≠ u := by
      rintro rfl
      rcases at_most_two flat n a1 b1 us ut r rB gr with k | k
      · exact nr.1 k
      · exact nr.2 (k ▸ w.start_mem_support)
    have hs : h ∉ s := fun k => hw.2 (H s (by simp) k ▸ w.end_mem_support)
    have d := hc.proper g u (np gK) gh (np uK) uh (hF.adj sB gs us ug)
    have := ih hb g1 s u a1 b1 uK uh us ut hw.2 hw.1 fun t ht k => H t (by simp [ht]) k
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← this]
    exact two_values a _ _ _ ((hc.lab g (np gK) gh).1 gK) ((hc.lab u (np uK) uh).1 uK) ((hc.lab g' (np gK') gh').1 gK') d

/-- **The route**, for a given pair of labels; `g` a mate of `h` in `K`. -/
theorem route (hF : Family G B) (hU : GraphUncolourable G B) (rp : mult B p = 1) (flat : ∀ v, mult B v ≤ 2) (hK : Two B K) (hc : Config G p K a c h)
    (rh : mult B h = 2) (h0 : extra G B p h = 0) {g : V} (gK : g ∈ K) (gh : g ≠ h) (hg : Common B h g) : RouteWith G B p h g := by
  obtain ⟨t1, t0, n, b1, b0, h1, h0', all, g1⟩ : ∃ t1 t0, t1 ≠ t0 ∧ t1 ∈ B ∧ t0 ∈ B ∧ h ∈ t1 ∧ h ∈ t0 ∧ (∀ t ∈ B, h ∈ t → t = t1 ∨ t = t0) ∧ g ∈ t1 := by
    obtain ⟨x, y, n, bx, by', hx, hy, m⟩ := mult_two rh
    obtain ⟨t, ht, a, b⟩ := hg
    rcases m t ht a with rfl | rfl
    · exact ⟨t, y, n, ht, by', a, hy, m, b⟩
    · exact ⟨t, x, n.symm, ht, bx, a, hx, fun t a b => (m t a b).symm, b⟩
  have eh := edgeOf flat n.symm b0 b1 h0' h1
  have ad : (basisGraph B).Adj t0 t1 := ⟨n.symm, b0, b1, h, h0', h1⟩
  by_cases re : (QQ B K h).Reachable t1 t0
  · -- the cycle
    obtain ⟨w, hw⟩ := re.exists_isPath
    have nil : w.edges ≠ [] := by cases w with
      | nil => exact absurd rfl n
      | cons e w => simp
    obtain ⟨eg, m, he⟩ := first_edge flat hK hc.hole h1 g1 gK gh w nil
    refine ⟨s(t0, t1), eg, eh, he, Or.inl ⟨s(t0, t1) :: w.edges, ⟨t0, .cons ad (w.mapLe QQ_le), ?_, ?_⟩, by simp, by simp [m]⟩⟩
    · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_mapLe, SimpleGraph.Walk.edges_mapLe_eq_edges]
      refine ⟨hw, fun k => ?_⟩
      obtain ⟨-, -, -, u, ⟨-, uh⟩, x, y⟩ := (SimpleGraph.mem_edgeSet _).1 (w.edges_subset_edgeSet k)
      exact n (hF.unique b1 b0 uh y h1 x h0')
    · obtain ⟨g', x1, x2, x3, x4⟩ := hK.other b0 h0' hc.hole
      have d := mates_differ hF hU hK hc all g1 gK gh x1 x2 x3
      have len : Even w.length ∧ w.length ≠ 0 ∧ w.length ≠ 2 := by
        cases w with
        | nil => exact absurd rfl n
        | @cons _ s _ e w =>
          obtain ⟨n', a1, bs, u, ⟨uK, uh⟩, us, ut⟩ := QQ_adj e
          obtain ⟨v, -, -, -, y⟩ := hK.other a1 h1 hc.hole
          have : u = g := ((y u us uK).resolve_left uh).trans ((y g g1 gK).resolve_left gh).symm
          subst this
          rw [SimpleGraph.Walk.cons_isPath_iff] at hw
          have A := alternate hF flat hK hc h0' x1 x2 x3 w t1 u b1 bs uK uh us ut hw.2 hw.1 fun t ht k => by
            rcases all t (support_mem w bs t ht) k with rfl | rfl
            · exact absurd ht hw.2
            · rfl
          rw [SimpleGraph.Walk.length_cons]
          refine ⟨by rw [Nat.even_add_one, ← A]; exact d, by omega, fun k => ?_⟩
          -- a triangle of bases
          have k : w.length = 1 := by omega
          cases w with
          | nil => simp at k
          | @cons _ s2 _ e w =>
            rw [SimpleGraph.Walk.length_cons] at k
            have := SimpleGraph.Walk.eq_of_length_eq_zero (p := w) (by omega)
            subst this
            obtain ⟨n2, -, -, q, ⟨qK, qh⟩, q1, q2⟩ := QQ_adj e
            have : q = g' := ((x4 q q2 qK).resolve_left qh).trans ((x4 g' x1 x2).resolve_left x3).symm
            subst this
            have uq : u ≠ q := fun e => d (by rw [e])
            obtain ⟨z, z1, z2, z3⟩ := hF.other b1 h1 us uh.symm
            have zt : z ∈ t1 := by rw [z3]; simp
            have := hF.thin h u z q (hF.adj b1 h1 us uh.symm) (hF.adj b1 h1 zt z1) (hF.adj b1 us zt z2) (hF.adj b0 h0' q2 qh.symm) (hF.adj bs ut q1 uq)
            subst this
            have r1 := (y z zt qK).resolve_left qh
            have r2 := (y u us uK).resolve_left uh
            exact uq (r2.trans r1.symm)
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_mapLe, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_mapLe_eq_edges]
      obtain ⟨⟨m, hm⟩, l1, l2⟩ := len
      exact ⟨⟨m, by omega⟩, by omega, rfl⟩
  · -- two stops
    obtain ⟨s1, w1, u1, es1, e1, P1, C1, X1, E1, L1, S1⟩ := start_out hF hU rp flat hK hc h0 b0 b1 h0' h1 (fun t a b => (all t a b).symm) re
    obtain ⟨s0, w0, u0, es0, e0, P0, C0, X0, E0, L0, S0⟩ := start_out hF hU rp flat hK hc h0 b1 b0 h1 h0' all fun k => re k.symm
    have dis : ∀ t, t ∈ w0.support → t ∈ w1.support → False := fun t a b => re ⟨(w1.takeUntil t b).append (w0.takeUntil t a).reverse⟩
    obtain ⟨eg, m, he⟩ := first_edge flat hK hc.hole h1 g1 gK gh w1 (by rw [L1]; simp)
    let W := (w0.mapLe (QQ_le (B := B) (K := K) (h := h))).reverse.append (.cons ad (w1.mapLe QQ_le))
    have ed : W.edges = e0 :: (es0.reverse ++ s(t0, t1) :: es1) ++ [e1] := by
      simp only [W, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_mapLe_eq_edges, L0, L1]
      simp
    refine ⟨s(t0, t1), eg, eh, he, Or.inr ⟨W.edges, es0.reverse ++ s(t0, t1) :: es1, ⟨s0, s1, W, u0, u1, e0, e1, ?_, ?_, C0, C1, X0, X1, E0, E1, rfl, ed⟩, by simp, ?_⟩⟩
    · rw [SimpleGraph.Walk.isPath_def]
      simp only [W, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_mapLe_eq_support]
      rw [List.nodup_append]
      refine ⟨List.nodup_reverse.2 P0.support_nodup, P1.support_nodup, ?_⟩
      rintro x hx y hy rfl
      exact dis x (List.mem_reverse.1 hx) hy
    · rintro rfl
      obtain ⟨t, ht⟩ : ∃ t, t ∈ e0 := by induction e0 with | h x y => exact ⟨x, by simp⟩
      have := (E0 t).1 ht
      exact dis t (S0 t this.1 this.2) (S1 t this.1 this.2)
    · simp only [W, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_mapLe_eq_edges, List.mem_append, List.mem_cons]
      exact Or.inr (Or.inr m)

/-- The rays of `K` for the label `a`: it fails at the bases of `p` and is present at the bases of `h` that avoid `p`. -/
lemma config_of (hF : Family G B) (hc : Proper G c p h) (ph : p ≠ h) (h1 : ∀ t ∈ B, p ∈ t → Fails c p h t a) (h2 : ∀ t ∈ B, h ∈ t → p ∉ t → ¬Fails c p h t a) :
    Two B {v | v ≠ p ∧ (v = h ∨ c v ≠ a)} ∧ Config G p {v | v ≠ p ∧ (v = h ∨ c v ≠ a)} a c h := by
  refine ⟨fun t ht => ?_, hc, ⟨ph.symm, Or.inl rfl⟩, fun k => k.1 rfl, fun v vp vh => ?_⟩
  · have : ∃ z ∈ t, ∀ w ∈ t, w ∉ {v | v ≠ p ∧ (v = h ∨ c v ≠ a)} ↔ w = z := by
      by_cases pt : p ∈ t
      · refine ⟨p, pt, fun w wt => ⟨fun k => ?_, fun k => by subst k; exact fun k => k.1 rfl⟩⟩
        by_contra n
        exact k ⟨n, or_iff_not_imp_left.2 fun m e => h1 t ht pt w wt ⟨n, m, e⟩⟩
      · have f : ¬Fails c p h t a := by
          by_cases hh : h ∈ t
          · exact h2 t ht hh pt
          · exact no_fail hF hc ht pt hh a
        unfold Fails at f; push Not at f
        obtain ⟨z, zt, z1, z2, z3⟩ := f
        refine ⟨z, zt, fun w wt => ⟨fun k => ?_, fun k => by subst k; rintro ⟨-, k | k⟩; exacts [z2 k, k z3]⟩⟩
        have wp : w ≠ p := fun e => pt (e ▸ wt)
        by_contra n
        exact k ⟨wp, or_iff_not_imp_left.2 fun m e => hc w z wp m z1 z2 (hF.adj ht wt zt n) (e.trans z3.symm)⟩
    obtain ⟨z, zt, hz⟩ := this
    obtain ⟨u, v, n1, n2, n3, e⟩ := hF.others ht zt
    refine ⟨u, v, n3, fun w => ⟨fun k => ?_, fun k => ?_⟩⟩
    · have := k.1; rw [e] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with r | r | r
      · exact absurd k.2 ((hz w k.1).2 r)
      · exact Or.inl r
      · exact Or.inr r
    · have wt : w ∈ t := by rw [e]; rcases k with rfl | rfl <;> simp
      refine ⟨wt, ?_⟩
      by_contra m
      have := (hz w wt).1 m
      rcases k with rfl | rfl
      exacts [n1 this.symm, n2 this.symm]
  · exact ⟨fun k => k.2.resolve_left vh, fun k => ⟨vp, Or.inr k⟩⟩

/-- Common basis: a route for each of the two mates of `h` in its other basis. -/
theorem route_common (hF : Family G B) (hU : GraphUncolourable G B) (rp : mult B p = 1) (flat : ∀ v, mult B v ≤ 2) (hh : h ∈ CC G B p)
    (h0 : extra G B p h = 0) (hco : Common B p h) {t : Finset V} (ht : t ∈ B) (hht : h ∈ t) (pt : p ∉ t) {g : V} (gt : g ∈ t) (gh : g ≠ h) :
    RouteWith G B p h g := by
  obtain ⟨rh, c, hc⟩ := (Finset.mem_filter.1 hh).2
  have ph := ne_of_mult rp rh
  obtain ⟨t1, b1, p1, h1⟩ := hco
  have n : t ≠ t1 := fun e => pt (e ▸ p1)
  have all := at_most_two flat n ht b1 hht h1
  obtain ⟨t', b', p', e'⟩ := mult_one rp
  obtain ⟨g', g1, g2, e⟩ := hF.other ht hht gt gh.symm
  have gt' : g' ∈ t := by rw [e]; simp
  have np : ∀ {v}, v ∈ t → v ≠ p := fun k m => pt (m ▸ k)
  have pres : ¬Fails c p h t (c g') := fun f => f g' gt' ⟨np gt', g1.symm, rfl⟩
  have x := exactly_one hF hU hc rp n ht b1 hht h1 all ph (c g') (Or.inl ⟨t1, b1, p1, h1⟩)
  obtain ⟨hK, hC⟩ := config_of (a := c g') hF hc ph (fun s hs ps => by
      rw [e' s hs ps, ← e' t1 b1 p1]; by_contra k; exact pres (x.2 k)) (fun s hs hs' ps => by
      rcases all s hs hs' with rfl | rfl
      exacts [pres, absurd p1 ps])
  exact route hF hU rp flat hK hC rh h0 ⟨np gt, Or.inr (hc g g' (np gt) gh (np gt') g1.symm (hF.adj ht gt gt' g2))⟩ gh ⟨t, ht, hht, gt⟩

lemma RouteWith.self {g : V} (r : RouteWith G B p h g) : RouteWith G B p h h := by
  obtain ⟨eh, eg, h1, -, r⟩ := r
  refine ⟨eh, eh, h1, h1, ?_⟩
  rcases r with ⟨es, a, b, -⟩ | ⟨es, inner, a, b, -⟩
  · exact Or.inl ⟨es, a, b, b⟩
  · refine Or.inr ⟨es, inner, a, b, ?_⟩
    obtain ⟨s, t, w, u, v, eu, ev, -, -, -, -, -, -, -, -, -, e⟩ := a
    rw [e]; simp [b]

/-- **Section 4**: a route through `h`. -/
theorem route_exists (hF : Family G B) (hU : GraphUncolourable G B) (rp : mult B p = 1) (flat : ∀ v, mult B v ≤ 2) (hh : h ∈ CC G B p)
    (h0 : extra G B p h = 0) : RouteWith G B p h h := by
  obtain ⟨rh, c, hc⟩ := (Finset.mem_filter.1 hh).2
  have ph := ne_of_mult rp rh
  obtain ⟨t1, t2, n, b1, b2, h1, h2, all⟩ := mult_two rh
  by_cases hco : Common B p h
  · obtain ⟨t0, b0, p0, e0⟩ := mult_one rp
    obtain ⟨t, ht, hht, pt⟩ : ∃ t ∈ B, h ∈ t ∧ p ∉ t := by
      by_cases k : p ∈ t1
      · exact ⟨t2, b2, h2, fun k' => n ((e0 _ b1 k).trans (e0 _ b2 k').symm)⟩
      · exact ⟨t1, b1, h1, k⟩
    obtain ⟨g, _, g1, -, -, e⟩ := hF.others ht hht
    exact (route_common hF hU rp flat hh h0 hco ht hht pt (g := g) (by rw [e]; simp) g1.symm).self
  · have p1 : p ∉ t1 := fun k => hco ⟨t1, b1, k, h1⟩
    have p2 : p ∉ t2 := fun k => hco ⟨t2, b2, k, h2⟩
    obtain ⟨t0, b0, p0, e0⟩ := mult_one rp
    have h0' : h ∉ t0 := fun k => hco ⟨t0, b0, p0, k⟩
    obtain ⟨_, _, -, -, -, -, -, -, d0, f0⟩ := one_hole hF hc b0 p0 h0'
    obtain ⟨_, _, -, -, -, -, -, -, d1, f1⟩ := one_hole hF hc.symm b1 h1 p1
    obtain ⟨_, _, -, -, -, -, -, -, d2, f2⟩ := one_hole hF hc.symm b2 h2 p2
    obtain ⟨a, ha⟩ : ∃ a, Fails c p h t0 a := by
      by_contra k; push Not at k
      have : ∀ i j : Fin 3, ∃ a, a ≠ i ∧ a ≠ j := by decide
      obtain ⟨a, x⟩ := this _ _
      exact k a ((f0 a).2 x)
    have F := first_only _ _ _ _ _ _ d0 d1 d2 (fun j => by
      obtain ⟨t, ht, f⟩ := all_fail hU hc j
      by_cases k : h ∈ t
      · rcases all t ht k with rfl | rfl
        · exact Or.inr (Or.inl ((f1 j).1 (fails_comm.1 f)))
        · exact Or.inr (Or.inr ((f2 j).1 (fails_comm.1 f)))
      · by_cases k' : p ∈ t
        · have := e0 _ ht k'; subst this; exact Or.inl ((f0 j).1 f)
        · exact absurd f (no_fail hF hc ht k' k j)) a ((f0 a).1 ha)
    rw [← f1, ← f2, fails_comm, fails_comm (t := t2)] at F
    obtain ⟨hK, hC⟩ := config_of (a := a) hF hc ph (fun s hs ps => by rw [e0 s hs ps]; exact ha) (fun s hs hs' _ => by
      rcases all s hs hs' with rfl | rfl
      exacts [F.1, F.2])
    obtain ⟨g, g1, gK, gh, -⟩ := hK.other b1 h1 hC.hole
    exact (route hF hU rp flat hK hC rh h0 gK gh ⟨t1, b1, h1, g1⟩).self

end TwoOmitted
