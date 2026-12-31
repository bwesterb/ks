import UnavoidablePairs.Ends
import EightOutsiders.Main

/-! # Outsiders and numbers: extending colourings, the family seen from the numbers, peeling -/

open Classical TriangleRules EightOutsiders

namespace UnavoidablePairs

variable {V : Type} {G : SimpleGraph V} {Q : Set V}

/-- **The extension**: a colouring `c` of `Q` and a fitting selection `I` of outsiders. -/
theorem extend_of_selection (h1 : OneNeighbour G Q) {e : ↥Qᶜ → ℕ} (he : Function.Injective e) {c : Set V} (hc : IsColouring G Q c) {I : ℕ → Prop}
    (i1 : ∀ v, I v → ¬∃ u : ↥Qᶜ, e u = v ∧ ∃ q ∈ c, G.Adj u q) (i2 : ∀ v w, I v → I w → ¬push e (oadj G Q) v w)
    (i3 : ∀ a b c, push e (oadj G Q) a b → push e (oadj G Q) a c → push e (oadj G Q) b c → I a ∨ I b ∨ I c)
    (i4 : ∀ i j, push e (mrel G Q) i j → ¬(∃ u : ↥Qᶜ, e u = i ∧ ∃ q ∈ c, G.Adj u q) → I i ∨ I j) :
    ∃ d, IsColouring G Set.univ d ∧ d ∩ Q = c := by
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

/-- A safe set none of whose supports is selected in `c`: `c` extends. -/
theorem extend_of_safe (h1 : OneNeighbour G Q) {e : ↥Qᶜ → ℕ} (he : Function.Injective e) {S : ℕ}
    (hS : Safe (push e (oadj G Q)) (push e (mrel G Q)) S) {c : Set V} (hc : IsColouring G Q c)
    (hn : ∀ u : ↥Qᶜ, S.testBit (e u) = true → ∀ q ∈ c, ¬G.Adj u q) : ∃ d, IsColouring G Set.univ d ∧ d ∩ Q = c := by
  obtain ⟨I, i1, i2, i3, i4⟩ := hS (fun i => ∃ u : ↥Qᶜ, e u = i ∧ ∃ q ∈ c, G.Adj u q) (by
      rintro _ _ ⟨u, w, rfl, rfl, uw, q, hq, uq, wq⟩ ⟨u', hu, q', hq', uq'⟩
      obtain rfl := he hu
      obtain rfl := h1 u' u'.2 q hq q' (hc.subset hq') uq uq'
      exact ⟨w, rfl, q, hq', wq⟩) (by
      rintro _ _ hv ⟨u, rfl, q, hq, uq⟩
      exact hn u hv q hq uq)
  exact extend_of_selection h1 he hc i1 i2 i3 i4

/-- The support of the outsider with number `i`. -/
noncomputable def spf (G : SimpleGraph V) (Q : Set V) (e : ↥Qᶜ → ℕ) (i : ℕ) : Option V :=
  if h : ∃ q ∈ Q, ∃ u : ↥Qᶜ, e u = i ∧ G.Adj u q then some h.choose else none

lemma spf_iff (h1 : OneNeighbour G Q) {e : ↥Qᶜ → ℕ} (he : Function.Injective e) {u : ↥Qᶜ} {q : V} : spf G Q e (e u) = some q ↔ q ∈ Q ∧ G.Adj u q := by
  unfold spf
  split
  · rename_i h
    obtain ⟨hq, u', hu, ha⟩ := h.choose_spec
    obtain rfl := he hu
    constructor
    · intro e; cases e; exact ⟨hq, ha⟩
    · rintro ⟨hq', ha'⟩
      rw [h1 u' u'.2 _ hq q hq' ha ha']
  · rename_i h
    constructor
    · intro e; cases e
    · rintro ⟨hq, ha⟩; exact absurd ⟨q, hq, u, rfl, ha⟩ h

lemma spf_num {e : ↥Qᶜ → ℕ} {i : ℕ} {q : V} (h : spf G Q e i = some q) : ∃ u, e u = i := by
  unfold spf at h
  split at h
  · rename_i h'
    obtain ⟨_, u, hu, _⟩ := h'.choose_spec
    exact ⟨u, hu⟩
  · cases h

theorem fam_of_family (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) {r : ℕ} {F : Set (Set V)} (hF : Family G Q r F) {e : ↥Qᶜ → ℕ}
    (he : Function.Injective e) {h : ℕ} (hlt : ∀ u, e u < h) : Fam h (push e (oadj G Q)) (push e (mrel G Q)) (spf G Q e) Q F r where
  mem := by
    intro i q hq
    obtain ⟨u, rfl⟩ := spf_num hq
    exact ((spf_iff h1 he).1 hq).1
  omits := by
    intro X hX
    obtain ⟨c, hc, hd⟩ := hF.omits (↑X ∩ Q) Set.inter_subset_right
      ((Set.encard_le_encard Set.inter_subset_left).trans (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hX))
    exact ⟨c, hc, fun q hq hqc => Set.disjoint_left.1 hd hqc ⟨hq, (hF.colours c hc).subset hqc⟩⟩
  hit := by
    intro S hS c hc
    by_contra hcon
    push Not at hcon
    refine hF.none c hc (extend_of_safe h1 he hS (hF.colours c hc) fun u hu q hq ha => ?_)
    exact hcon _ (hlt u) hu q ((spf_iff h1 he).2 ⟨(hF.colours c hc).subset hq, ha⟩) hq
  sup := by
    rintro _ _ ⟨u, w, rfl, rfl, uw, q, hq, uq, wq⟩
    exact ⟨q, (spf_iff h1 he).2 ⟨hq, uq⟩⟩
  same := by
    rintro _ _ ⟨u, w, rfl, rfl, uw, q, hq, uq, wq⟩
    rw [(spf_iff h1 he).2 ⟨hq, uq⟩, (spf_iff h1 he).2 ⟨hq, wq⟩]
  edge := by
    rintro _ _ q ⟨u, w, rfl, rfl, uw⟩ hn hu hw
    rw [spf_iff h1 he] at hu hw
    exact hn ⟨u, w, rfl, rfl, uw, q, hu.1, hu.2, hw.2⟩
  common := by
    rintro _ _ _ q ne ⟨u, k, rfl, rfl, uk⟩ ⟨w, k', rfl, hk, wk⟩ hu hw
    obtain rfl := he hk
    rw [spf_iff h1 he] at hu hw
    exact h4 u k' w q (fun h => ne (congrArg e (Subtype.ext h))) (fun h : (k' : V) = q => k'.2 (h ▸ hu.1)) uk (SimpleGraph.Adj.symm wk) hw.2 hu.2.symm

/-- The graph on numbers, for peeled outsiders. -/
theorem sem_of_peeled (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) (hP : Peeled G Q) {e : ↥Qᶜ → ℕ} (he : Function.Injective e) {h T0 : ℕ} (h9 : h ≤ 9)
    (hlt : ∀ u, e u < h) (hsurj : ∀ i < h, ∃ u, e u = i) (hst : ∀ u v w, Tri G Q u v w → bit T0 (e u) (e v) = true) :
    Sem h T0 (push e (oadj G Q)) (push e (mrel G Q)) where
  h9 := h9
  symm := by rintro _ _ ⟨u, w, rfl, rfl, h⟩; exact ⟨w, u, rfl, rfl, SimpleGraph.Adj.symm h⟩
  irr := by rintro _ ⟨u, w, rfl, h, h'⟩; rw [he h] at h'; exact G.loopless.irrefl _ h'
  lt := by rintro _ _ ⟨u, w, rfl, rfl, h⟩; exact hlt u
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
  deg := by
    intro i hi
    obtain ⟨u, rfl⟩ := hsurj i hi
    obtain ⟨a, b, c, ab, ac, bc, ha, hb, hc⟩ := hP.degree u u.2
    have key : ∀ a b, a ≠ b → G.Adj u a → G.Adj u b → a ∉ Q → b ∉ Q → ∃ j k, j ≠ k ∧ push e (oadj G Q) (e u) j ∧ push e (oadj G Q) (e u) k :=
      fun a b ab ha hb qa qb => ⟨e ⟨a, qa⟩, e ⟨b, qb⟩, fun h => ab (congrArg Subtype.val (he h)), ⟨u, _, rfl, rfl, ha⟩, ⟨u, _, rfl, rfl, hb⟩⟩
    by_cases qa : a ∈ Q
    · exact key b c bc hb hc (fun q => ab (h1 u u.2 a qa b q ha hb)) (fun q => ac (h1 u u.2 a qa c q ha hc))
    · by_cases qb : b ∈ Q
      · exact key a c ac ha hc qa (fun q => bc (h1 u u.2 b qb c q hb hc))
      · exact key a b ab ha hb qa qb
  cov := by
    intro i hi
    obtain ⟨u, rfl⟩ := hsurj i hi
    obtain ⟨a, b, ha, hb, ab⟩ := hP.triangle u u.2
    by_cases qa : a ∈ Q <;> by_cases qb : b ∈ Q
    · exact absurd (h1 u u.2 a qa b qb ha hb) ab.ne
    · exact .inl ⟨e ⟨b, qb⟩, u, _, rfl, rfl, hb, a, qa, ha, ab.symm⟩
    · exact .inl ⟨e ⟨a, qa⟩, u, _, rfl, rfl, ha, b, qb, hb, ab⟩
    · exact .inr ⟨e ⟨a, qa⟩, e ⟨b, qb⟩, ⟨u, _, rfl, rfl, ha⟩, ⟨u, _, rfl, rfl, hb⟩, ⟨_, _, rfl, rfl, ab⟩⟩
  str := by
    rintro _ _ _ ⟨a, b, rfl, rfl, ab⟩ ⟨a', c, ha, rfl, ac⟩ ⟨b', c', hb, hc, bc⟩
    obtain rfl := he ha; obtain rfl := he hb; obtain rfl := he hc
    exact hst _ _ _ ⟨ab, ac, bc⟩

/-- If a few omissions suffice, there is no family with these omissions. -/
theorem no_suffice {r : ℕ} {F : Set (Set V)} (hF : Family G Q r F) (hs : Suffice G Q r) : False := by
  obtain ⟨S, hS, hc, hE⟩ := hs
  obtain ⟨c, hcF, hd⟩ := hF.omits S hS hc
  exact hF.none c hcF (hE c (hF.colours c hcF) hd)

lemma Family.mono {r s : ℕ} {F : Set (Set V)} (hF : Family G Q r F) (h : s ≤ r) : Family G Q s F :=
  ⟨hF.colours, fun X hX hc => hF.omits X hX (hc.trans (by exact_mod_cast h)), hF.none⟩

/-! ### Peeling -/

/-- A vertex on no triangle or with at most two neighbours: every colouring without it extends. -/
theorem peel_one {v : V} (hv : ¬((∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c) ∧ ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b))
    {W c : Set V} (hW : v ∉ W) (hc : IsColouring G W c) : ∃ d, IsColouring G (insert v W) d ∧ d ∩ W = c := by
  have ne : ∀ {w}, w ∈ W → w ≠ v := fun h e => hW (e ▸ h)
  -- it is enough to say whether `v` is selected
  have key : ∀ s : Prop, (s → ∀ w ∈ W, G.Adj v w → w ∉ c) →
      (∀ a ∈ W, ∀ b ∈ W, G.Adj v a → G.Adj v b → G.Adj a b → s ∨ a ∈ c ∨ b ∈ c) → ∃ d, IsColouring G (insert v W) d ∧ d ∩ W = c := by
    intro s h1 h2
    let d : Set V := {w | w ∈ c ∨ (w = v ∧ s)}
    have dW : ∀ {w}, w ∈ W → (w ∈ d ↔ w ∈ c) := fun {w} hw => ⟨fun h => h.elim id fun h => absurd h.1 (ne hw), .inl⟩
    have dv : v ∈ d ↔ s := ⟨fun h => h.elim (fun h => absurd (hc.subset h) hW) And.right, fun h => .inr ⟨rfl, h⟩⟩
    have edge : ∀ a ∈ insert v W, ∀ b ∈ insert v W, G.Adj a b → ¬(a ∈ d ∧ b ∈ d) := by
      rintro a (rfl | ha) b (rfl | hb) ab ⟨h, h'⟩
      · exact ab.ne rfl
      · exact h1 (dv.1 h) b hb ab ((dW hb).1 h')
      · exact h1 (dv.1 h') a ha ab.symm ((dW ha).1 h)
      · exact hc.edge a ha b hb ab ⟨(dW ha).1 h, (dW hb).1 h'⟩
    have some_ : ∀ a ∈ insert v W, ∀ b ∈ insert v W, ∀ z ∈ insert v W, G.Adj a b → G.Adj a z → G.Adj b z → a ∈ d ∨ b ∈ d ∨ z ∈ d := by
      have h2' : ∀ a ∈ W, ∀ b ∈ W, G.Adj v a → G.Adj v b → G.Adj a b → v ∈ d ∨ a ∈ d ∨ b ∈ d := fun a ha b hb va vb ab => by
        rw [dv, dW ha, dW hb]; exact h2 a ha b hb va vb ab
      rintro a (rfl | ha) b (rfl | hb) z (rfl | hz) ab az bz
      · exact absurd rfl ab.ne
      · exact absurd rfl ab.ne
      · exact absurd rfl az.ne
      · exact h2' b hb z hz ab az bz
      · exact absurd rfl bz.ne
      · have := h2' a ha z hz ab.symm bz az; tauto
      · have := h2' a ha b hb az.symm bz.symm ab; tauto
      · obtain ⟨w, ⟨hw, hwc⟩, _⟩ := hc.triangle a ha b hb z hz ab az bz
        rcases hw with rfl | rfl | rfl
        · exact .inl (.inl hwc)
        · exact .inr (.inl (.inl hwc))
        · exact .inr (.inr (.inl hwc))
    refine ⟨d, ⟨?_, edge, fun a ha b hb z hz ab az bz => ?_⟩, ?_⟩
    · rintro w (h | ⟨rfl, _⟩)
      · exact .inr (hc.subset h)
      · exact .inl rfl
    · have e1 := edge a ha b hb ab
      have e2 := edge a ha z hz az
      have e3 := edge b hb z hz bz
      rcases some_ a ha b hb z hz ab az bz with h | h | h
      · refine ⟨a, ⟨.inl rfl, h⟩, ?_⟩
        rintro w ⟨rfl | rfl | rfl, hw⟩ <;> tauto
      · refine ⟨b, ⟨.inr (.inl rfl), h⟩, ?_⟩
        rintro w ⟨rfl | rfl | rfl, hw⟩ <;> tauto
      · refine ⟨z, ⟨.inr (.inr rfl), h⟩, ?_⟩
        rintro w ⟨rfl | rfl | rfl, hw⟩ <;> tauto
    · ext w
      constructor
      · rintro ⟨h, hw⟩; exact (dW hw).1 h
      · exact fun h => ⟨.inl h, hc.subset h⟩
  by_cases ht : ∃ a ∈ W, ∃ b ∈ W, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b
  · obtain ⟨a, ha, b, hb, va, vb, ab⟩ := ht
    have two : ∀ w, G.Adj v w → w = a ∨ w = b := by
      intro w vw
      by_contra h
      push Not at h
      exact hv ⟨⟨a, b, w, ab.ne, h.1.symm, h.2.symm, va, vb, vw⟩, a, b, va, vb, ab⟩
    apply key (a ∉ c ∧ b ∉ c)
    · rintro ⟨h1, h2⟩ w _ vw
      rcases two w vw with rfl | rfl <;> assumption
    · intro a' _ b' _ va' vb' ab'
      rcases two a' va' with rfl | rfl <;> rcases two b' vb' with rfl | rfl
      · exact absurd rfl ab'.ne
      · tauto
      · tauto
      · exact absurd rfl ab'.ne
  · refine key False (fun h => h.elim) fun a ha b hb va vb ab => absurd ⟨a, ha, b, hb, va, vb, ab⟩ ht

/-- Colourings of a part, as colourings of the induced graph. -/
theorem colouring_induce {W A : Set V} (hA : A ⊆ W) {c : Set V} (hcW : c ⊆ W) :
    IsColouring (G.induce W) {v | (v : V) ∈ A} {v | (v : V) ∈ c} ↔ IsColouring G A c := by
  constructor
  · intro h
    refine ⟨fun v hv => h.subset (show (⟨v, hcW hv⟩ : W) ∈ {v : W | (v : V) ∈ c} from hv), fun v hv w hw vw => ?_, fun u hu v hv w hw uv uw vw => ?_⟩
    · exact h.edge ⟨v, hA hv⟩ hv ⟨w, hA hw⟩ hw vw
    · obtain ⟨z, ⟨h1, h2⟩, h3⟩ := h.triangle ⟨u, hA hu⟩ hu ⟨v, hA hv⟩ hv ⟨w, hA hw⟩ hw uv uw vw
      refine ⟨z, ⟨by simpa only [Subtype.ext_iff] using h1, h2⟩, fun y ⟨y1, y2⟩ => ?_⟩
      have := h3 ⟨y, hcW y2⟩ ⟨by simpa only [Subtype.ext_iff] using y1, y2⟩
      exact congrArg Subtype.val this
  · intro h
    refine ⟨fun v hv => h.subset hv, fun v hv w hw vw => h.edge v hv w hw vw, fun u hu v hv w hw uv uw vw => ?_⟩
    obtain ⟨z, ⟨h1, h2⟩, h3⟩ := h.triangle u hu v hv w hw uv uw vw
    refine ⟨⟨z, hcW h2⟩, ⟨by simpa only [Subtype.ext_iff] using h1, h2⟩, fun y ⟨y1, y2⟩ => Subtype.ext (h3 y ⟨by simpa only [Subtype.ext_iff] using y1, y2⟩)⟩

/-- Peeling, inside a set `W` of vertices that contains `Q`. -/
theorem peel_within : ∀ (n : ℕ) (W : Set V), Q ⊆ W → (W \ Q).encard = n →
    ∃ W' ⊆ W, Q ⊆ W' ∧ (∀ v ∈ W', v ∉ Q → (∃ a ∈ W', ∃ b ∈ W', ∃ c ∈ W', a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c) ∧
      ∃ a ∈ W', ∃ b ∈ W', G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) ∧ ∀ c, IsColouring G W' c → ∃ d, IsColouring G W d ∧ d ∩ W' = c := by
  intro n
  induction n with
  | zero =>
    intro W hQ h0
    have : W ⊆ Q := by
      rw [Nat.cast_zero, Set.encard_eq_zero, Set.sdiff_eq_empty] at h0; exact h0
    exact ⟨W, le_rfl, hQ, fun v hv hq => absurd (this hv) hq, fun c hc => ⟨c, hc, Set.inter_eq_left.2 hc.subset⟩⟩
  | succ n ih =>
    intro W hQ hn
    by_cases hall : ∀ v ∈ W, v ∉ Q → (∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c) ∧
      ∃ a ∈ W, ∃ b ∈ W, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b
    · exact ⟨W, le_rfl, hQ, hall, fun c hc => ⟨c, hc, Set.inter_eq_left.2 hc.subset⟩⟩
    · push Not at hall
      obtain ⟨v, hvW, hvQ, hv⟩ := hall
      have hins : insert v (W \ {v}) = W := by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hvW]
      have hc1 : ((W \ {v}) \ Q).encard = n := by
        have e : W \ Q = insert v ((W \ {v}) \ Q) := by
          ext w
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hw : w = v
            · exact .inl hw
            · exact .inr ⟨⟨h1, hw⟩, h2⟩
          · rintro (rfl | ⟨⟨h1, _⟩, h2⟩)
            · exact ⟨hvW, hvQ⟩
            · exact ⟨h1, h2⟩
        rw [e, Set.encard_insert_of_notMem (by simp)] at hn
        rw [Nat.cast_add, Nat.cast_one] at hn
        exact WithTop.add_right_cancel WithTop.one_ne_top hn
      obtain ⟨W', h1, h2, h3, h4⟩ := ih (W \ {v}) (fun q hq => ⟨hQ hq, fun e => hvQ (e ▸ hq)⟩) hc1
      refine ⟨W', h1.trans Set.sdiff_subset, h2, h3, fun c hc => ?_⟩
      obtain ⟨d, hd, hdc⟩ := h4 c hc
      -- the vertex `v` in the graph induced on `W`
      have hP : ¬((∃ a b c : W, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (G.induce W).Adj ⟨v, hvW⟩ a ∧ (G.induce W).Adj ⟨v, hvW⟩ b ∧ (G.induce W).Adj ⟨v, hvW⟩ c) ∧
          ∃ a b : W, (G.induce W).Adj ⟨v, hvW⟩ a ∧ (G.induce W).Adj ⟨v, hvW⟩ b ∧ (G.induce W).Adj a b) := by
        rintro ⟨⟨a, b, c, ab, ac, bc, va, vb, vc⟩, a', b', va', vb', ab'⟩
        exact hv ⟨a, a.2, b, b.2, c, c.2, fun e => ab (Subtype.ext e), fun e => ac (Subtype.ext e), fun e => bc (Subtype.ext e), va, vb, vc⟩
          a' a'.2 b' b'.2 va' vb' ab'
      have hd' := (colouring_induce (G := G) (W := W) (A := W \ {v}) Set.sdiff_subset (hd.subset.trans Set.sdiff_subset)).2 hd
      obtain ⟨d', hd1, hd2⟩ := peel_one hP (by simp) hd'
      have im : ∀ w, w ∈ (Subtype.val '' d' : Set V) ↔ ∃ h : w ∈ W, (⟨w, h⟩ : W) ∈ d' := by simp
      have e1 : d' = {w : W | (w : V) ∈ Subtype.val '' d'} := by ext w; simp
      have e2 : insert (⟨v, hvW⟩ : W) {w : W | (w : V) ∈ W \ {v}} = {w : W | (w : V) ∈ W} := by
        ext w
        simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, w.2, true_and, iff_true, Subtype.ext_iff]
        exact Classical.em _
      rw [e2, e1] at hd1
      refine ⟨Subtype.val '' d', (colouring_induce le_rfl (by rintro _ ⟨w, _, rfl⟩; exact w.2)).1 hd1, ?_⟩
      rw [← hdc]
      ext w
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hw'⟩
        have : w ∈ d' ∩ {w : W | (w : V) ∈ W \ {v}} := ⟨hw, h1 hw'⟩
        rw [hd2] at this
        exact ⟨this, hw'⟩
      · rintro ⟨hw, hw'⟩
        have hwW := (h1 hw').1
        have : (⟨w, hwW⟩ : W) ∈ {w : W | (w : V) ∈ d} := hw
        rw [← hd2] at this
        exact ⟨⟨_, this.1, rfl⟩, hw'⟩

theorem peeling : PeelingTheorem := by
  intro V G Q hf
  obtain ⟨n, hn⟩ := (Set.encard_ne_top_iff.2 hf |> ENat.ne_top_iff_exists.1)
  obtain ⟨W, _, h2, h3, h4⟩ := peel_within (G := G) (Q := Q) n Set.univ (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff]; exact hn.symm)
  refine ⟨W, h2, ⟨fun v hv => ?_, fun v hv => ?_⟩, h4⟩
  · obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc, h⟩ := (h3 v v.2 hv).1
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, fun e => ab (congrArg Subtype.val e), fun e => ac (congrArg Subtype.val e), fun e => bc (congrArg Subtype.val e), h⟩
  · obtain ⟨a, ha, b, hb, h⟩ := (h3 v v.2 hv).2
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩

end UnavoidablePairs
