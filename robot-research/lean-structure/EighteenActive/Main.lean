import EighteenActive.OneMore
import SeventeenActive.Five

/-! # Main theorems, part A (math-model 030c)

The enumerations enter only as the hypotheses `Enumeration` (15 rays), `OnlyOne16` (16) and
`SelectionAt17` (17), and only where they are named. -/

open scoped InnerProductSpace
open TriangleRules FifteenActive SeventeenActive

namespace EighteenActive

/-- The bases on the rays other than `w` are contexts that avoid `w`. -/
theorem bases_without {W : Type} {y : W → E} {C : Set (Finset W)} (hC : bases y ⊆ C) (w : W) :
    bases (fun u : {u // u ≠ w} => y u.1) ⊆ without C w := by
  classical
  rintro t ⟨h3, ho⟩
  refine ⟨t.map (Function.Embedding.subtype _), hC ⟨by rw [Finset.card_map, h3], ?_⟩, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
    exact ho a' ha' b' hb' fun e => hab (by rw [e])
  · intro hw
    obtain ⟨a, -, e⟩ := Finset.mem_map.1 hw
    exact a.2 e
  · intro u; simpa using fun _ => u.2

/-- The printed list gives the statement that is used. -/
theorem selectionAt17_of {L : List Case} (h : Search17 L) (h' : Witnessed L) : SelectionAt17 := by
  intro W _ y p C hm
  obtain ⟨g, hg, l, hl, hP⟩ := h W y p C hm
  have hs := h' g hg _ p hP
  have lab : ∀ w, ∃ i : Fin 17, l i = w := fun w => by
    obtain ⟨i, hi, e⟩ := hl.surjOn (Set.mem_univ w); exact ⟨⟨i, hi⟩, e⟩
  let q : Fin 17 ≃ W := Equiv.ofBijective (fun i => l i)
    ⟨fun i j e => Fin.ext (hl.injOn i.2 j.2 e), lab⟩
  have hq : ∀ w, y w = y (l (q.symm w)) := fun w => congrArg y (q.apply_symm_apply w).symm
  have hsp : ∀ {b d}, SpanPair y p b d →
      SpanPair (fun i : Fin 17 => y (l i)) p (q.symm b) (q.symm d) := by
    rintro b d ⟨h1, h2, h3, h4⟩
    simp only [SpanPair, Active] at h1 h2 h3 h4 ⊢
    rw [hq b] at h1 h3 h4; rw [hq d] at h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨{w | q.symm w ∈ {i : Fin 17 | (i : ℕ) ∈ g.chosen}}, fun a _ => hm.active a, ?_, ?_, ?_, ?_, ?_⟩
  · rintro t ⟨h3, ho⟩ -
    obtain ⟨i, hi, hS⟩ := hs.hits (t.map q.symm.toEmbedding) ⟨by rw [Finset.card_map, h3], by
      intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
      have := ho a' ha' b' hb' fun e => hab (by rw [e])
      rw [hq a', hq b'] at this; exact this⟩ fun i _ => by
        exact hm.active (q i)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
    exact ⟨a, ha, hS⟩
  · intro a ha b hb hab
    rw [hq a, hq b]
    exact hs.one _ ha _ hb (by simpa using hab)
  · intro a ha b hb hab u k h1 h2 h3 h4 h5 h6
    rw [hq a] at h5; rw [hq b] at h6
    exact hs.two _ ha _ hb (by simpa using hab) u k h1 h2 h3 h4 h5 h6
  · intro a ha b d hbd hb hd u h1 h2 h3
    rw [hq b] at h2; rw [hq d] at h3; rw [hq a]
    exact hs.three _ ha _ _ (hsp hbd) hb hd u h1 h2 h3
  · intro b d b' d' h1 h2 n1 n2 n3 n4 e1 e2 e3 e4 u k h3 h4 h5 h6 h7 h8
    rw [hq b] at h5; rw [hq d] at h6; rw [hq b'] at h7; rw [hq d'] at h8
    exact hs.four _ _ _ _ (hsp h1) (hsp h2) n1 n2 n3 n4 (by simpa using e1) (by simpa using e2)
      (by simpa using e3) (by simpa using e4) u k h3 h4 h5 h6 h7 h8

/-- **Eighteen active rays** (math-model 030c).  Given the enumerations at 15 and 16, and a selection
for every minimal proof with 17 rays: in a Kochen-Specker system every direction `p`, a ray of the
system or not, has at least eighteen rays that are neither on the line of `p` nor at a right angle to
`p`. -/
theorem eighteen_active (h : Enumeration) (h16 : OnlyOne16) (h17 : SelectionAt17) {V : Type}
    {x : V → E} (hx : IsKS x) {p : E} (hp : p ≠ 0) [Fintype {w // Active x p w}] :
    18 ≤ Fintype.card {w // Active x p w} := by
  classical
  have h0 := seventeen_active h h16 hx hp
  by_contra hlt
  have hc : Fintype.card {w // Active x p w} = 17 := by omega
  have hg := (ghz_of_isKS hx hp).active
  have hb := bases_active (p := p) (subset_rfl : bases x ⊆ bases x)
  by_cases hm : ∃ w, IsGHZ (fun u : {u // u ≠ w} => x u.1.1) p (without (activeContexts x p (bases x)) w)
  · obtain ⟨w, hw⟩ := hm
    rcases two_cases h h16 hw (fun u => u.1.2) (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hc]) (bases_without hb w) with
      ⟨w', -, l, hP, hl⟩ | ⟨l, hP, hl⟩
    · obtain ⟨L, hL, -, h5⟩ := five_outside hx (l := fun i => (l i).1.1) hP
      have hsub : {v | Active x p v ∧ ¬InClosure x L v} ⊆ {w.1, w'.1.1} := by
        rintro v ⟨hv, hn⟩
        by_contra hvw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hvw
        obtain ⟨i, hi, e⟩ := hl ⟨⟨v, hv⟩, fun e => hvw.1 (congrArg Subtype.val e)⟩
          fun e => hvw.2 (congrArg (fun u => u.1.1) e)
        have e' : v = (l i).1.1 := congrArg (fun u => u.1.1) e
        exact hn (e' ▸ inClosure_of hi (hL i hi))
      have := h5.trans ((Set.encard_le_encard hsub).trans (Set.encard_insert_le _ _))
      rw [Set.encard_singleton] at this
      exact absurd this (by norm_num)
    · refine never_second_plus_one hx (l := fun i => (l i).1.1) hP (fun i _ => (l i).1.2.1) w.1
        fun v hv hvw => ?_
      obtain ⟨i, hi, e⟩ := hl ⟨⟨v, hv⟩, fun e => hvw (congrArg Subtype.val e)⟩
      exact ⟨i, hi, congrArg (fun u => u.1.1) e⟩
  · push Not at hm
    obtain ⟨S, hS⟩ := h17 _ _ p _ ⟨hg, fun w => w.2, hc, hb, hm⟩
    exact no_selection hx hp S hS

open Classical in
/-- **The degree bound** `Δ ≤ n - 19` (math-model 030c), given the enumerations: a ray of a
Kochen-Specker system on `n` rays is at a right angle to at most `n - 19` others. -/
theorem degree_add_19_le (h : Enumeration) (h16 : OnlyOne16) (h17 : SelectionAt17) {V : Type}
    [Fintype V] {x : V → E} (hx : IsKS x) (v : V) :
    (orthGraph x).degree v + 19 ≤ Fintype.card V := by
  have h1 := eighteen_active h h16 h17 hx (hx.ne_zero v)
  have h2 := card_active_add_degree hx.not_parallel v
  omega

open Classical in
/-- The same with the output of the search as a list `L`: the search finds only the graphs of `L`, and
the interval tests hold for each. -/
theorem degree_add_19_le_of_list (h : Enumeration) (h16 : OnlyOne16) {L : List Case}
    (h17 : Search17 L) (h17' : Witnessed L) {V : Type} [Fintype V] {x : V → E} (hx : IsKS x) (v : V) :
    (orthGraph x).degree v + 19 ≤ Fintype.card V :=
  degree_add_19_le h h16 (selectionAt17_of h17 h17') hx v

end EighteenActive
