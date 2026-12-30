import ForcedOne.Extend
import ForcedOne.PairsMain
import ForcedOne.Seventeen
import EighteenActive.Main

/-! # Main theorems (math-model 037 and 037b)

The searches enter only as the hypotheses `Enumeration` (15 active rays), `OnlyOne16` (16) and `PrescribedAt17` (17), and
only where they are named.  The search on graphs with 15 vertices (`matching.cpp`) is not used. -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive EighteenActive

namespace ForcedOne

/-- **A forced one needs at least 21 rays**, given only the enumeration at 15 active rays. -/
theorem oneNeeds_21 (h : Enumeration) : OneNeeds 21 := by
  classical
  refine oneNeeds_of h fivePairs (by norm_num) fun Y _ y u hy hu hlt a b hab => ?_
  have h1 := sixteen_of_one h hy hu (ne_of_orth hy hab.1) hab.1
  have h2 := card_eq hy a
  omega

/-- **A forced one needs at least 22 rays**, given the enumerations at 15 and 16 active rays. -/
theorem oneNeeds_22 (h : Enumeration) (h16 : OnlyOne16) : OneNeeds 22 := by
  refine oneNeeds_of h fivePairs (by norm_num) fun Y _ y u hy hu hlt a b hab => ?_
  have := degree_add_18_of_one h h16 hy hu (ne_of_orth hy hab.1) hab.1
  omega

section
variable {Y : Type} {y : Y → E} {u v : Y}

/-- **Math-model 037, the choice 0.**  Given the enumerations at 15, 16 and 17 active rays: `v` has at most 17 active rays
and is 0 in every colouring.  Then every ray `u` at a right angle to `v` is 0 in some colouring. -/
theorem zero_at (h : Enumeration) (h16 : OnlyOne16) (h17 : PrescribedAt17) (hy : IsRays y) (hf : Forced y v)
    (hup : ⟪y u, y v⟫_ℝ = 0) [Fintype {w // Active y (y v) w}] (hle : Fintype.card {w // Active y (y v) w} ≤ 17) :
    ∃ c, Col y c ∧ u ∉ c := by
  classical
  have hp := hy.ne_zero v
  have hg := (ghz_of_forced hy hf).active
  have h15 := h.1 _ _ _ _ hg fun w => w.2
  have hb := bases_active (p := y v) (y := y) (C := bases y ∪ {{v}}) Set.subset_union_left
  have hvu : v ≠ u := by rintro rfl; exact hp (inner_self_eq_zero.1 hup)
  obtain hc | hc | hc : Fintype.card {w // Active y (y v) w} = 15 ∨ Fintype.card {w // Active y (y v) w} = 16 ∨
      Fintype.card {w // Active y (y v) w} = 17 := by omega
  · obtain ⟨l, hl, hP⟩ := h.2 _ _ _ _ hg (fun w => w.2) hc
    obtain ⟨c, c1, c2, c3⟩ := fifteen_prescribe hy.ne_zero hy.not_parallel (l := fun i => (l i).1) hP v
      (fun w hw _ => by
        obtain ⟨i, hi, e⟩ := hl.surjOn (Set.mem_univ ⟨w, hw⟩)
        exact ⟨i, hi, (congrArg Subtype.val e).symm⟩) hup
    exact ⟨c, ⟨c1, c2⟩, c3⟩
  · rcases two_cases h h16 hg (fun w => w.2) hc hb with ⟨w, -, l, hP, hl⟩ | ⟨l, hP, hl⟩
    · obtain ⟨c, c1, c2, c3⟩ := fifteen_prescribe hy.ne_zero hy.not_parallel (l := fun i => (l i).1) hP w.1
        (fun w' hw' hne => by
          obtain ⟨i, hi, e⟩ := hl ⟨w', hw'⟩ fun e => hne (congrArg Subtype.val e)
          exact ⟨i, hi, congrArg Subtype.val e⟩) hup
      exact ⟨c, ⟨c1, c2⟩, c3⟩
    · obtain ⟨c, c1, c2, c3⟩ := sixteen_prescribe hy.ne_zero hy.not_parallel (l := fun i => (l i).1) hP
        (fun i _ => (l i).2.1) (fun w' hw' => by
          obtain ⟨i, hi, e⟩ := hl ⟨w', hw'⟩
          exact ⟨i, hi, congrArg Subtype.val e⟩) hup
      exact ⟨c, ⟨c1, c2⟩, c3⟩
  · by_cases hm : ∃ w, IsGHZ (fun u : {u // u ≠ w} => y u.1.1) (y v)
        (without (activeContexts y (y v) (bases y ∪ {{v}})) w)
    · obtain ⟨w, hw⟩ := hm
      rcases two_cases h h16 hw (fun u => u.1.2) (by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hc]) (bases_without hb w) with
        ⟨w', -, l, hP, hl⟩ | ⟨l, hP, hl⟩
      · obtain ⟨L, hL, hpL⟩ := hP.isExample
        have hS : Setup y (y v) L := ⟨hy.ne_zero, hy.not_parallel, hp, by rw [cl_ex (by norm_num)]; exact hpL⟩
        obtain ⟨c, c1, c2, c3⟩ := fifteen_prescribe2 hS (v := w.1) (w := w'.1.1) (u := u) (by
          rintro a ⟨ha, hn⟩
          by_contra hvw
          push Not at hvw
          obtain ⟨i, hi, e⟩ := hl ⟨⟨a, ha⟩, fun e => hvw.1 (congrArg Subtype.val e)⟩
            fun e => hvw.2 (congrArg (fun u => u.1.1) e)
          have e' : a = (l i).1.1 := congrArg (fun u => u.1.1) e
          exact hn (e' ▸ inClosure_of hi (hL i hi))) hup
        exact ⟨c, ⟨c1, c2⟩, c3⟩
      · obtain ⟨c, c1, c2, c3⟩ := sixteen_prescribe2 hy.ne_zero hy.not_parallel (l := fun i => (l i).1.1) hP
          (fun i _ => (l i).1.2.1) w.1 (fun a ha hne => by
            obtain ⟨i, hi, e⟩ := hl ⟨⟨a, ha⟩, fun e => hne (congrArg Subtype.val e)⟩
            exact ⟨i, hi, congrArg (fun u => u.1.1) e⟩) hup
        exact ⟨c, ⟨c1, c2⟩, c3⟩
    · push Not at hm
      have hcr : cr (y v) (y u) ≠ 0 := by
        intro e
        obtain ⟨r, hr⟩ := par_of_cr hp e
        exact hy.not_parallel v u hvu r hr
      obtain ⟨S, hS, s1, s2⟩ := h17 _ _ (y v) _ ⟨hg, fun w => w.2, hc, hb, hm⟩ (cr (y v) (y u)) hcr (cr_left _ _)
      obtain ⟨c, c1, c2, c3⟩ := selection_prescribe hy.ne_zero hy.not_parallel hp hS hcr (cr_left _ _) s1 s2 hup
        (symm0 (cr_right _ _))
      exact ⟨c, ⟨c1, c2⟩, c3⟩

/-- **Math-model 037, the choice 1**: under the same assumptions `u` is also 1 in some colouring. -/
theorem one_at_perp (h : Enumeration) (h16 : OnlyOne16) (h17 : PrescribedAt17) (hy : IsRays y) (hf : Forced y v)
    (hup : ⟪y u, y v⟫_ℝ = 0) [Fintype {w // Active y (y v) w}] (hle : Fintype.card {w // Active y (y v) w} ≤ 17) :
    ∃ c, Col y c ∧ u ∈ c := by
  classical
  have hp := hy.ne_zero v
  have hvu : v ≠ u := by rintro rfl; exact hp (inner_self_eq_zero.1 hup)
  set m := cr (y v) (y u) with hmdef
  have hm : m ≠ 0 := by
    intro e
    obtain ⟨r, hr⟩ := par_of_cr hp e
    exact hy.not_parallel v u hvu r hr
  have mv : ⟪m, y v⟫_ℝ = 0 := cr_left _ _
  have mu : ⟪m, y u⟫_ℝ = 0 := cr_right _ _
  -- if the third ray of the base is there
  have there : ∀ {Z : Type} {z : Z → E} (hz : IsRays z) {v u w : Z}, Forced z v → ⟪z u, z v⟫_ℝ = 0 →
      ⟪z w, z v⟫_ℝ = 0 → ⟪z w, z u⟫_ℝ = 0 → ∀ [Fintype {w // Active z (z v) w}],
      Fintype.card {w // Active z (z v) w} ≤ 17 → ∃ c, Col z c ∧ u ∈ c := by
    intro Z z hz v u w hf o1 o2 o3 _ hle
    obtain ⟨c, hc, hw⟩ := zero_at h h16 h17 hz hf o2 hle
    have hv : v ∉ c := hf c (isColouring_of hz hc.1 hc.2)
    obtain ⟨a, ha, hac⟩ := hc.2 {v, u, w} ⟨Finset.card_eq_three.2 ⟨v, u, w, (ne_of_orth hz o1).symm,
      (ne_of_orth hz o2).symm, (ne_of_orth hz o3).symm, rfl⟩, by
        intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | exact absurd rfl hab | assumption | exact symm0 (by assumption)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    exacts [absurd hac hv, ⟨c, hc, hac⟩, absurd hac hw]
  by_cases hd : ∃ w, Dir (y w) m
  · obtain ⟨w, hw⟩ := hd
    exact there hy hf hup ((hw.zero_iff _).2 mv) ((hw.zero_iff _).2 mu) hle
  · push Not at hd
    let y' : Option Y → E := fun o => o.elim m y
    have hy' : IsRays y' := by
      refine ⟨?_, ?_⟩
      · rintro (_ | w); exacts [hm, hy.ne_zero w]
      · rintro (_ | w) (_ | w') hne r e
        · exact hne rfl
        · exact hd w' ⟨r, by rintro rfl; exact hy.ne_zero w' (by simpa [y'] using e), e⟩
        · have hr : r ≠ 0 := by rintro rfl; exact hm (by simpa [y'] using e)
          exact hd w (Dir.symm ⟨r, hr, e⟩)
        · exact hy.not_parallel w w' (fun e => hne (by rw [e])) r e
    have down : ∀ {c : Set (Option Y)}, Col y' c → Col y {w | some w ∈ c} := by
      intro c hc
      refine ⟨fun a ha b hb hab => hc.1 _ ha _ hb fun e => hab (Option.some.inj e), fun t ht => ?_⟩
      obtain ⟨o, ho, hoc⟩ := hc.2 (t.map Function.Embedding.some) ⟨by rw [Finset.card_map, ht.1], by
        intro a ha b hb hab
        obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
        exact ht.2 a' ha' b' hb' fun e => hab (by rw [e])⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 ho
      exact ⟨a, ha, hoc⟩
    have hf' : Forced y' (some v) := fun c hc hv =>
      hf _ (isColouring_of hy (down ⟨hc.not_orth, fun t ht => IsColouring.hits hc ht⟩).1
        (down ⟨hc.not_orth, fun t ht => IsColouring.hits hc ht⟩).2) hv
    -- the new ray is not active
    let q : {w // Active y (y v) w} ≃ {w // Active y' (y' (some v)) w} :=
      Equiv.ofBijective (fun w => ⟨some w.1, w.2⟩) ⟨fun a b e => Subtype.ext (Option.some.inj (congrArg Subtype.val e)), by
        rintro ⟨_ | w, hw⟩
        exacts [absurd mv hw.1, ⟨⟨w, hw⟩, rfl⟩]⟩
    have := Fintype.ofEquiv _ q
    obtain ⟨c, hc, huc⟩ := there hy' (v := some v) (u := some u) (w := none) hf' hup mv mu
      (by rw [← Fintype.card_congr q]; exact hle)
    exact ⟨_, down hc, huc⟩

/-- **A neighbour of a forced one has at least eighteen active rays** (math-model 037), given the three
enumerations. -/
theorem eighteen_of_one (h : Enumeration) (h16 : OnlyOne16) (h17 : PrescribedAt17) (hy : IsRays y)
    (hu : AlwaysOne y u) (hne : v ≠ u) (ho : ⟪y v, y u⟫_ℝ = 0) [Fintype {w // Active y (y v) w}] :
    18 ≤ Fintype.card {w // Active y (y v) w} := by
  by_contra hlt
  obtain ⟨c, hc, hn⟩ := zero_at h h16 h17 hy (hu.forced hne ho) (symm0 ho) (by omega)
  exact hn (hu.no hy hc.1 hc.2)

open Classical in
/-- **Every neighbour of a forced one has degree at most `n - 19`** (math-model 037), given the three
enumerations. -/
theorem degree_add_19_of_one [Fintype Y] (h : Enumeration) (h16 : OnlyOne16) (h17 : PrescribedAt17)
    (hy : IsRays y) (hu : AlwaysOne y u) (huv : (orthGraph y).Adj u v) :
    (orthGraph y).degree v + 19 ≤ Fintype.card Y := by
  have huv := (orthGraph_adj ..).1 huv
  have h1 := eighteen_of_one h h16 h17 hy hu huv.1.symm (symm0 huv.2)
  have h2 := card_active_add_degree hy.not_parallel v
  omega

end

/-- **A forced one needs at least 23 rays** (math-model 037b), given the enumerations at 15 and 16 and `PrescribedAt17`.
Equivalently: on at most 22 real rays in space every ray is 0 in some colouring. -/
theorem oneNeeds_23 (h : Enumeration) (h16 : OnlyOne16) (h17 : PrescribedAt17) : OneNeeds 23 := by
  classical
  refine oneNeeds_of h fivePairs le_rfl fun Y _ y u hy hu hlt a b hab => ?_
  have h1 := eighteen_of_one h h16 h17 hy hu (ne_of_orth hy hab.1) hab.1
  have h2 := card_eq hy a
  omega

/-- The search at 17 and the check of its list give `PrescribedAt17`. -/
theorem prescribedAt17_of {L : List Case} (h : Search17 L) (h' : PrescribedOn L) : PrescribedAt17 := by
  intro W _ y p C hm m hm0 hmp
  obtain ⟨g, hg, l, hl, hP⟩ := h W y p C hm
  obtain ⟨S, hs, m1, m2⟩ := h' g hg _ p hP m hm0 hmp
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
  refine ⟨{w | q.symm w ∈ S}, ⟨fun a _ => hm.active a, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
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
  · intro a ha
    rw [hq a]; exact m1 _ ha
  · intro b d hbd hb hd k hk h1 h2
    rw [hq b] at h1; rw [hq d] at h2
    exact m2 _ _ (hsp hbd) hb hd k hk h1 h2

/-- **A forced one needs at least 23 rays**, with exactly what the programs find as hypotheses: the searches at 15, 16
and 17 active rays and the prescriptions on the list of the last. -/
theorem oneNeeds_23_of_searches (h : Enumeration) (h16 : OnlyOne16) {L : List Case} (h17 : Search17 L)
    (hL : PrescribedOn L) : OneNeeds 23 := oneNeeds_23 h h16 (prescribedAt17_of h17 hL)

end ForcedOne
