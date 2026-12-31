import LinearRelations.Pairs
import ThreeOnAPlane.Integer

/-! # At least ten, and at most thirty rays: at least fourteen rays in a component (049h, section 3) -/

open scoped InnerProductSpace
open TriangleRules SevenApart OneCut

namespace LinearRelations

variable {V : Type} {x : V → E} {S C : Set V} {m h : V → V}

/-- The three searches give the rule on forced zeros. -/
theorem forcedZeroRule_of_searches (hs : ThreeOnAPlane.Searches) : ForcedZeroRule := fun Y _ y v hy hf =>
  ⟨SeventeenActive.zeroNeeds_twenty hs.1 hs.2.1 Y y v hy hf, fun h20 => (ThreeOnAPlane.forced_no_base hs hy h20.le hf).1⟩

/-- A colouring of a set `Q` of rays outside `C` that contains all bases outside `C`. -/
theorem rest_of {Q : V → Prop} (hQ : ∀ v, Q v → v ∉ C)
    (ext : ∀ p q r, (orthGraph x).Adj p q → (orthGraph x).Adj p r → (orthGraph x).Adj q r → p ∉ C → q ∉ C → r ∉ C → Q p ∧ Q q ∧ Q r)
    {c : Set {v // Q v}} (hc : BowTies.IsColouring (fun w : {v // Q v} => x w.1) Set.univ c) :
    Rest x C {v | ∃ h : Q v, (⟨v, h⟩ : {v // Q v}) ∈ c} where
  sub := fun v ⟨h, _⟩ => hQ v h
  indep := fun v ⟨h, hv⟩ w ⟨h', hw⟩ a => hc.not_orth _ hv _ hw (fun e => a.ne (congrArg Subtype.val e)) a.2
  hits := fun p q r pq pr qr hp hq hr => by
    obtain ⟨h1, h2, h3⟩ := ext p q r pq pr qr hp hq hr
    obtain ⟨i, hi⟩ := hc.meets ![⟨p, h1⟩, ⟨q, h2⟩, ⟨r, h3⟩] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact pq.2
        | exact pr.2
        | exact qr.2
        | exact pq.symm.2
        | exact pr.symm.2
        | exact qr.symm.2) fun _ => trivial
    fin_cases i
    exacts [Or.inl ⟨h1, hi⟩, Or.inr (Or.inl ⟨h2, hi⟩), Or.inr (Or.inr ⟨h3, hi⟩)]

theorem isRays_sub (hx : IsKS x) (Q : V → Prop) : BowTies.IsRays (fun w : {v // Q v} => x w.1) :=
  ⟨fun _ => hx.ne_zero _, fun _ _ hvw r => hx.not_parallel _ _ (fun e => hvw (Subtype.ext e)) r⟩

section
variable [Fintype V] (hx : RayCritical x) (hM : MeetsBases x S) (P : Pairing x S m h) (hC : Piece x S C)
include hx hM P hC

open Classical in
/-- If one normal is 1, the pairs whose normal is 0 are among the others. -/
theorem five_of_one {c : Set V} (hc : Rest x C c) (D : Finset V) (hD : ∀ v, v ∈ D ↔ v ∈ C) {v : V} (hv : v ∈ C) (h1 : h v ∈ c) :
    6 ≤ (D.image P.base).card := by
  have h5 := five_zero hx hM P hC hc (D.filter fun w => h w ∉ c) (fun w => by rw [Finset.mem_filter, hD])
  have hs : (D.filter fun w => h w ∉ c).image P.base ⊆ (D.image P.base).erase (P.base v) := by
    intro t ht
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨hw, hn⟩ := Finset.mem_filter.1 hw
    refine Finset.mem_erase.2 ⟨fun e => hn ?_, Finset.mem_image_of_mem _ hw⟩
    rcases P.base_eq (hC.sub v hv) (hC.sub w ((hD w).1 hw)) e with rfl | rfl
    · exact h1
    · rw [P.hm (hC.sub v hv)]; exact h1
  have h6 := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ ((hD v).2 hv))] at h6
  omega

/-- Two different normals (in fact three that span the space). -/
theorem two_normals : ∃ v ∈ C, ∃ w ∈ C, h v ≠ h w := by
  obtain ⟨v, hv⟩ := hC.nonempty
  obtain ⟨d, d0, hd⟩ : ∃ d : E, d ≠ 0 ∧ ⟪d, x (h v)⟫_ℝ = 0 := ⟨x v, hx.ks.ne_zero v, (P.vh v (hC.sub v hv)).2⟩
  obtain ⟨w, hw, h'⟩ := normals_span hx hM P hC d0
  exact ⟨v, hv, w, hw, fun e => h' (e ▸ hd)⟩

open Classical in
/-- **Five pairs are impossible** if the other rays are at most twenty. -/
theorem not_five (hR : ForcedZeroRule) (D : Finset V) (hD : ∀ v, v ∈ D ↔ v ∈ C) (hn : Fintype.card V ≤ D.card + 20) :
    (D.image P.base).card ≠ 5 := by
  intro h5
  have zero : ∀ c, Rest x C c → ∀ v ∈ C, h v ∉ c := fun c hc v hv h1 => by
    have := five_of_one hx hM P hC hc D hD hv h1; omega
  have cardR : Fintype.card {v // v ∉ C} = Fintype.card V - D.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_of_subtype D hD]
  obtain ⟨v, hv, w, hw, hne⟩ := two_normals hx hM P hC
  have hvR : h v ∉ C := fun h' => hC.sub _ h' (P.hS v (hC.sub v hv))
  have hwR : h w ∉ C := fun h' => hC.sub _ h' (P.hS w (hC.sub w hw))
  obtain ⟨g1, g2⟩ := hR {v // v ∉ C} (fun w => x w.1) ⟨h v, hvR⟩ (isRays_sub hx.ks _) (fun c hc hm =>
    zero _ (rest_of (fun _ h => h) (fun p q r _ _ _ hp hq hr => ⟨hp, hq, hr⟩) hc) v hv ⟨hvR, hm⟩)
  have h20 : Fintype.card {v // v ∉ C} = 20 := by omega
  -- `h v` lies in no base of the other rays, so it can be left out
  have nb := g2 h20
  have ext : ∀ p q r, (orthGraph x).Adj p q → (orthGraph x).Adj p r → (orthGraph x).Adj q r → p ∉ C → q ∉ C → r ∉ C →
      (p ∉ C ∧ p ≠ h v) ∧ (q ∉ C ∧ q ≠ h v) ∧ r ∉ C ∧ r ≠ h v := by
    intro p q r pq pr qr hp hq hr
    refine ⟨⟨hp, ?_⟩, ⟨hq, ?_⟩, hr, ?_⟩ <;> rintro rfl
    · exact nb ⟨q, hq⟩ ⟨r, hr⟩ pq.2 pr.2 qr.2
    · exact nb ⟨p, hp⟩ ⟨r, hr⟩ pq.symm.2 qr.2 pr.2
    · exact nb ⟨p, hp⟩ ⟨q, hq⟩ pr.symm.2 qr.symm.2 pq.2
  obtain ⟨g3, -⟩ := hR {u // u ∉ C ∧ u ≠ h v} (fun w => x w.1) ⟨h w, hwR, hne.symm⟩ (isRays_sub hx.ks _) (fun c hc hm =>
    zero _ (rest_of (fun _ h => h.1) ext hc) w hw ⟨⟨hwR, hne.symm⟩, hm⟩)
  have lt : Fintype.card {u // u ∉ C ∧ u ≠ h v} < Fintype.card {v // v ∉ C} :=
    Fintype.card_lt_of_injective_of_notMem (fun u : {u // u ∉ C ∧ u ≠ h v} => (⟨u.1, u.2.1⟩ : {v // v ∉ C}))
      (fun a b e => Subtype.ext (congrArg (fun z : {v // v ∉ C} => z.1) e)) (b := ⟨h v, hvR⟩) (by
        rintro ⟨u, hu⟩; exact u.2.2 (congrArg Subtype.val hu))
  omega

open Classical in
/-- **Six pairs are impossible** if the other rays are at most nineteen (eighteen in the text). -/
theorem not_six (hR : ForcedZeroRule) (D : Finset V) (hD : ∀ v, v ∈ D ↔ v ∈ C) (hn : Fintype.card V ≤ D.card + 19) :
    (D.image P.base).card ≠ 6 := by
  intro h6
  have cardR : Fintype.card {v // v ∉ C} = Fintype.card V - D.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_of_subtype D hD]
  -- every normal is 1 in some colouring, so the other five pairs cannot be served
  have five : ∀ v ∈ C, ∀ T : Set V, T ⊆ C → (∀ a ∈ T, ∀ b ∈ T, ¬(orthGraph x).Adj a b) →
      ¬∀ w ∈ C, P.base w ≠ P.base v → w ∈ T ∨ m w ∈ T := by
    intro v hv T hT iT hit
    have hvR : h v ∉ C := fun h' => hC.sub _ h' (P.hS v (hC.sub v hv))
    obtain ⟨c, hc, h1⟩ : ∃ c, Rest x C c ∧ h v ∈ c := by
      by_contra hcon
      push Not at hcon
      have := (hR {v // v ∉ C} (fun w => x w.1) ⟨h v, hvR⟩ (isRays_sub hx.ks _) (fun c hc hm =>
        hcon _ (rest_of (fun _ h => h) (fun p q r _ _ _ hp hq hr => ⟨hp, hq, hr⟩) hc) ⟨hvR, hm⟩)).1
      omega
    refine no_selection hx hM P hC hc hT iT fun w hw hn => hit w hw fun e => hn ?_
    rcases P.base_eq (hC.sub v hv) (hC.sub w hw) e with rfl | rfl
    · exact h1
    · rw [P.hm (hC.sub v hv)]; exact h1
  have mC : ∀ v ∈ C, m v ∈ C := fun v hv => hC.closed v hv _ (P.mS v (hC.sub v hv)) (P.vm v (hC.sub v hv))
  -- at least two neighbours in other pairs
  have two : ∀ a ∈ C, ∀ b, ∃ w ∈ C, (orthGraph x).Adj a w ∧ w ≠ m a ∧ w ≠ b := by
    intro a ha b
    by_contra hcon
    push Not at hcon
    obtain ⟨v, hv, hva, hvb⟩ : ∃ v ∈ C, P.base v ≠ P.base a ∧ (b ∈ C → P.base b = P.base a ∨ P.base b = P.base v) := by
      by_cases hb : b ∈ C ∧ P.base b ≠ P.base a
      · exact ⟨b, hb.1, hb.2, fun _ => Or.inr rfl⟩
      · obtain ⟨t, ht, hta⟩ := Finset.exists_mem_ne (show 1 < (D.image P.base).card by omega) (P.base a)
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
        exact ⟨v, (hD v).1 hv, hta, fun h' => Or.inl (by by_contra h''; exact hb ⟨h', h''⟩)⟩
    obtain ⟨T, t1, t2, t3⟩ := serve hx P hC (D.filter fun w => P.base w ≠ P.base a ∧ P.base w ≠ P.base v)
      (fun w hw => (hD w).1 (Finset.mem_filter.1 hw).1) (by
        have hs : (D.filter fun w => P.base w ≠ P.base a ∧ P.base w ≠ P.base v).image P.base ⊆
            ((D.image P.base).erase (P.base a)).erase (P.base v) := by
          intro t ht
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ht
          obtain ⟨hw, h1, h2⟩ := Finset.mem_filter.1 hw
          exact Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_image_of_mem _ hw⟩⟩
        have := Finset.card_le_card hs
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hva, Finset.mem_image_of_mem _ ((hD v).2 hv)⟩),
          Finset.card_erase_of_mem (Finset.mem_image_of_mem _ ((hD a).2 ha)), h6] at this
        exact this)
    have t1' : ∀ w ∈ T, w ∈ C ∧ P.base w ≠ P.base a ∧ P.base w ≠ P.base v := fun w hw => by
      obtain ⟨h1, h2⟩ := t1 w hw
      obtain ⟨u, hu, e⟩ := Finset.mem_image.1 h2
      rw [← e]; exact ⟨h1, (Finset.mem_filter.1 hu).2⟩
    have na : ∀ w ∈ T, ¬(orthGraph x).Adj a w := fun w hw e => by
      obtain ⟨h1, h2, h3⟩ := t1' w hw
      by_cases hwm : w = m a
      · exact h2 (by rw [hwm, P.base_m (hC.sub a ha)])
      · have := hcon w h1 e hwm
        subst this
        exact (hvb h1).elim h2 h3
    refine five v hv (insert a T) (Set.insert_subset ha fun w hw => (t1 w hw).1) ?_ ?_
    · rintro p (rfl | hp) q (rfl | hq)
      · exact (orthGraph x).loopless.irrefl _
      · exact na q hq
      · exact fun e => na p hp e.symm
      · exact t2 p hp q hq
    · intro w hw hwv
      by_cases hwa : P.base w = P.base a
      · rcases P.base_eq (hC.sub a ha) (hC.sub w hw) hwa with rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl (P.mm (hC.sub a ha)))
      · exact (t3 w (Finset.mem_filter.2 ⟨(hD w).2 hw, hwa, hwv⟩)).imp Or.inr Or.inr
  -- the graph on the twelve rays
  let G : SimpleGraph {v // v ∈ C} := (orthGraph x).comap Subtype.val
  have adj : ∀ a b : {v // v ∈ C}, G.Adj a b ↔ (orthGraph x).Adj a.1 b.1 := fun _ _ => Iff.rfl
  have c12 : Fintype.card {v // v ∈ C} = 12 := by
    rw [Fintype.card_of_subtype D hD, card_pairs P hC D hD, h6]
  obtain ⟨s, s5, hs⟩ := five_independent (G := G) c12
    (fun a b c d hac hbd h1 h2 h3 h4 => noSquare (cut_rays hx.ks) a.1 b.1 c.1 d.1 (fun e => hac (Subtype.ext e))
      (fun e => hbd (Subtype.ext e)) h1 h2 h3 h4)
    (fun a b c h1 h2 h3 => by
      rcases hM a.1 b.1 c.1 h1 h3.symm h2 with h' | h' | h'
      exacts [hC.sub _ a.2 h', hC.sub _ b.2 h', hC.sub _ c.2 h'])
    (fun a => by
      obtain ⟨p, hp, p1, p2, -⟩ := two a.1 a.2 a.1
      obtain ⟨q, hq, q1, q2, q3⟩ := two a.1 a.2 p
      refine ⟨{⟨m a.1, mC _ a.2⟩, ⟨p, hp⟩, ⟨q, hq⟩}, ?_, ?_⟩
      · rw [Finset.card_eq_three]
        exact ⟨_, _, _, fun e => p2 (congrArg Subtype.val e).symm, fun e => q2 (congrArg Subtype.val e).symm,
          fun e => q3 (congrArg Subtype.val e).symm, rfl⟩
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        exacts [P.vm _ (hC.sub _ a.2), p1, q1])
  have inj : Set.InjOn (fun v : {v // v ∈ C} => P.base v.1) s := fun v hv w hw e => by
    rcases P.base_eq (hC.sub w.1 w.2) (hC.sub v.1 v.2) e with e | e
    · exact Subtype.ext e
    · exact absurd (show G.Adj w v by rw [adj, e]; exact P.vm _ (hC.sub _ w.2)) (hs w hw v hv)
  have sub : s.image (fun v => P.base v.1) ⊆ D.image P.base := fun t ht => by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.mem_image_of_mem _ ((hD _).2 v.2)
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (show (D.image P.base \ s.image fun v => P.base v.1).card = 1 by
    rw [Finset.card_sdiff_of_subset sub, Finset.card_image_of_injOn inj, h6, s5])
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 (ht ▸ Finset.mem_singleton_self t)).1
  refine five v ((hD v).1 hv) {w | ∃ h : w ∈ C, (⟨w, h⟩ : {v // v ∈ C}) ∈ s} (fun w ⟨h, _⟩ => h)
    (fun a ⟨h, ha⟩ b ⟨h', hb⟩ e => hs _ ha _ hb e) fun w hw hne => ?_
  have : P.base w ∈ s.image fun v => P.base v.1 := by
    by_contra hn
    have := Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem P.base ((hD w).2 hw), hn⟩
    rw [ht, Finset.mem_singleton] at this
    exact hne this
  obtain ⟨u, hu, e⟩ := Finset.mem_image.1 this
  rcases P.base_eq (hC.sub w hw) (hC.sub u.1 u.2) e with e | e
  · exact Or.inl ⟨hw, by rw [show (⟨w, hw⟩ : {v // v ∈ C}) = u from Subtype.ext e.symm]; exact hu⟩
  · exact Or.inr ⟨mC w hw, by rw [show (⟨m w, mC w hw⟩ : {v // v ∈ C}) = u from Subtype.ext e.symm]; exact hu⟩

end

/-! ### The component bound -/

variable [Fintype V]

/-- **At least ten rays**, an even number, in every component outside `S`; no hypothesis on the number of rays. -/
theorem piece_ten (hx : RayCritical x) (hM : MeetsBases x S) (hO : OneInside x S) (hC : Piece x S C) :
    10 ≤ C.ncard ∧ Even C.ncard := by
  classical
  obtain ⟨m, h, P⟩ := exists_pairing hx hM hO
  obtain ⟨c, hc⟩ := exists_rest hx hC.nonempty
  have hD : ∀ v, v ∈ C.toFinset ↔ v ∈ C := fun v => Set.mem_toFinset
  have h1 := card_pairs P hC C.toFinset hD
  have h2 := five_zero hx hM P hC hc (C.toFinset.filter fun v => h v ∉ c) fun v => by rw [Finset.mem_filter, hD]
  have h3 := Finset.card_le_card (Finset.image_subset_image (f := P.base)
    (Finset.filter_subset (fun v => h v ∉ c) C.toFinset))
  rw [Set.ncard_eq_toFinset_card']
  exact ⟨by omega, by rw [h1]; exact even_two_mul _⟩

/-- **At least fourteen rays** if there are at most thirty in all. -/
theorem piece_fourteen (hR : ForcedZeroRule) (hx : RayCritical x) (hM : MeetsBases x S) (hO : OneInside x S) (hC : Piece x S C)
    (hn : Fintype.card V ≤ 30) : 14 ≤ C.ncard := by
  classical
  obtain ⟨m, h, P⟩ := exists_pairing hx hM hO
  have hD : ∀ v, v ∈ C.toFinset ↔ v ∈ C := fun v => Set.mem_toFinset
  have h0 := (piece_ten hx hM hO hC).1
  have h1 := card_pairs P hC C.toFinset hD
  rw [Set.ncard_eq_toFinset_card'] at h0 ⊢
  by_contra hlt
  have h5 := fun g => not_five hx hM P hC hR C.toFinset hD g
  have h6 := fun g => not_six hx hM P hC hR C.toFinset hD g
  have : (C.toFinset.image P.base).card = 5 ∨ (C.toFinset.image P.base).card = 6 := by omega
  rcases this with g | g
  · exact h5 (by omega) g
  · exact h6 (by omega) g

/-- With at most thirty-one rays a component has 10 or at least 14 rays (not in the text). -/
theorem piece_ne_twelve (hR : ForcedZeroRule) (hx : RayCritical x) (hM : MeetsBases x S) (hO : OneInside x S) (hC : Piece x S C)
    (hn : Fintype.card V ≤ 31) : C.ncard ≠ 12 := by
  classical
  obtain ⟨m, h, P⟩ := exists_pairing hx hM hO
  have hD : ∀ v, v ∈ C.toFinset ↔ v ∈ C := fun v => Set.mem_toFinset
  have h1 := card_pairs P hC C.toFinset hD
  rw [Set.ncard_eq_toFinset_card']
  exact fun e => not_six hx hM P hC hR C.toFinset hD (by omega) (by omega)

/-- **The normals span the space**: for every direction `d` some ray of the component has a neighbour in `S` that is not at a
right angle to `d`. -/
theorem piece_normals_span (hx : RayCritical x) (hM : MeetsBases x S) (hO : OneInside x S) (hC : Piece x S C) {d : E}
    (hd : d ≠ 0) : ∃ v ∈ C, ∃ s ∈ S, (orthGraph x).Adj v s ∧ ⟪d, x s⟫_ℝ ≠ 0 := by
  obtain ⟨m, h, P⟩ := exists_pairing hx hM hO
  obtain ⟨v, hv, h'⟩ := normals_span hx hM P hC hd
  exact ⟨v, hv, h v, P.hS v (hC.sub v hv), P.vh v (hC.sub v hv), h'⟩

/-- At least three rays in `S` if there are rays outside. -/
theorem three_inside (hx : RayCritical x) (hM : MeetsBases x S) (hO : OneInside x S) (hC : Piece x S C) : 3 ≤ S.ncard := by
  classical
  obtain ⟨v, hv⟩ := hC.nonempty
  obtain ⟨_, -, s, hs, -, -⟩ := piece_normals_span hx hM hO hC (hx.ks.ne_zero v)
  obtain ⟨n, kn, hn⟩ : ∃ n : E, n ≠ 0 ∧ ⟪n, x s⟫_ℝ = 0 := by
    obtain ⟨a, b, h1, -, -⟩ := (Critical.in_triangle ⟨hx.ks.uncol, hx.needed⟩ s)
    exact ⟨x a, hx.ks.ne_zero a, by rw [real_inner_comm]; exact h1.2⟩
  obtain ⟨_, -, t, ht, -, h2⟩ := piece_normals_span hx hM hO hC kn
  have st : s ≠ t := by rintro rfl; exact h2 hn
  obtain ⟨n', kn', e1, e2⟩ : ∃ n : E, n ≠ 0 ∧ ⟪n, x s⟫_ℝ = 0 ∧ ⟪n, x t⟫_ℝ = 0 := by
    have fr : Module.finrank ℝ (Submodule.span ℝ {x s, x t}) ≤ 2 := by
      have := finrank_span_finset_le_card (R := ℝ) ({x s, x t} : Finset E)
      simp only [Finset.coe_insert, Finset.coe_singleton] at this
      exact this.trans Finset.card_le_two
    have : (Submodule.span ℝ {x s, x t})ᗮ ≠ ⊥ := fun h => by
      have := Submodule.finrank_add_finrank_orthogonal (𝕜 := ℝ) (Submodule.span ℝ {x s, x t})
      rw [h, finrank_bot, finrank_euclideanSpace_fin] at this
      omega
    obtain ⟨n, hn, n0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    rw [Submodule.mem_orthogonal'] at hn
    exact ⟨n, n0, hn _ (Submodule.subset_span (by simp)), hn _ (Submodule.subset_span (by simp))⟩
  obtain ⟨_, -, r, hr, -, h3⟩ := piece_normals_span hx hM hO hC kn'
  have rs : s ≠ r := by rintro rfl; exact h3 e1
  have rt : t ≠ r := by rintro rfl; exact h3 e2
  have := Set.ncard_le_ncard (show (({s, t, r} : Finset V) : Set V) ⊆ S by
    intro z hz; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> assumption) (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_eq_three.2 ⟨s, t, r, st, rs, rt, rfl⟩] at this
  exact this

/-- **At most one component** if there are at most thirty rays in all. -/
theorem one_component (hR : ForcedZeroRule) (hx : RayCritical x) (hM : MeetsBases x S) (hO : OneInside x S)
    (hn : Fintype.card V ≤ 30) : ((orthGraph x).induce Sᶜ).Preconnected := by
  classical
  rintro ⟨v, hv⟩ ⟨w, hw⟩
  by_contra hr
  have p1 := piece_component (x := x) hv
  have p2 := piece_component (x := x) hw
  have h1 := piece_fourteen hR hx hM hO p1 hn
  have h2 := piece_fourteen hR hx hM hO p2 hn
  have h3 := three_inside hx hM hO p1
  have d1 : Disjoint (component x S v) (component x S w) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, hz, r1⟩ ⟨_, _, r2⟩
    exact hr (r1.trans r2.symm)
  have d2 : Disjoint (component x S v ∪ component x S w) S := by
    rw [Set.disjoint_left]
    rintro z (hz | hz) hs
    exacts [p1.sub z hz hs, p2.sub z hz hs]
  have := Set.ncard_le_ncard (Set.subset_univ (component x S v ∪ component x S w ∪ S)) (Set.toFinite _)
  rw [Set.ncard_union_eq d2 (Set.toFinite _) (Set.toFinite _), Set.ncard_union_eq d1 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_univ, Nat.card_eq_fintype_card] at this
  omega

/-- **Nothing outside** if at most thirteen rays are outside. -/
theorem nothing_outside (hR : ForcedZeroRule) (hx : RayCritical x) (hM : MeetsBases x S) (hO : OneInside x S)
    (hn : Fintype.card V ≤ 30) (hS : Fintype.card V ≤ S.ncard + 13) (v : V) : v ∈ S := by
  classical
  by_contra hv
  have p := piece_component (x := x) hv
  have h1 := piece_fourteen hR hx hM hO p hn
  have d : Disjoint (component x S v) S := Set.disjoint_left.2 p.sub
  have := Set.ncard_le_ncard (Set.subset_univ (component x S v ∪ S)) (Set.toFinite _)
  rw [Set.ncard_union_eq d (Set.toFinite _) (Set.toFinite _), Set.ncard_univ, Nat.card_eq_fintype_card] at this
  omega

end LinearRelations
