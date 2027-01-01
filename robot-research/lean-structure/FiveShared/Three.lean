import FiveShared.Bare

/-! # At most three marks (057zzbj, section 1; 054d, sections 1 and 2) and the four marks -/

open TriangleRules BowTies BalancedCuts

namespace FiveShared

variable {V : Type} [DecidableEq V] {x : V → E} {A B S F : Finset V} {c d : Set V} {v : V}

/-- The marks are not in one plane: 053 gives zeros on both sides. -/
theorem noPlane_of (I : Inputs) (hx : IsRays x) (hA : A.card ≤ 18) (hB : B.card ≤ 18) (FA : F ⊆ A) (FB : F ⊆ B) (dis : ∀ W ∈ typ x A F, W ∉ typ x B F) : ¬∃ n, n ≠ 0 ∧ ∀ v ∈ F, inner ℝ n (x v) = 0 := by
  rintro ⟨n, hn, k⟩
  have key : ∀ S : Finset V, S.card ≤ 18 → F ⊆ S → ∅ ∈ typ x S F := fun S hS hF => by
    obtain ⟨c, h1, h2⟩ := ThreeOnAPlane.eighteen I.searches (isRays_only hx S) (by rwa [Fintype.card_coe]) hn
    refine empty_typ (col_image h1) ?_
    rintro w hw ⟨u, hu, rfl⟩
    exact h2 u (k _ hw) hu
  exact dis _ (key A hA FA) (key B hB FB)

/-- **No three of four marks are a base.** -/
theorem noBase_of (I : Inputs) (hx : IsRays x) (hA : A.card ≤ 18) (hB : B.card ≤ 18) (FA : F ⊆ A) (FB : F ⊆ B) (dis : ∀ W ∈ typ x A F, W ∉ typ x B F) (h4 : F.card = 4) : ∀ p ∈ F, ∀ q ∈ F, ∀ r ∈ F, ¬Base x p q r := by
  intro p hp q hq r hr T
  have pq := hx.ne_of_orth T.1
  have pr := hx.ne_of_orth T.2.1
  have qr := hx.ne_of_orth T.2.2
  have c3 : ({p, q, r} : Finset V).card = 3 := Finset.card_eq_three.2 ⟨p, q, r, pq, pr, qr, rfl⟩
  have sub : ({p, q, r} : Finset V) ⊆ F := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption
  obtain ⟨s, hs⟩ := Finset.card_eq_one.1 (by rw [Finset.card_sdiff_of_subset sub]; omega : (F \ {p, q, r}).card = 1)
  have sF : s ∈ F := (Finset.mem_sdiff.1 (hs.symm ▸ Finset.mem_singleton_self s)).1
  have other : ∀ u ∈ F, u = p ∨ u = q ∨ u = r ∨ u = s := fun u hu => by
    by_cases k : u ∈ ({p, q, r} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at k; tauto
    · have := Finset.mem_sdiff.2 ⟨hu, k⟩
      rw [hs, Finset.mem_singleton] at this; tauto
  have key : ∀ S : Finset V, S.card ≤ 18 → F ⊆ S → ∀ z ∈ F, ∃ y, (y = p ∨ y = q ∨ y = r) ∧ y ≠ z ∧ {y} ∈ typ x S F := fun S hS hF z hz => by
    obtain ⟨c, hc, k1, k2⟩ := two_zero (zero20 I.searches) (zeros20 I.searches) hx (hS.trans (by norm_num)) (hF sF) (hF hz)
    have mk : ∀ y ∈ F, y ∈ c → (∀ u, u = p ∨ u = q ∨ u = r → u ≠ y → Orth x y u) → {y} ∈ typ x S F := fun y hy yc o => single_typ hy hc yc fun u hu n k => by
      rcases other u hu with e | e | e | e
      · exact BalancedCuts.apart hx hc yc k (o u (Or.inl e) n)
      · exact BalancedCuts.apart hx hc yc k (o u (Or.inr (Or.inl e)) n)
      · exact BalancedCuts.apart hx hc yc k (o u (Or.inr (Or.inr e)) n)
      · exact k1 (e ▸ k)
    rcases meet hc (hF hp) (hF hq) (hF hr) T with yc | yc | yc
    · refine ⟨p, Or.inl rfl, fun e => k2 (e ▸ yc), mk p hp yc ?_⟩
      rintro u (rfl | rfl | rfl) n; exacts [absurd rfl n, T.1, T.2.1]
    · refine ⟨q, Or.inr (Or.inl rfl), fun e => k2 (e ▸ yc), mk q hq yc ?_⟩
      rintro u (rfl | rfl | rfl) n; exacts [orth_symm T.1, absurd rfl n, T.2.2]
    · refine ⟨r, Or.inr (Or.inr rfl), fun e => k2 (e ▸ yc), mk r hr yc ?_⟩
      rintro u (rfl | rfl | rfl) n; exacts [orth_symm T.2.1, orth_symm T.2.2, absurd rfl n]
  have a := key A hA FA
  have b := key B hB FB
  have split : ∀ S : Finset V, (∀ z ∈ F, ∃ y, (y = p ∨ y = q ∨ y = r) ∧ y ≠ z ∧ {y} ∈ typ x S F) →
      ({q} ∈ typ x S F ∨ {r} ∈ typ x S F) ∧ ({p} ∈ typ x S F ∨ {r} ∈ typ x S F) ∧ ({p} ∈ typ x S F ∨ {q} ∈ typ x S F) := fun S k => by
    obtain ⟨y1, e1, n1, t1⟩ := k p hp
    obtain ⟨y2, e2, n2, t2⟩ := k q hq
    obtain ⟨y3, e3, n3, t3⟩ := k r hr
    refine ⟨?_, ?_, ?_⟩
    · rcases e1 with rfl | rfl | rfl; exacts [absurd rfl n1, Or.inl t1, Or.inr t1]
    · rcases e2 with rfl | rfl | rfl; exacts [Or.inl t2, absurd rfl n2, Or.inr t2]
    · rcases e3 with rfl | rfl | rfl; exacts [Or.inl t3, Or.inr t3, absurd rfl n3]
  have a := split A a
  have b := split B b
  have dp := dis {p}
  have dq := dis {q}
  have dr := dis {r}
  tauto

theorem marks_left (A B : Finset V) : ∀ v ∈ A, v ∉ A ∩ B → v ∉ B := fun _ h k l => k (Finset.mem_inter.2 ⟨h, l⟩)

theorem Least.covered (h : Least x A B) : ∀ v ∈ A, v ∉ B → Covered x A v := fun v hv n =>
  (covered_of h.rays h.apart (h.both v (Finset.mem_union_left _ hv))).elim (fun k => k.2) fun k => absurd k.1 n

/-- **One side**, for four marks `F` among the common rays that determine the others: all that sections 1 to 3 say. -/
theorem side_on (I : Inputs) (hx : IsRays x) (hA : A.card ≤ 18) (hB : B.card ≤ 18) (FA : F ⊆ A) (FB : F ⊆ B) (h4 : F.card = 4) (dis : ∀ W ∈ typ x A F, W ∉ typ x B F) (hcov : ∀ v ∈ A, v ∉ F → Covered x A v)
    (hne : ∀ m ∈ F, (nbs x A F m).Nonempty) (hdeg : ∀ v ∈ A, v ∉ F → ¬∃ a b, ∀ w ∈ A, Orth x v w → w = a ∨ w = b) (del : ∀ v ∈ A, v ∉ F → Agree x (A.erase v) B) : Side x A B F := by
  refine ⟨hcov, neighbours_of hx hcov hne hdeg, ?_, hits_of hx FA hcov dis, several_of I hx hA FA hB FB h4 dis⟩
  refine tests_of I hx hB FB h4.le dis fun v hv n => ?_
  obtain ⟨c, d, hc, hd, e⟩ := del v hv n
  refine ⟨word F d, ⟨word_sub, c, hc, fun w hw => ?_⟩, word_typ hd⟩
  rw [mem_word, e w (Finset.mem_erase.2 ⟨fun e => n (e ▸ hw), FA hw⟩) (FB hw)]
  exact ⟨fun k => ⟨hw, k⟩, fun k => k.2⟩

theorem degree_side (hx : IsRays x) (h : ¬Agree x A B) (vA : v ∈ A) (vB : v ∉ B) (k : Agree x (A.erase v) (B.erase v)) : ¬∃ a b, ∀ w ∈ A, Orth x v w → w = a ∨ w = b := by
  rintro ⟨a, b, l⟩
  exact degree_of hx h k ⟨a, b, fun w hw => l w (hw.2.elim (fun q => q.2) fun q => absurd q.1 vB) hw.1⟩

/-- **One side of a least pair with four marks.** -/
theorem side_of (I : Inputs) (h : Least x A B) (f : Fits A B) (h4 : (A ∩ B).card = 4) : Side x A B (A ∩ B) := by
  refine side_on I h.rays f.left f.right Finset.inter_subset_left Finset.inter_subset_right h4 (fun W k => typ_disj h.apart k) (fun v hv n => h.covered v hv (marks_left A B v hv n)) (fun m hm => ?_)
    (fun v hv n => degree_side h.rays h.apart hv (marks_left A B v hv n) (h.both v (Finset.mem_union_left _ hv))) fun v hv _ => h.left v hv
  obtain ⟨mA, mB⟩ := Finset.mem_inter.1 hm
  exact unmarked_of h.rays h.apart mA mB (h.left m mA)

/-- **Sections 1 to 3 together**: a least pair with four marks is in the list of the program. -/
theorem fourListed (I : Inputs) (h : Least x A B) (f : Fits A B) (h4 : (A ∩ B).card = 4) : FourListed x A B := by
  have sB := side_of I h.symm f.symm (by rwa [Finset.inter_comm])
  rw [Finset.inter_comm] at sB
  have dis := fun W (k : W ∈ typ x A (A ∩ B)) => typ_disj h.apart k
  refine ⟨h.rays, f, h4, h.apart, fun v hv => degree_of h.rays h.apart (h.both v hv), ?_, noPlane_of I h.rays f.left f.right Finset.inter_subset_left Finset.inter_subset_right dis, noBase_of I h.rays f.left f.right Finset.inter_subset_left Finset.inter_subset_right dis h4, side_of I h f h4, sB⟩
  refine Finset.disjoint_left.2 fun v ha hb => ?_
  have hF := Finset.mem_inter.1 (mem_bare.1 ha).1
  rcases covered_of h.rays h.apart (h.both v (Finset.mem_union_left _ hF.1)) with k | k
  exacts [(mem_bare.1 ha).2 k.2, (mem_bare.1 hb).2 k.2]

/-! ### Three marks -/

/-- **054d, sections 1 and 2, on two sides**: a least pair with three marks is, in one of the two orders, in the list of 054d. -/
theorem threeListed (I : Inputs) (h : Least x A B) (f : Fits A B) (h3 : (A ∩ B).card = 3) (h0 : ∅ ∉ typ x B (A ∩ B)) : ThreeListed x A B := by
  have hx := h.rays
  have sA : A ∩ B ⊆ A := Finset.inter_subset_left
  have sB : A ∩ B ⊆ B := Finset.inter_subset_right
  have h20 := zero20 I.searches
  have h00 := zeros20 I.searches
  have a19 : A.card ≤ 19 := f.left.trans (by norm_num)
  have b19 : B.card ≤ 19 := f.right.trans (by norm_num)
  have rest : ∀ v ∈ A ∩ B, ∃ p q, p ∈ A ∩ B ∧ q ∈ A ∩ B ∧ p ≠ v ∧ q ≠ v ∧ p ≠ q ∧ ∀ u ∈ A ∩ B, u = v ∨ u = p ∨ u = q := fun v hv => by
    obtain ⟨p, q, pq, e⟩ := Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem hv]; omega : ((A ∩ B).erase v).card = 2)
    have hp := Finset.mem_erase.1 (e.symm ▸ Finset.mem_insert_self p {q} : p ∈ (A ∩ B).erase v)
    have hq := Finset.mem_erase.1 (e.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q) : q ∈ (A ∩ B).erase v)
    refine ⟨p, q, hp.2, hq.2, hp.1, hq.1, pq, fun u hu => ?_⟩
    by_cases k : u = v
    · exact Or.inl k
    · have := Finset.mem_erase.2 ⟨k, hu⟩
      rw [e, Finset.mem_insert, Finset.mem_singleton] at this; exact Or.inr this
  have singles : ∀ v ∈ A ∩ B, {v} ∈ typ x B (A ∩ B) := fun v hv => by
    obtain ⟨p, q, hp, hq, -, -, -, o⟩ := rest v hv
    obtain ⟨d, hd, k1, k2⟩ := two_zero h20 h00 hx b19 (sB hp) (sB hq)
    have vd : v ∈ d := by
      by_contra vd
      exact h0 (empty_typ hd fun u hu k => by rcases o u hu with rfl | rfl | rfl; exacts [vd k, k1 k, k2 k])
    exact single_typ hv hd vd fun u hu n k => by rcases o u hu with rfl | rfl | rfl; exacts [n rfl, k1 k, k2 k]
  have none : ∀ v ∈ A ∩ B, {v} ∉ typ x A (A ∩ B) := fun v hv k => typ_disj h.apart k (singles v hv)
  refine ⟨hx, f, h3, h.apart, fun v hv => degree_of hx h.apart (h.both v hv), noPlane_of I hx f.left f.right sA sB fun W k => typ_disj h.apart k, fun p hp q hq o => ?_, h.covered, fun v hv => ?_, ?_, none, h0, singles, fun m hm c hc p hp q hq pm qm => ?_⟩
  · have pq := hx.ne_of_orth o
    obtain ⟨a, b, ha, hb, ap, bp, ab, e⟩ := rest p hp
    obtain ⟨r, hr, rp, rq, e⟩ : ∃ r ∈ A ∩ B, r ≠ p ∧ r ≠ q ∧ ∀ u ∈ A ∩ B, u = p ∨ u = q ∨ u = r := by
      rcases e q hq with k | rfl | rfl
      · exact absurd k.symm pq
      · exact ⟨b, hb, bp, ab.symm, e⟩
      · exact ⟨a, ha, ap, ab, fun u hu => (e u hu).imp id Or.symm⟩
    obtain ⟨c, hc, rc, k⟩ := one_of_two h20 h00 hx f.left (sA hp) (sA hq) (sA hr) o
    rcases k with k | k
    · exact none p hp (single_typ hp hc k fun u hu n l => by rcases e u hu with rfl | rfl | rfl; exacts [n rfl, BalancedCuts.apart hx hc k l o, rc l])
    · exact none q hq (single_typ hq hc k fun u hu n l => by rcases e u hu with rfl | rfl | rfl; exacts [BalancedCuts.apart hx hc l k o, n rfl, rc l])
  · by_cases vA : v ∈ A
    · by_contra n
      have hF := Finset.mem_inter.2 ⟨vA, hv⟩
      have := typ_clear hx (N := {v}) (fun u hu => (Finset.mem_singleton.1 hu) ▸ n) (singles v hF)
      rw [sdiff_self] at this
      exact h0 this
    · exact h.symm.covered v hv vA
  · by_contra k
    obtain ⟨m, hm, m', hm', mm⟩ := Finset.one_lt_card.1 (not_le.1 k)
    have mF := (mem_bare.1 hm).1
    have mF' := (mem_bare.1 hm').1
    obtain ⟨a, b, ha, hb, am, bm, ab, e⟩ := rest m mF
    obtain ⟨r, hr, rm, rm', e⟩ : ∃ r ∈ A ∩ B, r ≠ m ∧ r ≠ m' ∧ ∀ u ∈ A ∩ B, u = m ∨ u = m' ∨ u = r := by
      rcases e m' mF' with k | rfl | rfl
      · exact absurd k.symm mm
      · exact ⟨b, hb, bm, ab.symm, e⟩
      · exact ⟨a, ha, am, ab, fun u hu => (e u hu).imp id Or.symm⟩
    obtain ⟨c, hc, rc⟩ := one h20 hx a19 (sA hr)
    refine none r hr (single_typ hr (clear hx (N := {m, m'}) (fun u hu => ?_) hc) ⟨rc, by simp [rm, rm']⟩ fun u hu n k => ?_)
    · rw [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl; exacts [(mem_bare.1 hm).2, (mem_bare.1 hm').2]
    · rcases e u hu with rfl | rfl | rfl
      exacts [k.2 (by simp), k.2 (by simp), n rfl]
  · have hc' : IsColouring x A c := put0 hx hc fun a ha b hb T => absurd ⟨a, ha, b, hb, T⟩ (mem_bare.1 hm).2
    have mc := notMem_erase hc
    have key : ∀ p ∈ A ∩ B, ∀ q ∈ A ∩ B, p ≠ m → q ≠ m → p ∈ c → q ∈ c := fun p hp q hq pm qm pc => by
      by_contra qc
      refine none p hp (single_typ hp hc' pc fun u hu n k => ?_)
      obtain ⟨a, b, ha, hb, am, bm, ab, e⟩ := rest m (mem_bare.1 hm).1
      have ep := (e p hp).resolve_left pm
      have eq := (e q hq).resolve_left qm
      have eu := (e u hu).resolve_left fun k' => mc (k' ▸ k)
      have uq : u ≠ q := fun k' => qc (k' ▸ k)
      have pq : p ≠ q := fun k' => qc (k' ▸ pc)
      rcases ep with rfl | rfl <;> rcases eq with rfl | rfl <;> rcases eu with rfl | rfl <;> contradiction
    exact ⟨key p hp q hq pm qm, key q hq p hp qm pm⟩

/-! ### At most two marks, and the induction -/

/-- At most two marks: both are zero on both sides. -/
theorem two_marks (I : Inputs) (hx : IsRays x) (f : Fits A B) (h2 : (A ∩ B).card ≤ 2) : Agree x A B := by
  have h20 := zero20 I.searches
  have a19 : A.card ≤ 19 := f.left.trans (by norm_num)
  have b19 : B.card ≤ 19 := f.right.trans (by norm_num)
  rcases (A ∩ B).eq_empty_or_nonempty with e | ⟨p, hp⟩
  · obtain ⟨c, hc⟩ := some_col h20 hx a19
    obtain ⟨d, hd⟩ := some_col h20 hx b19
    exact ⟨c, d, hc, hd, fun v ha hb => absurd (e ▸ Finset.mem_inter.2 ⟨ha, hb⟩) (Finset.notMem_empty v)⟩
  · obtain ⟨q, hq, e⟩ : ∃ q ∈ A ∩ B, ∀ u ∈ A ∩ B, u = p ∨ u = q := by
      by_cases k : ∃ q ∈ A ∩ B, q ≠ p
      · obtain ⟨q, hq, n⟩ := k
        refine ⟨q, hq, fun u hu => ?_⟩
        by_contra m
        push Not at m
        have : ({u, p, q} : Finset V) ⊆ A ∩ B := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> assumption
        have := Finset.card_le_card this
        rw [Finset.card_eq_three.2 ⟨u, p, q, m.1, m.2, n.symm, rfl⟩] at this
        omega
      · push Not at k
        exact ⟨p, hp, fun u hu => Or.inl (k u hu)⟩
    obtain ⟨c, hc, c1, c2⟩ := two_zero h20 (zeros20 I.searches) hx a19 (Finset.mem_inter.1 hp).1 (Finset.mem_inter.1 hq).1
    obtain ⟨d, hd, d1, d2⟩ := two_zero h20 (zeros20 I.searches) hx b19 (Finset.mem_inter.1 hp).2 (Finset.mem_inter.1 hq).2
    refine ⟨c, d, hc, hd, fun v ha hb => ?_⟩
    rcases e v (Finset.mem_inter.2 ⟨ha, hb⟩) with rfl | rfl
    exacts [iff_of_false c1 d1, iff_of_false c2 d2]

theorem Fits.mono {A' B' : Finset V} (f : Fits A B) (ha : A' ⊆ A) (hb : B' ⊆ B) : Fits A' B' :=
  ⟨(Finset.card_le_card ha).trans f.left, (Finset.card_le_card hb).trans f.right, (Finset.card_le_card (Finset.union_subset_union ha hb)).trans f.both⟩

/-- A least pair with at most four marks is impossible. -/
theorem no_least (I : Inputs) (h : Least x A B) (f : Fits A B) (h4 : (A ∩ B).card ≤ 4) : False := by
  by_cases h2 : (A ∩ B).card ≤ 2
  · exact h.apart (two_marks I h.rays f h2)
  by_cases h3 : (A ∩ B).card = 3
  · by_cases h0 : ∅ ∈ typ x B (A ∩ B)
    · have : ∅ ∉ typ x A (A ∩ B) := fun k => typ_disj h.apart k h0
      exact I.threeMarks x B A (threeListed I h.symm f.symm (by rwa [Finset.inter_comm]) (by rwa [Finset.inter_comm]))
    · exact I.threeMarks x A B (threeListed I h f h3 h0)
  · exact I.fourMarks x A B (fourListed I h f (by omega))

theorem atMostFour (I : Inputs) : AtMostFour := by
  intro V _ x A B hx f h4
  induction hn : A.card + B.card using Nat.strong_induction_on generalizing A B with
  | _ n ih =>
    by_contra h
    have less : ∀ A' B' : Finset V, A' ⊆ A → B' ⊆ B → A'.card + B'.card < n → Agree x A' B' := fun A' B' ha hb l =>
      ih _ l A' B' (f.mono ha hb) ((Finset.card_le_card (Finset.inter_subset_inter ha hb)).trans h4) rfl
    have ea := fun v => Finset.erase_subset v A
    have eb := fun v => Finset.erase_subset v B
    refine no_least I ⟨hx, h, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩ f h4
    · refine less _ _ (ea v) (eb v) ?_
      have := Finset.card_le_card (ea v)
      have := Finset.card_le_card (eb v)
      rcases Finset.mem_union.1 hv with k | k
      · have := Finset.card_erase_lt_of_mem k; omega
      · have := Finset.card_erase_lt_of_mem k; omega
    · refine less _ _ (ea v) subset_rfl ?_
      have := Finset.card_erase_lt_of_mem hv; omega
    · refine less _ _ subset_rfl (eb v) ?_
      have := Finset.card_erase_lt_of_mem hv; omega

end FiveShared
