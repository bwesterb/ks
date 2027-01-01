import ExceptionalBases.Reduce

/-!
# Two exceptional bases in every small alternative completion (math-model 049zza, 049zzc)

READ THIS.  A family `X` of at most 31 rays without a colouring, other than that of Conway and Kochen, contains the thirteen Yu–Oh rays and at most fourteen rays outside the 25 rays `Z`.

* `twoExceptional` (049zza): at least two exceptional bases, all their rays rational.
* `supportedCentre`, `noCentre` (049zzc): if all exceptional bases pass through one supported position, there is a base outside the closure `Q`.

By hand here: the reduction, the padding, the contacts with the unknown base, the selection that is never made.  `Inputs` and `StarTest` name the results of other notes and the searches; they are not proved.
-/

open TriangleRules BowTies BalancedCuts

namespace ExceptionalBases

open Classical

variable {X X₀ W T t : Finset Ray} {v w : Ray}

/-- **Full mode** (sections 1 and 2): the padded family is in the list of the program. -/
theorem full_listed (I : Inputs) (D : Pad X X₀ W) (k : 10 ≤ (new X₀).card) (E : Exceptional X T) (un : ∀ t, Exceptional X t → t = T) (gen : ∀ v ∈ X₀, Closed X₀ v ∨ ∃ H, IsBasis H ∧ H ⊆ new X₀ ∧ H ≠ T ∧ v ∈ H) : FullListed W T := by
  have F := D.family
  -- `T` is the only exceptional base of the padded family
  obtain ⟨T', E'⟩ := I.one W F
  have eT : T' = T := un _ (D.down E')
  subst eT
  have bare := I.bare W F _ E' fun t ht => un t (D.down ht)
  have sub : T' ⊆ new W := fun v hv => mem_new.2 ⟨(E'.closed v hv).mem, E'.new v hv⟩
  have oth : ∀ t, IsBasis t → t ⊆ new W → t ≠ T' → ∀ v ∈ t, Supported W v := fun t h1 h2 h3 v hv => by
    by_contra n
    exact h3 (un t (D.exceptional h1 h2 hv n))
  have hS : ∀ v ∈ old W ∪ basesUnion W T', v ∉ T' := fun v hv vT => by
    rcases Finset.mem_union.1 hv with h | h
    · exact (mem_new.1 (sub vT)).2 (mem_old.1 h).2
    · obtain ⟨-, t, h1, h2, h3, h4⟩ := Finset.mem_filter.1 h
      exact bare v vT (oth t h1 h2 h3 v h4)
  have g : ∀ v ∈ W, Gen W (old W ∪ basesUnion W T') v := fun v hv => by
    by_cases z : v ∈ Z
    · exact .base (Finset.mem_union_left _ (mem_old.2 ⟨hv, z⟩))
    · rcases gen v (D.newMem (mem_new.2 ⟨hv, z⟩)) with h | ⟨H, h1, h2, h3, h4⟩
      · exact Gen.mono h D.sub (D.red.old ▸ D.oldSub.trans Finset.subset_union_left)
      · exact .base (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨mem_new.2 ⟨hv, z⟩, H, h1, D.newEq ▸ h2, h3, h4⟩))
  have SW : old W ∪ basesUnion W T' ⊆ W := Finset.union_subset Finset.inter_subset_left fun v hv => (mem_new.1 (Finset.mem_filter.1 hv).1).1
  exact { yu := F.yu, rational := D.rational, noNineteen := D.noNineteen I.nineteen, basis := E'.basis, sub := sub, others := oth
          onBase := fun v hv => by obtain ⟨t, h1, h2, h3⟩ := D.onBase v hv; exact ⟨t, h1, h2, h3.trans D.sub⟩
          uncol := F.uncol, card := D.card, size := by rw [D.newEq]; exact ⟨k, D.red.fam.outside⟩, degree := D.degree, generated := g, bare := bare
          touch := ⟨fun v hv a ha b hb => contact_once E'.basis sub oth bare hv ha hb, fun v hv w hw => contact_apart E'.basis sub oth bare hv hw,
            four_contacts E'.basis sub oth bare hS SW (fun v hv => g v (mem_new.1 (sub hv)).1) D.degree⟩ }

/-- **Forced mode** (sections 1 and 2): the reduced set is not in the closure of `X`. -/
theorem forced_case (I : Inputs) (F : Family X) (E : Exceptional X T) (un : ∀ t, Exceptional X t → t = T) (R : Red X X₀) {H : Finset Ray} (L : Last X₀ H) (out : ∀ v ∈ H, ¬Closed X v)
    (k10 : 10 ≤ ((new X₀).filter fun v => Closed X₀ v).card) (act : ∀ v ∈ new X₀, Closed X₀ v → ∃ t, IsBasis t ∧ v ∈ t ∧ ∀ w ∈ t, Closed X₀ w) : False := by
  -- `T` survives
  obtain ⟨T', E'⟩ := I.one X₀ R.fam
  have eT : T' = T := un _ (R.exceptional E')
  subst eT
  set K := (new X₀).filter fun v => Closed X₀ v with hK
  have mK : ∀ v, v ∈ K ↔ v ∈ new X₀ ∧ Closed X₀ v := fun v => Finset.mem_filter
  have Hnew : H ⊆ new X₀ := fun v hv => mem_new.2 ⟨L.sub hv, fun z => (L.mem v (L.sub hv)).1 hv (.base (mem_old.2 ⟨L.sub hv, z⟩))⟩
  have dj : Disjoint K H := Finset.disjoint_left.2 fun v h1 h2 => (L.mem v (L.sub h2)).1 h2 ((mK v).1 h1).2
  have KH : K ∪ H = new X₀ := by
    ext v
    rw [Finset.mem_union, mK]
    exact ⟨fun h => h.elim (fun h => h.1) fun h => Hnew h, fun h => by
      by_cases c : Closed X₀ v
      · exact Or.inl ⟨h, c⟩
      · exact Or.inr ((L.mem v (mem_new.1 h).1).2 c)⟩
  have cKH : K.card + 3 = (new X₀).card := by rw [← L.basis.card, ← KH, Finset.card_union_of_disjoint dj]
  have cs := card_split X₀
  have c31 := R.fam.card
  have c14 := R.fam.outside
  obtain ⟨W, h1, h2, h3, h4⟩ := pad (P := old X₀) (K := K) Finset.inter_subset_right (fun v hv => (mem_new.1 ((mK v).1 hv).1).2) (n := 28) (by omega) (by omega)
  have inW : ∀ v, Closed X₀ v → v ∈ W := fun v c => h1 (by
    by_cases z : v ∈ Z
    · exact Finset.mem_union_left _ (mem_old.2 ⟨c.mem, z⟩)
    · exact Finset.mem_union_right _ ((mK v).2 ⟨mem_new.2 ⟨c.mem, z⟩, c⟩))
  have newW : ∀ v ∈ new W, v ∈ new X₀ ∧ Closed X₀ v := fun v hv => (mK v).1 (h3 ▸ hv)
  have genW : ∀ v, Closed X₀ v → Closed W v := fun v c => by
    induction c with
    | base h => exact .base (h4 h)
    | @step v a b hv n ga gb oa ob ia ib => exact .step (inW v (.step hv n ga gb oa ob)) n ia ib oa ob
  have toX : ∀ v, Supported X v → Supported W v := fun v h => h.mono (R.old ▸ h4)
  have exc : ∀ t, IsBasis t → t ⊆ new W → ∀ v ∈ t, ¬Supported W v → t = T' := fun t b s v hv n =>
    un t ⟨b, fun w hw => (newW w (s hw)).2.mono R.sub, fun w hw => (mem_new.1 (s hw)).2, v, hv, fun k => n (toX v k)⟩
  have sub : T' ⊆ new W := fun v hv => h3.symm ▸ (mK v).2 ⟨mem_new.2 ⟨(E'.closed v hv).mem, E'.new v hv⟩, E'.closed v hv⟩
  have oth : ∀ t, IsBasis t → t ⊆ new W → t ≠ T' → ∀ v ∈ t, Supported W v := fun t b s n v hv => by by_contra k; exact n (exc t b s v hv k)
  have onB : ∀ v ∈ new W, ∃ t, IsBasis t ∧ v ∈ t ∧ t ⊆ W := fun v hv => by
    obtain ⟨a, b⟩ := newW v hv
    obtain ⟨t, b1, b2, b3⟩ := act v a b
    exact ⟨t, b1, b2, fun w hw => inW w (b3 w hw)⟩
  -- the family with the last base
  have noN : ¬Nineteen W := fun ⟨p, inj, hp, hr⟩ => by
    have s : X₀ ⊆ W ∪ H := fun v hv => by
      by_cases c : Closed X₀ v
      · exact Finset.mem_union_left _ (inW v c)
      · exact Finset.mem_union_right _ ((L.mem v hv).2 c)
    have ck := I.nineteen (W ∪ H) (R.fam.uncol.mono s) ((Finset.card_union_le _ _).trans (by rw [h2, L.basis.card])) ⟨p, inj, fun i => Finset.mem_union_left _ (hp i), hr⟩
    exact R.fam.notCK (ck.whole R.fam.uncol s ▸ ck)
  -- the three selections
  obtain ⟨f, finj, hf⟩ := L.supports
  obtain ⟨p, q, r, B, eH⟩ := L.basis
  have hp : p ∈ H := by rw [eH]; simp
  have hq : q ∈ H := by rw [eH]; simp
  have hr : r ∈ H := by rw [eH]; simp
  have force : ∀ h ∈ H, ∀ c, IsColouring ray W c → f h ∈ c := fun h hh c hc => by
    have := (hf h hh).2.2.2 _ (restrict (fun v hv => inW v (Finset.mem_filter.1 hv).2) hc)
    exact this.1
  have pq := rays.ne_of_orth B.1
  have pr := rays.ne_of_orth B.2.1
  have qr := rays.ne_of_orth B.2.2
  have fi : Function.Injective ![f p, f q, f r] := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e ⊢
    exacts [absurd (finj hp hq e) pq, absurd (finj hp hr e) pr, absurd (finj hq hp e) pq.symm, absurd (finj hq hr e) qr, absurd (finj hr hp e) pr.symm, absurd (finj hr hq e) qr.symm]
  have inH : ∀ i, ∃ h ∈ H, ![f p, f q, f r] i = f h := fun i => by fin_cases i; exacts [⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, ⟨r, hr, rfl⟩]
  -- one selection outside `T`, and an old ray that is never selected
  have miss : ∃ n ∈ old W, ∀ c, IsColouring ray W c → n ∉ c := by
    by_cases hT : ∃ h ∈ H, f h ∉ T'
    · obtain ⟨h, hh, n⟩ := hT
      have cl := (hf h hh).2.1
      have sup : Supported W (f h) := by
        by_cases z : f h ∈ Z
        · obtain ⟨y, hy, o⟩ := old_near z
          exact ⟨y, h4 (mem_old.2 ⟨R.fam.yu hy, Y_sub hy⟩), o⟩
        · by_contra ns
          obtain ⟨t, b1, b2, b3⟩ := act (f h) (mem_new.2 ⟨cl.mem, z⟩) cl
          refine n ((exc t b1 (fun w hw => h3.symm ▸ (mK w).2 ⟨mem_new.2 ⟨(b3 w hw).mem, fun zw => ns ⟨w, h4 (mem_old.2 ⟨(b3 w hw).mem, zw⟩), b1.orth b2 hw fun e => z (e ▸ zw)⟩⟩, b3 w hw⟩) _ b2 ns) ▸ b2)
      obtain ⟨n, hn, o⟩ := sup
      exact ⟨n, hn, fun c hc k => BalancedCuts.apart rays hc (force h hh c hc) k o⟩
    · -- two selections in `T` are at a right angle: no colouring at all
      push Not at hT
      have o : Orth ray (f p) (f q) := E'.basis.orth (hT p hp) (hT q hq) fun e => pq (finj hp hq e)
      obtain ⟨y, hy, -⟩ := old_near (Y_sub (Finset.mem_image_of_mem point (by simp [yuList] : ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∈ yuList.toFinset)))
      exact ⟨y, h4 (mem_old.2 ⟨R.fam.yu hy, Y_sub hy⟩), fun c hc _ => BalancedCuts.apart rays hc (force p hp c hc) (force q hq c hc) o⟩
  have core : ForcedCore W T' ![f p, f q, f r] :=
    { yu := fun v hv => (mem_old.1 (h4 (mem_old.2 ⟨R.fam.yu hv, Y_sub hv⟩))).1
      rational := fun v hv => by
        by_cases z : v ∈ Z
        · exact rational_old z
        · exact (newW v (mem_new.2 ⟨hv, z⟩)).2.rational
      noNineteen := noN, basis := E'.basis, sub := sub, others := oth, onBase := onB, card := h2
      size := by rw [h3]; omega
      generated := fun v hv => by
        by_cases z : v ∈ Z
        · exact .base (mem_old.2 ⟨hv, z⟩)
        · exact genW v (newW v (mem_new.2 ⟨hv, z⟩)).2
      injective := fi
      mem := fun i => by obtain ⟨h, hh, e⟩ := inH i; rw [e]; exact inW _ (hf h hh).2.1
      forced := fun i c hc => by obtain ⟨h, hh, e⟩ := inH i; rw [e]; exact force h hh c hc
      missing := miss }
  have bare : ∀ v ∈ T', ¬Supported W v := fun v hv k => I.earlier _ _ _ core ⟨v, hv, k⟩
  have hS : ∀ v ∈ old W, v ∉ T' := fun v hv vT => (mem_new.1 (sub vT)).2 (mem_old.1 hv).2
  exact I.forced _ _ _ core bare ⟨fun v hv a ha b hb => contact_once E'.basis sub oth bare hv ha hb, fun v hv w hw => contact_apart E'.basis sub oth bare hv hw,
    three_contacts E'.basis sub oth bare hS Finset.inter_subset_left fun v hv => genW v (E'.closed v hv)⟩

/-- **049zza.** -/
theorem twoExceptional (I : Inputs) : TwoExceptional := by
  intro X F
  obtain ⟨T, E⟩ := I.one X F
  by_cases h : ∃ t, t ≠ T ∧ Exceptional X t
  · obtain ⟨t, n, E'⟩ := h
    exact ⟨t, T, n, E', E, fun v hv => (hv.elim (E'.closed v) (E.closed v)).rational⟩
  exfalso
  push Not at h
  have un : ∀ t, Exceptional X t → t = T := fun t ht => by by_contra n; exact h t n ht
  obtain ⟨X₀, R⟩ := exists_red F
  obtain ⟨k10, act, last⟩ := I.ten X₀ R.fam R.needed
  have k : 10 ≤ (new X₀).card := k10.trans (Finset.card_filter_le _ _)
  rcases last with all | ⟨H, L⟩
  · obtain ⟨W, D⟩ := exists_pad R (fun v hv => (all v hv).mono R.sub) k
    exact I.full W T (full_listed I D k E un fun v hv => Or.inl (all v hv))
  · by_cases c : ∃ v ∈ H, Closed X v
    · obtain ⟨v, hv, c⟩ := c
      have cH := last_closed L R.sub hv c
      obtain ⟨W, D⟩ := exists_pad R (fun w hw => by
        by_cases q : Closed X₀ w
        · exact q.mono R.sub
        · exact cH w ((L.mem w hw).2 q)) k
      refine I.full W T (full_listed I D k E un fun w hw => ?_)
      by_cases q : Closed X₀ w
      · exact Or.inl q
      · refine Or.inr ⟨H, L.basis, fun u hu => mem_new.2 ⟨L.sub hu, fun z => (L.mem u (L.sub hu)).1 hu (.base (mem_old.2 ⟨L.sub hu, z⟩))⟩, fun e => ?_, (L.mem w hw).2 q⟩
        -- `T` is generated in the reduced set, `H` is not
        obtain ⟨T', E'⟩ := I.one X₀ R.fam
        have eT : T' = T := un _ (R.exceptional E')
        have wH := (L.mem w hw).2 q
        exact q (E'.closed w (by rw [eT, ← e]; exact wH))
    · push Not at c
      exact forced_case I F E un R L c k10 act

/-! ### 049zzc -/

/-- The first position generated outside `P` has two supports. -/
theorem first_position (h : ∃ v ∈ new X, Closed X v) : ∃ v ∈ new X, Closed X v ∧ ∃ p ∈ old X, ∃ q ∈ old X, p ≠ q ∧ Orth ray v p ∧ Orth ray v q := by
  by_contra k
  push Not at k
  have key : ∀ v, Gen X (old X) v → v ∈ old X := fun v g => by
    induction g with
    | base h => exact h
    | @step v a b hv n ga gb oa ob ia ib =>
      by_contra z
      exact k v (mem_new.2 ⟨hv, fun y => z (mem_old.2 ⟨hv, y⟩)⟩) (.step hv n ga gb oa ob) a ia b ib n oa ob
  obtain ⟨v, hv, c⟩ := h
  exact (mem_new.1 hv).2 (mem_old.1 (key v c)).2

/-- **049zzc, section 1**: the padded family is in the list of the program. -/
theorem star_listed (I : Inputs) (D : Pad X X₀ W) (k : 10 ≤ ((new X₀).filter fun v => Closed X₀ v).card) {z : Ray} (zs : Supported X z) (all : ∀ t, Exceptional X t → z ∈ t)
    (gen : ∀ v ∈ X₀, Closed X₀ v ∨ ∃ H, IsBasis H ∧ H ⊆ new X₀ ∧ (∀ w ∈ H, ¬Closed X₀ w) ∧ v ∈ H) : StarListed W z := by
  have F := D.family
  have zW : Supported W z := zs.mono D.oldSub
  obtain ⟨t, t', n, E, E', -⟩ := twoExceptional I W F
  have mem : ∀ {t}, Exceptional W t → t ⊆ new W := fun E v hv => mem_new.2 ⟨(E.closed v hv).mem, E.new v hv⟩
  have zt := all t (D.down E)
  have zt' := all t' (D.down E')
  obtain ⟨u, hu, ub⟩ := E.bare
  obtain ⟨u', hu', ub'⟩ := E'.bare
  -- `z` is generated in the reduced set
  have zc : Closed X₀ z := by
    obtain ⟨s, Es⟩ := I.one X₀ D.red.fam
    exact Es.closed z (all s (D.red.exceptional Es))
  have star : ∀ v ∈ new W, ¬Supported W v → ∀ t', IsBasis t' → t' ⊆ W → v ∈ t' → t' ⊆ new W ∧ z ∈ t' := fun v hv nv t' b s vt => by
    have tn : t' ⊆ new W := fun w hw => mem_new.2 ⟨s hw, fun zw => nv ⟨w, mem_old.2 ⟨s hw, zw⟩, b.orth vt hw fun e => (mem_new.1 hv).2 (e ▸ zw)⟩⟩
    exact ⟨tn, all t' (D.exceptional b tn vt nv)⟩
  have ne : ∀ v, ¬Supported W v → v ≠ z := fun v nv e => nv (e ▸ zW)
  have onB : ∀ v ∈ new W, ∃ t, IsBasis t ∧ v ∈ t ∧ t ⊆ W := fun v hv => by obtain ⟨t, h1, h2, h3⟩ := D.onBase v hv; exact ⟨t, h1, h2, h3.trans D.sub⟩
  refine ⟨F.yu, D.rational, D.noNineteen I.nineteen, F.uncol, D.card, by rw [D.newEq]; exact ⟨k.trans (Finset.card_filter_le _ _), D.red.fam.outside⟩, onB, D.degree, ⟨mem E zt, zW⟩, fun v hv nv => ?_,
    ⟨u, mem E hu, u', mem E' hu', fun e => n (E.basis.eq E'.basis (ne u ub) hu zt (e ▸ hu') zt'), ub, ub'⟩, fun v hv sv nf => ?_, fun v hv => ?_, ?_⟩
  · obtain ⟨s, b, vs, sW⟩ := onB v hv
    obtain ⟨sn, zs⟩ := star v hv nv s b sW vs
    exact ⟨b.orth vs zs (ne v nv), s, b, sn, vs, zs, fun s' b' sW' vs' => b'.eq b (ne v nv) vs' (star v hv nv s' b' sW' vs').2 vs zs⟩
  · obtain ⟨s, b, vs, sW⟩ := onB v hv
    refine ⟨s, b, vs, sW, ?_⟩
    by_cases o : ∃ p ∈ s, p ∈ Z
    · exact Or.inr o
    push Not at o
    have sn : s ⊆ new W := fun w hw => mem_new.2 ⟨sW hw, o w hw⟩
    by_cases q : ∀ w ∈ s, Supported W w
    · exact absurd (Finset.mem_filter.2 ⟨hv, s, b, sn, q, vs⟩) nf
    push Not at q
    obtain ⟨w, hw, nw⟩ := q
    exact Or.inl ⟨all s (D.exceptional b sn hw nw), sn⟩
  · by_cases o : v ∈ Z
    · exact .base (Finset.mem_union_left _ (mem_old.2 ⟨hv, o⟩))
    rcases gen v (D.newMem (mem_new.2 ⟨hv, o⟩)) with h | ⟨H, h1, h2, h3, h4⟩
    · exact Gen.mono h D.sub (D.red.old ▸ D.oldSub.trans Finset.subset_union_left)
    · refine .base (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨mem_new.2 ⟨hv, o⟩, H, h1, D.newEq ▸ h2, fun w hw => ?_, h4⟩))
      by_contra nw
      exact h3 z (all H (D.exceptional h1 (D.newEq ▸ h2) hw nw)) zc
  · obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < ((new X₀).filter fun v => Closed X₀ v).card)
    obtain ⟨v, h1, -, p, hp, q, hq, h2⟩ := first_position ⟨w, (Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2⟩
    have up : ∀ p ∈ old X₀, p ∈ old W := fun p hp => D.oldSub (D.red.old ▸ hp)
    exact ⟨v, D.newEq ▸ h1, p, up p hp, q, up q hq, h2⟩

/-- **049zzc.** -/
theorem supportedCentre (I : Inputs) (S : StarTest) : SupportedCentre := by
  intro X F z zs all
  by_contra none
  push Not at none
  obtain ⟨X₀, R⟩ := exists_red F
  obtain ⟨k10, -, last⟩ := I.ten X₀ R.fam R.needed
  have k : 10 ≤ (new X₀).card := k10.trans (Finset.card_filter_le _ _)
  rcases last with c | ⟨H, L⟩
  · obtain ⟨W, D⟩ := exists_pad R (fun v hv => (c v hv).mono R.sub) k
    exact S W z (star_listed I D k10 zs all fun v hv => Or.inl (c v hv))
  · obtain ⟨v, hv, c⟩ := none H L.basis (L.sub.trans R.sub)
    have cH := last_closed L R.sub hv c
    obtain ⟨W, D⟩ := exists_pad R (fun w hw => by
      by_cases q : Closed X₀ w
      · exact q.mono R.sub
      · exact cH w ((L.mem w hw).2 q)) k
    refine S W z (star_listed I D k10 zs all fun w hw => ?_)
    by_cases q : Closed X₀ w
    · exact Or.inl q
    · exact Or.inr ⟨H, L.basis, fun u hu => mem_new.2 ⟨L.sub hu, fun y => (L.mem u (L.sub hu)).1 hu (.base (mem_old.2 ⟨L.sub hu, y⟩))⟩, fun u hu => (L.mem u (L.sub hu)).1 hu, (L.mem w hw).2 q⟩

/-- **049zzc for `X = Q`.** -/
theorem noCentre (I : Inputs) (S : StarTest) : NoCentre := by
  rintro X F c ⟨z, zs, all⟩
  obtain ⟨t, b, s, n⟩ := supportedCentre I S X F z zs all
  obtain ⟨a, _, _, _, e⟩ := b
  have : a ∈ t := by rw [e]; simp
  exact n a this (c a (s this))

end ExceptionalBases
