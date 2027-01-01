import ExternalSeven.Main

/-!
# The tight case (101zi §4)
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches SixUntouched
open Classical Finset
namespace ExternalSeven

variable {V : Type} [Fintype V] {x : V → E} {p : E}

theorem allBases_eq (x : V → E) : allBases x = TwoThreefold.bases (orthGraph x) := by
  ext t; simp only [allBases, TwoThreefold.bases, SimpleGraph.mem_cliqueFinset_iff]

/-! ### At most six repeated anchors -/

/-- **Six vertices, no triangle, no square**: the degrees have sum at most thirteen. -/
theorem sum_degree_le {W : Type} [Fintype W] (H : SimpleGraph W) (h6 : Fintype.card W = 6)
    (h1 : ∀ s t, H.Adj s t → ∀ r, ¬(H.Adj s r ∧ H.Adj t r))
    (h2 : ∀ s t, s ≠ t → ∀ r r', H.Adj s r → H.Adj t r → H.Adj s r' → H.Adj t r' → r = r') :
    ∑ s, (univ.filter fun t => H.Adj s t).card ≤ 13 := by
  let d : W → ℕ := fun s => (univ.filter fun t => H.Adj s t).card
  have e1 : ∑ r, d r * d r = ∑ s, ∑ t, (univ.filter fun r => H.Adj s r ∧ H.Adj t r).card := by
    simp only [d, card_filter, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun r _ => ?_
    rw [H.adj_comm r s, H.adj_comm r t]
    by_cases a : H.Adj s r <;> by_cases b : H.Adj t r <;> simp [a, b]
  have e2 : ∀ s, ∑ t, (univ.filter fun r => H.Adj s r ∧ H.Adj t r).card + d s ≤ d s + 5 := by
    intro s
    have : d s = ∑ t ∈ univ.erase s, if H.Adj s t then 1 else 0 := by
      simp only [d, card_filter]
      rw [← add_sum_erase univ (fun t => if H.Adj s t then 1 else 0) (mem_univ s)]; simp
    have h5 : (univ.erase s).card = 5 := by rw [card_erase_of_mem (mem_univ s), card_univ, h6]
    rw [← add_sum_erase _ _ (mem_univ s), add_assoc]
    refine add_le_add (by simp [d]) ?_
    conv_lhs => rw [this]
    rw [← sum_add_distrib, ← h5, card_eq_sum_ones]
    refine sum_le_sum fun t ht => ?_
    have n := (ne_of_mem_erase ht).symm
    split_ifs with a
    · rw [filter_eq_empty_iff.2 fun r _ hr => h1 s t a r hr]; simp
    · rw [add_zero, card_le_one]
      intro r hr r' hr'
      exact h2 s t n r r' (mem_filter.1 hr).2.1 (mem_filter.1 hr).2.2 (mem_filter.1 hr').2.1 (mem_filter.1 hr').2.2
  have e3 := sum_le_sum fun s (_ : s ∈ univ) => e2 s
  rw [sum_add_distrib, sum_add_distrib, ← e1, sum_const, card_univ, h6, smul_eq_mul] at e3
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : W => 1) d
  simp only [one_mul, one_pow, sum_const, card_univ, h6, smul_eq_mul, mul_one, sq] at cs
  change ∑ s, d s ≤ 13
  by_contra hlt
  have : 14 * 14 ≤ (∑ s, d s) * ∑ s, d s := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem Six.two_of (S : Six x p) {u : V} {t s r : Finset V} (ht : t ∈ untouched x (allBases x) p)
    (hs : s ∈ untouched x (allBases x) p) (hr : r ∈ untouched x (allBases x) p) (ut : u ∈ t) (us : u ∈ s) (ur : u ∈ r)
    (ts : t ≠ s) (tr : t ≠ r) (sr : s ≠ r) : False := by
  have h := S.le_two u
  have : ({t, s, r} : Finset (Finset V)).card ≤ M x p u := by
    refine card_le_card fun z hz => ?_
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> refine mem_filter.2 ⟨?_, ?_⟩ <;> assumption
  rw [card_insert_of_notMem (by simp [ts, tr]), card_pair sr] at this
  omega

/-- **At most six anchors are in two untouched bases.** -/
theorem Six.doubles_le (S : Six x p) : (doubles x p).card ≤ 6 := by
  have hx := S.ks.isRays
  let W := {t // t ∈ untouched x (allBases x) p}
  have bw : ∀ t : W, (orthGraph x).IsNClique 3 t.1 := fun t => bas x _ (mem_untouched.1 t.2).1
  let H : SimpleGraph W :=
    { Adj := fun s t => s ≠ t ∧ ∃ u, u ∈ s.1 ∧ u ∈ t.1
      symm := ⟨fun _ _ ⟨n, u, a, b⟩ => ⟨n.symm, u, b, a⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have vn : ∀ {s t : W}, s ≠ t → s.1 ≠ t.1 := fun h e => h (Subtype.ext e)
  have no3 : ∀ {u : V} {s t r : W}, u ∈ s.1 → u ∈ t.1 → u ∈ r.1 → s ≠ t → s ≠ r → t ≠ r → False := fun a b c d e f =>
    S.two_of (Subtype.prop _) (Subtype.prop _) (Subtype.prop _) a b c (vn d) (vn e) (vn f)
  have ne : Nonempty W := by
    have : 0 < (untouched x (allBases x) p).card := by rw [S.six]; omega
    obtain ⟨t, ht⟩ := card_pos.1 this
    exact ⟨⟨t, ht⟩⟩
  have h13 := sum_degree_le H (by rw [Fintype.card_coe]; exact S.six) ?_ ?_
  · have e1 : ∑ t : W, ((doubles x p).filter fun u => u ∈ t.1).card = 2 * (doubles x p).card := by
      rw [sum_coe_sort (untouched x (allBases x) p) fun t => ((doubles x p).filter fun u => u ∈ t).card]
      simp only [card_filter]
      rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun u hu => ?_
      rw [← card_filter]; exact (mem_filter.1 hu).2
    have e2 : ∑ t : W, ((doubles x p).filter fun u => u ∈ t.1).card ≤ ∑ t : W, (univ.filter fun s => H.Adj t s).card := by
      refine sum_le_sum fun t _ => ?_
      have ex : ∀ u ∈ (doubles x p).filter fun u => u ∈ t.1, ∃ s : W, s ≠ t ∧ u ∈ s.1 := by
        intro u hu
        obtain ⟨h1, h2⟩ := mem_filter.1 hu
        have h3 : 1 < ((untouched x (allBases x) p).filter fun t => u ∈ t).card := by
          have : ((untouched x (allBases x) p).filter fun t => u ∈ t).card = 2 := (mem_filter.1 h1).2
          omega
        obtain ⟨s, hs, n⟩ := exists_mem_ne h3 t.1
        exact ⟨⟨s, (mem_filter.1 hs).1⟩, fun e => n (congrArg Subtype.val e), (mem_filter.1 hs).2⟩
      choose! τ t1 t2 using ex
      refine card_le_card_of_injOn τ (fun u hu => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (t1 u hu).symm, u, (mem_filter.1 hu).2, t2 u hu⟩)) ?_
      intro u hu v hv e
      by_contra n
      have := base_ext hx (bw t) (bw (τ u)) n (mem_filter.1 hu).2 (mem_filter.1 hv).2 (t2 u hu) (e ▸ t2 v hv)
      exact t1 u hu (Subtype.ext this.symm)
    have e3 := e2.trans (by convert h13)
    omega
  · rintro s t ⟨n1, a, as, at'⟩ r ⟨⟨n2, b, bs, br⟩, n3, c, ct, cr⟩
    have ab : a ≠ b := by rintro rfl; exact no3 as at' br n1 n2 n3
    have ac : a ≠ c := by rintro rfl; exact no3 as at' cr n1 n2 n3
    have bc : b ≠ c := by rintro rfl; exact no3 bs ct br n1 n2 n3
    have : b ∈ t.1 := third_mem hx (bw t) at' ct ac (base_orth (bw s) bs as ab.symm) (base_orth (bw r) br cr bc)
    exact vn n3 (base_ext hx (bw t) (bw r) bc this ct br cr)
  · rintro s t n r r' ⟨n1, a, as, ar⟩ ⟨n2, b, bt, br⟩ ⟨n3, c, cs, cr⟩ ⟨n4, d, dt, dr⟩
    by_contra n5
    have ab : a ≠ b := by rintro rfl; exact no3 as bt ar n n1 n2
    have cd : c ≠ d := by rintro rfl; exact no3 cs dt cr n n3 n4
    have ac : a ≠ c := by rintro rfl; exact no3 as ar cr n1 n3 n5
    have bd : b ≠ d := by rintro rfl; exact no3 bt br dr n2 n4 n5
    have ad : a ≠ d := by rintro rfl; exact no3 as dt ar n n1 n2
    have : b = c := common_unique hx ad (base_orth (bw r) ar br ab) (base_orth (bw t) dt bt bd.symm)
      (base_orth (bw s) as cs ac) (base_orth (bw r') dr cr cd.symm)
    subst this; exact no3 cs bt br n n1 n2

/-! ### Equality -/

theorem not_bare (hc : OneCut.RayCritical x) (hp : p ≠ 0) (u : V) : ∃ t ∈ allBases x, u ∈ t := by
  by_contra hno; push Not at hno
  obtain ⟨c, h1, h2, h3⟩ := hc.needed u
  refine no_partial hc.ks hp (D := {u}) (fun d hd => Or.inl (mem_singleton.1 hd ▸ hno)) ⟨c, ?_, ?_, ?_⟩
  · intro v hv hd; rw [mem_singleton.1 hd] at hv; exact h1 hv
  · intro v hv w hw o; exact h2 v hv w hw ⟨orth_ne hc.ks.isRays o, o⟩
  · intro t ht hd; exact h3 t ht (disjoint_singleton_right.1 hd)

/-- A base through an active neighbour of `h` contains `h` or is untouched. -/
theorem Six.side_or (S : Six x p) {h w : V} (hh : Horizontal x p h) (o : Orth x h w) (wa : Active x p w) {r : Finset V}
    (hr : r ∈ allBases x) (wr : w ∈ r) : h ∈ r ∨ Anchor x p w := by
  by_cases c : ∃ k ∈ r, Horizontal x p k
  · obtain ⟨k, kr, k1⟩ := c
    have nk : k ≠ w := by rintro rfl; exact wa.1 k1
    obtain rfl := foot_unique S.ks.isRays S.pole wa hh k1 o (base_orth (bas x r hr) kr wr nk)
    exact Or.inl kr
  · push Not at c
    exact Or.inr (card_ne_zero.2 ⟨r, mem_filter.2 ⟨mem_untouched.2 ⟨hr, c⟩, wr⟩⟩)

theorem mem_near {h u : V} : u ∈ near x p h ↔ Anchor x p u ∧ Orth x h u := by simp [near]

theorem near_sum (h : V) : ∑ u with Orth x h u, M x p u = ∑ u ∈ near x p h, M x p u := by
  symm
  refine sum_subset (fun u hu => mem_filter.2 ⟨mem_univ _, (mem_near.1 hu).2⟩) fun u hu hn => ?_
  by_contra h0
  exact hn (mem_near.2 ⟨h0, (mem_filter.1 hu).2⟩)

theorem near_card_le (h : V) : (near x p h).card ≤ ∑ u ∈ near x p h, M x p u := by
  rw [card_eq_sum_ones]
  exact sum_le_sum fun u hu => Nat.one_le_iff_ne_zero.2 (mem_near.1 hu).1

/-- Two occurrences at one horizontal ray are in equal or opposite quadrants. -/
theorem Six.not_lone (S : Six x p) {a b : E} (X : Axes p a b) {h u v : V} (hh : Horizontal x p h) (o : Orth x h u) (o' : Orth x h v)
    (n : u ≠ v) (ua : Active x p u) (va : Active x p v) (v1 : M x p v = 1) : u ∉ lone x p a b := by
  intro hu
  refine (mem_filter.1 hu).2.2 ⟨v, n.symm, ⟨ua, va, Or.inr ⟨h, h, Mates.refl hh, o, o'⟩⟩, v1, ?_⟩
  have q1 := (geo_right S.ks.isRays S.pole X hh (Or.inr ua) o).1
  have q2 := (geo_right S.ks.isRays S.pole X hh (Or.inr va) o').1
  revert q1 q2
  generalize quadrant p a b (x u) = z1
  generalize quadrant p a b (x v) = z2
  generalize quadrant p a b (x h) = z3
  revert z1 z2 z3; decide

theorem Six.sum_mate (S : Six x p) (f : V → ℕ) : ∑ h ∈ hors x p, f (mate x p h) = ∑ h ∈ hors x p, f h := by
  refine sum_nbij' (mate x p) (mate x p) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro h hh; exact mem_coe.2 (mem_hors.2 (mate_mates (mem_hors.1 (mem_coe.1 hh))).2.1)
  · intro h hh; exact mem_coe.2 (mem_hors.2 (mate_mates (mem_hors.1 (mem_coe.1 hh))).2.1)
  · intro h hh; exact mate_mate S (mem_hors.1 (mem_coe.1 hh))
  · intro h hh; exact mate_mate S (mem_hors.1 (mem_coe.1 hh))

theorem mem_paired {h : V} : h ∈ paired x p ↔ Horizontal x p h ∧ ∃ k, Horizontal x p k ∧ Orth x h k := by simp [paired]
theorem mem_lonely {h : V} : h ∈ lonely x p ↔ Horizontal x p h ∧ ¬∃ k, Horizontal x p k ∧ Orth x h k := by simp [lonely]

/-- An unpaired horizontal ray with just two anchors, all neighbours in common bases, and in one base only: thin. -/
theorem Six.thin_of (S : Six x p) {h u v : V} (hh : h ∈ lonely x p) (e : near x p h = {u, v}) (n : u ≠ v) (hex : extras x p = ∅)
    (h1 : ((allBases x).filter fun t => h ∈ t).card ≤ 1) : h ∈ thin x p := by
  obtain ⟨h0, hno⟩ := mem_lonely.1 hh
  have mu := mem_near.1 (e ▸ mem_insert_self u {v})
  have mv := mem_near.1 (e ▸ mem_insert_of_mem (mem_singleton_self v) : v ∈ near x p h)
  have tog : ∀ w, Anchor x p w → Orth x h w → ∃ t ∈ allBases x, h ∈ t ∧ w ∈ t := fun w hw o => by
    by_contra c
    have : w ∈ extras x p := mem_filter.2 ⟨mem_univ _, hw, h, h0, o, c⟩
    rw [hex] at this; exact notMem_empty _ this
  obtain ⟨t, ht, tht, ut⟩ := tog u mu.1 mu.2
  obtain ⟨t', ht', tht', vt⟩ := tog v mv.1 mv.2
  have only : ∀ r ∈ allBases x, h ∈ r → r = t := fun r hr hhr =>
    card_le_one.1 h1 r (mem_filter.2 ⟨hr, hhr⟩) t (mem_filter.2 ⟨ht, tht⟩)
  obtain rfl := only t' ht' tht'
  have hu : h ≠ u := orth_ne S.ks.isRays mu.2
  have hv : h ≠ v := orth_ne S.ks.isRays mv.2
  have et : ({h, u, v} : Finset V) = t' := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [(bas x t' ht).2, card_insert_of_notMem (by simp [hu, hv]), card_pair n]
  refine mem_filter.2 ⟨mem_univ _, h0, u, v, et ▸ ht, mu.1, mv.1, hu, hv, fun w o ⟨r, hr, wr⟩ => ?_⟩
  have wa : Active x p w := (S.act_or w).resolve_left fun hw => hno ⟨w, hw, o⟩
  rcases S.side_or h0 o wa hr wr with c | c
  · rw [only r hr c, ← et] at wr
    simp only [mem_insert, mem_singleton] at wr
    exact wr.resolve_left (orth_ne S.ks.isRays o).symm
  · have := mem_near.2 ⟨c, o⟩
    rw [e] at this; simpa using this

/-- **101zi §4.** -/
theorem tight : Tight := by
  intro V _ x p S hc ⟨u₀, hu₀⟩ hN
  have hx := S.ks.isRays
  obtain ⟨a, b, X⟩ := exists_axes S.pole
  have a0 : Active x p u₀ := anc_act S (show mult x (allBases x) p u₀ ≠ 0 by omega)
  have h4 := four_lone S.ks S.pole S.absent S.six X (u₀ := u₀) (hu₀.trans (le_weight (SameGroup.refl a0)))
  obtain ⟨l1, l2⟩ := S.ledger X
  have cT := S.card_sds
  let f : V → ℕ := fun h => ∑ u with Orth x h u, gg x p a b u
  have l1' := l1
  rw [sum_const, smul_eq_mul] at l1'
  have hex : extras x p = ∅ := card_eq_zero.1 (by omega)
  have hf : ∑ h ∈ hors x p, f h = ∑ h ∈ hors x p, 2 := by
    rw [sum_const, smul_eq_mul]; change (∑ h ∈ hors x p, ∑ u with Orth x h u, gg x p a b u) = _; omega
  have each : ∀ h ∈ hors x p, f h + f (mate x p h) = 2 + 2 := by
    refine (sum_eq_sum_iff_of_le fun h hh => S.pay X h (mem_hors.1 hh)).1 ?_
    have := S.sum_mate f
    change ∑ h ∈ hors x p, (f h + f (mate x p h)) = _
    rw [sum_add_distrib, sum_add_distrib, this, hf]
  -- the unpaired horizontal rays
  have lon : ∀ h ∈ lonely x p, ∃ u v, u ≠ v ∧ near x p h = {u, v} ∧ M x p u = 1 ∧ M x p v = 1 ∧
      2 ≤ ((allBases x).filter fun t => h ∈ t).card := by
    intro h hl
    obtain ⟨hh, hno⟩ := mem_lonely.1 hl
    have act : ∀ w, Orth x h w → Active x p w := fun w o => (S.act_or w).resolve_left fun hw => hno ⟨w, hw, o⟩
    have tog : ∀ w, Orth x h w → ∃ t ∈ allBases x, h ∈ t ∧ w ∈ t := by
      intro w o
      obtain ⟨r, hr, wr⟩ := not_bare hc S.pole w
      rcases S.side_or hh o (act w o) hr wr with c | c
      · exact ⟨r, hr, c, wr⟩
      · by_contra c'
        have : w ∈ extras x p := mem_filter.2 ⟨mem_univ _, c, h, hh, o, c'⟩
        rw [hex] at this; exact notMem_empty _ this
    have ed : CommonMate.extraDeg (orthGraph x) h = 0 := by
      refine card_eq_zero.2 (filter_eq_empty_iff.2 fun w _ hw => hw.2 ?_)
      obtain ⟨t, ht, a, b⟩ := tog w hw.1.2
      exact ⟨t, allBases_eq x ▸ ht, a, b⟩
    have sm : 2 ≤ TwoHighStars.sharedMates (orthGraph x) h := by
      by_contra hlt
      have := TwoHighStars.ordinary_extra hc.ks hc.needed (v := h) ?_ (by omega)
      · omega
      · obtain ⟨t, ht, a⟩ := not_bare hc S.pole h
        exact card_pos.2 ⟨t, mem_filter.2 ⟨allBases_eq x ▸ ht, a⟩⟩
    have sub : TwoHighStars.sharedMates (orthGraph x) h ≤ (near x p h).card := by
      refine card_le_card fun w hw => ?_
      obtain ⟨-, w1, ⟨t, ht, a, b⟩, w2⟩ := mem_filter.1 hw
      refine mem_near.2 ⟨?_, w1.2⟩
      obtain ⟨s, hs, n⟩ := exists_mem_ne (show 1 < ((TwoThreefold.bases (orthGraph x)).filter fun t => w ∈ t).card from w2) t
      obtain ⟨hs, ws⟩ := mem_filter.1 hs
      rw [← allBases_eq] at hs ht
      refine (S.side_or hh w1.2 (act w w1.2) hs ws).resolve_left fun c => n ?_
      exact base_ext hx (bas x s hs) (bas x t ht) (orth_ne hx w1.2) c ws a b
    have h2 := S.le_around hh
    rw [near_sum] at h2
    have h3 := near_card_le (x := x) (p := p) h
    obtain ⟨u, v, n, e⟩ := card_eq_two.1 (by omega : (near x p h).card = 2)
    have mu := (mem_near.1 (e ▸ mem_insert_self u {v})).1
    have mv := (mem_near.1 (e ▸ mem_insert_of_mem (mem_singleton_self v) : v ∈ near x p h)).1
    have mu : M x p u ≠ 0 := mu
    have mv : M x p v ≠ 0 := mv
    rw [e, sum_pair n] at h2
    refine ⟨u, v, n, e, by omega, by omega, ?_⟩
    by_contra hlt
    have := S.thin_of hl e n hex (by omega)
    rw [noThin V x p hc S.pole S.absent] at this; exact notMem_empty _ this
  -- the paired ones
  have par : ∀ h ∈ paired x p, ∃ u, near x p h = {u} ∧ M x p u = 1 := by
    intro h hl
    obtain ⟨hh, hk⟩ := mem_paired.1 hl
    have n : mate x p h ≠ h := by
      rw [mate_eq hk]; intro e
      have := hk.choose_spec.2
      rw [e] at this; exact orth_ne hx this rfl
    have mm := (mate_mates hh).2.1
    have e1 := each h (mem_hors.2 hh)
    have e2 : f h + f (mate x p h) = ∑ u with u ∈ around x p h, gg x p a b u := S.two hh n _ (gg_act S a b)
    have e3 := S.around_le hh
    have e4 := S.two hh n (M x p) fun u hu => anc_act S hu
    have e5 : ∑ u with u ∈ around x p h, gg x p a b u = ∑ u with u ∈ around x p h, 2 * M x p u := by
      refine le_antisymm (sum_le_sum fun u _ => gg_le a b u) ?_
      rw [← mul_sum]; omega
    have e6 := (sum_eq_sum_iff_of_le fun u _ => gg_le a b u).1 e5
    rw [← mul_sum] at e5
    have prop : ∀ k, (k = h ∨ k = mate x p h) → ∀ u ∈ near x p k, M x p u = 1 ∧ u ∈ lone x p a b := by
      intro k hk u hu
      obtain ⟨u1, u2⟩ := mem_near.1 hu
      have ar : u ∈ around x p h := ⟨anc_act S u1, k, by rcases hk with rfl | rfl; exacts [Mates.refl hh, mate_mates hh], u2⟩
      have := e6 u (mem_filter.2 ⟨mem_univ _, ar⟩)
      have u1 : M x p u ≠ 0 := u1
      unfold gg at this
      split_ifs at this with c
      · exact ⟨by omega, c⟩
      · omega
    have one : ∀ k, (k = h ∨ k = mate x p h) → (near x p k).card ≤ 1 := by
      intro k hk
      rw [card_le_one]; intro u hu v hv
      by_contra nn
      have hk' : Horizontal x p k := by rcases hk with rfl | rfl; exacts [hh, mm]
      exact S.not_lone X hk' (mem_near.1 hu).2 (mem_near.1 hv).2 nn (anc_act S (mem_near.1 hu).1) (anc_act S (mem_near.1 hv).1)
        (prop k hk v hv).1 (prop k hk u hu).2
    have cs : ∀ k, (k = h ∨ k = mate x p h) → ∑ u with Orth x k u, M x p u = (near x p k).card := fun k hk => by
      rw [near_sum, card_eq_sum_ones]; exact sum_congr rfl fun u hu => (prop k hk u hu).1
    rw [cs h (Or.inl rfl), cs _ (Or.inr rfl)] at e4
    have o1 := one h (Or.inl rfl)
    have o2 := one _ (Or.inr rfl)
    obtain ⟨u, hu⟩ := card_eq_one.1 (by omega : (near x p h).card = 1)
    exact ⟨u, hu, (prop h (Or.inl rfl) u (hu ▸ mem_singleton_self u)).1⟩
  refine ⟨hex, par, lon, ?_⟩
  -- counting
  have hs : hors x p = paired x p ∪ lonely x p := by
    ext h; rw [mem_union, mem_hors, mem_paired, mem_lonely]
    by_cases c : ∃ k, Horizontal x p k ∧ Orth x h k <;> simp [c]
  have hd : Disjoint (paired x p) (lonely x p) := by
    rw [disjoint_left]; intro h h1 h2; exact (mem_lonely.1 h2).2 (mem_paired.1 h1).2
  have ch : (hors x p).card = (paired x p).card + (lonely x p).card := by rw [hs, card_union_of_disjoint hd]
  have sM : ∑ h ∈ hors x p, ∑ u with Orth x h u, M x p u = (paired x p).card + 2 * (lonely x p).card := by
    rw [hs, sum_union hd]
    congr 1
    · rw [card_eq_sum_ones]; refine sum_congr rfl fun h hh => ?_
      obtain ⟨u, e, m⟩ := par h hh
      rw [near_sum, e, sum_singleton, m]
    · rw [mul_comm, ← smul_eq_mul, ← sum_const]; refine sum_congr rfl fun h hh => ?_
      obtain ⟨u, v, n, e, m, m', -⟩ := lon h hh
      rw [near_sum, e, sum_pair n, m, m']
  rw [S.fibres (M x p) fun u hu => anc_act S hu] at sM
  have nodb : ∀ u ∈ doubles x p, ¬∃ h, Horizontal x p h ∧ Orth x h u := by
    rintro u hu ⟨h, hh, o⟩
    have m2 : M x p u = 2 := (mem_filter.1 hu).2
    have hn : u ∈ near x p h := mem_near.2 ⟨(by change M x p u ≠ 0; omega), o⟩
    have hh' := mem_hors.2 hh
    rw [hs, mem_union] at hh'
    rcases hh' with hh' | hh'
    · obtain ⟨u', e, m⟩ := par h hh'
      rw [e, mem_singleton] at hn; rw [hn] at m2; omega
    · obtain ⟨u', v', -, e, m, m', -⟩ := lon h hh'
      rw [e, mem_insert, mem_singleton] at hn
      rcases hn with rfl | rfl <;> omega
  have rest : ∀ (g : V → ℕ) (k : ℕ), (∀ u, M x p u = 0 → g u = 0) → (∀ u ∈ apart x p, g u = k) → (∀ u ∈ doubles x p, g u = 2) →
      ∑ u with ¬∃ h, Horizontal x p h ∧ Orth x h u, g u = (apart x p).card * k + (doubles x p).card * 2 := by
    intro g k g0 g1 g2
    have ds : Disjoint (apart x p) (doubles x p) := by
      rw [disjoint_left]; intro u h1 h2
      have h1 := (mem_filter.1 h1).2.1; have h2 := (mem_filter.1 h2).2; omega
    have : ∑ u ∈ apart x p ∪ doubles x p, g u = ∑ u with ¬∃ h, Horizontal x p h ∧ Orth x h u, g u := by
      refine sum_subset (fun u hu => mem_filter.2 ⟨mem_univ _, ?_⟩) fun u hu hn => g0 u ?_
      · rcases mem_union.1 hu with h | h
        · exact (mem_filter.1 h).2.2
        · exact nodb u h
      · have h2 := S.le_two u
        have n1 : M x p u ≠ 1 := fun h => hn (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h, (mem_filter.1 hu).2⟩))
        have n2 : M x p u ≠ 2 := fun h => hn (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩))
        omega
    rw [← this, sum_union ds, sum_congr rfl g1, sum_congr rfl g2, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  have r1 := rest (M x p) 1 (fun _ h => h) (fun u hu => (mem_filter.1 hu).2.1) fun u hu => (mem_filter.1 hu).2
  have inL : ∀ u ∈ apart x p, u ∈ lone x p a b := by
    intro u hu
    obtain ⟨-, u1, u2⟩ := mem_filter.1 hu
    refine mem_filter.2 ⟨mem_univ _, u1, ?_⟩
    rintro ⟨w, n, ⟨-, -, e | ⟨k, k', m, o1, -⟩⟩, -⟩
    · exact n e.symm
    · exact u2 ⟨k, m.1, o1⟩
  have r2 := rest (gg x p a b) 2 (fun u h => by have := gg_le (x := x) (p := p) a b u; omega)
    (fun u hu => by unfold gg; rw [ite_eq_left (inL u hu)]; have : M x p u = 1 := (mem_filter.1 hu).2.1; omega)
    (fun u hu => by
      have m : M x p u = 2 := (mem_filter.1 hu).2
      unfold gg; rw [ite_eq_right fun h => ?_]; · omega
      have := (mem_filter.1 h).2.1; omega)
  have t1 := sum_filter_add_sum_filter_not univ (fun u => ∃ h, Horizontal x p h ∧ Orth x h u) (M x p)
  have t2 := sum_filter_add_sum_filter_not univ (fun u => ∃ h, Horizontal x p h ∧ Orth x h u) (gg x p a b)
  rw [sM, r1, S.total] at t1
  have hf' := hf
  simp only [f] at hf'
  rw [S.fibres _ (gg_act S a b), sum_const, smul_eq_mul] at hf'
  have t3 : ∑ u, gg x p a b u = 18 + (lone x p a b).card := by
    unfold gg; rw [sum_add_distrib, S.total, ← card_filter]; congr 2; ext; simp
  have l4 : (lone x p a b).card = 4 := by omega
  rw [hf', r2, t3, l4] at t2
  have ev : (((paired x p).card : ℕ) : ZMod 2) = 0 := by
    have mp : ∀ h ∈ paired x p, Orth x h (mate x p h) ∧ Horizontal x p (mate x p h) := fun h hh => by
      have hk := (mem_paired.1 hh).2
      rw [mate_eq hk]; exact ⟨hk.choose_spec.2, hk.choose_spec.1⟩
    exact even_of_pairs (mate x p) (fun h hh => mem_paired.2 ⟨(mp h hh).2, h, (mem_paired.1 hh).1, osymm (mp h hh).1⟩)
      (fun h hh => mate_mate S (mem_paired.1 hh).1) fun h hh => (orth_ne hx (mp h hh).1).symm
  rw [ZMod.natCast_eq_zero_iff] at ev
  obtain ⟨q, hq⟩ := ev
  refine ⟨q, by omega, hq, by omega, by omega, S.doubles_le, fun h15 => ?_⟩
  -- the sides
  have s1 : ∑ h ∈ hors x p, ((allBases x).filter fun t => h ∈ t).card ≤ (sds x p).card := by
    simp only [card_filter]
    rw [sum_comm, sds, card_filter]
    refine sum_le_sum fun t ht => ?_
    rw [← card_filter]
    split_ifs with c
    · rw [card_le_one]; intro h hh k hk
      obtain ⟨a1, a2⟩ := mem_filter.1 hh
      obtain ⟨b1, b2⟩ := mem_filter.1 hk
      exact S.one_hor ht a2 b2 (mem_hors.1 a1) (mem_hors.1 b1)
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      exact fun h hh ht => c ⟨h, ht, mem_hors.1 hh⟩
  have s2 : (paired x p).card + 2 * (lonely x p).card ≤ ∑ h ∈ hors x p, ((allBases x).filter fun t => h ∈ t).card := by
    rw [hs, sum_union hd]
    refine add_le_add ?_ ?_
    · rw [card_eq_sum_ones]; refine sum_le_sum fun h _ => ?_
      obtain ⟨t, ht, a⟩ := not_bare hc S.pole h
      exact card_pos.2 ⟨t, mem_filter.2 ⟨ht, a⟩⟩
    · rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun h hh => ?_
      obtain ⟨_, _, _, _, _, _, r⟩ := lon h hh; exact r
  omega

/-- **101zi §4, the end**, from 057zk. -/
theorem tightFifteen (Z : AnyTwo) : TightFifteen := by
  intro V _ x p S hc hr h29 h15 h0
  obtain ⟨-, -, -, q, -, hq, -, h7, -, h3⟩ := tight V x p S hc hr (by omega)
  have h3 := h3 h15
  rw [h0, card_empty] at hq
  have hl : hors x p = lonely x p := by
    ext h; rw [mem_hors, mem_lonely]
    exact ⟨fun hh => ⟨hh, fun hk => by have := mem_paired.2 ⟨hh, hk⟩; rw [h0] at this; exact notMem_empty _ this⟩, And.left⟩
  suffices 3 ≤ (lonely x p).card by omega
  rw [← hl]
  by_contra hlt
  have cs : (sds x p).card ≤ ∑ h ∈ hors x p, ((allBases x).filter fun t => h ∈ t).card := by
    refine (card_le_card (t := (hors x p).biUnion fun h => (allBases x).filter fun t => h ∈ t) fun t ht => ?_).trans card_biUnion_le
    obtain ⟨t1, h, ht, hh⟩ := mem_filter.1 ht
    exact mem_biUnion.2 ⟨h, mem_hors.2 hh, mem_filter.2 ⟨t1, ht⟩⟩
  have c6 := S.card_sds
  -- two rays that include all horizontal rays
  obtain ⟨D, sD, -, cD⟩ := exists_subsuperset_card_eq (subset_univ (hors x p)) (by omega : (hors x p).card ≤ 2) (by rw [card_univ]; omega)
  obtain ⟨u, v, n, rfl⟩ := card_eq_two.1 cD
  have := cs.trans (sum_le_sum_of_subset sD)
  rw [sum_pair n] at this
  have := Z V x S.ks (by omega) u v n
  omega

end ExternalSeven
