import FourGapGraphs.Graph

/-!
# The graphs and bases tested in math-model 107h (sections 2 and 3): main theorems

READ THIS.  `exact` and `twice`: if the theorem of 107h fails for a class with its hole, then `K = G - D` is one of the graphs of section 2, and the bases are restored as in section 3.  No
hypothesis besides those of the text; nothing here is a run.
-/

open scoped Classical
open SimpleGraph Finset
open OddCycleMoves
open ThreePartnerPaths (CycleOrThree girth_of count_of)

namespace FourGapGraphs

variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : Finset (Finset V)}

/-! ### Section 3: the groups -/

/-- **Two bases with a common ray `d`**: their other rays are at distance at least three, apart from the way through `d`. -/
theorem far (S : Sys G B) {d : V} {s t : Finset V} (hs : s ∈ B) (ht : t ∈ B) (st : s ≠ t) (ds : d ∈ s) (dt : d ∈ t) {a b : V} (as : a ∈ s) (ad : a ≠ d) (bt : b ∈ t) (bd : b ≠ d) :
    a ≠ b ∧ ¬G.Adj a b ∧ ∀ z, z ≠ d → ¬(G.Adj a z ∧ G.Adj z b) := by
  have ab : a ≠ b := fun e => st (S.eq hs ht ad as ds (e ▸ bt) dt)
  refine ⟨ab, fun h => ?_, fun z zd h => S.sq d a z b zd.symm ab ((S.clique s hs).2 d ds a as ad.symm) h.1 h.2 ((S.clique t ht).2 b bt d dt bd)⟩
  obtain ⟨r, hr, ar, br, dr⟩ := S.all a b d h ((S.clique t ht).2 b bt d dt bd) ((S.clique s hs).2 a as d ds ad)
  exact st ((S.eq hs hr ad as ds ar dr).trans (S.eq hr ht bd br dr bt dt))

/-- **No two groups involve the same two old rays.** -/
theorem no_share (S : Sys G B) {d d' a b : V} (dd : d ≠ d') (ab : a ≠ b) (h1 : ∃ t ∈ B, d ∈ t ∧ a ∈ t) (h2 : ∃ t ∈ B, d ∈ t ∧ b ∈ t) (h3 : ∃ t ∈ B, d' ∈ t ∧ a ∈ t) (h4 : ∃ t ∈ B, d' ∈ t ∧ b ∈ t)
    (o : d ≠ a ∧ d ≠ b ∧ d' ≠ a ∧ d' ≠ b) : False := by
  obtain ⟨t1, h1, x1, y1⟩ := h1; obtain ⟨t2, h2, x2, y2⟩ := h2; obtain ⟨t3, h3, x3, y3⟩ := h3; obtain ⟨t4, h4, x4, y4⟩ := h4
  exact S.sq d a d' b dd ab ((S.clique _ h1).2 _ x1 _ y1 o.1) ((S.clique _ h3).2 _ y3 _ x3 o.2.2.1.symm) ((S.clique _ h4).2 _ x4 _ y4 o.2.2.2) ((S.clique _ h2).2 _ y2 _ x2 o.2.1.symm)

/-- **The discarded cases**: no independent set of `K` meets every base. -/
theorem no_selection (S : Sys G B) (D I : Finset V) (off : ∀ v ∈ I, v ∉ D) (ind : ∀ v ∈ I, ∀ w ∈ I, ¬(rem G D).Adj v w) (meet : ∀ t ∈ B, ∃ v ∈ I, v ∈ t) : False :=
  S.none ⟨I, fun v hv w hw a => ind v hv w hw ⟨a, off v hv, off w hw⟩, meet⟩

/-- **The counts**: if `D` meets the bases `#B + b` times, the excess of all rays of `K` over one, and two at a mark, is `2 #B - b - |K| - ℓ`. -/
theorem excess (S : Sys G B) {D : Finset V} {b : ℕ} (total : ∑ t ∈ B, #(t ∩ D) = #B + b) (two : ∀ v, Mark (rem G D) v → 2 ≤ mul B v) (nD : ∀ v, Mark (rem G D) v → v ∉ D) :
    (∀ v, 1 ≤ mul B v) ∧ ∑ v ∈ univ \ D, (mul B v - if Mark (rem G D) v then 2 else 1) + (#(univ \ D) + #{v | Mark (rem G D) v} + b) = 2 * #B := by
  have one : ∀ v, 1 ≤ mul B v := fun v => by
    obtain ⟨t, ht, h⟩ := S.covered v; exact card_pos.2 ⟨t, mem_filter.2 ⟨ht, h⟩⟩
  refine ⟨one, ?_⟩
  have e : ∑ v ∈ univ \ D, mul B v + (#B + b) = 3 * #B := by
    rw [OddCycleMoves.sum_mul, ← total, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun t ht => ?_
    rw [show t ∩ (univ \ D) = t \ D by ext; simp, card_sdiff_add_card_inter, (S.clique t ht).1]
  have e2 : ∑ v ∈ univ \ D, mul B v = ∑ v ∈ univ \ D, (mul B v - if Mark (rem G D) v then 2 else 1) + ∑ v ∈ univ \ D, (1 + if Mark (rem G D) v then 1 else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have := one v
    split_ifs with m
    · have := two v m; omega
    · omega
  have e3 : ∑ v ∈ univ \ D, (1 + if Mark (rem G D) v then 1 else 0) = #(univ \ D) + #{v | Mark (rem G D) v} := by
    rw [sum_add_distrib, ← card_eq_sum_ones, ← card_filter]
    congr 2; ext v; simp only [mem_filter, mem_sdiff, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨nD v h, h⟩⟩
  omega

/-! ### Failure of the theorem gives four gaps -/

theorem of_failure {K : SimpleGraph V} (g : Girth K) (n2 : ¬Two K) (m : ∃ v, Mark K v) (U : Finset V) (hU : ∀ v w, K.Adj v w → v ∈ U) (fail : ¬CycleOrThree K) (few : #U ≤ #{v | Mark K v} + 18) :
    ∃ n f, Ring K n f ∧ Mark K (f 0) ∧ Starting K n f U := by
  obtain ⟨z, mz⟩ := m
  rw [two_iff] at n2
  push Not at n2
  obtain ⟨u, p, hp, odd⟩ := n2
  have hz := mz u p hp odd
  have R := ring_of (hp.rotate hz) (by rw [Walk.length_rotate]; exact odd)
  have m0 : Mark K ((p.rotate z hz).getVert 0) := by simpa using mz
  refine ⟨_, _, R, m0, starting g R m0 U hU ?_ few⟩
  rcases shape R with h | ⟨h1, h2, h3⟩
  · exact (fail (Or.inl ⟨_, _, R, h⟩)).elim
  · by_contra k
    exact fail (Or.inr ⟨h1, h2, by omega⟩)

theorem marks_four {K : SimpleGraph V} {n : ℕ} {f : ℕ → V} {U : Finset V} (R : Ring K n f) (s : Starting K n f U) : 4 ≤ #{v | Mark K v} := by
  rw [← card_places R, ← s.four]; exact card_le_card (filter_subset _ _)

/-- **An exact transversal** (`b = 0`), any multiplicities. -/
theorem exact (S : Sys G B) (h13 : #B ≤ 13) {D : Finset V} (e : Exact B D) (m : ∃ v, Mark (rem G D) v) (fail : ¬CycleOrThree (rem G D)) :
    (∃ n f, Ring (rem G D) n f ∧ Mark (rem G D) (f 0) ∧ Starting (rem G D) n f (univ \ D)) ∧
    -- no isolated ray in `K`; the counts
    (∀ v ∉ D, ∃ w, (rem G D).Adj v w) ∧ (∀ v ∉ D, 1 ≤ mul B v ∧ mul B v ≤ 4) ∧ (∀ v, Mark (rem G D) v → 2 ≤ mul B v) ∧
    ∑ v ∈ univ \ D, (mul B v - if Mark (rem G D) v then 2 else 1) ≤ 2 := by
  have sh := fun v (m : Mark (rem G D) v) => e.shared S m
  have tot : ∑ t ∈ B, #(t ∩ D) = #B + 0 := by rw [sum_congr rfl e, sum_const, smul_eq_mul, mul_one, add_zero]
  have nD := fun v (m : Mark (rem G D) v) => m.notMem (e.not_two S)
  obtain ⟨one, ex⟩ := excess S tot sh nD
  have gi := girth_of S fun t ht => (e t ht).ge
  have hU : ∀ v w, (rem G D).Adj v w → v ∈ univ \ D := fun v w a => mem_sdiff.2 ⟨mem_univ _, a.2.1⟩
  have few : #(univ \ D) ≤ #{v | Mark (rem G D) v} + 18 := by
    rcases shape_le gi (e.not_two S) m _ hU with h | ⟨h1, h2, h3⟩
    · exact (fail (Or.inl h.1)).elim
    · have k4 : 4 ≤ Fintype.card (moves (rem G D)).ConnectedComponent := by by_contra k; exact fail (Or.inr ⟨h1, h2, by omega⟩)
      have : Fintype.card (moves (rem G D)).ConnectedComponent ≤ #{v | Mark (rem G D) v} := ThreePartnerPaths.paths_le_marks (G := G) D
      omega
  obtain ⟨n, f, R, m0, s⟩ := of_failure gi (e.not_two S) m _ hU fail few
  have m4 := marks_four R s
  have le := gaps_le gi R m0 _ hU
  rw [s.four] at le
  have ex2 : ∑ v ∈ univ \ D, (mul B v - if Mark (rem G D) v then 2 else 1) ≤ 2 := by omega
  refine ⟨⟨n, f, R, m0, s⟩, fun v hv => ?_, fun v hv => ⟨one v, ?_⟩, sh, ex2⟩
  · obtain ⟨t, ht, h⟩ := S.covered v
    obtain ⟨a, a1, a2, a3, -⟩ := S.pair ht (e t ht) h hv
    exact ⟨a, (S.clique t ht).2 v h a a1 a3.symm, hv, a2⟩
  · have := single_le_sum (f := fun v => mul B v - if Mark (rem G D) v then 2 else 1) (fun _ _ => Nat.zero_le _) (mem_sdiff.2 ⟨mem_univ v, hv⟩)
    have := this.trans ex2
    split_ifs at this <;> omega

/-- **The hole in the second case**: `D = C ∪ {y}` meets one base twice.  That base is `{y, c, s}` with `c` in `C`; the hole `y` is in exactly one other base `{y, p, q}`, with `p`, `q` in `K`,
and these are at distance at least three from the singleton `s`, apart from the way through `y`. -/
theorem hole (S : Sys G B) (fl : Flat B) {y : V} {C : Finset V} (yC : y ∉ C) (iC : ∀ a ∈ C, ∀ b ∈ C, ¬G.Adj a b)
    (tw : ∃ t ∈ B, #(t ∩ insert y C) = 2 ∧ ∀ s ∈ B, s ≠ t → #(s ∩ insert y C) = 1) :
    ∃ c ∈ C, ∃ s p q, s ∉ insert y C ∧ p ∉ insert y C ∧ q ∉ insert y C ∧ ({y, c, s} : Finset V) ∈ B ∧ ({y, p, q} : Finset V) ∈ B ∧ c ≠ s ∧ p ≠ q ∧
      (∀ t ∈ B, y ∈ t → t = {y, c, s} ∨ t = {y, p, q}) ∧ (∀ t ∈ B, t ≠ {y, c, s} → #(t ∩ insert y C) = 1) ∧
      ∀ r, r = p ∨ r = q → r ≠ s ∧ ¬G.Adj r s ∧ ∀ z, z ≠ y → ¬(G.Adj r z ∧ G.Adj z s) := by
  obtain ⟨t, ht, t2, ot⟩ := tw
  have c1 : ∀ r ∈ B, #(r ∩ C) ≤ 1 := fun r hr => card_le_one.2 fun a ha b hb => by
    by_contra n
    exact iC a (mem_inter.1 ha).2 b (mem_inter.1 hb).2 ((S.clique r hr).2 a (mem_inter.1 ha).1 b (mem_inter.1 hb).1 n)
  have yt : y ∈ t := by
    by_contra k
    have := c1 t ht
    rw [inter_insert_of_notMem k] at t2; omega
  have third : ∀ r ∈ B, y ∈ r → ∀ a ∈ r, a ≠ y → ∃ b, b ≠ y ∧ b ≠ a ∧ r = {y, a, b} := fun r hr yr a ar ay => by
    have h3 := (S.clique r hr).1
    have : #((r.erase y).erase a) = 1 := by rw [card_erase_of_mem (mem_erase.2 ⟨ay, ar⟩), card_erase_of_mem yr, h3]
    obtain ⟨b, hb⟩ := card_eq_one.1 this
    have bm : b ∈ (r.erase y).erase a := by rw [hb]; exact mem_singleton_self _
    have b1 := (mem_erase.1 bm).1; have b2 := (mem_erase.1 (mem_erase.1 bm).2).1
    refine ⟨b, b2, b1, ?_⟩
    rw [← insert_erase yr, ← insert_erase (mem_erase.2 ⟨ay, ar⟩), hb]
  obtain ⟨c, hc⟩ : (t ∩ C).Nonempty := by
    rw [inter_insert_of_mem yt, card_insert_of_notMem fun h => yC (mem_inter.1 h).2] at t2
    exact card_pos.1 (by omega)
  obtain ⟨ct, cC⟩ := mem_inter.1 hc
  have cy : c ≠ y := fun e => yC (e ▸ cC)
  obtain ⟨s, sy, sc, et⟩ := third t ht yt c ct cy
  have st : s ∈ t := by rw [et]; simp
  have sC : s ∉ insert y C := fun h => sc (card_le_one.1 (c1 t ht) s (mem_inter.2 ⟨st, (mem_insert.1 h).resolve_left sy⟩) c hc)
  -- a second base through the hole
  obtain ⟨r, hr, yr, rt⟩ : ∃ r ∈ B, y ∈ r ∧ r ≠ t := by
    by_contra k
    push Not at k
    refine S.none ⟨C, iC, fun r hr => ?_⟩
    by_cases yr : y ∈ r
    · rw [k r hr yr]; exact ⟨c, cC, ct⟩
    · have hne : r ≠ t := fun e => yr (e ▸ yt)
      have := ot r hr hne
      rw [inter_insert_of_notMem yr] at this
      obtain ⟨a, ha⟩ := card_pos.1 (show 0 < #(r ∩ C) by omega)
      exact ⟨a, (mem_inter.1 ha).2, (mem_inter.1 ha).1⟩
  have rC : ∀ a ∈ r, a ≠ y → a ∉ insert y C := fun a ar ay h => by
    have := ot r hr rt
    exact ay (card_le_one.1 this.le a (mem_inter.2 ⟨ar, h⟩) y (mem_inter.2 ⟨yr, mem_insert_self _ _⟩))
  obtain ⟨p, pr, py⟩ : ∃ p ∈ r, p ≠ y := by
    obtain ⟨p, hp, h⟩ := exists_mem_notMem_of_card_lt_card (s := {y}) (t := r) (by rw [(S.clique r hr).1, card_singleton]; norm_num)
    exact ⟨p, hp, by simpa using h⟩
  obtain ⟨q, qy, qp, er⟩ := third r hr yr p pr py
  have qr : q ∈ r := by rw [er]; simp
  refine ⟨c, cC, s, p, q, sC, rC p pr py, rC q qr qy, et ▸ ht, er ▸ hr, sc.symm, qp.symm, fun t' ht' yt' => ?_, fun t' ht' n => ot t' ht' (et ▸ n), fun a ha => ?_⟩
  · rw [← et, ← er]
    by_contra k
    rw [not_or] at k
    have : #({t, r, t'} : Finset (Finset V)) ≤ mul B y := card_le_card fun z hz => by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl; exacts [mem_filter.2 ⟨ht, yt⟩, mem_filter.2 ⟨hr, yr⟩, mem_filter.2 ⟨ht', yt'⟩]
    rw [card_eq_three.2 ⟨t, r, t', rt.symm, Ne.symm k.1, Ne.symm k.2, rfl⟩] at this
    have := fl y; omega
  · rcases ha with rfl | rfl
    exacts [far S hr ht rt yr yt pr py st sy, far S hr ht rt yr yt qr qy st sy]

/-- **One base met twice** (`b = 1`), every ray in at most two bases: four six-cycles and at most one further ray. -/
theorem twice (S : Sys G B) (fl : Flat B) (h13 : #B ≤ 13) {D : Finset V} (g : Good G B D 1) (m : ∃ v, Mark (rem G D) v) (fail : ¬CycleOrThree (rem G D)) :
    ∃ n f, Ring (rem G D) n f ∧ Mark (rem G D) (f 0) ∧ Starting (rem G D) n f (univ \ D) ∧ #(Rest (rem G D) n f (univ \ D)) ≤ 1 ∧ (∀ i ∈ gaps (rem G D) n f, Cyc (rem G D) (Blk (rem G D) n f i) 6) ∧
      #{v | Mark (rem G D) v} = 4 := by
  have c := g.count S
  have hU : ∀ v w, (rem G D).Adj v w → v ∈ univ \ D := fun v w a => mem_sdiff.2 ⟨mem_univ _, a.2.1⟩
  have few : #(univ \ D) ≤ #{v | Mark (rem G D) v} + 18 := by
    rcases shape_le (g.girth S) g.odd m _ hU with h | ⟨h1, h2, h3⟩
    · exact (fail (Or.inl h.1)).elim
    · have k4 : 4 ≤ Fintype.card (moves (rem G D)).ConnectedComponent := by by_contra k; exact fail (Or.inr ⟨h1, h2, by omega⟩)
      have : Fintype.card (moves (rem G D)).ConnectedComponent ≤ #{v | Mark (rem G D) v} := ThreePartnerPaths.paths_le_marks (G := G) D
      omega
  obtain ⟨n, f, R, m0, s⟩ := of_failure (g.girth S) g.odd m _ hU fail few
  have m4 := marks_four R s
  have le := gaps_le (g.girth S) R m0 _ hU
  rw [s.four] at le
  refine ⟨n, f, R, m0, s, ?_, ?_, by omega⟩
  · rcases s.size with h | h <;> omega
  · rcases s.size with h | h; exacts [h.1, by omega]

end FourGapGraphs
