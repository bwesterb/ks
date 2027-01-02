import FlatThirteen.Statement
import GeneratingMinimum.Two

/-!
# No flat system on 29 covered rays with thirteen bases (math-model 097l): proofs

READ THIS.  `noFlat`, `oneOrTwo`; section 1: `blocked`, `axis_unique`, `old`; section 2: `exchange`, `one_each`; section 3: `sole`; the `k` of the text: `k_eq`.
-/

open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open OneCut (RayCritical)
open LooseFull (Flat kk)
open InternalRays (NoFull)
open NoSharedExtra (IsMatching)
open GeneratingMinimum (no_ks)

namespace FlatThirteen
variable {V : Type} [Fintype V] {x : V → E}

theorem sq (k : IsKS x) {r z p q : V} (rz : r ≠ z) (pq : p ≠ q) (a : (orthGraph x).Adj r p) (b : (orthGraph x).Adj r q) (c : (orthGraph x).Adj z p) (d : (orthGraph x).Adj z q) : False :=
  EndPrices.noSquare_of (G := orthGraph x) (x := x) ⟨k.ne_zero, k.not_parallel, fun _ _ h => h.2⟩ r z p q rz pq a b c d

theorem ad {t : Finset V} (ht : t ∈ bases (orthGraph x)) {p q : V} (pt : p ∈ t) (qt : q ∈ t) (n : p ≠ q) : (orthGraph x).Adj p q := (mem_bases.1 ht).1 _ pt _ qt n

theorem third {t : Finset V} (ht : t ∈ bases (orthGraph x)) {p q : V} (pt : p ∈ t) (qt : q ∈ t) (n : p ≠ q) : ∃ r ∈ t, r ≠ p ∧ r ≠ q ∧ t = {p, q, r} := by
  obtain ⟨r, hr⟩ := card_pos.1 (show 0 < #((t.erase p).erase q) by rw [card_erase_of_mem (mem_erase.2 ⟨n.symm, qt⟩), card_erase_of_mem pt, (mem_bases.1 ht).2]; omega)
  obtain ⟨rq, h⟩ := mem_erase.1 hr; obtain ⟨rp, rt⟩ := mem_erase.1 h
  refine ⟨r, rt, rp, rq, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  · rw [(mem_bases.1 ht).2, card_eq_three.2 ⟨p, q, r, n, rp.symm, rq.symm, rfl⟩]

/-- A ray at a right angle to two rays of a base is its third ray. -/
theorem in_base (k : IsKS x) {t : Finset V} (ht : t ∈ bases (orthGraph x)) {p q z : V} (pt : p ∈ t) (qt : q ∈ t) (n : p ≠ q) (a : (orthGraph x).Adj z p) (b : (orthGraph x).Adj z q) : z ∈ t := by
  obtain ⟨r, rt, rp, rq, -⟩ := third ht pt qt n
  by_contra h
  exact sq k (fun e => h (by rw [e]; exact rt)) n a b (ad ht rt pt rp) (ad ht rt qt rq)

theorem base_mk {a b c : V} (ab : (orthGraph x).Adj a b) (ac : (orthGraph x).Adj a c) (bc : (orthGraph x).Adj b c) : ({a, b, c} : Finset V) ∈ bases (orthGraph x) :=
  SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨ab, ac, bc⟩)

variable {S F : Finset V}

/-- Section 1: an axis without a blocker could be added. -/
theorem blocked (k : IsKS x) (s : Seven x S F) : ∀ a ∈ F, ∃ v ∈ S, (orthGraph x).Adj a v := fun a aF => by
  by_contra no; push Not at no
  refine no_ks k (c := insert a (S : Set V)) ?_ fun t ht => ?_
  · rintro p (rfl | hp) q (rfl | hq) r
    exacts [r.ne rfl, no q hq r, no p hp r.symm, s.indep p hp q hq r]
  · by_cases e : t = F
    · exact ⟨a, by rw [e]; exact aF, Or.inl rfl⟩
    · obtain ⟨v, a, b⟩ := s.met t ht e; exact ⟨v, b, Or.inr a⟩

theorem axis_unique (k : IsKS x) (s : Seven x S F) {a b v : V} (aF : a ∈ F) (bF : b ∈ F) (vS : v ∈ S) (h : (orthGraph x).Adj a v) (h' : (orthGraph x).Adj b v) : a = b := by
  by_contra n; exact s.missed v vS (in_base k s.base aF bF n h.symm h'.symm)

theorem matching_of (s : Seven x S F) : IsMatching x {v ∈ S | mul (orthGraph x) v = 2} :=
  ⟨fun _ h => (mem_filter.1 h).2, fun t ht u hu v hv ut vt => by by_contra n; exact s.indep u (mem_filter.1 hu).1 v (mem_filter.1 hv).1 (ad ht ut vt n)⟩

theorem old (fl : Flat x) (nf : NoFull x) (five : ∀ M : Finset V, IsMatching x M → #M ≤ 5) (s : Seven x S F) : ∀ a ∈ F, mul (orthGraph x) a = 2 →
    ∃ m ∈ S, mul (orthGraph x) m = 2 ∧ ∃ p, mul (orthGraph x) p = 1 ∧ a ≠ m ∧ a ≠ p ∧ m ≠ p ∧ {a, m, p} ∈ bases (orthGraph x) ∧ {a, m, p} ≠ F := fun a aF a2 => by
  obtain ⟨A, hA, B, hB, AB, aA, aB, only⟩ := NoSharedExtra.two_bases a2
  obtain ⟨C, hC, aC, CF, onC⟩ : ∃ C ∈ bases (orthGraph x), a ∈ C ∧ C ≠ F ∧ ∀ t ∈ bases (orthGraph x), a ∈ t → t = F ∨ t = C := by
    rcases only F s.base aF with e | e
    · exact ⟨B, hB, aB, fun h => AB (h.trans e).symm, fun t ht h => by rw [e]; exact only t ht h⟩
    · exact ⟨A, hA, aA, fun h => AB (h.trans e), fun t ht h => by rw [e]; exact (only t ht h).symm⟩
  have aS : a ∉ S := fun h => s.missed a h aF
  obtain ⟨m, mS, m2, mC⟩ : ∃ m ∈ S, mul (orthGraph x) m = 2 ∧ m ∈ C := by
    by_contra no; push Not at no
    have M := matching_of s
    have free : ∀ v ∈ ({v ∈ S | mul (orthGraph x) v = 2} : Finset V), ∀ t ∈ bases (orthGraph x), a ∈ t → v ∉ t := fun v hv t ht h vt => by
      obtain ⟨vS, v2⟩ := mem_filter.1 hv
      rcases onC t ht h with e | e
      · exact s.missed v vS (e ▸ vt)
      · exact no v vS v2 (e ▸ vt)
    have := five (insert a {v ∈ S | mul (orthGraph x) v = 2}) ⟨fun v hv => by
        rcases mem_insert.1 hv with rfl | hv; exacts [a2, M.1 v hv], fun t ht u hu v hv ut vt => by
        rcases mem_insert.1 hu with rfl | h1 <;> rcases mem_insert.1 hv with rfl | h2
        exacts [rfl, absurd vt (free v h2 t ht ut), absurd ut (free u h1 t ht vt), M.2 t ht u h1 v h2 ut vt]⟩
    rw [card_insert_of_notMem fun h => aS (mem_filter.1 h).1, s.five] at this; omega
  have am : a ≠ m := fun e => aS (e ▸ mS)
  obtain ⟨p, pC, pa, pm, e⟩ := third hC aC mC am
  refine ⟨m, mS, m2, p, (fl.once_or_twice p).resolve_right fun p2 => nf C hC fun v hv => ?_, am, pa.symm, pm.symm, e ▸ hC, e ▸ CF⟩
  rw [e] at hv; simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

/-- Section 3: **a sole blocker** has a side whose two mates are blocked by other choices. -/
theorem sole (k : IsKS x) (s : Seven x S F) : ∀ a ∈ F, ∀ y ∈ S, (orthGraph x).Adj a y → (∀ z ∈ S, (orthGraph x).Adj a z → z = y) →
    ∃ t ∈ bases (orthGraph x), y ∈ t ∧ a ∉ t ∧ ∀ z ∈ t, z ≠ y → ∃ w ∈ S, w ≠ y ∧ (orthGraph x).Adj z w := fun a aF y yS ay only => by
  by_contra no; push Not at no
  have ch : ∀ t, ∃ z, t ∈ bases (orthGraph x) → y ∈ t → a ∉ t → z ∈ t ∧ z ≠ y ∧ ∀ w ∈ S, w ≠ y → ¬(orthGraph x).Adj z w := fun t => by
    by_cases h : t ∈ bases (orthGraph x) ∧ y ∈ t ∧ a ∉ t
    · obtain ⟨z, h⟩ := no t h.1 h.2.1 h.2.2; exact ⟨z, fun _ _ _ => h⟩
    · exact ⟨y, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose g hg using ch
  let T : Set V := {z | ∃ t ∈ bases (orthGraph x), y ∈ t ∧ a ∉ t ∧ g t = z}
  let R : Set V := {v | v ∈ S ∧ v ≠ y}
  have aR : ∀ v ∈ R, ¬(orthGraph x).Adj a v := fun v hv h => hv.2 (only v hv.1 h)
  have TR : ∀ z ∈ T, ∀ v ∈ R, ¬(orthGraph x).Adj z v := by
    rintro _ ⟨t, ht, yt, a_t, rfl⟩ v hv; exact (hg t ht yt a_t).2.2 v hv.1 hv.2
  have aT : ∀ z ∈ T, ¬(orthGraph x).Adj a z := by
    rintro _ ⟨t, ht, yt, a_t, rfl⟩ h
    obtain ⟨h1, h2, -⟩ := hg t ht yt a_t
    exact a_t (in_base k ht yt h1 h2.symm ay h)
  have TT : ∀ z ∈ T, ∀ z' ∈ T, ¬(orthGraph x).Adj z z' := by
    rintro _ ⟨t, ht, yt, a_t, rfl⟩ _ ⟨r, hr, yr, ar, rfl⟩ h
    obtain ⟨h1, h2, -⟩ := hg t ht yt a_t
    obtain ⟨k1, k2, -⟩ := hg r hr yr ar
    have m : g r ∈ t := in_base k ht yt h1 h2.symm (ad hr k1 yr k2) h.symm
    obtain ⟨-, n⟩ := third ht yt m k2.symm
    have e : t = r := by
      refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [(mem_bases.1 ht).2, (mem_bases.1 hr).2])
      by_cases zy : z = y
      · rw [zy]; exact yr
      by_cases zg : z = g r
      · rw [zg]; exact k1
      exact in_base k hr yr k1 k2.symm (ad ht hz yt zy) (ad ht hz m zg)
    rw [e] at h; exact h.ne rfl
  refine no_ks k (c := insert a (R ∪ T)) ?_ fun t ht => ?_
  · rintro p (rfl | hp | hp) q (rfl | hq | hq) r
    exacts [r.ne rfl, aR q hq r, aT q hq r, aR p hp r.symm, s.indep p hp.1 q hq.1 r, TR q hq p hp r.symm, aT p hp r.symm, TR p hp q hq r, TT p hp q hq r]
  · by_cases e : t = F
    · exact ⟨a, by rw [e]; exact aF, Or.inl rfl⟩
    · obtain ⟨v, vS, vt⟩ := s.met t ht e
      by_cases vy : v = y
      · rw [vy] at vt
        by_cases a_t : a ∈ t
        · exact ⟨a, a_t, Or.inl rfl⟩
        · exact ⟨g t, (hg t ht vt a_t).1, Or.inr (Or.inr ⟨t, ht, vt, a_t, rfl⟩)⟩
      · exact ⟨v, vt, Or.inr (Or.inl ⟨vS, vy⟩)⟩

/-- Five ordinary and two private independent rays meet twelve bases, so all but the missed one. -/
theorem seven_of (fl : Flat x) (indep : ∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b) (five : #{v ∈ S | mul (orthGraph x) v = 2} = 5) (two : #{v ∈ S | mul (orthGraph x) v = 1} = 2)
    (base : F ∈ bases (orthGraph x)) (missed : ∀ v ∈ S, v ∉ F) : Seven x S F := by
  have split : ({v ∈ S | ¬mul (orthGraph x) v = 2} : Finset V) = {v ∈ S | mul (orthGraph x) v = 1} := filter_congr fun v _ => by have := fl.once_or_twice v; omega
  refine ⟨indep, five, two, ?_, base, missed, fun t ht n => ?_⟩
  · have := card_filter_add_card_filter_not (s := S) fun v => mul (orthGraph x) v = 2
    rw [split, five, two] at this; exact this.symm
  · by_contra no; push Not at no
    have m := SevenChoices.card_met (x := x) S fun t ht u hu v hv ut vt => by by_contra n; exact indep u hu v hv (ad ht ut vt n)
    have e : ∑ v ∈ S, mul (orthGraph x) v = 12 := by
      rw [← sum_filter_add_sum_filter_not S fun v => mul (orthGraph x) v = 2, split, sum_congr rfl fun v hv => (mem_filter.1 hv).2, sum_congr (s₁ := {v ∈ S | mul (orthGraph x) v = 1}) rfl fun v hv => (mem_filter.1 hv).2]
      simp [five, two]
    have a := card_filter_add_card_filter_not (s := bases (orthGraph x)) fun t => ∃ v ∈ S, v ∈ t
    have b : 2 ≤ #{t ∈ bases (orthGraph x) | ¬∃ v ∈ S, v ∈ t} := by
      rw [← card_pair n]; refine card_le_card fun r hr => ?_
      rcases mem_insert.1 hr with rfl | hr
      · exact mem_filter.2 ⟨ht, fun ⟨v, a, b⟩ => no v a b⟩
      · rw [mem_singleton.1 hr]; exact mem_filter.2 ⟨base, fun ⟨v, a, b⟩ => missed v a b⟩
    rw [fl.thirteen] at a; omega

/-- **The exchange of section 2.** -/
theorem exchange (fl : Flat x) (s : Seven x S F) {a y : V} {t : Finset V} (aF : a ∈ F) (yS : y ∈ S) (only : ∀ z ∈ S, (orthGraph x).Adj a z → z = y) (e : mul (orthGraph x) a = mul (orthGraph x) y)
    (ht : t ∈ bases (orthGraph x)) (yt : y ∈ t) (a_t : a ∉ t) : Seven x (insert a (S.erase y)) t := by
  have aS : a ∉ S := fun h => s.missed a h aF
  have cnt : ∀ n, #{v ∈ insert a (S.erase y) | mul (orthGraph x) v = n} = #{v ∈ S | mul (orthGraph x) v = n} := fun n => by
    rw [filter_insert, filter_erase, e]
    split_ifs with h
    · rw [card_insert_of_notMem fun h => aS (mem_filter.1 (mem_of_mem_erase h)).1, card_erase_add_one (mem_filter.2 ⟨yS, h⟩)]
    · exact congrArg card (erase_eq_of_notMem fun k => h (mem_filter.1 k).2)
  have fr : ∀ v ∈ S.erase y, ¬(orthGraph x).Adj a v := fun v hv h => (mem_erase.1 hv).1 (only v (mem_erase.1 hv).2 h)
  refine seven_of fl ?_ (by rw [cnt, s.five]) (by rw [cnt, s.two]) ht fun v hv vt => ?_
  · intro p hp q hq r
    rcases mem_insert.1 hp with rfl | h1 <;> rcases mem_insert.1 hq with rfl | h2
    exacts [r.ne rfl, fr q h2 r, fr p h1 r.symm, s.indep p (mem_of_mem_erase h1) q (mem_of_mem_erase h2) r]
  · rcases mem_insert.1 hv with rfl | hv
    · exact a_t vt
    · exact s.indep v (mem_of_mem_erase hv) y yS (ad ht vt yt (ne_of_mem_erase hv))

theorem blockers (k : IsKS x) (s : Seven x S F) : ∑ a ∈ F, #{v ∈ S | (orthGraph x).Adj a v} + hh x S F = 7 := by
  rw [← s.seven, hh, ← card_biUnion fun a ha b hb n => disjoint_left.2 fun v h h' => n (axis_unique k s ha hb (mem_filter.1 h).1 (mem_filter.1 h).2 (mem_filter.1 h').2),
    ← card_filter_add_card_filter_not (s := S) fun v => ∀ a ∈ F, ¬(orthGraph x).Adj a v, add_comm]
  congr 2; ext v; simp only [mem_biUnion, mem_filter]; push Not; tauto

theorem h_le (k : IsKS x) (s : Seven x S F) : hh x S F ≤ 4 := by
  have := blockers k s
  have l : ∑ a ∈ F, 1 ≤ ∑ a ∈ F, #{v ∈ S | (orthGraph x).Adj a v} := sum_le_sum fun a ha => by
    obtain ⟨v, h1, h2⟩ := blocked k s a ha; exact card_pos.2 ⟨v, mem_filter.2 ⟨h1, h2⟩⟩
  rw [sum_const, smul_eq_mul, mul_one, (mem_bases.1 s.base).2] at l; omega

/-- With four interior choices each axis has exactly one blocker. -/
theorem one_each (k : IsKS x) (s : Seven x S F) (four : 4 ≤ hh x S F) : ∀ a ∈ F, ∃! v, v ∈ S ∧ (orthGraph x).Adj a v := fun a ha => by
  have := blockers k s
  rw [← add_sum_erase F _ ha] at this
  have l : ∑ a ∈ F.erase a, 1 ≤ ∑ a ∈ F.erase a, #{v ∈ S | (orthGraph x).Adj a v} := sum_le_sum fun a ha => by
    obtain ⟨v, h1, h2⟩ := blocked k s a (mem_of_mem_erase ha); exact card_pos.2 ⟨v, mem_filter.2 ⟨h1, h2⟩⟩
  rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem ha, (mem_bases.1 s.base).2] at l
  obtain ⟨v, h1, h2⟩ := blocked k s a ha
  refine ⟨v, ⟨h1, h2⟩, fun w hw => ?_⟩
  exact card_le_one.1 (show #{v ∈ S | (orthGraph x).Adj a v} ≤ 1 by omega) w (mem_filter.2 hw) v (mem_filter.2 ⟨h1, h2⟩)

theorem q_le (nf : NoFull x) (s : Seven x S F) : qq x F ≤ 2 := by
  have h := nf F s.base
  unfold LooseFull.Full at h; push Not at h
  obtain ⟨a, aF, a2⟩ := h
  have := card_lt_card (show {a ∈ F | mul (orthGraph x) a = 2} ⊂ F from filter_ssubset.2 ⟨a, aF, a2⟩)
  rw [(mem_bases.1 s.base).2] at this; unfold qq; omega

/-- All reached selections are of the same kind, if none has fewer than four interior choices. -/
theorem reach (fl : Flat x) (s : Seven x S F) (least : ∀ S' F', Seven x S' F' → 4 ≤ hh x S' F') {S' F' : Finset V} (r : Reach x S F S' F') : Seven x S' F' := by
  induction r with
  | start => exact s
  | move _ ha hy ay e ht yt a_t ih =>
    refine exchange fl ih ha hy (fun z hz az => ?_) e ht yt a_t
    exact (one_each fl.ks ih (least _ _ ih) _ ha).unique ⟨hz, az⟩ ⟨hy, ay⟩

/-- The `k` of the text: sum over the neighbours `y` of the number of bases of `y` without `v`, so `r(y) - 1` for a mate and `r(y)` for an extra neighbour. -/
theorem k_eq (k : IsKS x) (v : V) : kk (orthGraph x) v = ∑ y with (orthGraph x).Adj v y, #{t ∈ bases (orthGraph x) | y ∈ t ∧ v ∉ t} := by
  rw [← card_biUnion fun a ha b hb n => disjoint_left.2 fun t h h' => ?_]
  · unfold kk; congr 1; ext t; simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨a, b, y, c, d⟩ => ⟨y, d, a, c, b⟩, fun ⟨y, d, a, c, b⟩ => ⟨a, b, y, c, d⟩⟩
  · obtain ⟨ht, a1, a2⟩ := mem_filter.1 h; obtain ⟨-, b1, -⟩ := mem_filter.1 h'
    exact a2 (in_base k ht a1 b1 n (mem_filter.1 ha).2 (mem_filter.1 hb).2)

/-- Three priorities: least `f`, then greatest `g`, then greatest `h`. -/
theorem priorities {A : Type} [Fintype A] (P : A → Prop) (f g h : A → ℕ) (ne : ∃ a, P a) : ∃ a, P a ∧ (∀ b, P b → f a ≤ f b) ∧ ∀ b, P b → f b = f a → g b ≤ g a ∧ (g b = g a → h b ≤ h a) := by
  obtain ⟨a0, h0⟩ := ne
  obtain ⟨a, ha, m1⟩ := exists_min_image (univ.filter P) f ⟨a0, by simpa using h0⟩
  obtain ⟨b, hb, m2⟩ := exists_max_image (univ.filter fun c => P c ∧ f c = f a) g ⟨a, by simpa using ha⟩
  obtain ⟨c, hc, m3⟩ := exists_max_image (univ.filter fun c => (P c ∧ f c = f a) ∧ g c = g b) h ⟨b, by simpa using hb⟩
  simp only [mem_filter, mem_univ, true_and] at ha m1 hb m2 hc m3
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  exact ⟨c, c1, fun d hd => by rw [c2]; exact m1 d hd, fun d hd e => ⟨by rw [c3]; exact m2 d ⟨hd, e.trans c2⟩, fun e' => m3 d ⟨⟨hd, e.trans c2⟩, e'.trans c3⟩⟩⟩

theorem exists_seven (fl : Flat x) {M : Finset V} {p q : V} (c : SevenChoices.FiveTwo x M p q) : ∃ S F, Seven x S F := by
  obtain ⟨pq, p1, q1⟩ := c.privates
  have pM : p ∉ M := fun h => by have := c.ordinary p h; omega
  have qM : q ∉ M := fun h => by have := c.ordinary q h; omega
  have a := card_filter_add_card_filter_not (s := bases (orthGraph x)) fun t => ∃ v ∈ insert p (insert q M), v ∈ t
  rw [c.meets, fl.thirteen] at a
  obtain ⟨F, hF⟩ := card_pos.1 (show 0 < #{t ∈ bases (orthGraph x) | ¬∃ v ∈ insert p (insert q M), v ∈ t} by omega)
  obtain ⟨F1, F2⟩ := mem_filter.1 hF
  refine ⟨insert p (insert q M), F, seven_of fl c.indep ?_ ?_ F1 fun v a b => F2 ⟨v, a, b⟩⟩
  · rw [filter_insert, filter_insert, p1, q1, filter_true_of_mem c.ordinary]; simpa using c.five
  · rw [filter_insert, filter_insert, p1, q1, filter_false_of_mem fun v hv => by rw [c.ordinary v hv]; omega]; simpa using card_pair pq

/-- **The theorem of 097l** from 087g, 094i, 094g and its section 3, 097i, 057zh, 047f, 093 and the fifteen rows. -/
theorem noFlat (H : LooseFull.ThirteenBases) (I : NoFullBase) (N : NoSharedExtra.NoExtra) (T : NoSharedExtra.ThreeOdd) (X : SevenChoices.Exists) (L : SixUntouched.LoadBound) (J : TwoHighStars.Interiors 15)
    (Z : ForcedOne.OneNeeds 25) (R : Runs) : NoFlat := fun V _ x fl => by
  have nf := I V x fl
  obtain ⟨t3, t5, -⟩ := T V x fl nf
  obtain ⟨M, p, q, c⟩ := X V x fl nf
  obtain ⟨S0, F0, s0⟩ := exists_seven fl c
  obtain ⟨⟨S, F⟩, s, least, top⟩ := priorities (A := Finset V × Finset V) (fun s => Seven x s.1 s.2) (fun s => hh x s.1 s.2) (fun s => qq x s.2) (fun s => ks x s.2) ⟨(S0, F0), s0⟩
  replace s : Seven x S F := s
  replace least : ∀ S' F', Seven x S' F' → hh x S F ≤ hh x S' F' := fun S' F' h => least (S', F') h
  replace top : ∀ S' F', Seven x S' F' → hh x S' F' = hh x S F → qq x F' ≤ qq x F ∧ (qq x F' = qq x F → ks x F' ≤ ks x F) := fun S' F' h e => top (S', F') h e
  have k := fl.ks
  have one : ∀ v ∈ S, (∀ a ∈ F, ¬(orthGraph x).Adj a v) ∨ ∃! a, a ∈ F ∧ (orthGraph x).Adj a v := fun v vS => by
    by_cases h : ∀ a ∈ F, ¬(orthGraph x).Adj a v
    · exact Or.inl h
    · push Not at h; obtain ⟨a, aF, av⟩ := h
      exact Or.inr ⟨a, ⟨aF, av⟩, fun b hb => axis_unique k s hb.1 aF vS hb.2 av⟩
  have ld : ∀ v, mul (orthGraph x) v + TwoThreefold.load (orthGraph x) v + 6 ≤ 13 := fun v => by
    have := L x k (by rw [fl.order]; omega) v; rwa [fl.thirteen] at this
  have mv : hh x S F = 4 → ∀ S' F', Reach x S F S' F' → Seven x S' F' ∧ (∀ a ∈ F', ∃! v, v ∈ S' ∧ (orthGraph x).Adj a v) ∧ qq x F' ≤ qq x F ∧ (qq x F' = qq x F → ks x F' ≤ ks x F) := fun four S' F' r => by
    have l4 : ∀ S' F', Seven x S' F' → 4 ≤ hh x S' F' := fun S' F' h => by rw [← four]; exact least S' F' h
    have s' := reach fl s l4 r
    have h' : hh x S' F' = hh x S F := by rw [four]; exact le_antisymm (h_le k s') (l4 _ _ s')
    exact ⟨s', one_each k s' (l4 _ _ s'), top S' F' s' h'⟩
  have inn := fun e he => J x k (by rw [fl.order]; omega) e he
  exact R (qq x F) (q_le nf s) (hh x S F) (h_le k s) V x S F ⟨fl.critical H, fl, nf, fun u v hu hv a => ((N V x fl nf u v hu hv).1 a).2, t3, t5, s, rfl, rfl, one, blocked k s, old fl nf t5 s, sole k s, ld, inn,
    fun v v2 z => NoSharedExtra.two_extras Z fl v2 z, mv⟩

/-- **The consequence**, with 098. -/
theorem oneOrTwo (F : NoFlat) (A : AtMostTwo) : OneOrTwo := fun V _ x rc c29 c13 => by
  obtain ⟨a, b⟩ := A V x rc c29 c13
  by_contra no
  have z : #{v | mul (orthGraph x) v = 3} = 0 := by omega
  rw [card_eq_zero, filter_eq_empty_iff] at z
  refine F V x ⟨rc.ks, c29, c13, fun v => ?_⟩
  obtain ⟨p, q, h1, h2, h3⟩ := OneFailure.inBase_of_critical rc v
  have : 0 < mul (orthGraph x) v := card_pos.2 ⟨{v, p, q}, mem_filter.2 ⟨base_mk h1 h2 h3, by simp⟩⟩
  have := a v; have := z (mem_univ v); omega
end FlatThirteen
