import TwoHighStars.Frame
import TwoHighStars.Table
import ThreeStars.System
import CommonMate.Private

/-!
# Two nonorthogonal rays in three bases: facts without a frame (math-model 056v, sections 1 and 4), and the frame

* `Pair x a b`: the families of the theorem, symmetric in `a` and `b`;
* `ordinary_extra`: a ray with at most one shared mate has an extra neighbour (only criticality; any multiplicity);
* `rule_B`: Rule B with the counts of section 4;  `degree_bound`: 047f at a base;
* `exists_frame`: the frame of the two high rays.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult FourteenInterior
open SevenApart30
open TwoThreefold CommonMate

namespace TwoHighStars

open Place

variable {V : Type} [Fintype V] {x : V → E}

/-- **The families of 056v**: twelve bases, 29 or 30 rays, exactly two rays `a`, `b` in three bases, not orthogonal. -/
structure Pair (x : V → E) (a b : V) : Prop where
  twelve : Twelve x
  order : 29 ≤ Fintype.card V
  ma : mul (orthGraph x) a = 3
  mb : mul (orthGraph x) b = 3
  ne : a ≠ b
  apart : ¬(orthGraph x).Adj a b
  only : ∀ u, mul (orthGraph x) u = 3 → u = a ∨ u = b

/-! ### Any critical system -/

/-- **046f, section 1**: in a ray-critical system a ray with at most one mate in two bases has an extra neighbour, whatever its own
multiplicity.  No bound on the numbers of rays and bases. -/
theorem ordinary_extra (h : IsKS x) (hc : ∀ v, Needed (orthGraph x) v) {v : V} (h1 : 1 ≤ mul (orthGraph x) v)
    (hz : sharedMates (orthGraph x) v ≤ 1) : 1 ≤ extraDeg (orthGraph x) v := by
  by_contra h0
  set G := orthGraph x with hG
  have none : ∀ w, G.Adj v w → Together G v w := fun w hw => by
    by_contra hn
    exact h0 (Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw, hn⟩⟩)
  -- a base `B` of `v` such that all mates of `v` outside `B` are private, with a private mate `p` in it
  obtain ⟨B, hB, vB, hout⟩ : ∃ B ∈ bases G, v ∈ B ∧ ∀ w, G.Adj v w → w ∉ B → mul G w ≤ 1 := by
    by_cases hs : ∃ w, G.Adj v w ∧ Together G v w ∧ 2 ≤ mul G w
    · obtain ⟨w, w1, ⟨B, hB, vB, wB⟩, w2⟩ := hs
      refine ⟨B, hB, vB, fun u hu uB => ?_⟩
      by_contra hu2
      have := Finset.card_le_one.1 hz w (Finset.mem_filter.2 ⟨Finset.mem_univ _, w1, ⟨B, hB, vB, wB⟩, w2⟩) u
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu, none u hu, by omega⟩)
      exact uB (this ▸ wB)
    · obtain ⟨B, hB⟩ := Finset.card_pos.1 h1
      obtain ⟨hB, vB⟩ := Finset.mem_filter.1 hB
      exact ⟨B, hB, vB, fun w hw _ => by by_contra hn; exact hs ⟨w, hw, none w hw, by omega⟩⟩
  obtain ⟨p, hp, pv, hpm⟩ : ∃ p ∈ B, p ≠ v ∧ mul G p ≤ 1 := by
    by_contra hn
    push Not at hn
    obtain ⟨p, hp, pv, -⟩ := third hB v v
    obtain ⟨q, hq, qv, qp⟩ := third hB v p
    have a := (mem_bases.1 hB).1
    exact qp (Finset.card_le_one.1 hz q (Finset.mem_filter.2 ⟨Finset.mem_univ _, a v vB q hq qv.symm, ⟨B, hB, vB, hq⟩, hn q hq qv⟩) p
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, a v vB p hp pv.symm, ⟨B, hB, vB, hp⟩, hn p hp pv⟩))
  have only : ∀ {t w}, t ∈ bases G → B ∈ bases G → w ∈ B → w ∈ t → mul G w ≤ 1 → t = B := fun ht hB wB wt hw =>
    Finset.card_le_one.1 hw _ (Finset.mem_filter.2 ⟨ht, wt⟩) _ (Finset.mem_filter.2 ⟨hB, wB⟩)
  obtain ⟨c, -, hci, hit⟩ := hc p
  have hit' : ∀ t ∈ bases G, t ≠ B → ∃ w ∈ t, w ∈ c := fun t ht htB =>
    hit t (bases_clique (G := G) ▸ ht) fun pt => htB (only ht hB hp pt hpm)
  -- the base `B` is missed
  have miss : ∀ w ∈ B, w ∉ c := by
    obtain ⟨t, ht, m⟩ := unc h c hci
    have : t = B := by
      by_contra hne
      obtain ⟨w, hw, hwc⟩ := hit' t ht hne
      exact m w hw hwc
    exact this ▸ m
  -- `v` can be set to one, all its mates to zero
  obtain ⟨t, ht, m⟩ := unc h {w | w ∈ c ∧ ¬G.Adj v w ∨ w = v} (by
    rintro u (⟨hu, hu'⟩ | rfl) w (⟨hw, hw'⟩ | rfl)
    · exact hci u hu w hw
    · exact fun o => hu' o.symm
    · exact hw'
    · exact G.loopless.irrefl _)
  have vt : v ∉ t := fun h => m v h (Or.inr rfl)
  obtain ⟨w, hw, hwc⟩ := hit' t ht (by rintro rfl; exact vt vB)
  have vw : G.Adj v w := by by_contra hn; exact m w hw (Or.inl ⟨hwc, hn⟩)
  obtain ⟨s, hs, vs, ws⟩ := none w vw
  have := Finset.card_le_one.1 (hout w vw fun hwB => miss w hwB hwc) s (Finset.mem_filter.2 ⟨hs, ws⟩) t (Finset.mem_filter.2 ⟨ht, hw⟩)
  exact vt (this ▸ vs)

/-- **Rule B with the count of section 4**: `∑ k(v) + (needed untouched bases) ≤ T - 4 + ∑ r(v)` over the rays of any base; any number
`T` of bases and any number of rays. -/
theorem rule_B (h : IsKS x) {t : Finset V} (ht : t ∈ bases (orthGraph x)) :
    ∑ v ∈ t, load (orthGraph x) v + needB (orthGraph x) t + 4 ≤ (bases (orthGraph x)).card + ∑ v ∈ t, mul (orthGraph x) v := by
  set G := orthGraph x with hG
  have rays : BowTies.IsRays x := ⟨h.ne_zero, h.not_parallel⟩
  have key : ∀ {p q r : V}, t = {p, q, r} → G.Adj p q → G.Adj p r → G.Adj q r → (side G p q r).ncard ≤ sideRays G t p := by
    intro p q r e pq pr qr
    unfold sideRays
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun u hu => ?_) (Finset.finite_toSet _)
    obtain ⟨h1', s, hs, us, ps, hs'⟩ := hu
    have sb : s ∈ bases G := SimpleGraph.mem_cliqueFinset_iff.2 hs
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1', fun ut => ?_, ?_⟩)
    · rw [e] at ut
      simp only [Finset.mem_insert, Finset.mem_singleton] at ut
      rcases ut with ut | ut | ut
      exacts [h1'.ne ut.symm, (hs' u us).1 ut, (hs' u us).2.1 ut]
    · by_contra hn
      push Not at hn
      obtain ⟨s', hs1, ps', us'⟩ := hn.1
      have := Finset.card_le_one.1 (show ((bases G).filter fun t => u ∈ t).card ≤ 1 from Nat.le_of_lt_succ hn.2) s (Finset.mem_filter.2 ⟨sb, us⟩) s'
        (Finset.mem_filter.2 ⟨hs1, us'⟩)
      exact ps (this ▸ ps')
  obtain ⟨p, q, r, pq, pr, qr, e⟩ := Finset.card_eq_three.1 (mem_bases.1 ht).2
  have adj := (mem_bases.1 ht).1
  have o1 := adj p (by simp [e]) q (by simp [e]) pq
  have o2 := adj p (by simp [e]) r (by simp [e]) pr
  have o3 := adj q (by simp [e]) r (by simp [e]) qr
  have count := ThreeStars.away_count (TurnsHarmonic.noSq rays) o1 o2 o3
  have sum : ∀ f : V → ℕ, ∑ v ∈ t, f v = f p + f q + f r := fun f => by
    rw [e, Finset.sum_insert (by simp [pq, pr]), Finset.sum_insert (by simp [qr]), Finset.sum_singleton]; ring
  suffices needB G t ≤ (away G p q r).card by
    rw [sum, sum]
    have count : (away G p q r).card + (load G p + load G q + load G r) + 4 = (bases G).card + (mul G p + mul G q + mul G r) := count
    omega
  have R := fun p q r => ruleBCount G x h.embedding (fun a b hab h => ⟨hab.symm, h⟩) h.uncol p q r
  -- the count of the untouched bases does not depend on the order
  have perm : ∀ {a b c}, t = {a, b, c} → away G a b c = away G p q r := fun {a b c} e' => by
    have : ∀ v, (v = a ∨ v = b ∨ v = c) ↔ (v = p ∨ v = q ∨ v = r) := fun v => by
      have := congrArg (v ∈ ·) (e'.symm.trans e); simpa using this
    unfold away
    refine Finset.filter_congr fun s _ => forall₂_congr fun v _ => ?_
    have h1 : ∀ a b c : V, (v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ ¬G.Adj a v ∧ ¬G.Adj b v ∧ ¬G.Adj c v) ↔
        ∀ u, (u = a ∨ u = b ∨ u = c) → v ≠ u ∧ ¬G.Adj u v := fun a b c =>
      ⟨by rintro ⟨h1, h2, h3, h4, h5, h6⟩ u (rfl | rfl | rfl); exacts [⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩],
        fun h => ⟨(h a (by simp)).1, (h b (by simp)).1, (h c (by simp)).1, (h a (by simp)).2, (h b (by simp)).2, (h c (by simp)).2⟩⟩
    rw [h1, h1]
    exact forall_congr' fun u => by rw [this]
  have fin : ∀ {a b c : V}, (side G a b c).Finite := fun {a b c} => Set.toFinite _
  -- the order in which a given ray, or two given rays, come first
  have first : ∀ v ∈ t, ∃ b c, t = {v, b, c} ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj b c := fun v hv => by
    obtain ⟨b, hb, bv, -⟩ := third ht v v
    obtain ⟨c, hc, cv, cb⟩ := third ht v b
    refine ⟨b, c, ?_, adj v hv b hb bv.symm, adj v hv c hc cv.symm, adj b hb c hc cb.symm⟩
    refine (Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    · rw [(mem_bases.1 ht).2, Finset.card_eq_three.2 ⟨v, b, c, bv.symm, cv.symm, cb.symm, rfl⟩]
  unfold needB
  split_ifs with c1 c2 c3
  · obtain ⟨v, hv, h0⟩ := c1
    obtain ⟨b, c, e', a1, a2, a3⟩ := first v hv
    have := key e' a1 a2 a3
    rw [h0, Nat.le_zero, Set.ncard_eq_zero fin] at this
    rw [← perm e']
    exact (R v b c a1 a2 a3).1 this
  · obtain ⟨v, hv, w, hw, vw⟩ := Finset.one_lt_card.1 c2
    obtain ⟨hv, v1⟩ := Finset.mem_filter.1 hv
    obtain ⟨hw, w1⟩ := Finset.mem_filter.1 hw
    obtain ⟨c, hc, cv, cw⟩ := third ht v w
    have a1 := adj v hv w hw vw
    have a2 := adj v hv c hc cv.symm
    have a3 := adj w hw c hc cw.symm
    have e' : t = {v, w, c} := by
      refine (Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · rw [(mem_bases.1 ht).2, Finset.card_eq_three.2 ⟨v, w, c, vw, cv.symm, cw.symm, rfl⟩]
    have k1 := (key e' a1 a2 a3).trans v1
    have k2 := (key (by rw [e', Finset.insert_comm]) a1.symm a3 a2).trans w1
    rw [← perm e']
    exact (R v w c a1 a2 a3).2.2 (Set.ncard_le_one_iff_subsingleton.1 k1) (Set.ncard_le_one_iff_subsingleton.1 k2)
  · obtain ⟨v, hv, h0⟩ := c3
    obtain ⟨b, c, e', a1, a2, a3⟩ := first v hv
    rw [← perm e']
    exact (R v b c a1 a2 a3).2.1 (Set.ncard_le_one_iff_subsingleton.1 ((key e' a1 a2 a3).trans h0))
  · exact Nat.zero_le _

/-! ### Interior rays -/

/-- The interior places are the interior coordinate vectors. -/
lemma inner_iff (h : IsKS x) {e : Fin 3 → E} (he : Orthonormal ℝ e) (v : V) :
    (∃ q, placeOf x e v = inner q) ↔ SevenApart30.Interior (TwelveInterior.coords e (x v)) := by
  have n0 : at_ x e v ≠ 0 := TwelveInterior.coords_ne he (h.ne_zero v)
  exact ⟨fun ⟨q, hq⟩ => ((place_inner n0).1 hq).ne, fun hi => (exists_oct hi).imp fun q hq => place_of_oct hq⟩

lemma interiors_ge {m : ℕ} (H : Interiors m) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {e : Fin 3 → E} (he : Orthonormal ℝ e) :
    m ≤ (Finset.univ.filter fun v => ∃ q, placeOf x e v = inner q).card := by
  refine (H x h h30 e he).trans (le_of_eq ?_)
  congr 1; ext v; simp only [Finset.mem_filter, inner_iff h he]

/-- **047f at a base**: the three degrees have the sum `≤ N + 3 - m`. -/
theorem degree_bound {m : ℕ} (H : Interiors m) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {t : Finset V} (ht : t ∈ bases (orthGraph x)) :
    ∑ v ∈ t, (orthGraph x).degree v + m ≤ Fintype.card V + 3 := by
  have hx := ks_rays h
  obtain ⟨p, q, r, pq, pr, qr, e⟩ := Finset.card_eq_three.1 (mem_bases.1 ht).2
  have adj := (mem_bases.1 ht).1
  have o1 := adj p (by simp [e]) q (by simp [e]) pq
  have o2 := adj p (by simp [e]) r (by simp [e]) pr
  have o3 := adj q (by simp [e]) r (by simp [e]) qr
  let b : Fin 3 → V := ![p, q, r]
  have hb : FrameForest.IsFrame (orthGraph x) b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact o1
      | exact o2
      | exact o3
      | exact o1.symm
      | exact o2.symm
      | exact o3.symm
  have h0 : ∀ i, x (b i) ≠ 0 := fun i => hx.ne_zero _
  have ho : ∀ i j, i ≠ j → ⟪x (b i), x (b j)⟫_ℝ = 0 := fun i j hij => (hb i j hij).2
  have he := unit_orthonormal h0 ho
  have line : ∀ i, OnLine x (unit (fun i => x (b i)) i) (b i) := fun i => (unit_onLine h0).2 ⟨1, (one_smul _ _).symm⟩
  have c := FrameForest.card_inner hb (FrameForest.noSquare ⟨h.ne_zero, h.not_parallel⟩)
  have le : m ≤ (FrameForest.inner (orthGraph x) b).card := by
    refine (H x h h30 _ he).trans (Finset.card_le_card fun v hv => ?_)
    have hi := (Finset.mem_filter.1 hv).2
    unfold FrameForest.inner
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have na : ∀ i, ¬(orthGraph x).Adj (b i) v := fun i o => by
      have o := (adj_axis hx line i v).1 o
      exact hi i o
    have nb : ∀ i, v ≠ b i := by
      rintro i rfl
      obtain ⟨j, hj⟩ := exists_ne i
      exact na j (hb j i hj)
    exact fun i => ⟨nb i, na i⟩
  have sum : ∑ v ∈ t, (orthGraph x).degree v = ∑ i, (orthGraph x).degree (b i) := by
    rw [e, Finset.sum_insert (by simp [pq, pr]), Finset.sum_insert (by simp [qr]), Finset.sum_singleton, Fin.sum_univ_three, add_assoc]; rfl
  have c' : (FrameForest.inner (orthGraph x) b).card + ∑ i, (orthGraph x).degree (b i) = Fintype.card V + 3 := by convert c
  rw [sum]; omega

namespace Pair
variable {a b : V} (S : Pair x a b)
include S

theorem symm : Pair x b a := ⟨S.twelve, S.order, S.mb, S.ma, S.ne.symm, fun h => S.apart h.symm, fun u hu => (S.only u hu).symm⟩

lemma ks : IsKS x := S.twelve.ks
lemma rays : Cutting.IsRays x := ks_rays S.ks
lemma one_le (v : V) : 1 ≤ mul (orthGraph x) v := S.twelve.one_le v
lemma sq : TwoThreefold.NoSquare (orthGraph x) := noSquare S.ks

lemma others (v : V) (h1 : v ≠ a) (h2 : v ≠ b) : 1 ≤ mul (orthGraph x) v ∧ mul (orthGraph x) v ≤ 2 := by
  have h3 := S.twelve.le_three v
  have : mul (orthGraph x) v ≠ 3 := fun h => (S.only v h).elim h1 h2
  exact ⟨S.one_le v, by omega⟩

/-- The rays in three bases are pairwise nonorthogonal, without 056n. -/
theorem system : ThreeStars.System x := ⟨S.twelve, fun v w hv hw o => by
  rcases S.only v hv with rfl | rfl <;> rcases S.only w hw with rfl | rfl
  exacts [o.ne rfl, S.apart o, S.apart o.symm, o.ne rfl]⟩

lemma load1 (v : V) : load (orthGraph x) v + mul (orthGraph x) v ≤ 7 := S.system.load1 v

lemma load2 {v w : V} (h : Extra (orthGraph x) v w) : load (orthGraph x) v + load (orthGraph x) w ≤ 8 := by
  have := pair_load_bound S.ks h.1 h.2
  rw [S.twelve.twelve] at this; omega

lemma extra_eq (v : V) : EndPrices.mm (orthGraph x) v = extraDeg (orthGraph x) v := by
  unfold EndPrices.mm EndPrices.partners extraDeg
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact EndPrices.partner_iff

/-- Section 1: a high ray has `m + z ≥ 2`. -/
lemma high {v : V} (hv : mul (orthGraph x) v = 3) : 2 ≤ extraDeg (orthGraph x) v + sharedMates (orthGraph x) v := by
  have := S.system.two_le (c := v) hv
  rw [extra_eq S] at this
  refine this.trans (Nat.add_le_add_left (Finset.card_le_card fun w hw => ?_) _)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
  obtain ⟨h3, s, hs, vs, ws⟩ := TurnsHarmonic.mate_base h1
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_bases.1 hs).1 v vs w ws h3.symm, ⟨s, hs, vs, ws⟩, ?_⟩
  have h2 : mul (orthGraph x) w ≠ 1 := h2
  have := S.one_le w
  omega

/-- Section 1: the only extra neighbour of a private ray is not joined to a high ray. -/
lemma no_target {v w y : V} (h1 : mul (orthGraph x) v = 1) (h2 : extraDeg (orthGraph x) v = 1) (h3 : Extra (orthGraph x) v w)
    (hy : mul (orthGraph x) y = 3) : ¬(orthGraph x).Adj w y :=
  S.system.no_target (a := v) (w := w) (y := y) h1 ((extra_eq S v).trans h2) (EndPrices.partner_iff.2 h3) hy

/-- **Rule V**, section 2: without a common normal in the family `k = 2` at both high rays. -/
lemma load_two_of (hn : ∀ v, ¬((orthGraph x).Adj a v ∧ (orthGraph x).Adj b v)) : load (orthGraph x) a = 2 := by
  refine le_antisymm ?_ ((S.high S.ma).trans (load_ge S.one_le a))
  by_contra hlt
  have adj : ∀ {t : Finset V} {u v : V}, t ∈ bases (orthGraph x) → v ∈ t → u ∈ t → u ≠ v → (orthGraph x).Adj v u := fun ht hv hu h =>
    (mem_bases.1 ht).1 _ hv _ hu h.symm
  rcases S.system.rule_V (v := a) (z := b) (by have : EndPrices.numBases (orthGraph x) a = 3 := S.ma; omega) S.mb S.ne with h | h | h
  · exact S.apart h
  · obtain ⟨u, h1, ⟨t, ht, h2, h3⟩, h4⟩ := h
    exact hn u ⟨h1, adj ht h2 h3 h4⟩
  · obtain ⟨u, h1, ⟨t, ht, h2, h3⟩, h4⟩ := h
    exact hn u ⟨adj ht h2 h3 h4, h1⟩

/-- **The frame of 056v**: `a` on the axis 0, `b` in the plane 2, so the axis 2 is the common normal. -/
theorem exists_frame : ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ placeOf x e a = axis 0 ∧ (∃ s, placeOf x e b = plane 2 s) ∧
    ∃ r : ℝ, r ≠ 0 ∧ e 2 = r • TriangleRules.cross (x a) (x b) := by
  have hx := S.rays
  let n := TriangleRules.cross (x a) (x b)
  have n0 : n ≠ 0 := fun h0 => by
    obtain ⟨r, hr⟩ := parallel_of_cross (hx.ne_zero a) h0
    exact S.ks.not_parallel a b S.ne r hr
  let f : Fin 3 → E := ![x a, TriangleRules.cross n (x a), n]
  have na : ⟪x a, n⟫_ℝ = 0 := inner_cross_left _ _
  have nb : ⟪x b, n⟫_ℝ = 0 := inner_cross_right _ _
  have h0 : ∀ i, f i ≠ 0 := by
    intro i
    fin_cases i
    · exact hx.ne_zero a
    · intro h0
      obtain ⟨r, hr⟩ := parallel_of_cross n0 h0
      rw [hr, real_inner_smul_left] at na
      rcases mul_eq_zero.1 na with h | h
      · exact hx.ne_zero a (by rw [hr, h, zero_smul])
      · exact n0 (inner_self_eq_zero.1 h)
    · exact n0
  have ho : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0 := by
    have o1 : ⟪x a, TriangleRules.cross n (x a)⟫_ℝ = 0 := inner_cross_right _ _
    have o2 : ⟪n, TriangleRules.cross n (x a)⟫_ℝ = 0 := inner_cross_left _ _
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact o1
      | exact na
      | exact o2
      | (rw [real_inner_comm]; first | exact o1 | exact na | exact o2)
  have he := unit_orthonormal h0 ho
  have la : OnLine x (unit f 0) a := (unit_onLine h0).2 ⟨1, (one_smul _ _).symm⟩
  have pa : placeOf x (unit f) a = axis 0 := place_of_ax (ax_of_onLine he (hx.ne_zero a) la)
  refine ⟨unit f, he, pa, ?_, ‖n‖⁻¹, inv_ne_zero (norm_ne_zero_iff.2 n0), rfl⟩
  have ks := full_ks S.ks he
  have P := full_placed S.ks he
  have e2 : ∃ r : ℝ, unit f 2 = r • n := ⟨‖n‖⁻¹, rfl⟩
  have o : (orthGraph (Full x (unit f))).Adj (ax x (unit f) 2) (Sum.inl b) := by
    refine (adj_axis (ks_rays ks) ax_line 2 _).2 ?_
    obtain ⟨r, hr⟩ := e2
    change ⟪unit f 2, x b⟫_ℝ = 0
    rw [hr, real_inner_smul_left, real_inner_comm, nb, mul_zero]
  rcases (P.axis_adj 2 _).1 o with ⟨j, hj, h⟩ | h
  · exfalso
    have hb : placeOf x (unit f) b = axis j := (inl_ax S.ks he j b).2 h
    have g := geo S.ks he
    by_cases j0 : j = 0
    · subst j0; exact S.ne (g.axis_one 0 a b pa hb)
    · exact S.apart ((g.axis_axis pa hb).2 (Ne.symm j0))
  · exact h

end Pair
end TwoHighStars
