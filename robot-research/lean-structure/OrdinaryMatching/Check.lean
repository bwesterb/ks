import TwoHighStars.Data
import OrdinaryMatching.Statement

/-!
# A checker for the rules (controls)

`Chk`: decidable statements about a graph on 29 vertices with places and whole numbers in place of the logarithms (data type `Dat` of `TwoHighStars.Control`); `link_rules`: they imply `LinkRules`.
The lemmas up to `geo` are those of `TwoHighStars/Control.lean`, for the present list of checks.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open SixResidual (pos)
open TwoThreefold hiding sides triples weight
open CommonMate
open TwoHighStars (Geo sides triples untouched weight sharedMates sideRays needB)
open TwoHighStars.Control (Dat lg isAx isPl isIn unt sid tri wt sr nb su eb ob nth bit)

namespace OrdinaryMatching.Control

open Place

section
variable {n : ℕ} (D : Dat n)

/-- The checks. -/
structure Chk : Prop where
  symm : ∀ v w, D.A v w = true → D.A w v = true
  irr : ∀ v, D.A v v = false
  sub : ∀ t ∈ D.B, t.card = 3 ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → D.A v w = true
  all : ∀ a b, D.A a b = true → ∀ c, D.A a c = true → D.A b c = true → ({a, b, c} : Finset (Fin n)) ∈ D.B
  square : ∀ a c, a ≠ c → ∀ b, D.A a b = true → D.A b c = true → ∀ d, D.A c d = true → D.A d a = true → b = d
  tog : ∀ v w, D.T v w = true ↔ ∃ t ∈ D.B, v ∈ t ∧ w ∈ t
  mul : ∀ v, D.R v = (D.B.filter fun t => v ∈ t).card
  load : ∀ v, D.K v = ∑ w with D.A v w = true, if D.T v w = true then D.R w - 1 else D.R w
  ext : ∀ v, D.M v = (Finset.univ.filter fun w => D.A v w = true ∧ D.T v w = false).card
  sh : ∀ v, D.Z v = (Finset.univ.filter fun w => D.A v w = true ∧ D.T v w = true ∧ 2 ≤ D.R w).card
  axis_one : ∀ v w, isAx D v = true → D.place v = D.place w → v = w
  axis_adj : ∀ i a, D.place a = axis i → ∀ v, D.A a v = true ↔ (∃ j, j ≠ i ∧ D.place v = axis j) ∨ isPl D i v = true
  plane_adj : ∀ v w, D.A v w = true → ∀ i, isPl D i v = true → (∃ j, isPl D j w = true) → isPl D i w = true ∧ D.place v ≠ D.place w
  normal_adj : ∀ h u, D.A h u = true → ∀ i s q, D.place h = plane i s → D.place u = Place.inner q → pos q i = s
  inner_adj : ∀ u v, D.A u v = true → isIn D u = true → D.place u ≠ D.place v
  sum_zero : ∀ u, D.P 0 u + D.P 1 u + D.P 2 u = 3 * D.c
  mem_E : ∀ u v, D.A u v = true → ∀ q q' i, D.place u = Place.inner q → D.place v = Place.inner q' → pos q i = pos q' i → (u, v, i) ∈ D.E
  edge : (D.E.all (eb D)) = true
  order : (D.E.all fun e => D.E.all fun f => ob D e f) = true
  same : ∀ h u, D.A h u = true → isIn D u = true → ∀ v, D.A h v = true → isIn D v = true → ∀ i, isPl D i h = true → D.P i u = D.P i v
  opposite : ∀ h h', D.A h h' = true → ∀ i, isPl D i h = true → isPl D i h' = true → ∀ u, D.A h u = true → isIn D u = true →
    ∀ v, D.A h' v = true → isIn D v = true → D.P i u + D.P i v = 2 * D.c
  first : D.place D.x = axis 0
  second : D.place D.y = axis 1
  absent : ∀ v, D.place v ≠ axis 2
  twelve : D.B.card = 12
  flat : ∀ v, 1 ≤ D.R v ∧ D.R v ≤ 2
  two : D.R D.x = 2 ∧ D.R D.y = 2
  words : ∀ q, ∃ t ∈ D.B, ∀ v ∈ t, isIn D v = true ∧ D.place v ≠ Place.inner q
  degrees : ∀ t ∈ D.B, ∑ v ∈ t, (Finset.univ.filter fun w => D.A v w = true).card + 12 ≤ 29
  unpaired : ∀ i h, isPl D i h = true → (∀ h', D.A h h' = true → isPl D i h' = false) →
    ((unt D i).filter fun t => ∃ v ∈ t, D.A h v = true).card + 4 ≤ (unt D i).card
  paired : ∀ i h, isPl D i h = true → ∀ h', isPl D i h' = true → D.A h h' = true →
    ∑ q, wt D i h h' q ≤ (unt D i).card ∧ (∀ q, wt D i h h' q + 3 ≤ (unt D i).card) ∧
    ∀ q q', wt D i h h' q + 3 = (unt D i).card → wt D i h h' q' + 3 = (unt D i).card → q = q'
  private_extra : ∀ v, D.R v = 1 → 1 ≤ D.M v
  ordinary_extra : ∀ v, D.R v = 2 → D.Z v ≤ 1 → 1 ≤ D.M v
  load_one : ∀ v, D.K v + D.R v ≤ 6
  load_two : ∀ v w, D.A v w = true → D.T v w = false → D.K v + D.K w ≤ 8
  rule_B : ∀ t ∈ D.B, ∑ v ∈ t, D.K v + nb D t ≤ 8 + ∑ v ∈ t, D.R v
  bare : D.Z D.x = 0 ∨ D.Z D.y = 0
  two_extra : ∀ v, D.R v = 2 → D.Z v = 0 → 2 ≤ D.M v
  high : ∀ v w, D.A v w = true → D.T v w = false → D.R v = 2 → D.R w = 2 → 1 ≤ D.Z v → 1 ≤ D.Z w → D.K v ≤ 3 ∧ D.K w ≤ 3

end

section
variable {n : ℕ} {D : Dat n} (H : Chk D)
include H

/-- The graph. -/
def graph : SimpleGraph (Fin n) where
  Adj v w := D.A v w = true
  symm := ⟨H.symm⟩
  loopless := ⟨fun v h => by rw [H.irr v] at h; cases h⟩

lemma ax_iff {v : Fin n} : isAx D v = true ↔ ∃ i, D.place v = axis i := by
  unfold isAx; cases D.place v <;> simp
lemma pl_iff {i : Fin 3} {v : Fin n} : isPl D i v = true ↔ ∃ s, D.place v = plane i s := by
  unfold isPl
  rcases D.place v with j | ⟨j, s⟩ | q
  · simp
  · constructor
    · intro h; exact ⟨s, by rw [beq_iff_eq.1 h]⟩
    · rintro ⟨s', h⟩; cases h; exact beq_self_eq_true _
  · simp
lemma in_iff {v : Fin n} : isIn D v = true ↔ ∃ q, D.place v = Place.inner q := by
  unfold isIn; cases D.place v <;> simp

lemma bases_eq : bases (graph H) = D.B := by
  ext t
  rw [mem_bases]
  constructor
  · rintro ⟨h, h3⟩
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 h3
    have := H.all a b (h a (by simp) b (by simp) ab) c (h a (by simp) c (by simp) ac) (h b (by simp) c (by simp) bc)
    convert this
  · intro ht; exact ⟨(H.sub t ht).2, (H.sub t ht).1⟩

lemma tog_iff (v w : Fin n) : Together (graph H) v w ↔ D.T v w = true := by
  unfold Together; rw [bases_eq, H.tog]

lemma tog_false (v w : Fin n) : ¬Together (graph H) v w ↔ D.T v w = false := by rw [tog_iff H, Bool.not_eq_true]

lemma mul_eq (v : Fin n) : mul (graph H) v = D.R v := by
  rw [H.mul, PolePair.mul_eq, bases_eq]

lemma load_eq (v : Fin n) : load (graph H) v = D.K v := by
  rw [H.load]; unfold TwoThreefold.load cost
  refine Finset.sum_congr (by ext w; simp only [Finset.mem_filter]; exact Iff.rfl) fun w _ => ?_
  simp only [tog_iff H, mul_eq H]

lemma ext_eq (v : Fin n) : extraDeg (graph H) v = D.M v := by
  rw [H.ext]; unfold extraDeg Extra
  congr 1; ext w; simp only [Finset.mem_filter, tog_false H]; exact Iff.rfl

lemma sh_eq (v : Fin n) : sharedMates (graph H) v = D.Z v := by
  rw [H.sh]; unfold sharedMates
  congr 1; ext w; simp only [Finset.mem_filter, tog_iff H, mul_eq H]; exact Iff.rfl

lemma sr_eq (t : Finset (Fin n)) (v : Fin n) : sideRays (graph H) t v = sr D t v := by
  unfold sideRays sr
  congr 1; ext w; simp only [Finset.mem_filter, tog_false H, mul_eq H]; exact Iff.rfl

lemma nb_eq (t : Finset (Fin n)) : needB (graph H) t = nb D t := by
  unfold needB nb
  simp only [sr_eq H]

lemma unt_eq (i : Fin 3) : untouched (graph H) D.place i = unt D i := by
  unfold untouched unt; rw [bases_eq]
  ext t; simp only [Finset.mem_filter, ← Bool.not_eq_true, ax_iff H, pl_iff H, not_exists]

lemma sid_eq (i : Fin 3) : sides (graph H) D.place i = sid D i := by
  unfold sides sid; rw [bases_eq]
  ext t; simp only [Finset.mem_filter, ← Bool.not_eq_true, ax_iff H, pl_iff H, not_exists]

lemma tri_eq : triples (graph H) D.place = tri D := by
  unfold triples tri; rw [bases_eq]
  ext t; simp only [Finset.mem_filter, in_iff H]

lemma wt_eq (i : Fin 3) (h h' : Fin n) (q : Fin 4) : weight (graph H) D.place i h h' q = wt D i h h' q := by
  unfold weight wt; rw [unt_eq]
  congr 1; ext t; simp only [Finset.mem_filter]; exact Iff.rfl

lemma geo : Geo (graph H) D.place (lg D) := by
  have pl : ∀ {v i s}, D.place v = plane i s → isPl D i v = true := fun h => (pl_iff H).2 ⟨_, h⟩
  have inn : ∀ {v q}, D.place v = Place.inner q → isIn D v = true := fun h => (in_iff H).2 ⟨_, h⟩
  refine ⟨fun a b c d ac bd h1 h2 h3 h4 => bd (H.square a c ac b h1 h2 d h3 h4), fun i v w hv hw => H.axis_one v w ((ax_iff H).2 ⟨i, hv⟩) (hv.trans hw.symm),
    fun i a ha v => (H.axis_adj i a ha v).trans (or_congr Iff.rfl (pl_iff H)), fun v w i j s s' h h1 h2 => ?_,
    fun h u i s q a h1 h2 => H.normal_adj h u a i s q h1 h2, fun u v q q' h h1 h2 e => H.inner_adj u v h (inn h1) (by rw [h1, h2, e]),
    fun u _ _ => ?_, fun u v q q' i h h1 h2 h3 => ?_, fun u v u' v' q q' r r' i h h1 h2 h3 h' h1' h2' h3' => ?_,
    fun h u v i s q q' h1 h2 h3 a a' => ?_, fun h h' u v i s s' q q' h1 h2 h3 h4 a a' a'' => ?_⟩
  rotate_left
  · have : ((D.P 0 u + D.P 1 u + D.P 2 u : ℕ) : ℝ) = (3 * D.c : ℕ) := congrArg _ (H.sum_zero u)
    push_cast at this
    simp only [lg]; linarith
  · have e := List.all_eq_true.1 H.edge _ (H.mem_E u v h q q' i h1 h2 h3)
    simp only [eb, su, Bool.and_eq_true, Nat.blt_eq] at e
    obtain ⟨a, b⟩ := e
    have a' : ((_ : ℕ) : ℝ) < (_ : ℕ) := Nat.cast_lt.2 a
    have b' : ((_ : ℕ) : ℝ) < (_ : ℕ) := Nat.cast_lt.2 b
    push_cast at a' b'
    simp only [lg]; exact ⟨by linarith, by linarith⟩
  · have e := List.all_eq_true.1 (List.all_eq_true.1 H.order _ (H.mem_E u v h q q' i h1 h2 h3)) _ (H.mem_E u' v' h' r r' i h1' h2' h3')
    simp only [ob, su, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq, add_zero] at e
    obtain ⟨a, b⟩ := e
    rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq] at a b
    have key : ∀ p q r s : ℕ, ((p : ℝ) - D.c + (q - D.c) < r - D.c + (s - D.c)) ↔ p + q < r + s := fun p q r s => by
      rw [← Nat.cast_lt (α := ℝ)]; push_cast; constructor <;> intro h <;> linarith
    simp only [lg, key]; exact ⟨a, b⟩
  · simp only [lg]; rw [H.same h u a (inn h2) v a' (inn h3) i (pl h1)]
  · have : ((D.P i u + D.P i v : ℕ) : ℝ) = (2 * D.c : ℕ) := congrArg _ (H.opposite h h' a i (pl h1) (pl h2) u a' (inn h3) v a'' (inn h4))
    push_cast at this
    simp only [lg]; linarith
  obtain ⟨h3, h4⟩ := H.plane_adj v w h i (pl h1) ⟨j, pl h2⟩
  obtain ⟨s'', h3⟩ := (pl_iff H).1 h3
  rw [h2] at h3
  cases h3
  exact ⟨rfl, fun e => h4 (by rw [h1, h2, e])⟩

end

/-- **The checks imply the rules** of 066i, so those of 066g without its condition that both ends have an ordinary mate. -/
theorem link_rules {D : Dat 29} (H : Chk D) {s : Fin 3 → ℕ} (hs : ∀ i, (sid D i).card = s i) (row : s = ![1, 2, 0] ∨ s = ![1, 2, 1] ∨ s = ![2, 2, 0]) :
    LinkRules (graph H) D.place (lg D) D.x D.y s := by
  refine {
    toFrame := ⟨geo H, by rw [bases_eq]; exact H.twelve, fun v => by rw [mul_eq]; exact H.flat v, H.first, H.second, H.absent, by rw [mul_eq, mul_eq]; exact H.two⟩, order := Fintype.card_fin 29, sides_card := fun i => by rw [sid_eq]; exact hs i, row := row, words := fun q => ?_,
    groups := fun i => ⟨fun h hh => ?_, fun h h' s s' h1 h2 a => ?_, fun h h' s s' h1 h2 a q => ?_, fun h h' s s' h1 h2 a _ q q' => ?_⟩, degrees := fun t ht => ?_,
    private_extra := fun v => by rw [mul_eq, ext_eq]; exact H.private_extra v, ordinary_extra := fun v => by rw [mul_eq, ext_eq, sh_eq]; exact H.ordinary_extra v,
    load_one := fun v => by rw [mul_eq, load_eq]; exact H.load_one v, load_two := fun v w h => by rw [load_eq, load_eq]; exact H.load_two v w h.1 ((tog_false H v w).1 h.2),
    rule_B := fun t ht => ?_, bare := by rw [sh_eq, sh_eq]; exact H.bare, two_extra := fun v => by rw [mul_eq, ext_eq, sh_eq]; exact H.two_extra v,
    high := fun v w h => by rw [mul_eq, mul_eq, sh_eq, sh_eq, load_eq, load_eq]; exact H.high v w h.1 ((tog_false H v w).1 h.2) }
  · obtain ⟨t, ht, h1⟩ := H.words q
    refine ⟨t, by rw [bases_eq]; exact ht, fun v hv => ?_⟩
    obtain ⟨q', hq⟩ := (in_iff H).1 (h1 v hv).1
    exact ⟨q', hq, fun e => (h1 v hv).2 (by rw [hq, e])⟩
  · rw [unt_eq]
    refine le_trans (le_of_eq ?_) (H.unpaired i h ((pl_iff H).2 hh.1) fun h' a => ?_)
    · congr 2; ext t; simp only [Finset.mem_filter]; exact Iff.rfl
    · by_contra hc
      obtain ⟨s, hs⟩ := (pl_iff H).1 (by simpa using hc : isPl D i h' = true)
      exact hh.2 h' s a hs
  · simp only [wt_eq H, unt_eq H]; exact (H.paired i h ((pl_iff H).2 ⟨s, h1⟩) h' ((pl_iff H).2 ⟨s', h2⟩) a).1
  · rw [wt_eq, unt_eq]; exact (H.paired i h ((pl_iff H).2 ⟨s, h1⟩) h' ((pl_iff H).2 ⟨s', h2⟩) a).2.1 q
  · rw [wt_eq, wt_eq, unt_eq]; exact (H.paired i h ((pl_iff H).2 ⟨s, h1⟩) h' ((pl_iff H).2 ⟨s', h2⟩) a).2.2 q q'
  · rw [bases_eq] at ht
    refine le_trans (le_of_eq ?_) (H.degrees t ht)
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  · rw [bases_eq] at ht
    simp only [load_eq H, mul_eq H, nb_eq H]; exact H.rule_B t ht

end OrdinaryMatching.Control
