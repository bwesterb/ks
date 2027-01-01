import FivePath.Main

/-!
# A checker for the rules (control)

`Chk` is a list of decidable statements about a graph on 29 vertices with places and whole numbers in place of the logarithms; `rules`: they imply `Rules G place l`.  Copied from `OrdinaryInteriors.Control`, with the fields
of this library.  The tables `R`, `K`, `M`, `Z`, `T` (multiplicity, `k`, number of extra neighbours, of ordinary mates, common base) are checked, not trusted.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open SixResidual (pos)
open FivePath
open TwoThreefold CommonMate
open TwoHighStars (sharedMates sideRays needB)

open ThreeWings (signed)

namespace FivePath.Control

open Place

/-- The data of a control. -/
structure Dat where
  A : Fin 29 → Fin 29 → Bool
  place : Fin 29 → Place
  P : Fin 3 → Fin 29 → ℕ
  c : ℕ
  T : Fin 29 → Fin 29 → Bool
  R : Fin 29 → ℕ
  K : Fin 29 → ℕ
  M : Fin 29 → ℕ
  Z : Fin 29 → ℕ
  E : List (Fin 29 × Fin 29 × Fin 3)

/-- The bases, and the frame. -/
def Dat.B (_ : Dat) : Finset (Finset (Fin 29)) := list33.toFinset
def Dat.p (_ : Dat) : Fin 3 → Fin 29 := axes

section
variable (D : Dat)

/-- The logarithms: `P` minus the constant `c`. -/
def lg (i : Fin 3) (v : Fin 29) : ℝ := (D.P i v : ℝ) - D.c

def isAx (v : Fin 29) : Bool := match D.place v with | axis _ => true | _ => false
def isPl (i : Fin 3) (v : Fin 29) : Bool := match D.place v with | plane j _ => i == j | _ => false
def isIn (v : Fin 29) : Bool := match D.place v with | Place.inner _ => true | _ => false

def fr (a : Fin 29) : Finset (Finset (Fin 29)) := D.B.filter fun t => ∀ v ∈ t, D.A a v = false
def sid (i : Fin 3) : Finset (Finset (Fin 29)) := D.B.filter fun t => (∀ j, D.p j ∉ t) ∧ ∃ v ∈ t, isPl D i v = true
def sgn (i : Fin 3) (s : Bool) : ℕ := ((sid D i).filter fun t => ∃ v ∈ t, D.place v = plane i s).card
def wt (a h h' : Fin 29) (q : Fin 4) : ℕ := ((fr D a).filter fun t => ∃ v ∈ t, D.place v = Place.inner q ∧ (D.A h v = true ∨ D.A h' v = true)).card
def sr (t : Finset (Fin 29)) (v : Fin 29) : ℕ :=
  (Finset.univ.filter fun w => D.A v w = true ∧ w ∉ t ∧ (D.T v w = false ∨ 2 ≤ D.R w)).card
def nb (t : Finset (Fin 29)) : ℕ :=
  if ∃ v ∈ t, sr D t v = 0 then 4 else if 2 ≤ (t.filter fun v => sr D t v ≤ 1).card then 3 else if ∃ v ∈ t, sr D t v ≤ 1 then 2 else 0

/-- Sum of the entries number `i + j` of the two ends of a right angle with exceptional coordinate `i`. -/
def su (j : Fin 3) (e : Fin 29 × Fin 29 × Fin 3) : ℕ := D.P (e.2.2 + j) e.1 + D.P (e.2.2 + j) e.2.1
/-- Signs at a right angle (as a Boolean: the kernel is much faster on it). -/
def eb (e : Fin 29 × Fin 29 × Fin 3) : Bool := Nat.blt (su D 1 e) (2 * D.c) && Nat.blt (2 * D.c) (su D 2 e)
/-- The order rule for two right angles with the same exceptional coordinate. -/
def ob (e f : Fin 29 × Fin 29 × Fin 3) : Bool :=
  (e.2.2 != f.2.2) || ((Nat.blt (su D 0 e) (su D 0 f) == Nat.blt (su D 1 f) (su D 1 e)) && (Nat.blt (su D 0 e) (su D 0 f) == Nat.blt (su D 2 f) (su D 2 e)))

/-- The checks. -/
structure Chk : Prop where
  symm : ∀ v w, D.A v w = true → D.A w v = true
  irr : ∀ v, D.A v v = false
  sub : ∀ t ∈ D.B, t.card = 3 ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → D.A v w = true
  all : ∀ a b, D.A a b = true → ∀ c, D.A a c = true → D.A b c = true → ({a, b, c} : Finset (Fin 29)) ∈ D.B
  square : ∀ a c, a ≠ c → ∀ b, D.A a b = true → D.A b c = true → ∀ d, D.A c d = true → D.A d a = true → b = d
  tog : ∀ v w, D.T v w = true ↔ ∃ t ∈ D.B, v ∈ t ∧ w ∈ t
  mul : ∀ v, D.R v = (D.B.filter fun t => v ∈ t).card
  load : ∀ v, D.K v = ∑ w with D.A v w = true, if D.T v w = true then D.R w - 1 else D.R w
  ext : ∀ v, D.M v = (Finset.univ.filter fun w => D.A v w = true ∧ D.T v w = false).card
  sh : ∀ v, D.Z v = (Finset.univ.filter fun w => D.A v w = true ∧ D.T v w = true ∧ 2 ≤ D.R w).card
  axis_iff : ∀ i v, D.place v = axis i ↔ v = D.p i
  axis_adj : ∀ i v, D.A (D.p i) v = true ↔ (∃ j, j ≠ i ∧ v = D.p j) ∨ isPl D i v = true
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
  sides_range : ∀ i, 1 ≤ (sid D i).card ∧ (sid D i).card ≤ 3
  private_normal : ∀ v i, i ≠ 2 → isPl D i v = true → v ∉ old → D.R v = 1
  repair : ∀ (q : Fin 4) (i : Fin 3), (list33.any fun t => (List.finRange 29).all fun v => !decide (v ∈ t) || (!isAx D v && (isPl D i v || (isIn D v && !decide (D.place v = Place.inner q))))) = true
  words : D.place 7 = Place.inner 0 ∧ D.place 8 = Place.inner 1 ∧ D.place 9 = Place.inner 0 ∧ D.place 10 = Place.inner 2 ∧ isIn D 3 = false ∧ isIn D 5 = false
  degrees : ∀ t ∈ D.B, ∑ v ∈ t, (Finset.univ.filter fun w => D.A v w = true).card + 12 ≤ 29
  unpaired : ∀ i h, isPl D i h = true → (∀ h', D.A h h' = true → isPl D i h' = false) →
    ((fr D (D.p i)).filter fun t => ∃ v ∈ t, D.A h v = true).card + 4 ≤ (fr D (D.p i)).card
  paired : ∀ i h, isPl D i h = true → ∀ h', isPl D i h' = true → D.A h h' = true →
    ∑ q, wt D (D.p i) h h' q ≤ (fr D (D.p i)).card ∧ (∀ q, wt D (D.p i) h h' q + 3 ≤ (fr D (D.p i)).card) ∧
    (∀ q q', wt D (D.p i) h h' q + 3 = (fr D (D.p i)).card → wt D (D.p i) h h' q' + 3 = (fr D (D.p i)).card → q = q') ∧
    ∀ q q', wt D (D.p i) h h' q + 4 ≤ wt D (D.p i) h h' q' + (fr D (D.p i)).card
  alone : ∀ i v, isIn D v = true → (∀ h, D.A v h = true → isPl D i h = false) →
    ((fr D (D.p i)).filter fun t => v ∈ t).card + 4 ≤ (fr D (D.p i)).card
  axes : ∀ i : Fin 3, ∑ s, ∑ s', |(sgn D (i + 1) s : ℤ) - sgn D (i + 2) s'| ≤ 2 * ((fr D (D.p i)).card - 4)
  private_extra : ∀ v, D.R v = 1 → 1 ≤ D.M v
  ordinary_extra : ∀ v, D.R v = 2 → D.Z v ≤ 1 → 1 ≤ D.M v
  two_extra : ∀ v, D.R v = 2 → D.Z v = 0 → 2 ≤ D.M v
  load_one : ∀ v, D.K v + D.R v ≤ 6
  load_two : ∀ v w, D.A v w = true → D.T v w = false → D.K v + D.K w ≤ 8
  high : ∀ v w, D.A v w = true → D.T v w = false → D.R v = 2 → D.R w = 2 → D.K v ≤ 3 ∧ D.K w ≤ 3
  rule_B : ∀ t ∈ D.B, ∑ v ∈ t, D.K v + nb D t ≤ 8 + ∑ v ∈ t, D.R v

end

section
variable {D : Dat} (H : Chk D)
include H

/-- The graph. -/
def graph : SimpleGraph (Fin 29) where
  Adj v w := D.A v w = true
  symm := ⟨H.symm⟩
  loopless := ⟨fun v h => by rw [H.irr v] at h; cases h⟩

lemma ax_iff {v : Fin 29} : isAx D v = true ↔ ∃ i, D.place v = axis i := by
  unfold isAx; cases D.place v <;> simp
lemma pl_iff {i : Fin 3} {v : Fin 29} : isPl D i v = true ↔ ∃ s, D.place v = plane i s := by
  unfold isPl
  rcases D.place v with j | ⟨j, s⟩ | q
  · simp
  · constructor
    · intro h; exact ⟨s, by rw [beq_iff_eq.1 h]⟩
    · rintro ⟨s', h⟩; cases h; exact beq_self_eq_true _
  · simp
lemma in_iff {v : Fin 29} : isIn D v = true ↔ ∃ q, D.place v = Place.inner q := by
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

lemma tog_iff (v w : Fin 29) : Together (graph H) v w ↔ D.T v w = true := by
  unfold Together; rw [bases_eq, H.tog]

lemma tog_false (v w : Fin 29) : ¬Together (graph H) v w ↔ D.T v w = false := by rw [tog_iff H, Bool.not_eq_true]

lemma mul_eq (v : Fin 29) : mul (graph H) v = D.R v := by
  rw [H.mul, PolePair.mul_eq, bases_eq]

lemma load_eq (v : Fin 29) : load (graph H) v = D.K v := by
  rw [H.load]; unfold TwoThreefold.load cost
  refine Finset.sum_congr (by ext w; simp only [Finset.mem_filter]; exact Iff.rfl) fun w _ => ?_
  simp only [tog_iff H, mul_eq H]

lemma ext_eq (v : Fin 29) : extraDeg (graph H) v = D.M v := by
  rw [H.ext]; unfold extraDeg Extra
  congr 1; ext w; simp only [Finset.mem_filter, tog_false H]; exact Iff.rfl

lemma sh_eq (v : Fin 29) : sharedMates (graph H) v = D.Z v := by
  rw [H.sh]; unfold sharedMates
  congr 1; ext w; simp only [Finset.mem_filter, tog_iff H, mul_eq H]; exact Iff.rfl

lemma sr_eq (t : Finset (Fin 29)) (v : Fin 29) : sideRays (graph H) t v = sr D t v := by
  unfold sideRays sr
  congr 1; ext w; simp only [Finset.mem_filter, tog_false H, mul_eq H]; exact Iff.rfl

lemma nb_eq (t : Finset (Fin 29)) : needB (graph H) t = nb D t := by
  unfold needB nb
  simp only [sr_eq H]

lemma fr_eq (a : Fin 29) : free (graph H) a = fr D a := by
  unfold free fr; rw [bases_eq]
  ext t; simp only [Finset.mem_filter, ← Bool.not_eq_true]; exact Iff.rfl

lemma sid_eq (i : Fin 3) : sides (graph H) D.place D.p i = sid D i := by
  unfold sides sid; rw [bases_eq]
  ext t; simp only [Finset.mem_filter, pl_iff H]

lemma sgn_eq (i : Fin 3) (s : Bool) : signed (graph H) D.place D.p i s = sgn D i s := by
  unfold signed sgn; rw [sid_eq]
  congr 1; ext t; simp only [Finset.mem_filter]

lemma wt_eq (a h h' : Fin 29) (q : Fin 4) : weight (graph H) D.place a h h' q = wt D a h h' q := by
  unfold weight wt; rw [fr_eq]
  congr 1; ext t; simp only [Finset.mem_filter]; exact Iff.rfl

lemma placed : Placed (graph H) D.place D.p (lg D) := by
  have pl : ∀ {v i s}, D.place v = plane i s → isPl D i v = true := fun h => (pl_iff H).2 ⟨_, h⟩
  have inn : ∀ {v q}, D.place v = Place.inner q → isIn D v = true := fun h => (in_iff H).2 ⟨_, h⟩
  refine ⟨fun a b c d ac bd h1 h2 h3 h4 => bd (H.square a c ac b h1 h2 d h3 h4), H.axis_iff,
    fun i v => (H.axis_adj i v).trans (or_congr Iff.rfl (pl_iff H)), fun v w i j s s' h h1 h2 => ?_,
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

/-- **The checks imply the rules.** -/
theorem rules : Rules (graph H) D.place (lg D) := by
  have P := placed H
  have w1 : word D.place {3, 7, 8} = {0, 1} ∧ word D.place {5, 9, 10} = {0, 2} := by
    obtain ⟨h7, h8, h9, h10, h3, h5⟩ := H.words
    have n3 : ∀ q, D.place 3 ≠ Place.inner q := fun q e => by rw [(in_iff H).2 ⟨q, e⟩] at h3; cases h3
    have n5 : ∀ q, D.place 5 ≠ Place.inner q := fun q e => by rw [(in_iff H).2 ⟨q, e⟩] at h5; cases h5
    constructor <;> ext q <;> simp only [word, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, h7, h8, h9, h10, n3, n5, false_or, Place.inner.injEq, @eq_comm _ q]
  have re : ∀ (q : Fin 4) (i : Fin 3), ∃ t ∈ bases (graph H), (∀ j, axes j ∉ t) ∧ (∀ v ∈ t, ∀ j s, D.place v = plane j s → j = i) ∧ q ∉ word D.place t := fun q i => by
    obtain ⟨t, ht, h⟩ := List.any_eq_true.1 (H.repair q i)
    have h : ∀ v ∈ t, isAx D v = false ∧ (isPl D i v = true ∨ isIn D v = true ∧ D.place v ≠ Place.inner q) := fun v hv => by
      have := List.all_eq_true.1 h v (List.mem_finRange v)
      simpa [hv] using this
    refine ⟨t, by rw [bases_eq]; exact List.mem_toFinset.2 ht, fun j hj => ?_, fun v hv j s pv => ?_, ?_⟩
    · have : isAx D (D.p j) = false := (h _ hj).1; rw [(ax_iff H).2 ⟨j, (H.axis_iff j _).2 rfl⟩] at this; cases this
    · rcases (h v hv).2 with k | ⟨k, -⟩
      · obtain ⟨s', k⟩ := (pl_iff H).1 k; rw [pv] at k; injection k
      · obtain ⟨q', k⟩ := (in_iff H).1 k; rw [pv] at k; cases k
    · simp only [word, Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨v, hv, pv⟩
      rcases (h v hv).2 with k | ⟨-, k⟩
      · obtain ⟨s', k⟩ := (pl_iff H).1 k; rw [pv] at k; cases k
      · exact k pv
  refine ⟨P, bases_eq H, fun i => by have := H.sides_range i; rw [← sid_eq H] at this; exact this, fun v i s i2 pv n => by rw [mul_eq]; exact H.private_normal v i i2 ((pl_iff H).2 ⟨s, pv⟩) n, re, w1.1, w1.2,
    fun i => ⟨fun h hh => ?_, fun h h' s s' h1 h2 a => ?_, fun h h' s s' h1 h2 a q => ?_, fun h h' s s' h1 h2 a q q' => ?_, fun v q hv hh => ?_⟩,
    fun i h h' s s' h1 h2 a q q' => ?_, fun i => by have := H.axes i; simp only [← sgn_eq H, ← fr_eq H] at this; exact this, fun t ht => ?_,
    fun v => by rw [mul_eq, ext_eq]; exact H.private_extra v, fun v => by rw [mul_eq, ext_eq, sh_eq]; exact H.ordinary_extra v, fun v => by rw [mul_eq, ext_eq, sh_eq]; exact H.two_extra v,
    fun v => by rw [mul_eq, load_eq]; exact H.load_one v,
    fun v w h => by rw [load_eq, load_eq]; exact H.load_two v w h.1 ((tog_false H v w).1 h.2), fun t ht => ?_,
    fun v w h hv hw => by rw [mul_eq] at hv hw; rw [load_eq, load_eq]; exact H.high v w h.1 ((tog_false H v w).1 h.2) hv hw⟩
  · rw [fr_eq]
    refine le_trans (le_of_eq ?_) (H.unpaired i h ((pl_iff H).2 hh.1) fun h' a => ?_)
    · congr 2; ext t; simp only [Finset.mem_filter]; exact Iff.rfl
    · by_contra hc
      obtain ⟨s, hs⟩ := (pl_iff H).1 (by simpa using hc : isPl D i h' = true)
      exact hh.2 h' s a hs
  · simp only [wt_eq H, fr_eq H]; exact (H.paired i h ((pl_iff H).2 ⟨s, h1⟩) h' ((pl_iff H).2 ⟨s', h2⟩) a).1
  · rw [wt_eq, fr_eq]; exact (H.paired i h ((pl_iff H).2 ⟨s, h1⟩) h' ((pl_iff H).2 ⟨s', h2⟩) a).2.1 q
  · rw [wt_eq, wt_eq, fr_eq]; exact (H.paired i h ((pl_iff H).2 ⟨s, h1⟩) h' ((pl_iff H).2 ⟨s', h2⟩) a).2.2.1 q q'
  · rw [fr_eq]
    refine le_trans (le_of_eq ?_) (H.alone i v ((in_iff H).2 ⟨q, hv⟩) fun h a => ?_)
    · congr 2; ext t; simp only [Finset.mem_filter]; exact Iff.rfl
    · by_contra hc
      obtain ⟨s, hs⟩ := (pl_iff H).1 (by simpa using hc : isPl D i h = true)
      exact hh h s a hs
  · rw [wt_eq, wt_eq, fr_eq]; exact (H.paired i h ((pl_iff H).2 ⟨s, h1⟩) h' ((pl_iff H).2 ⟨s', h2⟩) a).2.2.2 q q'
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

end
/-- Tables. -/
def nth {n : ℕ} (l : List ℕ) (v : Fin n) : ℕ := l.getD v.1 0
def bit {n : ℕ} (l : List ℕ) (v w : Fin n) : Bool := (l.getD v.1 0).testBit w.1

end FivePath.Control
