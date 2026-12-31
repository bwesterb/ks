import FlatTwelve.Main

/-!
# A checker for the rules (controls)

`Chk` is a list of decidable statements about a finite graph on `Fin n` with places (after `TwoHighStars.Control`) and whole numbers in place of the logarithms;
`Chk.rules`: they imply `Rules G place p l 29 2 b 15`.  Copied from `ThreeWings.Control` and changed in the fields marked NEW in `Statement.lean`.  The tables `R`, `K`, `M`, `Z`, `T`, `S` (multiplicity, `k`, `m`, `z`, common base, `share`) are checked, not trusted.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open SixResidual (pos)
open TwoThreefold CommonMate
open TwoHighStars (sharedMates sideRays needB)

open ThreeWings (signed Winged PairContext)

namespace FlatTwelve.Control

open Place

/-- The data of a control. -/
structure Dat (n : ℕ) where
  A : Fin n → Fin n → Bool
  place : Fin n → Place
  P : Fin 3 → Fin n → ℕ
  c : ℕ
  B : Finset (Finset (Fin n))
  T : Fin n → Fin n → Bool
  R : Fin n → ℕ
  K : Fin n → ℕ
  M : Fin n → ℕ
  Z : Fin n → ℕ
  E : List (Fin n × Fin n × Fin 3)
  S : Fin n → Fin n → Bool
  p : Fin 3 → Fin n

section
variable {n : ℕ} (D : Dat n)

/-- The logarithms: `P` minus the constant `c`. -/
def lg (i : Fin 3) (v : Fin n) : ℝ := (D.P i v : ℝ) - D.c

def isAx (v : Fin n) : Bool := match D.place v with | axis _ => true | _ => false
def isPl (i : Fin 3) (v : Fin n) : Bool := match D.place v with | plane j _ => i == j | _ => false
def isIn (v : Fin n) : Bool := match D.place v with | Place.inner _ => true | _ => false

def fr (a : Fin n) : Finset (Finset (Fin n)) := D.B.filter fun t => ∀ v ∈ t, D.A a v = false
def sid (i : Fin 3) : Finset (Finset (Fin n)) := D.B.filter fun t => (∀ j, D.p j ∉ t) ∧ ∃ v ∈ t, isPl D i v = true
def sgn (i : Fin 3) (s : Bool) : ℕ := ((sid D i).filter fun t => ∃ v ∈ t, D.place v = plane i s).card
def wt (a h h' : Fin n) (q : Fin 4) : ℕ := ((fr D a).filter fun t => ∃ v ∈ t, D.place v = Place.inner q ∧ (D.A h v = true ∨ D.A h' v = true)).card
/-- Active for `X`. -/
def ac (v : Fin n) : Bool := v != D.p 0 && !D.A (D.p 0) v
/-- A pair context. -/
def pc (t : Finset (Fin n)) : Prop := D.p 0 ∉ t ∧ ∃ h ∈ t, D.A (D.p 0) h = true
instance (t : Finset (Fin n)) : Decidable (pc D t) := by unfold pc; infer_instance
def sr (t : Finset (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun w => D.A v w = true ∧ w ∉ t ∧ (D.T v w = false ∨ 2 ≤ D.R w)).card
def nb (t : Finset (Fin n)) : ℕ :=
  if ∃ v ∈ t, sr D t v = 0 then 4 else if 2 ≤ (t.filter fun v => sr D t v ≤ 1).card then 3 else if ∃ v ∈ t, sr D t v ≤ 1 then 2 else 0

/-- Sum of the entries number `i + j` of the two ends of a right angle with exceptional coordinate `i`. -/
def su (j : Fin 3) (e : Fin n × Fin n × Fin 3) : ℕ := D.P (e.2.2 + j) e.1 + D.P (e.2.2 + j) e.2.1
/-- Signs at a right angle (as a Boolean: the kernel is much faster on it). -/
def eb (e : Fin n × Fin n × Fin 3) : Bool := Nat.blt (su D 1 e) (2 * D.c) && Nat.blt (2 * D.c) (su D 2 e)
/-- The order rule for two right angles with the same exceptional coordinate. -/
def ob (e f : Fin n × Fin n × Fin 3) : Bool :=
  (e.2.2 != f.2.2) || ((Nat.blt (su D 0 e) (su D 0 f) == Nat.blt (su D 1 f) (su D 1 e)) && (Nat.blt (su D 0 e) (su D 0 f) == Nat.blt (su D 2 f) (su D 2 e)))

/-- The number `d` of a wing. -/
def sup (t : Finset (Fin n)) : ℕ := (Finset.univ.filter fun v => ac D v = true ∧ D.R v = 2 ∧ ∃ y ∈ t, D.A v y = true).card
/-- The wing of the frame. -/
def wing : Finset (Fin n) := Finset.univ.image D.p

/-- The checks. -/
structure Chk (b : ℕ) : Prop where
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
  shr : ∀ v w, D.S v w = true ↔ ∃ y, (D.A v y = true ∧ D.T v y = true) ∧ D.A w y = true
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
  twelve : D.B.card = 12
  frame : D.R (D.p 0) = 3 ∧ D.R (D.p 1) = 2 ∧ D.R (D.p 2) = 1
  others : ∀ v, v ≠ D.p 0 → 1 ≤ D.R v ∧ D.R v ≤ 2
  mates : ∀ y, D.A (D.p 0) y = true → D.R y = 2 → D.T (D.p 0) y = true
  single : ∀ t ∈ D.B, D.p 0 ∈ t → ∀ y ∈ t, ∀ z ∈ t, D.R y = 2 → D.R z = 2 → y = z
  count : D.Z (D.p 0) = 2
  sides_at : D.K (D.p 0) = b
  widest : ∀ t ∈ D.B, D.p 0 ∈ t → (∃ y ∈ t, D.R y = 2) → sup D t ≤ sup D (wing D)
  best : ∀ t ∈ D.B, D.p 0 ∈ t → (∃ y ∈ t, D.R y = 2) → sup D t = sup D (wing D) → ∑ v ∈ t, D.K v ≤ ∑ i, D.K (D.p i)
  interiors : 15 ≤ (Finset.univ.filter fun v => isIn D v = true).card
  degrees : ∀ t ∈ D.B, ∑ v ∈ t, (Finset.univ.filter fun w => D.A v w = true).card + 15 ≤ n + 3
  free : ∀ v, 6 ≤ (fr D v).card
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
  no_target : ∀ v, D.R v = 1 → D.M v = 1 → ∀ w, D.A v w = true → D.T v w = false → D.A w (D.p 0) = false
  one_source : ∀ h, D.A (D.p 0) h = true → D.T (D.p 0) h = false → ∀ h', D.A (D.p 0) h' = true → D.T (D.p 0) h' = false → h ≠ h' →
    D.R h = 1 → D.R h' = 1 → 2 ≤ D.M h ∨ 2 ≤ D.M h'
  private_active : ∀ v, ac D v = true → D.R v = 1 → ∃ w, ac D w = true ∧ D.A v w = true ∧ D.T v w = false
  ordinary_active : ∀ v, ac D v = true → D.R v = 2 → (∃ t ∈ D.B, v ∈ t ∧ ∀ w ∈ t, w ≠ v → ac D w = true → D.R w = 1) →
    ∃ w, ac D w = true ∧ D.A v w = true ∧ D.T v w = false
  load_one : ∀ v, D.K v + D.R v ≤ 6
  load_two : ∀ v w, D.A v w = true → D.T v w = false → D.K v + D.K w ≤ 8
  load_far : ∀ v z, z ≠ v → D.A v z = false → D.R v + D.R z + max (D.K v) (D.K z) ≤ 8 + ((if D.S v z = true then 1 else 0) + if D.S z v = true then 1 else 0)
  rule_B : ∀ t ∈ D.B, ∑ v ∈ t, D.K v + nb D t ≤ 8 + ∑ v ∈ t, D.R v
  low_pair : ((D.B.filter fun t => pc D t ∧ ∃ u ∈ t, ac D u = true ∧ sr D t u < 2).card) ≤ 1

end

section
variable {n b : ℕ} {D : Dat n} (H : Chk D b)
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

lemma fr_eq (a : Fin n) : free (graph H) a = fr D a := by
  unfold free fr; rw [bases_eq]
  ext t; simp only [Finset.mem_filter, ← Bool.not_eq_true]; exact Iff.rfl

lemma sid_eq (i : Fin 3) : sides (graph H) D.place D.p i = sid D i := by
  unfold sides sid; rw [bases_eq]
  ext t; simp only [Finset.mem_filter, pl_iff H]

lemma sgn_eq (i : Fin 3) (s : Bool) : signed (graph H) D.place D.p i s = sgn D i s := by
  unfold signed sgn; rw [sid_eq]
  congr 1; ext t; simp only [Finset.mem_filter]

lemma wt_eq (a h h' : Fin n) (q : Fin 4) : weight (graph H) D.place a h h' q = wt D a h h' q := by
  unfold weight wt; rw [fr_eq]
  congr 1; ext t; simp only [Finset.mem_filter]; exact Iff.rfl

lemma ac_iff (v : Fin n) : Act (graph H) (D.p 0) v ↔ ac D v = true := by
  unfold Act ac
  rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true]; exact Iff.rfl

lemma extra_iff (v w : Fin n) : Extra (graph H) v w ↔ D.A v w = true ∧ D.T v w = false := by
  unfold Extra; rw [tog_false H]; exact Iff.rfl

lemma share_eq (v z : Fin n) : share (graph H) v z = if D.S v z = true then 1 else 0 := by
  unfold share Mate
  have e : (∃ y, ((graph H).Adj v y ∧ Together (graph H) v y) ∧ (graph H).Adj z y) ↔ D.S v z = true := by
    rw [H.shr]; simp only [tog_iff H]; exact Iff.rfl
  by_cases h : D.S v z = true
  · rw [ite_eq_left h, ite_eq_left (e.2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt e.1 h)]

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

lemma sup_eq (t : Finset (Fin n)) : support (graph H) (D.p 0) t = sup D t := by
  unfold support sup
  congr 1; ext v; simp only [Finset.mem_filter, ac_iff H, mul_eq H]; exact Iff.rfl

/-- **The checks imply the rules.** -/
theorem rules : Rules (graph H) D.place D.p (lg D) n 2 b 15 := by
  have m0 := H.frame.1
  have pq : ∀ t, PairContext (graph H) D.p t ↔ t ∈ D.B ∧ pc D t := fun t => by unfold PairContext pc; rw [bases_eq]; exact Iff.rfl
  refine ⟨placed H, by rw [Fintype.card_fin], by rw [bases_eq]; exact H.twelve, by rw [mul_eq, mul_eq, mul_eq]; exact H.frame,
    fun v => by rw [mul_eq]; exact H.others v, fun y a => by rw [mul_eq, tog_iff]; exact H.mates y a, by simp only [bases_eq, mul_eq]; exact H.single,
    by rw [sh_eq]; exact H.count, by rw [load_eq]; exact H.sides_at, ?_, ?_, ?_, fun t ht => ?_, fun v => by rw [fr_eq]; exact H.free v,
    fun i => ⟨fun h hh => ?_, fun h h' s s' h1 h2 a => ?_, fun h h' s s' h1 h2 a q => ?_, fun h h' s s' h1 h2 a q q' => ?_, fun v q hv hh => ?_⟩,
    fun i h h' s s' h1 h2 a q q' => ?_, by simp only [sgn_eq, fr_eq]; exact H.axes,
    fun v => by rw [mul_eq, ext_eq]; exact H.private_extra v, fun v => by rw [mul_eq, ext_eq, sh_eq]; exact H.ordinary_extra v,
    by rw [ext_eq, sh_eq, H.count]; exact Nat.le_add_left _ _, fun v w h1 h2 h3 o => ?_,
    fun a b => by rw [extra_iff, extra_iff, mul_eq, mul_eq, ext_eq, ext_eq]; exact fun ha hb => H.one_source a ha.1 ha.2 b hb.1 hb.2,
    fun v => by simp only [ac_iff, mul_eq, extra_iff]; exact H.private_active v,
    fun v => by
      simp only [ac_iff, mul_eq, extra_iff, bases_eq]
      exact fun h1 h2 t ht vt h => H.ordinary_active v h1 h2 ⟨t, ht, vt, h⟩,
    fun v => by rw [mul_eq, load_eq]; exact H.load_one v,
    fun v w h => by rw [load_eq, load_eq]; exact H.load_two v w h.1 ((tog_false H v w).1 h.2), fun v z a => ?_, fun t ht => ?_,
    fun t t' ht ht' n u hu v hv au av => ?_⟩
  · intro t ht
    unfold Winged at ht
    simp only [bases_eq, mul_eq] at ht
    rw [sup_eq, sup_eq]
    convert H.widest t ht.1 ht.2.1 ht.2.2 using 2; unfold wing; congr!
  · intro t ht
    unfold Winged at ht
    simp only [bases_eq, mul_eq] at ht
    rw [sup_eq, sup_eq]
    simp only [load_eq]
    intro e
    refine H.best t ht.1 ht.2.1 ht.2.2 (e.trans ?_)
    unfold wing; congr!
  · refine H.interiors.trans (le_of_eq ?_)
    congr 1; ext v; simp only [Finset.mem_filter, in_iff H]
  · rw [bases_eq] at ht
    rw [Fintype.card_fin]
    refine le_trans (le_of_eq ?_) (H.degrees t ht)
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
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
    · congr 2; ext t; simp only [Finset.mem_filter]
    · by_contra hc
      obtain ⟨s, hs⟩ := (pl_iff H).1 (by simpa using hc : isPl D i h = true)
      exact hh h s a hs
  · rw [wt_eq, wt_eq, fr_eq]; exact (H.paired i h ((pl_iff H).2 ⟨s, h1⟩) h' ((pl_iff H).2 ⟨s', h2⟩) a).2.2.2 q q'
  · rw [mul_eq] at h1; rw [ext_eq] at h2
    have o : D.A w (D.p 0) = true := o
    rw [H.no_target v h1 h2 w h3.1 ((tog_false H v w).1 h3.2)] at o; cases o
  · unfold both
    rw [mul_eq, mul_eq, load_eq, load_eq, share_eq, share_eq]
    exact H.load_far v z a.1 (by rw [← Bool.not_eq_true]; exact a.2)
  · rw [bases_eq] at ht
    simp only [load_eq H, mul_eq H, nb_eq H]; exact H.rule_B t ht
  · rw [sr_eq, sr_eq]
    by_contra hc
    push Not at hc
    obtain ⟨tb, tp⟩ := (pq t).1 ht
    obtain ⟨tb', tp'⟩ := (pq t').1 ht'
    exact n (Finset.card_le_one.1 H.low_pair t (Finset.mem_filter.2 ⟨tb, tp, u, hu, (ac_iff H u).1 au, hc.1⟩) t'
      (Finset.mem_filter.2 ⟨tb', tp', v, hv, (ac_iff H v).1 av, hc.2⟩))

end
end FlatTwelve.Control
