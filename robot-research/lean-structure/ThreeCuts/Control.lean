import ThreeCuts.Main

/-!
# A checker for the shape of a form (controls)

`Chk` is a list of decidable statements about a finite graph on `Fin n` with places and whole numbers in place of the logarithms;
`Chk.shape`: they imply `Shape G place l x y`.  After the checker of the library TwoHighStars.  The table `R` (multiplicity) is checked, not trusted.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open SixResidual (pos)
open TwoThreefold hiding sides triples
open CommonMate
open TwoHighStars (Geo sides triples untouched)

namespace ThreeCuts.Control

open Place

/-- The data of a control. -/
structure Dat (n : ℕ) where
  A : Fin n → Fin n → Bool
  place : Fin n → Place
  P : Fin 3 → Fin n → ℕ
  c : ℕ
  B : Finset (Finset (Fin n))
  R : Fin n → ℕ
  E : List (Fin n × Fin n × Fin 3)
  x : Fin n
  y : Fin n
  e : ℕ

section
variable {n : ℕ} (D : Dat n)

/-- The logarithms: `P` minus the constant `c`. -/
def lg (i : Fin 3) (v : Fin n) : ℝ := (D.P i v : ℝ) - D.c

def isAx (v : Fin n) : Bool := match D.place v with | axis _ => true | _ => false
def isPl (i : Fin 3) (v : Fin n) : Bool := match D.place v with | plane j _ => i == j | _ => false
def isIn (v : Fin n) : Bool := match D.place v with | Place.inner _ => true | _ => false

def sid (i : Fin 3) : Finset (Finset (Fin n)) := D.B.filter fun t => (∀ v ∈ t, isAx D v = false) ∧ ∃ v ∈ t, isPl D i v = true
def tri : Finset (Finset (Fin n)) := D.B.filter fun t => ∀ v ∈ t, isIn D v = true
/-- The cuts. -/
def cu : Finset (Finset (Fin n)) := D.B.filter fun t => D.x ∉ t ∧ ∃ h ∈ t, D.A D.x h = true

/-- Sum of the entries number `i + j` of the two ends of a right angle with exceptional coordinate `i`. -/
def su (j : Fin 3) (e : Fin n × Fin n × Fin 3) : ℕ := D.P (e.2.2 + j) e.1 + D.P (e.2.2 + j) e.2.1
/-- Signs at a right angle (as a Boolean: the kernel is much faster on it). -/
def eb (e : Fin n × Fin n × Fin 3) : Bool := Nat.blt (su D 1 e) (2 * D.c) && Nat.blt (2 * D.c) (su D 2 e)
/-- The order rule for two right angles with the same exceptional coordinate. -/
def ob (e f : Fin n × Fin n × Fin 3) : Bool :=
  (e.2.2 != f.2.2) || ((Nat.blt (su D 0 e) (su D 0 f) == Nat.blt (su D 1 f) (su D 1 e)) && (Nat.blt (su D 0 e) (su D 0 f) == Nat.blt (su D 2 f) (su D 2 e)))

/-- The checks. -/
structure Chk : Prop where
  symm : ∀ v w, D.A v w = true → D.A w v = true
  irr : ∀ v, D.A v v = false
  sub : ∀ t ∈ D.B, t.card = 3 ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → D.A v w = true
  all : ∀ a b, D.A a b = true → ∀ c, D.A a c = true → D.A b c = true → ({a, b, c} : Finset (Fin n)) ∈ D.B
  square : ∀ a c, a ≠ c → ∀ b, D.A a b = true → D.A b c = true → ∀ d, D.A c d = true → D.A d a = true → b = d
  mul : ∀ v, D.R v = (D.B.filter fun t => v ∈ t).card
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
  pole : D.place D.x = axis 0
  second : isPl D 2 D.y = true
  order' : n = 29 ∧ D.e = 0 ∨ n = 30 ∧ D.e ≤ 1
  ext : D.e = (Finset.univ.filter fun w => D.A D.x w = true ∧ (D.B.filter fun t => D.x ∈ t ∧ w ∈ t).card = 0).card
  thirteen : D.B.card = 13
  four : D.R D.x = 4
  three : D.R D.y = 3
  others : ∀ v, v ≠ D.x → 1 ≤ D.R v ∧ D.R v ≤ 3
  once : ∀ h, D.A D.x h = true → ((cu D).filter fun t => h ∈ t).card ≤ 1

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

lemma mul_eq (v : Fin n) : mul (graph H) v = D.R v := by
  rw [H.mul, PolePair.mul_eq, bases_eq]

lemma sid_eq (i : Fin 3) : sides (graph H) D.place i = sid D i := by
  unfold sides sid; rw [bases_eq]
  ext t; simp only [Finset.mem_filter, ← Bool.not_eq_true, ax_iff H, pl_iff H, not_exists]

lemma tri_eq : triples (graph H) D.place = tri D := by
  unfold triples tri; rw [bases_eq]
  ext t; simp only [Finset.mem_filter, in_iff H]

lemma cu_eq : cuts (graph H) D.x = cu D := by
  unfold cuts cu; rw [bases_eq]; ext t; simp only [Finset.mem_filter]; exact Iff.rfl

lemma ext_eq : extraDeg (graph H) D.x = D.e := by
  rw [H.ext]; unfold extraDeg Extra Together; rw [bases_eq]
  congr 1; ext w; simp only [Finset.mem_filter, not_exists, not_and, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact Iff.rfl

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

/-- **The checks imply the shape.** -/
theorem shape (hC : Case0 (graph H) D.place ∨ Case1 (graph H) D.place ∨ Case2 (graph H) D.place D.y ∨ Case3 (graph H) D.place D.y) :
    Shape (graph H) D.place (lg D) D.x D.y :=
  ⟨geo H, H.pole, (pl_iff H).1 H.second, by rw [Fintype.card_fin, ext_eq]; exact H.order', by rw [bases_eq]; exact H.thirteen, by rw [mul_eq]; exact H.four,
    by rw [mul_eq]; exact H.three, fun v h => by rw [mul_eq]; exact H.others v h, fun h o => by rw [cu_eq]; convert H.once h o, hC⟩

end
end ThreeCuts.Control
