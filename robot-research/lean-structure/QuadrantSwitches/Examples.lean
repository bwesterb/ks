import QuadrantSwitches.Main
import Exchange.Examples

/-!
# Controls

* `sharp_five`: 31 whole-number rays for which `(0,0,1)` cannot be zero: exactly five untouched bases, with exactly thirteen
  rays, two of them twice.  So the hypotheses of `five_untouched` can be met, both numbers are sharp, and "`t ≥ 6`" in
  `multiplicity_unique` cannot be replaced by "`t ≥ 5`".
* `sharp_six`: 29 whole-number rays for which `(1,-1,0)` cannot be zero: exactly six untouched bases, one ray in three of
  them.  So `t - 3` in `multiplicity` is attained at `t = 6`.
* `forced_needed`: twelve rays with exactly five untouched bases for `(0,0,1)`, eleven rays in them and one ray in all five.  Without
  "`v` cannot be zero" the multiplicity bound and "thirteen" are false.
* `ck_met`: the 31 rays of Conway and Kochen, a Kochen-Specker system, meet the hypotheses for every ray.

The first two sets are not Kochen-Specker systems: only `v = 0` is impossible.
-/

open scoped InnerProductSpace
open TriangleRules BowTies
open Exchange.Examples (dot vec inner_vec)

namespace QuadrantSwitches.Examples

abbrev Z3 := ℤ × ℤ × ℤ

/-! ### Whole-number rays -/

section generic
variable {n : ℕ} (L : List Z3) (T : List (Fin n × Fin n × Fin n))

def pt (i : Fin n) : Z3 := L.getD i.1 (0, 0, 0)
/-- The rays with the coordinates of the list. -/
noncomputable def sys (i : Fin n) : E := vec (pt L i)

def ob (a b : Fin n) : Bool := decide (dot (pt L a) (pt L b) = 0)

theorem sys_orth {i j : Fin n} : ⟪sys L i, sys L j⟫_ℝ = 0 ↔ dot (pt L i) (pt L j) = 0 := by
  unfold sys; rw [inner_vec]; exact_mod_cast Iff.rfl

def raysOK (n : ℕ) : Bool := (List.finRange n).all fun v => !ob L v v && (List.finRange n).all fun w => v == w ||
  decide (dot (pt L v) (pt L v) * dot (pt L w) (pt L w) ≠ dot (pt L v) (pt L w) * dot (pt L v) (pt L w))

theorem isRays (h : raysOK L n = true) : IsRays (sys L : Fin n → E) := by
  have h := fun v => List.all_eq_true.1 h v (List.mem_finRange v)
  simp only [Bool.and_eq_true, Bool.not_eq_true', ob, decide_eq_false_iff_not] at h
  refine ⟨fun v e => (h v).1 ((sys_orth L).1 (by rw [e]; simp)), fun v w n r e => ?_⟩
  have h2 := List.all_eq_true.1 (h v).2 w (List.mem_finRange w)
  rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  have k : ⟪sys L v, sys L v⟫_ℝ * ⟪sys L w, sys L w⟫_ℝ = ⟪sys L v, sys L w⟫_ℝ * ⟪sys L v, sys L w⟫_ℝ := by
    rw [e]; simp only [real_inner_smul_left, real_inner_smul_right]; ring
  unfold sys at k
  rw [inner_vec, inner_vec, inner_vec] at k
  exact h2.resolve_left n (by exact_mod_cast k)

/-- The list of bases as sets. -/
def sets : Finset (Finset (Fin n)) := (T.map fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin n))).toFinset

def good : Bool := T.all fun t => t.1 != t.2.1 && (t.1 != t.2.2 && (t.2.1 != t.2.2 &&
    (ob L t.1 t.2.1 && (ob L t.1 t.2.2 && ob L t.2.1 t.2.2))))

/-- Every orthogonal triple is in the list. -/
def full : Bool := (List.finRange n).all fun a => ((List.finRange n).filter fun b => a != b && ob L a b).all fun b =>
  ((List.finRange n).filter fun d => a != d && (b != d && (ob L a d && ob L b d))).all fun d =>
    decide (({a, b, d} : Finset (Fin n)) ∈ sets T)

theorem mem_all (hg : good L T = true) (hf : full L T = true) (t : Finset (Fin n)) :
    t ∈ allBases (sys L : Fin n → E) ↔ t ∈ sets T := by
  rw [mem_allBases]
  constructor
  · intro h
    obtain ⟨a, b, d, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 h
    have h := List.all_eq_true.1 hf a (List.mem_finRange a)
    have h := List.all_eq_true.1 h b (List.mem_filter.2 ⟨List.mem_finRange b, by simp [ob, h1.1, (sys_orth L).1 h1.2]⟩)
    exact of_decide_eq_true (List.all_eq_true.1 h d (List.mem_filter.2 ⟨List.mem_finRange d, by
      simp [ob, h2.1, h3.1, (sys_orth L).1 h2.2, (sys_orth L).1 h3.2]⟩))
  · intro h
    obtain ⟨t', hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    have h := List.all_eq_true.1 hg _ hm
    simp only [Bool.and_eq_true, bne_iff_ne, ob, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨h1, (sys_orth L).2 h4⟩, ⟨h2, (sys_orth L).2 h5⟩, ⟨h3, (sys_orth L).2 h6⟩, rfl⟩

/-- No choice of one ray different from `v` in every base, pairwise not orthogonal, extends `one`. -/
def fails (v : Fin n) : List (Fin n × Fin n × Fin n) → List (Fin n) → Bool
  | [], _ => false
  | (a, b, d) :: ts, one =>
    (a == v || (one.any (fun i => i != a && ob L i a) || fails v ts (a :: one))) &&
    ((b == v || (one.any (fun i => i != b && ob L i b) || fails v ts (b :: one))) &&
    (d == v || (one.any (fun i => i != d && ob L i d) || fails v ts (d :: one))))

theorem fails_sound {v : Fin n} {c : Set (Fin n)} (hv : v ∉ c)
    (hc : ∀ i ∈ c, ∀ j ∈ c, i ≠ j → dot (pt L i) (pt L j) ≠ 0) (ts : List (Fin n × Fin n × Fin n)) :
    ∀ one : List (Fin n), fails L v ts one = true → (∀ i ∈ one, i ∈ c) →
      ∃ t ∈ ts, t.1 ∉ c ∧ t.2.1 ∉ c ∧ t.2.2 ∉ c := by
  induction ts with
  | nil => intro one h; simp [fails] at h
  | cons t ts ih =>
    obtain ⟨a, b, d⟩ := t
    intro one h h1
    have go : ∀ e, (e == v || (one.any (fun i => i != e && ob L i e) || fails L v ts (e :: one))) = true → e ∈ c →
        ∃ t ∈ ts, t.1 ∉ c ∧ t.2.1 ∉ c ∧ t.2.2 ∉ c := by
      intro e he hec
      rw [Bool.or_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at he
      rcases he with rfl | ⟨i, hi, hie⟩ | he
      · exact absurd hec hv
      · simp only [Bool.and_eq_true, bne_iff_ne, ob, decide_eq_true_eq] at hie
        exact absurd hie.2 (hc i (h1 i hi) e hec hie.1)
      · exact ih _ he fun i hi => by
          rcases List.mem_cons.1 hi with rfl | hi
          · exact hec
          · exact h1 i hi
    simp only [fails, Bool.and_eq_true] at h
    by_cases ha : a ∈ c
    · obtain ⟨t, ht, h⟩ := go a h.1 ha; exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    by_cases hb : b ∈ c
    · obtain ⟨t, ht, h⟩ := go b h.2.1 hb; exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    by_cases hd : d ∈ c
    · obtain ⟨t, ht, h⟩ := go d h.2.2 hd; exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    exact ⟨_, List.mem_cons_self, ha, hb, hd⟩

theorem cannot (hg : good L T = true) (hf : full L T = true) {v : Fin n} (h : fails L v T [] = true) :
    CannotBeZero (sys L : Fin n → E) v := by
  intro c hc hv
  obtain ⟨t, ht, h1, h2, h3⟩ := fails_sound L hv (fun i hi j hj ne e => hc i hi j hj ne ((sys_orth L).2 e)) T [] h
    (fun i hi => absurd hi List.not_mem_nil)
  refine ⟨{t.1, t.2.1, t.2.2}, (mem_all L T hg hf _).2 (List.mem_toFinset.2 (List.mem_map.2 ⟨t, ht, rfl⟩)), fun u hu => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl <;> assumption

/-- The untouched bases, computed. -/
def free (v : Fin n) : Finset (Finset (Fin n)) := (sets T).filter fun t => ∀ u ∈ t, dot (pt L v) (pt L u) ≠ 0

theorem free_eq (hg : good L T = true) (hf : full L T = true) (v : Fin n) :
    untouched (sys L : Fin n → E) (allBases (sys L)) (sys L v) = free L T v := by
  ext t
  rw [mem_untouched, mem_all L T hg hf]
  unfold free
  rw [Finset.mem_filter]
  exact and_congr_right fun _ => forall₂_congr fun u _ => not_congr (sys_orth L)

theorem mult_eq (hg : good L T = true) (hf : full L T = true) (v u : Fin n) :
    mult (sys L : Fin n → E) (allBases (sys L)) (sys L v) u = ((free L T v).filter fun t => u ∈ t).card := by
  unfold mult; rw [free_eq L T hg hf]; congr 1; ext t; simp

theorem used_eq (hg : good L T = true) (hf : full L T = true) (v : Fin n) :
    (usedRays (sys L : Fin n → E) (allBases (sys L)) (sys L v)).card =
      (Finset.univ.filter fun u => ((free L T v).filter fun t => u ∈ t).card ≠ 0).card := by
  congr 1; ext u
  rw [mem_used, mult_eq L T hg hf]; simp

theorem times_eq (hg : good L T = true) (hf : full L T = true) (v : Fin n) (m : ℕ) :
    Nat.card {u | mult (sys L : Fin n → E) (allBases (sys L)) (sys L v) u = m} =
      (Finset.univ.filter fun u => ((free L T v).filter fun t => u ∈ t).card = m).card := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  congr 1; ext u
  simp [mult_eq L T hg hf]

end generic

/-! ### Five and six untouched bases -/

def L5 : List Z3 :=
  [(0, 0, 1), (0, 1, -2), (0, 1, -1), (0, 1, 0), (0, 1, 1), (0, 2, 1), (1, -2, -1), (1, -2, 0), (1, -1, -1),
   (1, -1, 0), (1, -1, 1), (1, -1, 2), (1, 0, -2), (1, 0, -1), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, -2),
   (1, 1, -1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 0), (1, 2, 1), (2, -1, -1), (2, -1, 0), (2, 0, -1), (2, 0, 1),
   (2, 1, -1), (2, 1, 0), (2, 1, 1)]

def T5 : List (Fin 31 × Fin 31 × Fin 31) :=
  [(0, 3, 14), (3, 16, 26), (2, 4, 14), (3, 13, 15), (4, 10, 28), (10, 13, 23), (1, 5, 14), (8, 11, 19), (2, 8, 30),
   (0, 9, 19), (9, 18, 21), (9, 17, 20), (6, 15, 18), (0, 7, 29), (3, 12, 27), (2, 20, 24), (0, 22, 25)]

def L6 : List Z3 :=
  [(1, -1, 0), (0, 0, 1), (0, 1, -1), (0, 1, 0), (0, 1, 1), (1, -2, -1), (1, -2, 0), (1, -2, 1), (1, -1, -2),
   (1, -1, -1), (1, -1, 1), (1, -1, 2), (1, 0, -2), (1, 0, -1), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, -2),
   (1, 1, -1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, -1, -1), (2, -1, 1), (2, 0, -1), (2, 0, 1), (2, 1, -1),
   (2, 1, 0), (2, 1, 1)]

def T6 : List (Fin 29 × Fin 29 × Fin 29) :=
  [(0, 1, 19), (8, 10, 19), (1, 3, 14), (2, 4, 14), (4, 10, 26), (2, 9, 28), (3, 12, 25), (9, 11, 19), (3, 16, 24),
   (1, 6, 27), (3, 13, 15), (7, 13, 20), (0, 17, 20), (0, 18, 21), (5, 15, 18), (4, 18, 23), (2, 20, 22)]

set_option maxRecDepth 100000 in
theorem ok5 : good L5 T5 = true ∧ full L5 T5 = true ∧ raysOK L5 31 = true ∧ fails L5 0 T5 [] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok6 : good L6 T6 = true ∧ full L6 T6 = true ∧ raysOK L6 29 = true ∧ fails L6 0 T6 [] = true := by decide +kernel

/-- Five untouched bases with exactly thirteen rays, exactly two of them twice. -/
theorem sharp_five : IsRays (sys L5 : Fin 31 → E) ∧ CannotBeZero (sys L5 : Fin 31 → E) 0 ∧
    (untouched (sys L5 : Fin 31 → E) (allBases (sys L5)) (sys L5 (0 : Fin 31))).card = 5 ∧
    (usedRays (sys L5 : Fin 31 → E) (allBases (sys L5)) (sys L5 (0 : Fin 31))).card = 13 ∧
    Nat.card {u : Fin 31 | mult (sys L5) (allBases (sys L5)) (sys L5 (0 : Fin 31)) u = 2} = 2 := by
  obtain ⟨g, f, r, c⟩ := ok5
  refine ⟨isRays L5 r, cannot L5 T5 g f c, ?_, ?_, ?_⟩
  · rw [free_eq L5 T5 g f]; decide +kernel
  · rw [used_eq L5 T5 g f]; decide +kernel
  · rw [times_eq L5 T5 g f]; decide +kernel

/-- Six untouched bases, exactly one ray in three of them. -/
theorem sharp_six : IsRays (sys L6 : Fin 29 → E) ∧ CannotBeZero (sys L6 : Fin 29 → E) 0 ∧
    (untouched (sys L6 : Fin 29 → E) (allBases (sys L6)) (sys L6 (0 : Fin 29))).card = 6 ∧
    Nat.card {u : Fin 29 | mult (sys L6) (allBases (sys L6)) (sys L6 (0 : Fin 29)) u = 3} = 1 := by
  obtain ⟨g, f, r, c⟩ := ok6
  refine ⟨isRays L6 r, cannot L6 T6 g f c, ?_, ?_⟩
  · rw [free_eq L6 T6 g f]; decide +kernel
  · rw [times_eq L6 T6 g f]; decide +kernel

/-! ### Without the hypothesis on `v` -/

def L0 : List Z3 := [(0, 0, 1), (1, 0, 1), (1, 1, -1), (1, -2, -1), (1, 2, -1), (2, -2, -2), (1, 3, -1), (3, -2, -3),
  (1, 4, -1), (4, -2, -4), (1, 5, -1), (5, -2, -5)]
def T0 : List (Fin 12 × Fin 12 × Fin 12) := [(1, 2, 3), (1, 4, 5), (1, 6, 7), (1, 8, 9), (1, 10, 11)]

set_option maxRecDepth 100000 in
theorem ok0 : good L0 T0 = true ∧ full L0 T0 = true ∧ raysOK L0 12 = true := by decide +kernel

/-- **The hypothesis on `v` is needed**: five untouched bases with eleven rays, one of them in all five. -/
theorem forced_needed : IsRays (sys L0 : Fin 12 → E) ∧
    (untouched (sys L0 : Fin 12 → E) (allBases (sys L0)) (sys L0 (0 : Fin 12))).card = 5 ∧
    (usedRays (sys L0 : Fin 12 → E) (allBases (sys L0)) (sys L0 (0 : Fin 12))).card = 11 ∧
    mult (sys L0 : Fin 12 → E) (allBases (sys L0)) (sys L0 (0 : Fin 12)) 1 = 5 := by
  obtain ⟨g, f, r⟩ := ok0
  refine ⟨isRays L0 r, ?_, ?_, ?_⟩
  · rw [free_eq L0 T0 g f]; decide +kernel
  · rw [used_eq L0 T0 g f]; decide +kernel
  · rw [mult_eq L0 T0 g f]; decide +kernel

/-! ### A Kochen-Specker system -/

/-- The 31 rays of Conway and Kochen meet the hypotheses for every ray, and there are axes for every ray. -/
theorem ck_met : IsKS Exchange.Examples.ck ∧ ∀ v, IsRays Exchange.Examples.ck ∧ CannotBeZero Exchange.Examples.ck v ∧
    ∃ a b, Axes (Exchange.Examples.ck v) a b :=
  ⟨Exchange.Examples.ck_isKS, fun v => ⟨(ks_cannotBeZero Exchange.Examples.ck_isKS v).1,
    (ks_cannotBeZero Exchange.Examples.ck_isKS v).2, exists_axes (Exchange.Examples.ck_isKS.ne_zero v)⟩⟩

end QuadrantSwitches.Examples
