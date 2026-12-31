import AlternatingPaths.Main

/-! Whole coordinates: the notions of `Statement.lean` as programs for the kernel, and their soundness. -/

open scoped InnerProductSpace symmDiff
open TriangleRules

namespace AlternatingPaths

abbrev Z3 := ℤ × ℤ × ℤ

def dotZ (u v : Z3) : ℤ := u.1 * v.1 + (u.2.1 * v.2.1 + u.2.2 * v.2.2)

/-- The vector with these whole coordinates. -/
noncomputable def toE (v : Z3) : E := !₂[(v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ)]

/-- The unit vector on its line. -/
noncomputable def unit (v : Z3) : E := (‖toE v‖)⁻¹ • toE v

/-- The rays of a list. -/
def ray (L : List Z3) {n : ℕ} (v : Fin n) : Z3 := L.getD v (0, 0, 0)

noncomputable def rays (L : List Z3) (n : ℕ) (v : Fin n) : E := toE (ray L v)

theorem inner_toE (u v : Z3) : ⟪toE u, toE v⟫_ℝ = (dotZ u v : ℝ) := by
  rw [inner_eq]; simp [toE, dotZ]; ring

theorem toE_ne {v : Z3} (h : v ≠ (0, 0, 0)) : toE v ≠ 0 := by
  intro e; apply h
  have h0 := congrArg (fun w : E => w 0) e
  have h1 := congrArg (fun w : E => w 1) e
  have h2 := congrArg (fun w : E => w 2) e
  simp [toE] at h0 h1 h2
  ext <;> simp [h0, h1, h2]

theorem inner_unit (u v : Z3) : ⟪toE u, unit v⟫_ℝ = (‖toE v‖)⁻¹ * (dotZ u v : ℝ) := by
  rw [unit, real_inner_smul_right, inner_toE]

def FrameZ (A B C : Z3) : Prop :=
  A ≠ (0, 0, 0) ∧ B ≠ (0, 0, 0) ∧ C ≠ (0, 0, 0) ∧ dotZ A B = 0 ∧ dotZ A C = 0 ∧ dotZ B C = 0
instance (A B C : Z3) : Decidable (FrameZ A B C) := by unfold FrameZ; infer_instance

variable {A B C : Z3}

theorem isFrame (h : FrameZ A B C) : IsFrame (unit A) (unit B) (unit C) := by
  obtain ⟨a, b, c, ab, ac, bc⟩ := h
  have n : ∀ {v : Z3}, v ≠ (0, 0, 0) → ‖unit v‖ = 1 := fun h => norm_smul_inv_norm (𝕜 := ℝ) (toE_ne h)
  have o : ∀ {u v : Z3}, dotZ u v = 0 → ⟪unit u, unit v⟫_ℝ = 0 := fun {u v} h => by
    rw [inner_unit' , h]; simp
  exact ⟨n a, n b, n c, o ab, o ac, o bc⟩
where
  inner_unit' {u v : Z3} : ⟪unit u, unit v⟫_ℝ = (‖toE u‖)⁻¹ * ((‖toE v‖)⁻¹ * (dotZ u v : ℝ)) := by
    rw [show unit u = (‖toE u‖)⁻¹ • toE u from rfl, real_inner_smul_left, inner_unit]

def sgZ (k : Fin 4) (i : Fin 3) : ℤ := if k.val = i.val + 1 then -1 else 1

def posZ (x y z : ℤ) : Bool := decide (0 ≤ x * y) && decide (0 ≤ x * z) && decide (0 ≤ y * z) &&
  decide (0 < x * y + x * z + y * z)

/-- Octant test. -/
def clsZ (A B C : Z3) (i : Fin 4) (v : Z3) : Bool :=
  posZ (sgZ i 0 * dotZ v A) (sgZ i 1 * dotZ v B) (sgZ i 2 * dotZ v C)

theorem pos_scale {r s t x y z : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    Pos (r * x) (s * y) (t * z) ↔ Pos x y z := by
  have np : ∀ {r x : ℝ}, 0 < r → (r * x ≤ 0 ↔ x ≤ 0) := fun h => by
    rw [← not_lt, ← not_lt, mul_pos_iff_of_pos_left h]
  rw [pos_iff, pos_iff]
  simp only [mul_nonneg_iff_of_pos_left hr, mul_nonneg_iff_of_pos_left hs, mul_nonneg_iff_of_pos_left ht,
    np hr, np hs, np ht, ne_eq, mul_eq_zero,
    hr.ne', hs.ne', ht.ne', false_or]

theorem norm_inv_pos {v : Z3} (h : v ≠ (0, 0, 0)) : 0 < (‖toE v‖)⁻¹ :=
  inv_pos.2 (norm_pos_iff.2 (toE_ne h))

theorem inClass_iff (h : FrameZ A B C) (i : Fin 4) (v : Z3) :
    InClass (unit A) (unit B) (unit C) i (toE v) ↔ clsZ A B C i v = true := by
  unfold InClass
  rw [inner_unit, inner_unit, inner_unit, mul_left_comm, mul_left_comm (sg i 1), mul_left_comm (sg i 2),
    pos_scale (norm_inv_pos h.1) (norm_inv_pos h.2.1) (norm_inv_pos h.2.2.1)]
  have s : ∀ r, sg i r = (sgZ i r : ℝ) := fun r => by unfold sg sgZ; split_ifs <;> simp
  rw [s, s, s]
  simp only [clsZ, posZ, Pos, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  norm_cast

theorem offPlanes_iff (h : FrameZ A B C) (v : Z3) :
    OffPlanes (unit A) (unit B) (unit C) (toE v) ↔ dotZ v A ≠ 0 ∧ dotZ v B ≠ 0 ∧ dotZ v C ≠ 0 := by
  unfold OffPlanes
  rw [inner_unit, inner_unit, inner_unit]
  simp only [ne_eq, mul_eq_zero, (norm_inv_pos h.1).ne', (norm_inv_pos h.2.1).ne', (norm_inv_pos h.2.2.1).ne',
    false_or, Int.cast_eq_zero]

theorem onAxis_iff (h : FrameZ A B C) (v : Z3) :
    OnAxis (unit A) (unit B) (unit C) (toE v) ↔ (dotZ v B = 0 ∧ dotZ v C = 0) ∨ (dotZ v A = 0 ∧ dotZ v C = 0) ∨
      (dotZ v A = 0 ∧ dotZ v B = 0) := by
  unfold OnAxis
  rw [inner_unit, inner_unit, inner_unit]
  simp only [mul_eq_zero, (norm_inv_pos h.1).ne', (norm_inv_pos h.2.1).ne', (norm_inv_pos h.2.2.1).ne',
    false_or, Int.cast_eq_zero]

section lists
variable {L : List Z3} {n : ℕ}

def orthZ (L : List Z3) (u v : Fin n) : Bool := decide (dotZ (ray L u) (ray L v) = 0)

theorem inner_rays (u v : Fin n) : ⟪rays L n u, rays L n v⟫_ℝ = 0 ↔ orthZ L u v = true := by
  rw [rays, rays, inner_toE, orthZ, decide_eq_true_eq, Int.cast_eq_zero]

/-- Edge test for the pair graph. -/
def adjZ (L : List Z3) (A B C : Z3) (i j : Fin 4) (u v : Fin n) : Bool :=
  orthZ L u v && (u != v) && (clsZ A B C i (ray L u) != clsZ A B C j (ray L u)) &&
    (clsZ A B C i (ray L v) != clsZ A B C j (ray L v))

theorem mem_selected (h : FrameZ A B C) (i : Fin 4) (v : Fin n) :
    v ∈ selected (rays L n) (unit A) (unit B) (unit C) i ↔ clsZ A B C i (ray L v) = true :=
  inClass_iff h i _

theorem adj_iff (h : FrameZ A B C) (i j : Fin 4) (u v : Fin n) :
    (pairGraph (rays L n) (unit A) (unit B) (unit C) i j).Adj u v ↔ adjZ L A B C i j u v = true := by
  simp only [pairGraph, switchGraph, rightAngles, Set.mem_symmDiff, mem_selected h, inner_rays, adjZ,
    Bool.and_eq_true, bne_iff_ne]
  cases clsZ A B C i (ray L u) <;> cases clsZ A B C j (ray L u) <;> cases clsZ A B C i (ray L v) <;>
    cases clsZ A B C j (ray L v) <;> simp [and_comm]

/-- A list of vertices, each joined to the next. -/
def isWalk (r : Fin n → Fin n → Bool) (u v : Fin n) : List (Fin n) → Bool
  | [] => u == v
  | w :: l => r u w && isWalk r w v l

theorem walk_of {G : SimpleGraph (Fin n)} {r : Fin n → Fin n → Bool} (hr : ∀ u v, r u v = true → G.Adj u v) :
    ∀ (l : List (Fin n)) (u v : Fin n), isWalk r u v l = true → ∃ w : G.Walk u v, w.length = l.length
  | [], u, v, h => by
    obtain rfl : u = v := by simpa [isWalk] using h
    exact ⟨.nil, rfl⟩
  | w :: l, u, v, h => by
    simp only [isWalk, Bool.and_eq_true] at h
    obtain ⟨p, hp⟩ := walk_of hr l w v h.2
    exact ⟨.cons (hr u w h.1) p, by simp [hp]⟩

/-- `f` rises by at most one along every edge, so `f v` is a lower bound for the distance. -/
theorem pot_le {G : SimpleGraph (Fin n)} {f : Fin n → ℕ} (hf : ∀ u v, G.Adj u v → f v ≤ f u + 1) :
    ∀ {u v : Fin n} (w : G.Walk u v), f v ≤ f u + w.length
  | _, _, .nil => by simp
  | _, _, .cons e w => by
    have := pot_le hf w; have := hf _ _ e; simp only [SimpleGraph.Walk.length_cons]; omega

theorem reachable_of_walk (h : FrameZ A B C) {i j : Fin 4} {u v : Fin n} {l : List (Fin n)}
    (hl : isWalk (adjZ L A B C i j) u v l = true) :
    (pairGraph (rays L n) (unit A) (unit B) (unit C) i j).Reachable u v ∧
    (pairGraph (rays L n) (unit A) (unit B) (unit C) i j).dist u v ≤ l.length := by
  obtain ⟨w, hw⟩ := walk_of (fun u v e => (adj_iff h i j u v).2 e) l u v hl
  exact ⟨⟨w⟩, hw ▸ SimpleGraph.dist_le w⟩

theorem dist_eq (h : FrameZ A B C) {i j : Fin 4} {u v : Fin n} {l : List (Fin n)} {f : List ℕ}
    (hl : isWalk (adjZ L A B C i j) u v l = true) (h0 : f.getD u 0 = 0) (h1 : f.getD v 0 = l.length)
    (hf : ∀ s t : Fin n, adjZ L A B C i j s t = true → f.getD t 0 ≤ f.getD s 0 + 1) :
    (pairGraph (rays L n) (unit A) (unit B) (unit C) i j).dist u v = l.length := by
  obtain ⟨hr, hle⟩ := reachable_of_walk h hl
  refine le_antisymm hle ?_
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  have := pot_le (f := fun s => f.getD s 0) (fun s t e => hf s t ((adj_iff h i j s t).1 e)) w
  simp only [h0, h1, hw] at this
  omega

theorem not_reachable (h : FrameZ A B C) {i j : Fin 4} {u v : Fin n} (P : Fin n → Bool) (hu : P u = true)
    (hv : P v = false) (hP : ∀ s t : Fin n, adjZ L A B C i j s t = true → P s = P t) :
    ¬(pairGraph (rays L n) (unit A) (unit B) (unit C) i j).Reachable u v := by
  rintro ⟨w⟩
  have : ∀ {u v : Fin n} (w : (pairGraph (rays L n) (unit A) (unit B) (unit C) i j).Walk u v), P u = P v := by
    intro u v w
    induction w with
    | nil => rfl
    | cons e w ih => exact (hP _ _ ((adj_iff h i j _ _).1 e)).trans ih
  rw [this w, hv] at hu; exact absurd hu (by decide)

/-! ### The required bases, and a colouring search -/

/-- The bases as sets. -/
def toT (T : List (Fin n × Fin n × Fin n)) : Finset (Finset (Fin n)) :=
  (T.map fun t => {t.1, t.2.1, t.2.2}).toFinset

theorem mem_toT {T : List (Fin n × Fin n × Fin n)} {s : Finset (Fin n)} :
    s ∈ toT T ↔ ∃ t ∈ T, {t.1, t.2.1, t.2.2} = s := by simp [toT]

def basesOK (L : List Z3) (T : List (Fin n × Fin n × Fin n)) : Bool :=
  T.all fun t => (t.1 != t.2.1) && (t.1 != t.2.2) && (t.2.1 != t.2.2) && orthZ L t.1 t.2.1 && orthZ L t.1 t.2.2 &&
    orthZ L t.2.1 t.2.2 && (ray L t.1 != (0, 0, 0)) && (ray L t.2.1 != (0, 0, 0)) && (ray L t.2.2 != (0, 0, 0))

theorem realizes {T : List (Fin n × Fin n × Fin n)} (h : basesOK L T = true) : Realizes (rays L n) (toT T) := by
  intro s hs
  obtain ⟨⟨u, v, w⟩, ht, rfl⟩ := mem_toT.1 hs
  have := List.all_eq_true.1 h _ ht
  simp only [Bool.and_eq_true, bne_iff_ne, ← inner_rays] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨uv, uw⟩, vw⟩, o1⟩, o2⟩, o3⟩, z1⟩, z2⟩, z3⟩ := this
  have o1' := o1; have o2' := o2; have o3' := o3
  rw [real_inner_comm] at o1' o2' o3'
  refine ⟨Finset.card_eq_three.2 ⟨u, v, w, uv, uw, vw, rfl⟩, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨toE_ne z1, toE_ne z2, toE_ne z3⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    tauto

/-- A search tree: branch on the three rays of base number `m`. -/
inductive Tr | no | nd (m : ℕ) (a b c : Tr)

/-- `S` are the rays that are 1 so far; every branch ends at a right angle. -/
def Tr.ok (L : List Z3) (T : List (Fin n × Fin n × Fin n)) : Tr → List (Fin n) → Bool
  | .no, _ => false
  | .nd m a b c, S => match T[m]? with
    | none => false
    | some (u, v, w) => (S.any (orthZ L u ·) || a.ok L T (u :: S)) && (S.any (orthZ L v ·) || b.ok L T (v :: S)) &&
        (S.any (orthZ L w ·) || c.ok L T (w :: S))

theorem Tr.sound {T : List (Fin n × Fin n × Fin n)} (hz : ∀ v : Fin n, orthZ L v v = false) {c : Set (Fin n)}
    (hc : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪rays L n v, rays L n w⟫_ℝ ≠ 0) (hT : ∀ t ∈ T, t.1 ∈ c ∨ t.2.1 ∈ c ∨ t.2.2 ∈ c)
    (t : Tr) : ∀ S : List (Fin n), (∀ v ∈ S, v ∈ c) → t.ok L T S = false := by
  induction t with
  | no => intro S _; rfl
  | nd m a b d ia ib id =>
    intro S hS
    by_contra h
    rw [Bool.not_eq_false, Tr.ok] at h
    split at h
    · exact absurd h (by decide)
    · rename_i u v w e
      simp only [Bool.and_eq_true] at h
      have key : ∀ (r : Fin n) (t : Tr), (∀ S : List (Fin n), (∀ v ∈ S, v ∈ c) → t.ok L T S = false) → r ∈ c →
          (S.any (orthZ L r ·) || t.ok L T (r :: S)) = true → False := by
        intro r t it hr h
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        · obtain ⟨s, hs, h⟩ := List.any_eq_true.1 h
          by_cases ne : r = s
          · subst ne; rw [hz] at h; exact absurd h (by decide)
          · exact hc r hr s (hS s hs) ne ((inner_rays r s).2 h)
        · rw [it _ (by simpa using ⟨hr, hS⟩)] at h; exact absurd h (by decide)
      rcases hT _ (List.mem_of_getElem? e) with h' | h' | h'
      exacts [key u a ia h' h.1.1, key v b ib h' h.1.2, key w d id h' h.2]

theorem uncolourable {T : List (Fin n × Fin n × Fin n)} (hz : ∀ v : Fin n, orthZ L v v = false) {t : Tr}
    (h : t.ok L T [] = true) : VectorUncolourable (rays L n) (toT T) := by
  intro c hc
  by_contra hno
  push Not at hno
  have := t.sound hz hc (T := T) (by
    intro s hs
    obtain ⟨v, hv, hv'⟩ := hno _ (mem_toT.2 ⟨s, hs, rfl⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> tauto) [] (by simp)
  rw [h] at this; exact absurd this (by decide)

def offZ (A B C : Z3) (v : Z3) : Bool := (dotZ v A != 0) && (dotZ v B != 0) && (dotZ v C != 0)
def axisZ (A B C : Z3) (v : Z3) : Bool := ((dotZ v B == 0) && (dotZ v C == 0)) || ((dotZ v A == 0) && (dotZ v C == 0)) ||
  ((dotZ v A == 0) && (dotZ v B == 0))

theorem off_iff (h : FrameZ A B C) (v : Z3) :
    OffPlanes (unit A) (unit B) (unit C) (toE v) ↔ offZ A B C v = true := by
  rw [offPlanes_iff h]; simp [offZ, and_assoc]

theorem axis_iff (h : FrameZ A B C) (v : Z3) :
    OnAxis (unit A) (unit B) (unit C) (toE v) ↔ axisZ A B C v = true := by
  rw [onAxis_iff h]; simp [axisZ, or_assoc]

theorem frame_not_required (h : FrameZ A B C) {T : List (Fin n × Fin n × Fin n)}
    (hT : (T.all fun t => !(axisZ A B C (ray L t.1) && axisZ A B C (ray L t.2.1) && axisZ A B C (ray L t.2.2))) = true) :
    ∀ t ∈ toT T, ∃ v ∈ t, ¬OnAxis (unit A) (unit B) (unit C) (rays L n v) := by
  intro s hs
  obtain ⟨⟨u, v, w⟩, ht, rfl⟩ := mem_toT.1 hs
  have := List.all_eq_true.1 hT _ ht
  simp only [rays, axis_iff h, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  revert this
  dsimp only
  cases axisZ A B C (ray L u) <;> cases axisZ A B C (ray L v) <;> cases axisZ A B C (ray L w) <;> simp

theorem interior_card (h : FrameZ A B C) {T : List (Fin n × Fin n × Fin n)} {k : ℕ}
    (hk : (toT (T.filter fun t => offZ A B C (ray L t.1) && offZ A B C (ray L t.2.1) &&
      offZ A B C (ray L t.2.2))).card = k) :
    (interiorBases (rays L n) (toT T) (unit A) (unit B) (unit C)).ncard = k := by
  rw [← hk, ← Set.ncard_coe_finset]
  congr 1
  ext s
  simp only [interiorBases, InteriorBase, Set.mem_ofPred_eq, Finset.mem_coe, mem_toT, List.mem_filter, rays, off_iff h,
    Bool.and_eq_true]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ⟨ht, by simp at h; tauto⟩, rfl⟩
  · rintro ⟨t, ⟨ht, h⟩, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, by simp; tauto⟩

theorem isQuad (h : FrameZ A B C) {p : Fin 4 → Fin 4 → Fin n}
    (h1 : ∀ i j, i ≠ j → offZ A B C (ray L (p i j)) = true ∧ clsZ A B C j (ray L (p i j)) = true)
    (h2 : ∀ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k → orthZ L (p i j) (p i k) = true) :
    IsQuad (rays L n) (unit A) (unit B) (unit C) p :=
  ⟨fun i j ij => (off_iff h _).2 (h1 i j ij).1, fun i j ij => (mem_selected h _ _).2 (h1 i j ij).2,
    fun i j k ij ik jk => (inner_rays _ _).2 (h2 i j k ⟨ij, ik, jk⟩)⟩

end lists

end AlternatingPaths
