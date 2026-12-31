import EssentialBases.Extend
import CubicSystem.Main

/-!
# The two systems satisfy the hypotheses of `Extend.lean`

Finite facts are computed by the kernel from the coordinates: whole numbers `p + q √2`, and `a + b t + c t²` with `t³ = 2`.
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior SixResidual

namespace EssentialBases

/-- What `Extend.lean` and the construction of a copy need: a system and the list `B` of its needed bases. -/
structure NeededBases {W : Type*} [DecidableEq W] (m : W → Vec) (B : Finset (Finset W)) : Prop where
  model : IsModel m
  not_parallel : ∀ v w, v ≠ w → ∀ s : ℝ, m v ≠ s • m w
  card : ∀ b ∈ B, b.card = 3
  cover : ∀ w, ∃ b ∈ B, w ∈ b
  frame : ∃ b ∈ B, ∀ i, ∃ a ∈ b, Ax i (m a)
  uncolourable : ∀ c : Set W, (∀ v ∈ c, ∀ w ∈ c, dot (m v) (m w) ≠ 0) → ∃ b ∈ B, ∀ w ∈ b, w ∉ c
  apart : ∃ S ⊆ B, S.card = 6 ∧ (∀ s ∈ S, ∀ w ∈ s, ∀ i, ¬Ax i (m w)) ∧ ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → Disjoint s s'
  needed : ∀ b ∈ B, ∃ c : Set W, (∀ v ∈ c, ∀ w ∈ c, dot (m v) (m w) ≠ 0) ∧
    ∀ u v w, dot (m u) (m v) = 0 → dot (m u) (m w) = 0 → dot (m v) (m w) = 0 → u ∈ c ∨ v ∈ c ∨ w ∈ c ∨ b ⊆ {u, v, w}

/-- Six bases of three rays each, without a common ray and without an axis. -/
lemma apart_of {W : Type*} [DecidableEq W] {m : W → Vec} {B : Finset (Finset W)} {b : Fin 6 → Fin 3 → W}
    (hB : ∀ n, Finset.univ.image (b n) ∈ B) (hd : ∀ n n', n ≠ n' → ∀ i j, b n i ≠ b n' j) (ha : ∀ n l i, ¬Ax i (m (b n l))) :
    ∃ S ⊆ B, S.card = 6 ∧ (∀ s ∈ S, ∀ w ∈ s, ∀ i, ¬Ax i (m w)) ∧ ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → Disjoint s s' := by
  have dis : ∀ n n', n ≠ n' → Disjoint (Finset.univ.image (b n)) (Finset.univ.image (b n')) := by
    intro n n' h
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hw'
    exact hd n n' h i j hj.symm
  refine ⟨Finset.univ.image fun n => Finset.univ.image (b n), fun s hs => ?_, ?_, fun s hs w hw i => ?_, ?_⟩
  · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hs
    exact hB n
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro n n' h
    by_contra hne
    have a := dis n n' hne
    have h : Finset.univ.image (b n) = Finset.univ.image (b n') := h
    rw [← h, Finset.disjoint_left] at a
    exact a (Finset.mem_image_of_mem (b n) (Finset.mem_univ 0)) (Finset.mem_image_of_mem (b n) (Finset.mem_univ 0))
  · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hw
    exact ha n l i
  · intro s hs s' hs' h
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨n', -, rfl⟩ := Finset.mem_image.1 hs'
    exact dis n n' fun e => h (by rw [e])

/-! ### Peres -/

lemma peres_inner (v w : Fin 33) : dot (peresVec v) (peresVec w) = ⟪Peres.ray v, Peres.ray w⟫_ℝ := by
  simp only [Peres.ray, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, dot, peresVec]
  ring

lemma peres_dot {v w : Fin 33} : dot (peresVec v) (peresVec w) = 0 ↔ Peres.od v w = true := by
  rw [peres_inner]; exact Peres.orth

lemma peres_zero {v : Fin 33} {i : Fin 3} : peresVec v i = 0 ↔ Peres.z v i = (0, 0) := by
  unfold peresVec; rw [Peres.sqrt_zero, Prod.ext_iff]

/-- The six bases of Peres that avoid the frame. -/
def peresFree : Fin 6 → Fin 3 → Fin 33 := ![![17, 30, 32], ![16, 18, 31], ![3, 8, 15], ![19, 26, 27], ![7, 10, 13], ![21, 22, 29]]

set_option maxRecDepth 100000 in
lemma peres_free : (∀ n n', n ≠ n' → ∀ i j, peresFree n i ≠ peresFree n' j) ∧ (∀ n i j, peresFree n i ≠ Peres.axis j) ∧
    (∀ n, (peresFree n 0, peresFree n 1, peresFree n 2) ∈ Peres.required) ∧
      ∀ (w : Fin 33) (i : Fin 3), (∀ j, j ≠ i → Peres.z w j = (0, 0)) → w = Peres.axis i := by decide +kernel

/-- For every needed base a set of rays (as bits) that meets all others. -/
def peresCert : List ((Fin 33 × Fin 33 × Fin 33) × ℕ) :=
  [((0, 5, 24), 881027148), ((2, 4, 24), 1086924873), ((5, 11, 25), 4308148301), ((17, 30, 32), 13183053),
   ((5, 12, 23), 4333306957), ((1, 6, 24), 1151412249), ((16, 18, 31), 4333245517), ((3, 8, 15), 4341694661),
   ((19, 26, 27), 1086400601), ((0, 9, 28), 538641516), ((0, 14, 20), 806035564), ((7, 10, 13), 4341694541),
   ((21, 22, 29), 1149315161)]

lemma peresCert_fst : peresCert.map Prod.fst = Peres.required := by decide +kernel

def pchk (z : (Fin 33 × Fin 33 × Fin 33) × ℕ) : Bool :=
  ((List.finRange 33).all fun v => !(z.2.testBit v) || Nat.beq (Nat.land (Peres.tab v) z.2) 0) &&
    (Peres.required ++ Peres.optional).all fun t => decide (t = z.1) || z.2.testBit t.1 || z.2.testBit t.2.1 || z.2.testBit t.2.2

set_option maxRecDepth 100000 in
lemma pchk_all : peresCert.all pchk = true := by decide +kernel

lemma peres_check : ∀ z ∈ peresCert, (∀ v : Fin 33, z.2.testBit v = true → Peres.tab v &&& z.2 = 0) ∧
    ∀ t ∈ Peres.required ++ Peres.optional, t = z.1 ∨ z.2.testBit t.1 = true ∨ z.2.testBit t.2.1 = true ∨
      z.2.testBit t.2.2 = true := by
  intro z hz
  have h := List.all_eq_true.1 pchk_all z hz
  unfold pchk at h
  rw [Bool.and_eq_true] at h
  constructor
  · intro v hv
    have := List.all_eq_true.1 h.1 v (List.mem_finRange v)
    rw [hv] at this
    exact Nat.eq_of_beq_eq_true (by simpa using this)
  · intro t ht
    have := List.all_eq_true.1 h.2 t ht
    simpa [Bool.or_eq_true, or_assoc] using this

set_option maxRecDepth 100000 in
lemma peres_contact : ∀ w : Fin 33, (∀ j, Peres.z w j ≠ (0, 0)) → ∀ i : Fin 3, ∃ h : Fin 33, Peres.od h w = true ∧
    Peres.z h i = (0, 0) ∧ ∀ j, j ≠ i → Peres.z h j ≠ (0, 0) := by decide +kernel

set_option maxRecDepth 100000 in
lemma peres_cover : ∀ w : Fin 33, ∃ t ∈ Peres.required, w = t.1 ∨ w = t.2.1 ∨ w = t.2.2 := by decide +kernel

theorem peres_needed : NeededBases peresVec Peres.T13 where
  model :=
    { ne := fun v h => by
        have h1 : dot (peresVec v) (peresVec v) = 0 := by rw [h]; simp [dot]
        rw [peres_dot, Peres.self_ne] at h1; simp at h1
      axes := fun i => by
        have : ∀ i : Fin 3, Peres.z (Peres.axis i) i ≠ (0, 0) ∧ ∀ j, j ≠ i → Peres.z (Peres.axis i) j = (0, 0) := by
          decide +kernel
        exact ⟨Peres.axis i, fun h => (this i).1 (peres_zero.1 h), fun j hj => peres_zero.2 ((this i).2 j hj)⟩
      contact := fun w hw i => by
        obtain ⟨h, h1, h2, h3⟩ := peres_contact w (fun j h => hw j (peres_zero.2 h)) i
        exact Or.inl ⟨h, ⟨peres_zero.2 h2, fun j hj h => h3 j hj (peres_zero.1 h)⟩, peres_dot.2 h1⟩ }
  not_parallel := fun v w hvw s h => by
    refine Peres.rays.not_parallel w v (Ne.symm hvw) s ?_
    ext i; exact congrFun h i
  card := fun b hb => (Peres.T16_good b (Peres.T13_sub hb)).1
  cover := fun w => by
    obtain ⟨t, ht, h⟩ := peres_cover w
    exact ⟨Peres.set3 t, List.mem_toFinset.2 (List.mem_map_of_mem ht), by simp only [Peres.set3, Finset.mem_insert, Finset.mem_singleton]; exact h⟩
  frame := by
    have h : (∃ b ∈ Peres.T13, ∀ i, Peres.axis i ∈ b) ∧ ∀ i : Fin 3, Peres.z (Peres.axis i) i ≠ (0, 0) ∧
        ∀ j, j ≠ i → Peres.z (Peres.axis i) j = (0, 0) := by decide +kernel
    obtain ⟨⟨b, hb, h1⟩, h2⟩ := h
    exact ⟨b, hb, fun i => ⟨_, h1 i, fun h => (h2 i).1 (peres_zero.1 h), fun j hj => peres_zero.2 ((h2 i).2 j hj)⟩⟩
  uncolourable := fun c hc => by
    obtain ⟨t, ht, h⟩ := Peres.uncol_of subset_rfl c fun v hv w hw _ h => hc v hv w hw (by rw [peres_inner]; exact h)
    exact ⟨t, ht, h⟩
  apart := apart_of (b := peresFree) (fun n => by
      have e : Finset.univ.image (peresFree n) = Peres.set3 (peresFree n 0, peresFree n 1, peresFree n 2) := by
        ext w; simp [Peres.set3, Fin.exists_fin_succ, eq_comm]
      rw [e]; exact List.mem_toFinset.2 (List.mem_map_of_mem (peres_free.2.2.1 n))) peres_free.1 fun n l i ha =>
    peres_free.2.1 n l i (peres_free.2.2.2 _ i fun j hj => peres_zero.1 (ha.2 j hj))
  needed := fun b hb => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hb)
    rw [← peresCert_fst] at ht
    obtain ⟨⟨t, k⟩, hz, rfl⟩ := List.mem_map.1 ht
    obtain ⟨h1, h2⟩ := peres_check _ hz
    refine ⟨{v | k.testBit v = true}, fun v hv w hw h => ?_, fun u v w uv uw vw => ?_⟩
    · have a := congrArg (fun n => n.testBit w) (h1 v hv)
      have hw : k.testBit w = true := hw
      simp only [Nat.testBit_and, hw, Bool.and_true, Nat.zero_testBit] at a
      rw [peres_dot, Peres.od, a] at h; simp at h
    · have m := Peres.triples_all u v (peres_dot.1 uv) w (peres_dot.1 uw) (peres_dot.1 vw)
      obtain ⟨t', ht', e⟩ := List.mem_map.1 (List.mem_toFinset.1 m)
      have key : ∀ y ∈ Peres.set3 t', k.testBit y = true → k.testBit u = true ∨ k.testBit v = true ∨ k.testBit w = true := by
        intro y hy hk
        rw [e] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        exacts [Or.inl hk, Or.inr (Or.inl hk), Or.inr (Or.inr hk)]
      have fin : (k.testBit u = true ∨ k.testBit v = true ∨ k.testBit w = true) →
          u ∈ {v : Fin 33 | k.testBit v = true} ∨ v ∈ {v : Fin 33 | k.testBit v = true} ∨ w ∈ {v : Fin 33 | k.testBit v = true} ∨
            Peres.set3 t ⊆ {u, v, w} := fun h => by
        rcases h with h | h | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
      rcases h2 t' ht' with rfl | h | h | h
      · exact Or.inr (Or.inr (Or.inr (by rw [← e])))
      · exact fin (key _ (by simp [Peres.set3]) h)
      · exact fin (key _ (by simp [Peres.set3]) h)
      · exact fin (key _ (by simp [Peres.set3]) h)

/-! ### The cubic system -/

section
open CubicSystem

lemma cubic_dot_eq (v w : Ray) : dot (cubicVec v) (cubicVec w) = val t (cdot v w) := by
  rw [← model_dot t_cube, Fin.sum_univ_three]; rfl

lemma cubic_dot {v w : Ray} : dot (cubicVec v) (cubicVec w) = 0 ↔ Listed v w := by
  have e : dot (cubicVec v) (cubicVec w) = ⟪ray v, ray w⟫_ℝ := by rw [CubicSystem.inner_ray, Fin.sum_univ_three]; rfl
  rw [e]
  refine ⟨ray_eq_or_orth, fun h => (CubicSystem.orth_iff h.ne).2 h⟩

lemma cubic_zero {v : Ray} {i : Fin 3} : cubicVec v i = 0 ↔ coef v i = 0 := val_eq_zero t_cube

/-- The second condition of `IsModel.contact`, for whole numbers. -/
def free2 (w : Ray) (i : Fin 3) : Prop :=
  (∀ k j, (∀ l, coef (k, j) l ≠ 0) → cdot w (k, j) - (coef w i).mul (coef (k, j) i) ≠ 0) ∧
    ∀ k j, (coef (k, j) i = 0 ∧ ∀ l, l ≠ i → coef (k, j) l ≠ 0) →
      (coef (k, j) (i + 1)).mul (coef w (i + 2)) - (coef (k, j) (i + 2)).mul (coef w (i + 1)) ≠ 0

instance (w i) : Decidable (free2 w i) := inferInstanceAs (Decidable (_ ∧ _))

/-- The neighbours of the interior rays `A B C D E` in the planes `i, i + 1, i + 2` (the table of 056c, section 1); `none` for `B`. -/
def near : Fin 13 → Fin 3 → Option (Fin 13)
  | 1, 0 => some 6 | 1, 1 => some 8 | 1, 2 => some 6
  | 2, 1 => some 7 | 2, 2 => some 9
  | 3, 0 => some 10 | 3, 1 => some 11 | 3, 2 => some 12
  | 4, 0 => some 6 | 4, 1 => some 12 | 4, 2 => some 7
  | 5, 0 => some 8 | 5, 1 => some 9 | 5, 2 => some 12
  | _, _ => none

def near1 (k : Fin 13) (j i : Fin 3) : Prop := match near k (i - j) with
  | some h => cdot (h, i) (k, j) = 0 ∧ coef (h, i) i = 0 ∧ ∀ l, l ≠ i → coef (h, i) l ≠ 0
  | none => free2 (k, j) i

instance (k j i) : Decidable (near1 k j i) := by unfold near1; split <;> infer_instance

set_option maxRecDepth 100000 in
lemma near_check : ∀ k j, (∀ l, coef (k, j) l ≠ 0) → ∀ i, near1 k j i := by decide +kernel

lemma cubic_contact (k j) (hw : ∀ l, coef (k, j) l ≠ 0) (i : Fin 3) :
    (∃ h, cdot h (k, j) = 0 ∧ coef h i = 0 ∧ ∀ l, l ≠ i → coef h l ≠ 0) ∨ free2 (k, j) i := by
  have := near_check k j hw i
  unfold near1 at this
  split at this
  · exact Or.inl ⟨_, this⟩
  · exact Or.inr this

set_option maxRecDepth 100000 in
lemma cubic_cover : ∀ k j, ∃ b ∈ bases, ∃ i, b i = ((k, j) : Ray) := by decide +kernel

lemma cubic_base_mem {b : Fin 3 → Ray} (hb : b ∈ bases) : Finset.univ.image b ∈ cubicBases :=
  List.mem_toFinset.2 (List.mem_map_of_mem hb)

/-- The numbers, in the list `bases`, of the six bases that avoid the frame. -/
def freeNr : Fin 6 → Fin 16 := ![4, 5, 9, 10, 14, 15]

lemma bases_length : bases.length = 16 := by decide +kernel

/-- The six bases of the cubic system that avoid the frame. -/
def freeBase (n : Fin 6) : Fin 3 → Ray := bases.get ((freeNr n).cast bases_length.symm)

set_option maxRecDepth 100000 in
lemma free_check : (∀ n i j, freeBase n i ≠ e j) ∧ ∀ n n', n ≠ n' → ∀ i j, freeBase n i ≠ freeBase n' j := by decide +kernel

set_option maxRecDepth 100000 in
lemma cubic_axis : ∀ (k : Fin 13) (j i : Fin 3), (∀ l, l ≠ i → coef (k, j) l = 0) → ((k, j) : Ray) = e i := by decide +kernel

theorem cubic_needed : NeededBases cubicVec cubicBases where
  model :=
    { ne := fun v h => by
        have h1 : dot (cubicVec v) (cubicVec v) = 0 := by rw [h]; simp [dot]
        exact (cubic_dot.1 h1).ne rfl
      axes := fun i => by
        have : ∀ i : Fin 3, coef (e i) i ≠ 0 ∧ ∀ j, j ≠ i → coef (e i) j = 0 := by decide +kernel
        exact ⟨e i, fun h => (this i).1 (cubic_zero.1 h), fun j hj => cubic_zero.2 ((this i).2 j hj)⟩
      contact := fun w hw i => by
        rcases cubic_contact w.1 w.2 (fun l h => hw l (cubic_zero.2 h)) i with ⟨g, h1, h2, h3⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨g, ⟨cubic_zero.2 h2, fun l hl h => h3 l hl (cubic_zero.1 h)⟩, by rw [cubic_dot_eq, h1, val_zero]⟩
        · refine Or.inr ⟨fun w' hw' ho => ?_, fun h hh hs => ?_⟩
          · refine h1 w'.1 w'.2 (fun l h => hw' l (cubic_zero.2 h)) ((val_eq_zero t_cube).1 ?_)
            rw [val_sub, val_mul t_cube, ← cubic_dot_eq]; exact sub_eq_zero.2 ho
          · refine h2 h.1 h.2 ⟨cubic_zero.1 hh.1, fun l hl h' => hh.2 l hl (cubic_zero.2 h')⟩ ((val_eq_zero t_cube).1 ?_)
            rw [val_sub, val_mul t_cube, val_mul t_cube]
            have a : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i := by decide
            exact sub_eq_zero.2 (hs (i + 1) (i + 2) (a i).1 (a i).2) }
  not_parallel := fun v w hvw s h => model_not_parallel t_cube w v (Ne.symm hvw) s h
  card := fun b hb => by
    obtain ⟨b, hb1, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hb)
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j hij; by_contra h; exact (base_listed b hb1 i j h).ne hij
  cover := fun w => by
    obtain ⟨b, hb, i, hi⟩ := cubic_cover w.1 w.2
    exact ⟨_, cubic_base_mem hb, Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩⟩
  frame := by
    have h : (∃ b ∈ bases, ∀ i, b i = e i) ∧ ∀ i : Fin 3, coef (e i) i ≠ 0 ∧ ∀ j, j ≠ i → coef (e i) j = 0 := by
      decide +kernel
    obtain ⟨⟨b, hb, h1⟩, h2⟩ := h
    exact ⟨_, cubic_base_mem hb, fun i => ⟨b i, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, by
      rw [h1]; exact ⟨fun h => (h2 i).1 (cubic_zero.1 h), fun j hj => cubic_zero.2 ((h2 i).2 j hj)⟩⟩⟩
  uncolourable := fun c hc => by
    by_contra h
    push Not at h
    refine no_colouring c ⟨fun v hv w hw h => hc v hv w hw (cubic_dot.2 h), fun b hb => ?_⟩
    obtain ⟨w, hw, hwc⟩ := h _ (cubic_base_mem hb)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨i, hwc⟩
  apart := apart_of (b := freeBase) (fun n => cubic_base_mem (List.get_mem _ _)) free_check.2 fun n l i ha =>
    free_check.1 n l i (cubic_axis _ _ i fun j hj => cubic_zero.1 (ha.2 j hj))
  needed := fun b hb => by
    obtain ⟨b, hb1, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hb)
    obtain ⟨c, h1, h2⟩ := base_needed hb1
    refine ⟨c, fun v hv w hw h => h1 v hv w hw (cubic_dot.1 h), fun u v w uv uw vw => ?_⟩
    have uv := cubic_dot.1 uv; have uw := cubic_dot.1 uw; have vw := cubic_dot.1 vw
    obtain ⟨b', hb', ⟨i, hi⟩, ⟨j, hj⟩, k, hk⟩ := triangle uv uw vw
    have ij : i ≠ j := by rintro rfl; exact uv.ne (hi.symm.trans hj)
    have ik : i ≠ k := by rintro rfl; exact uw.ne (hi.symm.trans hk)
    have jk : j ≠ k := by rintro rfl; exact vw.ne (hj.symm.trans hk)
    have all : ∀ m, m = i ∨ m = j ∨ m = k := by intro m; omega
    by_cases hbb : b' = b
    · subst hbb
      refine Or.inr (Or.inr (Or.inr fun z hz => ?_))
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hz
      rcases all l with rfl | rfl | rfl
      · simp [hi]
      · simp [hj]
      · simp [hk]
    · obtain ⟨l, hl⟩ := h2 b' hb' hbb
      rcases all l with rfl | rfl | rfl
      · exact Or.inl (hi ▸ hl)
      · exact Or.inr (Or.inl (hj ▸ hl))
      · exact Or.inr (Or.inr (Or.inl (hk ▸ hl)))
end

end EssentialBases
