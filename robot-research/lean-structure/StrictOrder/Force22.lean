import StrictOrder.Touched
import Mathlib.NumberTheory.Zsqrtd.ToReal

/-!
# Control for the theorem on one untouched base: such a list exists

Written by `gen22.py`.  64 rays with coordinates `a + b √753`, `v = (1,1,1)` is ray 0; one untouched base (the
three axes) and 21 touched bases force `v` to 0.  From every axis two branches of 4 and 3 projections end
in two orthogonal rays.
-/

set_option linter.style.longLine false

open scoped InnerProductSpace
open TriangleRules Cutting Exchange

namespace StrictOrder.Force22

/-- Numbers `a + b √753`, `a`, `b` whole. -/
abbrev Z := ℤ√753

/-- The rays, each as `[a₁, b₁, a₂, b₂, a₃, b₃]`. -/
def raw : List (List ℤ) := [
  [1, 0, 1, 0, 1, 0],
  [1, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 1, 0],
  [1, 0, -3, 0, 2, 0],
  [0, 0, 2, 0, 3, 0],
  [13, 0, 3, 0, -2, 0],
  [11, 0, -19, 0, 8, 0],
  [1, 0, 9, 0, 20, 0],
  [226, 0, 106, 0, -59, 0],
  [4, 0, -5, 0, 1, 0],
  [9, 0, 22, 0, 74, 0],
  [56, 0, 41, 0, -19, 0],
  [416, 0, -343, 1, -73, -1],
  [2776, 0, 1147, -19, 10657, -41],
  [3472, 0, 4537, 17, -1367, 1],
  [1, 0, 1, 0, -2, 0],
  [0, 0, 2, 0, 1, 0],
  [5, 0, -1, 0, 2, 0],
  [1, 0, 0, 0, -1, 0],
  [1, 0, 7, 0, 1, 0],
  [7, 0, -2, 0, 7, 0],
  [2, 0, -1, 0, -1, 0],
  [3, 0, 7, 0, -1, 0],
  [8, 0, -1, 0, 17, 0],
  [2, 0, 1, 0, -3, 0],
  [3, 0, 0, 0, 2, 0],
  [2, 0, -13, 0, -3, 0],
  [8, 0, 11, 0, -19, 0],
  [20, 0, 1, 0, 9, 0],
  [59, 0, -226, 0, -106, 0],
  [1, 0, 4, 0, -5, 0],
  [74, 0, 9, 0, 22, 0],
  [19, 0, -56, 0, -41, 0],
  [11, 0, -73, 1, 62, -1],
  [40456, 0, 10657, 41, 4192, -56],
  [538, 0, -1367, -1, -1790, -8],
  [1, 0, 0, 0, 2, 0],
  [2, 0, 5, 0, -1, 0],
  [1, 0, -1, 0, 0, 0],
  [1, 0, 1, 0, 7, 0],
  [7, 0, 7, 0, -2, 0],
  [1, 0, -2, 0, 1, 0],
  [1, 0, -3, 0, -7, 0],
  [17, 0, 8, 0, -1, 0],
  [3, 0, -2, 0, -1, 0],
  [2, 0, 3, 0, 0, 0],
  [3, 0, -2, 0, 13, 0],
  [19, 0, -8, 0, -11, 0],
  [9, 0, 20, 0, 1, 0],
  [106, 0, -59, 0, 226, 0],
  [5, 0, -1, 0, -4, 0],
  [22, 0, 74, 0, 9, 0],
  [41, 0, -19, 0, 56, 0],
  [281, 0, 62, 1, -343, -1],
  [376, 0, 4192, 56, 1147, 19],
  [5866, 0, -1790, 8, 4537, -17],
  [2, 0, 1, 0, 0, 0],
  [1, 0, -2, 0, -5, 0],
  [0, 0, 1, 0, -1, 0],
  [7, 0, 1, 0, 1, 0],
  [2, 0, -7, 0, -7, 0],
  [7, 0, -1, 0, 3, 0],
  [1, 0, -17, 0, -8, 0]]

def co (i : Fin 64) (k : ℕ) : Z := ⟨(raw.getD i []).getD (2 * k) 0, (raw.getD i []).getD (2 * k + 1) 0⟩
def dot (i j : Fin 64) : Z := co i 0 * co j 0 + co i 1 * co j 1 + co i 2 * co j 2

/-- The whole numbers behind `co`, and the test that `dot i j = 0`. -/
def cn (i : Fin 64) (k : ℕ) : ℤ := (raw.getD i []).getD k 0
def z0 (i j : Fin 64) : Bool :=
  decide (cn i 0 * cn j 0 + cn i 2 * cn j 2 + cn i 4 * cn j 4 +
    753 * (cn i 1 * cn j 1 + cn i 3 * cn j 3 + cn i 5 * cn j 5) = 0) &&
  decide (cn i 0 * cn j 1 + cn i 1 * cn j 0 + (cn i 2 * cn j 3 + cn i 3 * cn j 2) +
    (cn i 4 * cn j 5 + cn i 5 * cn j 4) = 0)
theorem z0_iff {i j : Fin 64} : z0 i j = true ↔ dot i j = 0 := by
  rw [Zsqrtd.ext_iff, z0, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simp only [dot, co, cn, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_zero,
    Zsqrtd.im_zero]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> first | linear_combination h1 | linear_combination h2

/-- The bases. -/
def bs : List (Fin 64 × Fin 64 × Fin 64) := [
  (1, 2, 3), (4, 5, 6), (7, 8, 9), (10, 11, 12), (13, 14, 15), (16, 17, 18), (19, 20, 21), (22, 23, 24), (25, 26, 27), (28, 29, 30), (31, 32, 33), (34, 35, 36), (22, 37, 38), (39, 40, 41), (42, 43, 44), (45, 46, 47), (48, 49, 50), (51, 52, 53), (54, 55, 56), (42, 57, 58), (59, 60, 61), (16, 62, 63)]

def F : Finset (Finset (Fin 64)) := (bs.map fun b => {b.1, b.2.1, b.2.2}).toFinset
/-- Two rays are parallel only if these three are 0. -/
def par (i j : Fin 64) : Bool := decide (co i 0 * co j 1 = co i 1 * co j 0) &&
  (decide (co i 0 * co j 2 = co i 2 * co j 0) && decide (co i 1 * co j 2 = co i 2 * co j 1))

noncomputable def re : Z →+* ℝ := Zsqrtd.toReal (by norm_num)
noncomputable def x (i : Fin 64) : E := !₂[re (co i 0), re (co i 1), re (co i 2)]

theorem re_inj : Function.Injective re := Zsqrtd.toReal_injective (by norm_num) (by
  intro n h
  have h1 : n.natAbs * n.natAbs = 753 := by
    have := congrArg Int.natAbs h
    rw [Int.natAbs_mul] at this; exact this.symm
  have h2 : n.natAbs < 28 := by nlinarith
  interval_cases n.natAbs <;> omega)

theorem inner_x (i j : Fin 64) : ⟪x i, x j⟫_ℝ = re (dot i j) := by
  simp [x, dot, PiLp.inner_apply, Fin.sum_univ_three, map_add, map_mul]; ring

theorem inner_zero (i j : Fin 64) : ⟪x i, x j⟫_ℝ = 0 ↔ dot i j = 0 := by
  rw [inner_x, ← map_zero re]; exact re_inj.eq_iff

theorem nz : ∀ i, dot i i ≠ 0 := by decide +kernel
theorem np : ∀ i j, i ≠ j → par i j = false := by decide +kernel
/-- Three different rays, none of them ray 0, pairwise orthogonal. -/
def okb (b : Fin 64 × Fin 64 × Fin 64) : Bool := decide (b.1 ≠ b.2.1) && (decide (b.1 ≠ b.2.2) && (decide (b.2.1 ≠ b.2.2) &&
  (decide (b.1 ≠ 0) && (decide (b.2.1 ≠ 0) && (decide (b.2.2 ≠ 0) && (z0 b.1 b.2.1 &&
  (z0 b.1 b.2.2 && z0 b.2.1 b.2.2)))))))
theorem ob0 : bs.all okb = true := by decide +kernel
theorem ob : ∀ b ∈ bs, okb b = true := List.all_eq_true.1 ob0
theorem mem_F {t : Finset (Fin 64)} : t ∈ F ↔ ∃ b ∈ bs, {b.1, b.2.1, b.2.2} = t := by simp [F]
theorem in_F {a h y : Fin 64} (hb : (a, h, y) ∈ bs) : {a, h, y} ∈ F := mem_F.2 ⟨_, hb, rfl⟩
theorem all_F {P : Finset (Fin 64) → Prop} (hP : ∀ b ∈ bs, P {b.1, b.2.1, b.2.2}) : ∀ t ∈ F, P t := by
  intro t ht; obtain ⟨b, hb, rfl⟩ := mem_F.1 ht; exact hP b hb

/-- The rays of `b` all belong to `d`. -/
def sub (b d : Fin 64 × Fin 64 × Fin 64) : Bool := (b.1 == d.1 || b.1 == d.2.1 || b.1 == d.2.2) &&
  ((b.2.1 == d.1 || b.2.1 == d.2.1 || b.2.1 == d.2.2) && (b.2.2 == d.1 || b.2.2 == d.2.1 || b.2.2 == d.2.2))
theorem diff : bs.Pairwise fun b d => sub b d = false := by decide +kernel
theorem card_F : F.card = 22 := by
  have h : (bs.map fun b => ({b.1, b.2.1, b.2.2} : Finset (Fin 64))).Nodup := by
    refine List.Pairwise.map _ (fun b d h e => ?_) diff
    have h1 : b.1 ∈ ({d.1, d.2.1, d.2.2} : Finset (Fin 64)) := e ▸ (by simp)
    have h2 : b.2.1 ∈ ({d.1, d.2.1, d.2.2} : Finset (Fin 64)) := e ▸ (by simp)
    have h3 : b.2.2 ∈ ({d.1, d.2.1, d.2.2} : Finset (Fin 64)) := e ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
    have : sub b d = true := by
      simp only [sub, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc]; exact ⟨h1, h2, h3⟩
    rw [h] at this; exact Bool.noConfusion this
  rw [F, List.toFinset_card_of_nodup h, List.length_map]; rfl

theorem isRays : IsRays x := by
  refine ⟨fun i h => nz i ?_, fun i j hij r h => ?_⟩
  · rw [← inner_zero, h, inner_zero_left]
  · have e : ∀ k : Fin 3, x j k = r * x i k := fun k => by rw [h]; simp
    have e0 : re (co j 0) = r * re (co i 0) := e 0
    have e1 : re (co j 1) = r * re (co i 1) := e 1
    have e2 : re (co j 2) = r * re (co i 2) := e 2
    have := np i j hij
    have p : par i j = true := by
      simp only [par, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨re_inj ?_, re_inj ?_, re_inj ?_⟩ <;> simp only [map_mul, e0, e1, e2] <;> ring
    rw [p] at this; exact Bool.noConfusion this

theorem isBase : ∀ t ∈ F, IsBase x t ∧ (0 : Fin 64) ∉ t := by
  refine all_F fun b hb => ?_
  have h := ob b hb
  simp only [okb, Bool.and_eq_true, decide_eq_true_eq, z0_iff] at h
  obtain ⟨h1, h2, h3, n1, n2, n3, o1, o2, o3⟩ := h
  refine ⟨SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨h1, (inner_zero _ _).2 o1⟩, ⟨h2, (inner_zero _ _).2 o2⟩,
    ⟨h3, (inner_zero _ _).2 o3⟩, rfl⟩, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨n1.symm, n2.symm, n3.symm⟩

/-- One forced step from `p` to `y` over the base `{a, h, y}`. -/
theorem st {c : Set (Fin 64)} (hc : NoRightAngle x c) (h0 : 0 ∈ c) (hF : ∀ t ∈ F, ∃ a ∈ t, a ∈ c)
    (p a h y : Fin 64) (hp : p ∈ c) (hb : (a, h, y) ∈ bs ∧ z0 a 0 = true ∧ a ≠ 0 ∧ z0 p h = true ∧ p ≠ h) :
    y ∈ c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  obtain ⟨b, hb, hbc⟩ := hF _ (in_F h1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact absurd ((inner_zero _ _).2 (z0_iff.1 h2)) (hc _ hbc _ h0 h3)
  · exact absurd ((inner_zero _ _).2 (z0_iff.1 h4)) (hc _ hp _ hbc h5)
  · exact hbc

theorem forces : Forces x F 0 := by
  intro c hc h0
  by_contra hn
  push Not at hn
  have hn : ∀ t ∈ F, ∃ a ∈ t, a ∈ c := hn
  have s := st hc h0 hn
  obtain ⟨b, hb, hbc⟩ := hn {1, 2, 3} (in_F (by decide +kernel))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · have h6 := s 1 4 5 6 hbc (by decide +kernel)
    have h9 := s 6 7 8 9 h6 (by decide +kernel)
    have h12 := s 9 10 11 12 h9 (by decide +kernel)
    have h15 := s 12 13 14 15 h12 (by decide +kernel)
    have h18 := s 1 16 17 18 hbc (by decide +kernel)
    have h21 := s 18 19 20 21 h18 (by decide +kernel)
    have h24 := s 21 22 23 24 h21 (by decide +kernel)
    exact hc _ h15 _ h24 (by decide) ((inner_zero _ _).2 (z0_iff.1 (by decide +kernel)))
  · have h27 := s 2 25 26 27 hbc (by decide +kernel)
    have h30 := s 27 28 29 30 h27 (by decide +kernel)
    have h33 := s 30 31 32 33 h30 (by decide +kernel)
    have h36 := s 33 34 35 36 h33 (by decide +kernel)
    have h38 := s 2 22 37 38 hbc (by decide +kernel)
    have h41 := s 38 39 40 41 h38 (by decide +kernel)
    have h44 := s 41 42 43 44 h41 (by decide +kernel)
    exact hc _ h36 _ h44 (by decide) ((inner_zero _ _).2 (z0_iff.1 (by decide +kernel)))
  · have h47 := s 3 45 46 47 hbc (by decide +kernel)
    have h50 := s 47 48 49 50 h47 (by decide +kernel)
    have h53 := s 50 51 52 53 h50 (by decide +kernel)
    have h56 := s 53 54 55 56 h53 (by decide +kernel)
    have h58 := s 3 42 57 58 hbc (by decide +kernel)
    have h61 := s 58 59 60 61 h58 (by decide +kernel)
    have h63 := s 61 16 62 63 h61 (by decide +kernel)
    exact hc _ h56 _ h63 (by decide) ((inner_zero _ _).2 (z0_iff.1 (by decide +kernel)))

theorem touched_iff (t : Finset (Fin 64)) : Touched x 0 t ↔ ∃ a ∈ t, dot a 0 = 0 := by
  simp only [Touched, inner_zero]

open Classical in
/-- **22 bases, one of them untouched, force `v` to 0.** -/
theorem force22 : IsRays x ∧ (∀ t ∈ F, IsBase x t ∧ (0 : Fin 64) ∉ t) ∧ {t ∈ F | ¬Touched x 0 t}.card = 1 ∧
    Forces x F 0 ∧ F.card = 22 := by
  refine ⟨isRays, isBase, ?_, forces, card_F⟩
  have : {t ∈ F | ¬Touched x 0 t} = {{1, 2, 3}} := by
    have q0 : (bs.all fun b => decide (b = (1, 2, 3)) || z0 b.1 0) = true := by decide +kernel
    have q : ∀ b ∈ bs, b = (1, 2, 3) ∨ z0 b.1 0 = true := fun b hb => by
      simpa using List.all_eq_true.1 q0 b hb
    have z : ¬∃ a ∈ ({1, 2, 3} : Finset (Fin 64)), dot a 0 = 0 := by
      simp only [← z0_iff]; decide +kernel
    ext t
    simp only [Finset.mem_filter, Finset.mem_singleton, touched_iff]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun e => by subst e; exact ⟨in_F (by decide +kernel), z⟩⟩
    obtain ⟨b, hb, rfl⟩ := mem_F.1 h1
    rcases q b hb with e | e
    · rw [e]
    · exact absurd ⟨b.1, by simp, z0_iff.1 e⟩ h2
  rw [this, Finset.card_singleton]

end StrictOrder.Force22
