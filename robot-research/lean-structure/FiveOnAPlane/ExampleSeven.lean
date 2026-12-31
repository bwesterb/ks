import FiveOnAPlane.Types
import FiveOnAPlane.DataSeven
import FiveOnAPlane.RigidSeven

/-! # Both placements exist, and their type (math-model 053c, sections 3 to 5)

The text evaluates the polynomial coordinates at the root with interval arithmetic.  Here a contraction (`Box.lean`) gives
25 vectors with exactly the right angles of the table near each of the two approximate placements; by `rigid7` each is one of
the two placements `ex7`, and not the same one, since the angle of the rays 0 and 12 differs. -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive CosineField ThreeOnAPlane

namespace FiveOnAPlane

theorem box7_1 : boxOk rows7 25 z7_1 m7_1 = true := by decide +kernel
theorem box7_2 : boxOk rows7 25 z7_2 m7_2 = true := by decide +kernel

theorem sep7 : (∀ i ∈ Finset.range 25, bit rows7 i i = false) ∧ ∀ i ∈ Finset.range 25, ∀ j ∈ Finset.range 25, i ≠ j →
    ∃ k ∈ Finset.range 25, bit rows7 k i = true ∧ bit rows7 k j = false := by constructor <;> decide +kernel

theorem fits_of_table {X : ℕ → E} (h : IsTable rows7 25 X) : Fits rows7 25 X := by
  have r := h.rays sep7.1 sep7.2
  exact ⟨fun i hi => r.ne_zero ⟨i, hi⟩, fun i hi j hj hij s => r.not_parallel ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (Fin.ext_iff.1 e)) s,
    fun i hi j hj hb => (h i hi j hj).2 hb⟩

/-- The product of a vector near the first axis with a vector near `q`. -/
theorem near_axis {a b : E} {q : ℝ} (h0 : |a 0 - 1| ≤ 1 / 500000000) (h1 : |a 1| ≤ 1 / 500000000)
    (h2 : |a 2| ≤ 1 / 500000000) (g0 : |b 0 - q| ≤ 1 / 500000000) (hq : |q| ≤ 1) (g1 : |b 1| ≤ 2) (g2 : |b 2| ≤ 2) :
    |⟪a, b⟫_ℝ - q| ≤ 1 / 1000000 := by
  have e : ⟪a, b⟫_ℝ - q = (a 0 - 1) * (b 0 - q) + (a 0 - 1) * q + (b 0 - q) + a 1 * b 1 + a 2 * b 2 := by
    rw [eq_vec a, eq_vec b, inner_vec]; simp [vec]; ring
  have k0 := mul_le_mul h0 g0 (abs_nonneg _) (by norm_num)
  have k1 := mul_le_mul h0 hq (abs_nonneg _) (by norm_num)
  have k2 := mul_le_mul h1 g1 (abs_nonneg _) (by norm_num)
  have k3 := mul_le_mul h2 g2 (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at k0 k1 k2 k3
  rw [e]
  rw [abs_le] at *
  constructor <;> linarith [k0.1, k0.2, k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, g0.1, g0.2]

theorem box_placement {Z M : List (List ℤ)} (hb : boxOk rows7 25 Z M = true) (q : ℝ)
    (h0 : (ent Z 0 0 : ℝ) / 1000000000000 = 1) (h1 : (ent Z 0 1 : ℝ) / 1000000000000 = 0)
    (h2 : (ent Z 0 2 : ℝ) / 1000000000000 = 0) (g0 : (ent Z 12 0 : ℝ) / 1000000000000 = q) (hq : |q| ≤ 1)
    (g1 : |(ent Z 12 1 : ℝ) / 1000000000000| ≤ 1) (g2 : |(ent Z 12 2 : ℝ) / 1000000000000| ≤ 1) :
    ∃ e : Bool, IsTable rows7 25 (ex7 e) ∧ ∃ p : ℝ, |p - q| ≤ 1 / 1000000 ∧ cosSq (ex7 e 0) (ex7 e 12) = p ^ 2 := by
  obtain ⟨X, hX, h11, hn⟩ := box_table (by norm_num) hb
  obtain ⟨e, L, hL⟩ := rigid7 (fits_of_table hX)
  refine ⟨e, fun i hi j hj => ?_, ⟪X 0, X 12⟫_ℝ, ?_, ?_⟩
  · rw [← hX i hi j hj, (hL i hi).inner (hL j hj), L.inner_map_map]
  · have big : ∀ {s t : ℝ}, |s - t| ≤ 1 / 500000000 → |t| ≤ 1 → |s| ≤ 2 := fun {s t} h h' => by
      rw [abs_le] at *; constructor <;> linarith [h.1, h.2, h'.1, h'.2]
    refine near_axis ?_ ?_ ?_ ?_ hq (big (hn 12 1) g1) (big (hn 12 2) g2)
    · have := hn 0 0; rwa [show ((0 : Fin 3) : ℕ) = 0 from rfl, h0] at this
    · have := hn 0 1; rwa [show ((1 : Fin 3) : ℕ) = 1 from rfl, h1, sub_zero] at this
    · have := hn 0 2; rwa [show ((2 : Fin 3) : ℕ) = 2 from rfl, h2, sub_zero] at this
    · have := hn 12 0; rwa [show ((0 : Fin 3) : ℕ) = 0 from rfl, g0] at this
  · rw [← cosSq_copy L (hL 0 (by norm_num)) (hL 12 (by norm_num)), cosSq_eq, h11 0 (by norm_num), h11 12 (by norm_num)]
    simp

theorem both7 : ∃ a b : Bool, a ≠ b ∧ IsTable rows7 25 (ex7 a) ∧ IsTable rows7 25 (ex7 b) ∧
    cosSq (ex7 a 0) (ex7 a 12) < 0.5 ∧ 0.9 < cosSq (ex7 b 0) (ex7 b 12) := by
  obtain ⟨a, ha, p, hp, ea⟩ := box_placement box7_1 (669441230253 / 1000000000000)
    (by rw [show ent z7_1 0 0 = 1000000000000 by decide +kernel]; norm_num)
    (by rw [show ent z7_1 0 1 = 0 by decide +kernel]; norm_num)
    (by rw [show ent z7_1 0 2 = 0 by decide +kernel]; norm_num)
    (by rw [show ent z7_1 12 0 = 669441230253 by decide +kernel]; norm_num) (by rw [abs_le]; constructor <;> norm_num)
    (by rw [show ent z7_1 12 1 = 0 by decide +kernel]; norm_num)
    (by rw [show ent z7_1 12 2 = 742865020874 by decide +kernel, abs_le]; constructor <;> norm_num)
  obtain ⟨b, hb, q, hq, eb⟩ := box_placement box7_2 (951416484129 / 1000000000000)
    (by rw [show ent z7_2 0 0 = 1000000000000 by decide +kernel]; norm_num)
    (by rw [show ent z7_2 0 1 = 0 by decide +kernel]; norm_num)
    (by rw [show ent z7_2 0 2 = 0 by decide +kernel]; norm_num)
    (by rw [show ent z7_2 12 0 = 951416484129 by decide +kernel]; norm_num) (by rw [abs_le]; constructor <;> norm_num)
    (by rw [show ent z7_2 12 1 = 0 by decide +kernel]; norm_num)
    (by rw [show ent z7_2 12 2 = 307906923807 by decide +kernel, abs_le]; constructor <;> norm_num)
  rw [abs_le] at hp hq
  have c1 : cosSq (ex7 a 0) (ex7 a 12) < 0.5 := by rw [ea]; norm_num at hp ⊢; nlinarith [hp.1, hp.2]
  have c2 : 0.9 < cosSq (ex7 b 0) (ex7 b 12) := by rw [eb]; norm_num at hq ⊢; nlinarith [hq.1, hq.2]
  exact ⟨a, b, fun e => by rw [e] at c1; linarith, ha, hb, c1, c2⟩

/-- **Both placements have exactly the right angles of the table.** -/
theorem isTable7 (e : Bool) : IsTable rows7 25 (ex7 e) := by
  obtain ⟨a, b, hab, ha, hb, -⟩ := both7
  revert e ha hb hab; cases a <;> cases b <;> simp +contextual

theorem cos7_ne : cosSq (ex7 true 0) (ex7 true 12) ≠ cosSq (ex7 false 0) (ex7 false 12) := by
  obtain ⟨a, b, hab, -, -, h1, h2⟩ := both7
  revert hab h1 h2
  cases a <;> cases b <;> intro hab h1 h2 e <;> first
    | exact hab rfl
    | linarith

theorem ex7_ne (e : Bool) {i : ℕ} (hi : i < 25) : ex7 e i ≠ 0 := (fits_of_table (isTable7 e)).ne_zero i hi

theorem isTable24 (e : Bool) : IsTable rows7 24 (ex7 e) := fun i hi j hj => isTable7 e i (by omega) j (by omega)

/-- **The 24 rays lie on different lines.** -/
theorem raysSeven_rays (e : Bool) : IsRays (raysSeven e) := (isTable24 e).rays (by decide +kernel) (by decide +kernel)

theorem list7 : ListOk rows7 24 := by constructor <;> decide +kernel

/-- The marked labels 17 to 23 as a number. -/
def mark7 : ℕ := 16646144

/-- The marked rays 17, ..., 23. -/
def marks7 : Set (Fin 24) := {i | 17 ≤ (i : ℕ)}

theorem mark7_eq : ofBits 24 mark7 = marks7 := by
  ext w; change mark7.testBit w = true ↔ 17 ≤ (w : ℕ); revert w; decide +kernel

/-- **The marked rays are exactly the rays at a right angle to the normal 24.** -/
theorem raysSeven_plane (e : Bool) : plane (raysSeven e) (ex7 e 24) = marks7 := by
  rw [← mark7_eq]; exact plane_eq (isTable7 e) (by norm_num) (by norm_num) (by decide +kernel)

theorem raysSeven_irredundant (e : Bool) : Irredundant (raysSeven e) marks7 := by
  rw [← mark7_eq]; exact irredundant_of (raysSeven_rays e) (isTable24 e) list7 (by decide +kernel) (by decide +kernel)

theorem raysSeven_pairsFull (e : Bool) : PairsFull (raysSeven e) marks7 := by
  rw [← mark7_eq]; exact pairs_of (raysSeven_rays e) (isTable24 e) list7 (by decide +kernel)

/-- **147 colourings, and 92 strings on the marked rays.** -/
theorem raysSeven_count (e : Bool) : {c | IsColouring (raysSeven e) Set.univ c}.ncard = 147 ∧
    (strings (raysSeven e) marks7).ncard = 92 := by
  constructor
  · exact (colourings_ncard (raysSeven_rays e) (isTable24 e) list7).trans (by decide +kernel)
  · rw [← mark7_eq]
    have := strings_ncard (raysSeven_rays e) (isTable24 e) list7 mark7 (fun _ => True) (fun _ => true) (by simp)
    simp only [and_true, Set.ofPred_mem_eq] at this
    exact Eq.trans (by congr 1) (this.trans (by decide +kernel))

theorem marks7_card : marks7.ncard = 7 := by
  rw [show marks7 = ((Finset.univ.filter fun i : Fin 24 => 17 ≤ (i : ℕ) : Finset (Fin 24)) : Set (Fin 24)) by ext; simp [marks7],
    Set.ncard_coe_finset]
  decide

/-! ### The two placements are different -/

/-- Values attached to the labels in a way that depends on the graph only. -/
def shade : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t + 1, v => (∑ u : Fin 24, if bit rows7 v u = true then (shade t u) ^ 2 + 3 * shade t u + 1 else 0) % 1000003

theorem shade_inj : ∀ i j : Fin 24, shade 3 i = shade 3 j → i = j := by decide +kernel

/-- **The graph of right angles has no symmetry.** -/
theorem no_symmetry (s : Fin 24 ≃ Fin 24) (h : ∀ i j : Fin 24, bit rows7 (s i) (s j) = bit rows7 i j) : ∀ i, s i = i := by
  have k : ∀ t (v : Fin 24), shade t (s v) = shade t v := by
    intro t
    induction t with
    | zero => intro v; rfl
    | succ t ih =>
      intro v
      rw [shade, shade, ← Equiv.sum_comp s]
      simp only [h, ih]
  exact fun i => shade_inj _ _ (k 3 i)

/-- **The two placements are not equal up to rotation, reflection and relabelling**, whatever happens to the marks. -/
theorem raysSeven_different : ¬∃ l, IsCopy (raysSeven true) 24 (ex7 false) l := by
  rintro ⟨l, hl, L, hL⟩
  have hL : ∀ i < 24, Dir (ex7 true (l i)) (L (ex7 false i)) := hL
  let s0 : Fin 24 → Fin 24 := fun i => l i
  have inj : Function.Injective s0 := fun i j e => Fin.ext (hl.injOn i.2 j.2 e)
  let s := Equiv.ofBijective s0 (Finite.injective_iff_bijective.1 inj)
  have hs := no_symmetry s fun i j => by
    rw [Bool.eq_iff_iff, ← isTable24 true _ (s i).2 _ (s j).2, ← isTable24 false _ i.2 _ j.2,
      ← L.inner_map_map (ex7 false i)]
    exact (hL i i.2).inner (hL j j.2)
  have h0 : l 0 = 0 := hs 0
  have h12 : l 12 = 12 := hs 12
  have := cosSq_copy L (hL 0 (by norm_num)) (hL 12 (by norm_num))
  rw [h0, h12] at this
  exact cos7_ne this

end FiveOnAPlane
