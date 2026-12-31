import TwoGrams.Apply
import RamseyTest.Examples

/-! # Controls for 078b and 078c -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares RamseyTest

namespace TwoGrams

/-! ### Distance zero: ranks six and six -/

/-- **Congruent placements give six and six**, for every family of 078c and every list with bisectors. -/
theorem far_zero {V B L : Type*} [Fintype L] {G : SimpleGraph V} {t : B → Fin 3 → V} {x y : V → E} {X Y : L → E} (h : Family G t x) (uX : ∀ l, ‖X l‖ = 1) (hl : Enlarged G.Adj x x X X)
    (Q : E ≃ₗᵢ[ℝ] E) (hY : ∀ l, Y l = Q (X l)) : (product X Y).rank = 6 ∧ (ones L + product X Y).rank = 6 := by
  have e : product X Y = product X X := by ext k l; simp only [product, Matrix.of_apply, hY, Q.inner_map_map]
  rw [e]
  refine rank_six uX fun H hH k p => ?_
  obtain ⟨v₀⟩ := h.connected.nonempty
  obtain ⟨b, -, -⟩ := h.cover v₀
  let v : Fin 0 → V → E := fun j => j.elim0
  have sym2 : ∀ p q, bil H 0 p q = bil H 0 q p := bil_symm hH
  have ray : ∀ i, bil H 0 (x i) (x i) = 0 := fun i => by obtain ⟨l, e, -⟩ := hl.ray i; rw [← e]; exact k l
  have edge : ∀ i j, G.Adj i j → bil H 0 (x i) (x j) = 0 := by
    have gen : ∀ i j l, ∀ s : ℝ, (s = 1 ∨ s = -1) → X l = (√2)⁻¹ • (x i + s • x j) → bil H 0 (x i) (x j) = 0 := fun i j l s hs e => by
      have t := k l
      rw [e] at t; simp only [smul_add, smul_smul] at t; rw [bil_comb hH, ray, ray] at t
      have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      have := root_sq
      refine (mul_eq_zero.1 (show s * bil H 0 (x i) (x j) = 0 from ?_)).resolve_left s0
      linear_combination t - 2 * s * bil H 0 (x i) (x j) * root_sq
    intro i j ij
    obtain ⟨l, s, hs, ⟨e, -⟩ | ⟨e, -⟩⟩ := hl.bisector i j ij
    · exact gen i j l s hs e
    · rw [sym2]; exact gen j i l s hs e
  exact form_zero hH (h.frame b) (ray _) (ray _) (ray _) (edge _ _ (h.base b 0 1 (by decide))) (edge _ _ (h.base b 0 2 (by decide))) (edge _ _ (h.base b 1 2 (by decide))) p

/-! ### The families of 078c exist -/

/-- Smallest Kochen-Specker systems are families of 078c, with all their right angles and all their bases. -/
theorem family_of_covered {V : Type} {x : V → E} (h : Covered x) : Family (orthGraph x) (fun b : Bases (orthGraph x) => b.1) x where
  unit := h.unit
  lines := h.lines
  right := fun _ _ a => a.2
  base := fun b k l kl => b.2 k l kl
  cover := fun v => by
    obtain ⟨p, q, hB⟩ := h.base v
    exact ⟨⟨![v, p, q], fun k l kl => by
      fin_cases k <;> fin_cases l <;> first | exact absurd rfl kl | exact hB.1 | exact hB.2.1 | exact hB.2.2 | exact hB.1.symm | exact hB.2.1.symm | exact hB.2.2.symm⟩, 0, rfl⟩
  connected := h.connected
  without := h.without

theorem family_exists : ∃ (V : Type) (_ : Fintype V) (x : V → E), IsSmallestKS x ∧ Family (orthGraph x) (fun b : Bases (orthGraph x) => b.1) x := by
  obtain ⟨V, i, x, h1, -, h3⟩ := covered_exists
  exact ⟨V, i, x, h1, family_of_covered h3⟩

/-! ### Integer vectors -/

/-- A ray with integer coordinates, as a unit vector. -/
noncomputable def ray (z : Fin 3 → ℤ) : E := ‖(WithLp.toLp 2 fun k => (z k : ℝ) : E)‖⁻¹ • WithLp.toLp 2 fun k => (z k : ℝ)

theorem int_inner (z w : Fin 3 → ℤ) : ⟪(WithLp.toLp 2 fun k => (z k : ℝ) : E), WithLp.toLp 2 fun k => (w k : ℝ)⟫_ℝ = ((z 0 * w 0 + z 1 * w 1 + z 2 * w 2 : ℤ) : ℝ) := by
  rw [inner_eq]; push_cast; rfl

theorem int_ne {z : Fin 3 → ℤ} (h : z 0 * z 0 + z 1 * z 1 + z 2 * z 2 ≠ 0) : ‖(WithLp.toLp 2 fun k => (z k : ℝ) : E)‖ ≠ 0 :=
  norm_ne_zero_iff.2 fun e => h (by have := int_inner z z; rw [e, inner_zero_left] at this; exact_mod_cast this.symm)

theorem ray_unit {z : Fin 3 → ℤ} (h : z 0 * z 0 + z 1 * z 1 + z 2 * z 2 ≠ 0) : ‖ray z‖ = 1 := by
  have n : (WithLp.toLp 2 fun k => (z k : ℝ) : E) ≠ 0 := fun e => h (by have := int_inner z z; rw [e, inner_zero_left] at this; exact_mod_cast this.symm)
  rw [ray, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 n)]

theorem ray_right {z w : Fin 3 → ℤ} (h : z 0 * w 0 + z 1 * w 1 + z 2 * w 2 = 0) : ⟪ray z, ray w⟫_ℝ = 0 := by
  rw [ray, ray, real_inner_smul_left, real_inner_smul_right, int_inner, h]; simp

theorem ray_sq (z w : Fin 3 → ℤ) : ⟪ray z, ray w⟫_ℝ ^ 2 * (((z 0 * z 0 + z 1 * z 1 + z 2 * z 2) * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) : ℤ) : ℝ) = (((z 0 * w 0 + z 1 * w 1 + z 2 * w 2) ^ 2 : ℤ) : ℝ) ∨
    z 0 * z 0 + z 1 * z 1 + z 2 * z 2 = 0 ∨ w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 0 := by
  by_cases h1 : z 0 * z 0 + z 1 * z 1 + z 2 * z 2 = 0
  · exact Or.inr (Or.inl h1)
  by_cases h2 : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 0
  · exact Or.inr (Or.inr h2)
  left
  have n1 := int_inner z z; have n2 := int_inner w w
  rw [real_inner_self_eq_norm_sq] at n1 n2
  rw [ray, ray, real_inner_smul_left, real_inner_smul_right, int_inner, Int.cast_mul, ← n1, ← n2]
  have p1 := int_ne h1; have p2 := int_ne h2
  field_simp
  push_cast; ring

theorem ray_lines {z w : Fin 3 → ℤ} (hw : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 ≠ 0) (h : ¬(z 0 * w 1 = z 1 * w 0 ∧ z 0 * w 2 = z 2 * w 0 ∧ z 1 * w 2 = z 2 * w 1)) (r : ℝ) : ray w ≠ r • ray z := fun e => by
  have n := int_ne hw
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ k, (w k : ℝ) = c * z k := by
    refine ⟨‖(WithLp.toLp 2 fun k => (w k : ℝ) : E)‖ * (r * ‖(WithLp.toLp 2 fun k => (z k : ℝ) : E)‖⁻¹), fun k => ?_⟩
    have := congrArg (fun p : E => p k) e
    simp only [ray, PiLp.smul_apply, smul_eq_mul] at this
    rw [mul_assoc, mul_assoc, ← this, ← mul_assoc, mul_inv_cancel₀ n, one_mul]
  refine h ⟨?_, ?_, ?_⟩ <;> have h0 := hc 0 <;> have h1 := hc 1 <;> have h2 := hc 2
  · have : (z 0 * w 1 : ℝ) = z 1 * w 0 := by rw [h0, h1]; ring
    exact_mod_cast this
  · have : (z 0 * w 2 : ℝ) = z 2 * w 0 := by rw [h0, h2]; ring
    exact_mod_cast this
  · have : (z 1 * w 2 : ℝ) = z 2 * w 1 := by rw [h1, h2]; ring
    exact_mod_cast this

/-- Connected without `u`, from a rank that falls along right angles. -/
theorem preconnected_of_rank {V : Type*} {G : SimpleGraph V} (u r : V) (ru : r ≠ u) (ρ : V → ℕ) (h : ∀ w, w ≠ u → w = r ∨ ∃ p, p ≠ u ∧ G.Adj p w ∧ ρ p < ρ w) :
    (G.comap (Subtype.val : {w // w ≠ u} → V)).Preconnected := by
  have key : ∀ n w, ∀ hw : w ≠ u, ρ w = n → (G.comap (Subtype.val : {w // w ≠ u} → V)).Reachable ⟨r, ru⟩ ⟨w, hw⟩ := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hw e
      rcases h w hw with rfl | ⟨p, pu, pw, lt⟩
      · exact SimpleGraph.Reachable.refl _
      · have a : (G.comap (Subtype.val : {w // w ≠ u} → V)).Adj ⟨p, pu⟩ ⟨w, hw⟩ := pw
        exact (ih _ (e ▸ lt) p pu rfl).trans a.reachable
  exact fun a b => (key _ a.1 a.2 rfl).symm.trans (key _ b.1 b.2 rfl)

/-! ### Five hinged bases in a ring: ten rays with two placements -/

/-- Ray `i ≤ 4` is a hinge, `5 + i` the third direction of the base with the hinges `i`, `i + 1`. -/
def ring5 : Fin 5 → Fin 3 → Fin 10 := ![![0, 1, 5], ![1, 2, 6], ![2, 3, 7], ![3, 4, 8], ![4, 0, 9]]

/-- The fifteen right angles. -/
def ringGraph : SimpleGraph (Fin 10) where
  Adj i j := i ≠ j ∧ ∃ b k l, ring5 b k = i ∧ ring5 b l = j
  symm := ⟨fun i j ⟨h, b, k, l, e, e'⟩ => ⟨h.symm, b, l, k, e', e⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel ringGraph.Adj := fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ∃ b k l, ring5 b k = i ∧ ring5 b l = j))

def ringX : Fin 10 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1], ![-1, -1, 1], ![0, 1, 1], ![0, 0, 1], ![1, 0, -1], ![1, -2, -1], ![-2, 1, -1], ![0, 1, -1]]
def ringY : Fin 10 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![1, 0, 2], ![-2, -1, 1], ![0, 1, 1], ![0, 0, 1], ![2, 0, -1], ![2, -5, -1], ![-2, 2, -2], ![0, 1, -1]]

def root5 (u : Fin 10) : Fin 10 := if u.1 < 5 then ⟨(u.1 + 1) % 5, by omega⟩ else 0
def rank5 (u w : Fin 10) : ℕ := if w.1 < 5 then (if u.1 < 5 then (w.1 + 9 - u.1) % 5 else w.1) else 9

theorem ring_family : Family ringGraph ring5 fun i => ray (ringX i) := by
  have wo : ∀ v, (ringGraph.comap (Subtype.val : {w // w ≠ v} → Fin 10)).Preconnected := fun v =>
    preconnected_of_rank v (root5 v) (by revert v; decide) (rank5 v) (by revert v; decide +kernel)
  refine ⟨fun v => ray_unit (by revert v; decide), fun v w vw => ray_lines ((by decide : ∀ w, ringX w 0 * ringX w 0 + ringX w 1 * ringX w 1 + ringX w 2 * ringX w 2 ≠ 0) w) (by revert v w; decide +kernel), fun v w a => ray_right (by revert v w; decide +kernel), by decide +kernel,
    by decide +kernel, { preconnected := ?_, nonempty := ⟨0⟩ }, wo⟩
  have z : ∀ w, ringGraph.Reachable 0 w := fun w => by
    by_cases e : w = 5
    · rw [e]; exact SimpleGraph.Adj.reachable (by decide)
    · exact (wo 5 ⟨0, by decide⟩ ⟨w, e⟩).map (⟨Subtype.val, fun {_ _} a => a⟩ : ringGraph.comap (Subtype.val : {w // w ≠ (5 : Fin 10)} → Fin 10) →g ringGraph)
  exact fun a b => (z a).symm.trans (z b)

theorem ring_placement : Placement ringGraph fun i => ray (ringY i) :=
  ⟨fun v => ray_unit (by revert v; decide), fun v w a => ray_right (by revert v w; decide +kernel)⟩

/-- The two placements are not congruent: rays 0 and 2 have squared cosine 1/2 in one and 1/5 in the other. -/
theorem ring_not_same : ¬SameRays (fun i => ray (ringX i)) fun i => ray (ringY i) := fun ⟨Q, hQ⟩ => by
  have e : ⟪ray (ringY 0), ray (ringY 2)⟫_ℝ ^ 2 = ⟪ray (ringX 0), ray (ringX 2)⟫_ℝ ^ 2 := by
    rcases hQ 0 with e | e <;> rcases hQ 2 with e' | e' <;> simp only [e, e', inner_neg_left, inner_neg_right, Q.inner_map_map, neg_neg, neg_sq]
  have a := (ray_sq (ringX 0) (ringX 2)).resolve_right (by decide)
  have b := (ray_sq (ringY 0) (ringY 2)).resolve_right (by decide)
  simp [ringX, ringY] at a b e
  rw [← e] at a; linarith

/-- **The theorem applies to a system that really moves**: five bases in a ring, ten rays, two placements that are not congruent; ranks nine and ten with one label for each incidence and one
bisector for each pair of incidences at a right angle. -/
theorem ring_ranks : ∃ (L : Type) (_ : Fintype L) (X Y : L → E) (z : Fin 5 → Fin 3 → E), FrameSigns ring5 (fun i => ray (ringX i)) (fun i => ray (ringY i)) z ∧
    Enlarged (fun i j : Fin 5 × Fin 3 => ringGraph.Adj (ring5 i.1 i.2) (ring5 j.1 j.2)) (fun i => ray (ringX (ring5 i.1 i.2))) (fun i => z i.1 i.2) X Y ∧ FullRank X Y := by
  obtain ⟨z, hz⟩ := exists_signs ring_family ring_placement
  let r : Fin 5 × Fin 3 → Fin 5 × Fin 3 → Prop := fun i j => ringGraph.Adj (ring5 i.1 i.2) (ring5 j.1 j.2)
  let list : (Fin 5 × Fin 3 → E) → (Fin 5 × Fin 3) ⊕ {p : (Fin 5 × Fin 3) × (Fin 5 × Fin 3) // r p.1 p.2} → E := fun y => Sum.elim y fun p => (√2)⁻¹ • (y p.1.1 + (1 : ℝ) • y p.1.2)
  have en : Enlarged r (fun i => ray (ringX (ring5 i.1 i.2))) (fun i => z i.1 i.2) (list _) (list _) :=
    ⟨fun i => ⟨Sum.inl i, rfl, rfl⟩, fun i j ij => ⟨Sum.inr ⟨(i, j), ij⟩, 1, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  classical
  exact ⟨_, inferInstance, _, _, z, hz, en, far_signs ring_family ring_placement hz en ring_not_same⟩

/-! ### Without 2-connectedness it fails -/

/-- **Two bases with one common ray**: deleting it disconnects the graph.  Turn the second base about the common ray: the placements are not congruent and have the same orientations, but the
rows with all bisectors satisfy `xᵀ A y = 1` for one matrix `A`, so the ranks are not nine and ten. -/
theorem cut_fails : ∃ (x y : Fin 5 → E) (α : E →ₗ[ℝ] E), (∀ i, ⟪x i, x i⟫_ℝ = 1 ∧ ⟪y i, y i⟫_ℝ = 1) ∧
    (∀ t : Fin 3 → Fin 5, t = ![0, 1, 2] ∨ t = ![0, 3, 4] → (∀ k l, k ≠ l → ⟪x (t k), x (t l)⟫_ℝ = 0 ∧ ⟪y (t k), y (t l)⟫_ℝ = 0 ∧ ⟪α (x (t k)), y (t l)⟫_ℝ + ⟪α (x (t l)), y (t k)⟫_ℝ = 0) ∧
      orient (fun k => y (t k)) = orient fun k => x (t k)) ∧
    (∀ i, ⟪α (x i), y i⟫_ℝ = 1) ∧ ¬SameRays x y := by
  let α : E →ₗ[ℝ] E := { toFun := fun p => p - cr !₂[1 / 2, 0, 0] p, map_add' := fun p q => by rw [cr_add_right]; abel, map_smul' := fun r p => by rw [cr_smul_right, RingHom.id_apply, smul_sub] }
  have hα : ∀ p, α p = p - cr !₂[1 / 2, 0, 0] p := fun p => rfl
  let x : Fin 5 → E := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[0, 12 / 13, 5 / 13], !₂[0, -(5 / 13), 12 / 13]]
  let y : Fin 5 → E := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[0, 56 / 65, -(33 / 65)], !₂[0, 33 / 65, 56 / 65]]
  refine ⟨x, y, α, fun i => ?_, fun t ht => ?_, fun i => ?_, fun ⟨Q, hQ⟩ => ?_⟩
  · fin_cases i <;> constructor <;> rw [inner_eq] <;> simp [x, y] <;> norm_num
  · rcases ht with rfl | rfl
    · refine ⟨fun k l kl => ?_, ?_⟩
      · fin_cases k <;> fin_cases l <;> first | exact absurd rfl kl | (refine ⟨?_, ?_, ?_⟩ <;> simp only [inner_eq] <;> simp [x, y, hα, cr])
      · simp only [orient, inner_eq]; simp [x, y, cr]
    · refine ⟨fun k l kl => ?_, ?_⟩
      · fin_cases k <;> fin_cases l <;> first | exact absurd rfl kl | (refine ⟨?_, ?_, ?_⟩ <;> simp only [inner_eq] <;> simp [x, y, hα, cr] <;> norm_num)
      · simp only [orient, inner_eq]; simp [x, y, cr]; norm_num
  · fin_cases i <;> simp only [inner_eq] <;> simp [x, y, hα, cr] <;> norm_num
  · have e : ⟪y 1, y 3⟫_ℝ ^ 2 = ⟪x 1, x 3⟫_ℝ ^ 2 := by
      rcases hQ 1 with e | e <;> rcases hQ 3 with e' | e' <;> simp only [e, e', inner_neg_left, inner_neg_right, Q.inner_map_map, neg_neg, neg_sq]
    simp only [inner_eq] at e; simp [x, y] at e; norm_num at e

end TwoGrams
