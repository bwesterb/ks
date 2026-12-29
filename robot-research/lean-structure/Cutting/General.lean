import Cutting.Main
import StarBases.Caps

/-!
# General forms

* 1: any notion of allowed assignment and any family of finite sets ("bases" of any size, not
  necessarily triangles of a graph).  `forces_off`, `uncolourable_iff`, `closed_drop`, `needed_nb` in
  `Proofs.lean` are already general; here they get names and the missing variants.
* 2: the covering theorem for weights, and for any real or complex inner product space.
* 3: `basePrice_three`: a forced 0 needs at least three bases that miss it, by area alone.
* 4: rays outside a base.
-/

open scoped InnerProductSpace
open TriangleRules Exchange

namespace Cutting.General

/-! ### 1. Any family -/

section Any
variable {V : Type*}

/-- **Cutting, general form.**  `Ok` says which assignments are allowed (any condition); `T` is any
family of finite sets, and every allowed assignment misses a member of `T`.  Then every allowed
assignment with `v` misses a member of `T` that does not contain `v`. -/
theorem cut {Ok : Set V → Prop} {T : Set (Finset V)} (h : ∀ c, Ok c → ∃ t ∈ T, ∀ a ∈ t, a ∉ c)
    (v : V) : ForcesG Ok {t ∈ T | v ∉ t} v := forces_off h v

/-- If every part of an allowed assignment is allowed, only the part on `v` and the sets of the list
matters. -/
theorem local_iff {Ok : Set V → Prop} (hOk : ∀ c d, c ⊆ d → Ok d → Ok c) {F : Set (Finset V)}
    {v : V} : ForcesG Ok F v ↔ ∀ c, Ok c → c ⊆ {w | w = v ∨ ∃ t ∈ F, w ∈ t} → v ∈ c →
      ∃ t ∈ F, ∀ a ∈ t, a ∉ c := by
  refine ⟨fun h c hc _ hv => h c hc hv, fun h c hc hv => ?_⟩
  obtain ⟨t, ht, hm⟩ := h (c ∩ {w | w = v ∨ ∃ t ∈ F, w ∈ t}) (hOk _ _ Set.inter_subset_left hc)
    Set.inter_subset_right ⟨hv, Or.inl rfl⟩
  exact ⟨t, ht, fun a ha hac => hm a ha ⟨hac, Or.inr ⟨t, ht, ha⟩⟩⟩

/-- **One set of the family is enough, general form.**  `T` has no colouring exactly when every member
of one set `t` of `T` is forced to 0 by the sets that do not contain it.  `t` may have any size. -/
theorem one_set {Ok : Set V → Prop} {T : Set (Finset V)} {t : Finset V} (ht : t ∈ T) :
    (∀ c, Ok c → ∃ s ∈ T, ∀ a ∈ s, a ∉ c) ↔ ∀ v ∈ t, ForcesG Ok {s ∈ T | v ∉ s} v :=
  uncolourable_iff ht

/-- **Theorem E, general form.**  Any graph, any family `F` that forces `v` to 0 (so the theorem can be
used again on what is left), any sizes; the selected members `y B` may lie in several sets of
`F'`. -/
theorem closed {G : SimpleGraph V} {F F' : Set (Finset V)} {v : V} (hF : ForcesG (Free G) F v)
    (y : Finset V → V) (mem : ∀ B ∈ F', y B ∈ B) (hv : ∀ B ∈ F', v ≠ y B ∧ ¬G.Adj v (y B))
    (only : ∀ B ∈ F', ∀ t ∈ F, y B ∈ t → t ∈ F')
    (apart : ∀ B ∈ F', ∀ B' ∈ F', ¬G.Adj (y B) (y B'))
    (nb : ∀ B ∈ F', ∀ z, z ∉ B → G.Adj (y B) z → G.Adj v z ∨ ∀ t ∈ F, z ∈ t → t ∈ F') :
    ForcesG (Free G) (F \ F') v := closed_drop hF y mem hv only apart nb

/-- **A needed right angle, general form.**  Any graph, any family `T`; `c` meets every set of `T`, and
the only joined pair in it is `a, v`.  Then without `a` it is an allowed assignment with `v = 1`
that meets every set of `T` without `a`. -/
theorem needed_edge {G : SimpleGraph V} {T : Set (Finset V)} {c : Set V} {a v : V} (hne : a ≠ v)
    (hv : v ∈ c) (hc : ∀ u ∈ c, ∀ w ∈ c, G.Adj u w → (u = a ∧ w = v) ∨ (u = v ∧ w = a))
    (hT : ∀ t ∈ T, ∃ u ∈ t, u ∈ c) :
    Free G (c \ {a}) ∧ v ∈ c \ {a} ∧ ∀ t ∈ T, a ∉ t → ∃ u ∈ t, u ∈ c \ {a} := by
  refine ⟨fun u hu w hw h => ?_, ⟨hv, fun e => hne (Set.mem_singleton_iff.1 e).symm⟩,
    fun t ht hat => ?_⟩
  · rcases hc u hu.1 w hw.1 h with e | e
    · exact hu.2 e.1
    · exact hw.2 e.2
  · obtain ⟨u, hu, huc⟩ := hT t ht
    exact ⟨u, hu, huc, fun e => hat (Set.mem_singleton_iff.1 e ▸ hu)⟩

/-! ### 2. Coverings -/

/-- **Covering, for weights.**  `f` gives a number to every vertex, with sum at most 1 on every joined
pair.  If `v` is forced to 0 and `f v ≥ 1/2`, some set of the list has all its numbers at most
`1/2`. -/
theorem cover_weights {G : SimpleGraph V} {F : Set (Finset V)} {v : V} (h : ForcesG (Free G) F v)
    (f : V → ℝ) (hf : ∀ a b, G.Adj a b → f a + f b ≤ 1) (hv : 1 / 2 ≤ f v) :
    ∃ t ∈ F, v ∉ t ∧ ∀ a ∈ t, f a ≤ 1 / 2 := by
  obtain ⟨t, ht, hm⟩ := h {w | w = v ∨ 1 / 2 < f w} (by
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact hab.ne rfl
    · have := hf _ _ hab; linarith
    · have := hf _ _ hab; linarith
    · have := hf _ _ hab; linarith) (Or.inl rfl)
  exact ⟨t, ht, fun hvt => hm v hvt (Or.inl rfl), fun a ha => not_lt.1 fun h => hm a ha (Or.inr h)⟩

section Space
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- `cos²` of the angle between the lines of `p` and `v` (0 if a vector is 0). -/
noncomputable def cosSq (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (p v : H) : ℝ := ‖inner 𝕜 p v‖ ^ 2 / (‖p‖ ^ 2 * ‖v‖ ^ 2)

/-- For two orthogonal vectors `cos² + cos² ≤ 1` (Bessel). -/
theorem cosSq_add (p : H) {v w : H} (h : inner 𝕜 v w = 0) : cosSq 𝕜 p v + cosSq 𝕜 p w ≤ 1 := by
  have le1 : ∀ w : H, cosSq 𝕜 p w ≤ 1 := fun w => by
    unfold cosSq
    refine div_le_one_of_le₀ ?_ (by positivity)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm p w) 2
  rcases eq_or_ne v 0 with rfl | hv
  · simpa [cosSq] using le1 w
  rcases eq_or_ne w 0 with rfl | hw
  · simpa [cosSq] using le1 v
  rcases eq_or_ne p 0 with rfl | hp
  · simp [cosSq]
  have nv := norm_ne_zero_iff.2 hv
  have nw := norm_ne_zero_iff.2 hw
  have np := norm_ne_zero_iff.2 hp
  -- the orthonormal pair
  let e : Fin 2 → H := ![((‖v‖⁻¹ : ℝ) : 𝕜) • v, ((‖w‖⁻¹ : ℝ) : 𝕜) • w]
  have he : Orthonormal 𝕜 e := by
    have hwv : inner 𝕜 w v = 0 := inner_eq_zero_symm.1 h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [e, norm_smul, nv, nw]
    · fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | simp [e, inner_smul_left, inner_smul_right, h, hwv]
  have b := he.sum_inner_products_le (x := p) (s := Finset.univ)
  rw [Fin.sum_univ_two] at b
  have c1 : ‖inner 𝕜 (e 0) p‖ ^ 2 = ‖inner 𝕜 p v‖ ^ 2 / ‖v‖ ^ 2 := by
    rw [norm_inner_symm]; simp [e, inner_smul_right, mul_pow, div_eq_inv_mul]
  have c2 : ‖inner 𝕜 (e 1) p‖ ^ 2 = ‖inner 𝕜 p w‖ ^ 2 / ‖w‖ ^ 2 := by
    rw [norm_inner_symm]; simp [e, inner_smul_right, mul_pow, div_eq_inv_mul]
  rw [c1, c2] at b
  have hp2 : 0 < ‖p‖ ^ 2 := by positivity
  have : cosSq 𝕜 p v + cosSq 𝕜 p w =
      (‖inner 𝕜 p v‖ ^ 2 / ‖v‖ ^ 2 + ‖inner 𝕜 p w‖ ^ 2 / ‖w‖ ^ 2) / ‖p‖ ^ 2 := by
    unfold cosSq; field_simp
  rw [this]
  exact div_le_one_of_le₀ b hp2.le

/-- **A forced 0 is a covering, in any real or complex inner product space**, for full or partial
bases of any size: if `F` forces `v` to 0 and `p` is at 45 degrees or less from `v`, all rays of some
set of `F` without `v` are at 45 degrees or more from `p`. -/
theorem cover_space {x : V → H} {G : SimpleGraph V} (hG : ∀ a b, G.Adj a b → inner 𝕜 (x a) (x b) = 0)
    {F : Set (Finset V)} {v : V} (h : ForcesG (Free G) F v) (p : H)
    (hv : 1 / 2 ≤ cosSq 𝕜 p (x v)) : ∃ t ∈ F, v ∉ t ∧ ∀ a ∈ t, cosSq 𝕜 p (x a) ≤ 1 / 2 :=
  cover_weights h (fun a => cosSq 𝕜 p (x a)) (fun a b hab => cosSq_add p (hG a b hab)) hv

end Space
end Any

/-! ### 3. Three bases at least -/

section Area
variable {V : Type} {x : V → E}

/-- **A forced 0 needs at least three bases that miss it**, by area: a circle of 45 degrees has
29.3% of the sphere (with its opposite), a gap 12.1%. -/
theorem basePrice_three : BasePrice 3 := by
  intro V x v F hx hF hf
  have hsub : StarBases.cap (x v) ⊆ ⋃ t ∈ F, {p | InGap x t p} := by
    intro p hp
    obtain ⟨t, ht, -, hg⟩ := forced_cover hf (hx.ne_zero v) (p := p) (le_of_lt hp)
    exact Set.mem_iUnion₂.2 ⟨t, ht, hg⟩
  have hgap : ∀ t ∈ F, StarBases.sh {p | InGap x t p} = StarBases.g := by
    classical
    intro t ht
    obtain ⟨a, b, d, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 (hF t ht).1
    rw [← StarBases.sh_gap (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero d) h1.2 h2.2 h3.2]
    congr 1
    ext p
    simp [InGap, StarBases.gap, Exchange.Near, StarBases.Near]
  have h1 := (StarBases.sh_mono hsub).trans (StarBases.sh_biUnion_le F _)
  rw [StarBases.sh_cap (hx.ne_zero v), Finset.sum_congr rfl hgap, Finset.sum_const, nsmul_eq_mul]
    at h1
  by_contra hlt
  have h2 : (F.card : ℝ) ≤ 2 := by exact_mod_cast (by omega : F.card ≤ 2)
  have h3 := StarBases.c45_gt
  have h4 := StarBases.c45_lt
  have h5 : 0 < StarBases.g := by unfold StarBases.g; linarith
  have h6 := mul_le_mul_of_nonneg_right h2 h5.le
  unfold StarBases.g at h1 h6
  linarith

/-- Without any hypothesis on prices: a closed family at `v` (Theorem E) in a system with `T` bases,
`k(v)` of them through `v`, has at most `T - k(v) - 3` bases. -/
theorem closed_family_three [Fintype V] (h : IsKS x) {v : V} (F' : Finset (Finset V))
    {y : Finset V → V} (hF : IsClosedFamily x v F' y) :
    F'.card + (through x v).card + 3 ≤ (bases x).card :=
  closed_family_count basePrice_three h F' hF

/-! ### 4. Rays outside a base -/

/-- A ray outside a base is orthogonal to at most one of its rays. -/
theorem outside_one (hx : IsRays x) {B : Finset V} (hB : IsBase x B) {a b v : V} (ha : a ∈ B)
    (hb : b ∈ B) (hab : a ≠ b) (hv : v ∉ B) (hav : ⟪x a, x v⟫_ℝ = 0) : ⟪x b, x v⟫_ℝ ≠ 0 := by
  classical
  intro hbv
  have hva : a ≠ v := fun e => hv (e ▸ ha)
  have hvb : b ≠ v := fun e => hv (e ▸ hb)
  have h : IsBase x {a, b, v} := SimpleGraph.is3Clique_iff.2
    ⟨a, b, v, ⟨hab, base_orth hB ha hb hab⟩, ⟨hva, hav⟩, ⟨hvb, hbv⟩, rfl⟩
  have := base_eq hx hB h hab ha hb (by simp) (by simp)
  exact hv (this ▸ by simp)

/-- **A needed base, sharper**: an assignment that is right everywhere except at the base `B` has three
different rays outside `B` with 1, one orthogonal to each ray of `B`. -/
theorem needed_base_three (h : IsKS x) {B : Finset V} (hB : IsBase x B) {c : Set V}
    (hc : ColoursBut x B c) : ∃ w : V → V, Set.InjOn w B ∧
      ∀ a ∈ B, w a ∈ c ∧ w a ∉ B ∧ ⟪x a, x (w a)⟫_ℝ = 0 := by
  classical
  choose! w hw using needed_base_one h hc
  refine ⟨w, fun a ha b hb e => ?_, hw⟩
  by_contra hab
  exact outside_one (IsKS.isRays' h) hB ha hb hab (hw a ha).2.1 (hw a ha).2.2 (e ▸ (hw b hb).2.2)

end Area
end Cutting.General
