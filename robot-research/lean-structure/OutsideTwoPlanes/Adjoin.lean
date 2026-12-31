import OutsideTwoPlanes.Blocks
import FiveMoreRays.Consequences

/-! # Section 2, inequality (2): `t + b ≥ 4 - δ`, from 056y after adjoining `X` and `Y` -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies FifteenActive TwoThreefold
open QuadrantSwitches (CannotBeZero ks_cannotBeZero)

namespace OutsideTwoPlanes

variable {V : Type} [Fintype V] {x : V → E} {X Y : E}

set_option linter.unusedSectionVars false

/-! ### Both directions in the family -/

/-- **Inequality (2) with `X = x o` and `Y = x q` in the family**: `t + b + δ ≥ 4`, if `o` cannot have the value 0 in a colouring (in an
uncolourable family: always). -/
theorem two_present {o q : V} (S : Dirs x (x o) (x q)) (ho : CannotBeZero x o) :
    4 ≤ (triples x (x o) (x q)).card + (pairs x (x q) (x o)).card + delta x (x o) (x q) := by
  have hx := S.rays
  have oq : q ≠ o := by rintro rfl; exact S.ne 1 (one_smul _ _).symm
  have na : ¬(orthGraph x).Adj o q := fun h => S.C h.2
  have act : CommonMate.Act (orthGraph x) o q := ⟨oq, na⟩
  have h := CommonMate.first_inequality hx ho act
  unfold CommonMate.both at h
  -- the common mate at `o`
  have s1 : CommonMate.share (orthGraph x) o q ≤ delta x (x o) (x q) := by
    unfold CommonMate.share delta
    split_ifs with h1 h2 <;> try omega
    exfalso; apply h2
    obtain ⟨y, ⟨a, s, hs, os, ys⟩, b⟩ := h1
    obtain ⟨A, -, c1, c2, c3⟩ := CommonMate.mem_pair hs os ys a.1
    exact ⟨y, A, ip0 a.2, ip0 b.2, ip0 c2.2, ip0 c3.2⟩
  -- the untouched bases through `q`
  have s2 : ((free (orthGraph x) o).filter fun s => q ∈ s).card + CommonMate.share (orthGraph x) q o ≤ mul (orthGraph x) q := by
    have sub : ((free (orthGraph x) o).filter fun s => q ∈ s) ⊆ (bases (orthGraph x)).filter fun s => q ∈ s := fun s hs => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
      exact Finset.mem_filter.2 ⟨(mem_free.1 h1).1, h2⟩
    unfold CommonMate.share
    split_ifs with h1
    · obtain ⟨y, ⟨a, s, hs, qs, ys⟩, b⟩ := h1
      have hn : s ∉ (free (orthGraph x) o).filter fun s => q ∈ s := fun h => (mem_free.1 (Finset.mem_filter.1 h).1).2 y ys b
      have := Finset.card_le_card (Finset.insert_subset (Finset.mem_filter.2 ⟨hs, qs⟩) sub)
      rwa [Finset.card_insert_of_notMem hn] at this
    · exact Finset.card_le_card sub
  -- the other untouched bases
  have s3 : ((free (orthGraph x) o).filter fun s => q ∉ s) ⊆ triples x (x o) (x q) ∪ pairs x (x q) (x o) := fun s hs => by
    obtain ⟨h1, qs⟩ := Finset.mem_filter.1 hs
    obtain ⟨b, un⟩ := mem_free.1 h1
    have os : o ∉ s := fun os => by
      obtain ⟨c, hc, n, -⟩ := third b o o
      exact un c hc ((mem_bases.1 b).1 o os c hc n.symm)
    have A : ∀ v ∈ s, Active x (x o) v := fun v hv =>
      ⟨fun h => un v hv ⟨by rintro rfl; exact os hv, ip0 h⟩, hx.not_parallel o v (by rintro rfl; exact os hv)⟩
    have nq : ∀ v ∈ s, ∀ r : ℝ, x v ≠ r • x q := fun v hv => hx.not_parallel q v (by rintro rfl; exact qs hv)
    by_cases h : ∃ l ∈ s, ⟪x l, x q⟫_ℝ = 0
    · obtain ⟨l, ls, hl⟩ := h
      refine Finset.mem_union_right _ (mem_pairs.2 ⟨b, l, ls, mem_leaves.2 ⟨hl, (A l ls).1⟩, fun v hv => ?_⟩)
      obtain ⟨n, vs⟩ := Finset.mem_erase.1 hv
      exact mem_off.2 ⟨⟨fun h => n (one_perp hx S.Y0 b nq vs ls h hl), nq v vs⟩, A v vs⟩
    · push Not at h
      exact Finset.mem_union_left _ (mem_triples.2 ⟨b, fun v hv => mem_off.2 ⟨A v hv, h v hv, nq v hv⟩⟩)
  have s4 := (Finset.card_le_card s3).trans (Finset.card_union_le _ _)
  have s5 := Finset.card_filter_add_card_filter_not (s := free (orthGraph x) o) (fun s => q ∈ s)
  omega

/-! ### Adjoining a direction -/

/-- **"This preserves uncolourability."**  A family with one more direction `X`, if it is absent. -/
theorem adjoin (hx : IsKS x) (hX : X ≠ 0) : ∃ (W : Type) (_ : Fintype W) (y : W → E) (i : V ↪ W) (o : W), IsKS y ∧ (∀ v, y (i v) = x v) ∧
    (∃ r : ℝ, r ≠ 0 ∧ y o = r • X) ∧ ∀ w, w = o ∨ ∃ v, i v = w := by
  by_cases h : ∃ v, ∃ r : ℝ, x v = r • X
  · obtain ⟨v, r, e⟩ := h
    exact ⟨V, inferInstance, x, Function.Embedding.refl V, v, hx, fun _ => rfl, ⟨r, by rintro rfl; exact hx.ne_zero v (by rw [e, zero_smul]), e⟩,
      fun w => Or.inr ⟨w, rfl⟩⟩
  · push Not at h
    have hr := FiveMoreRays.more_rays (y := x) ⟨hx.ne_zero, hx.not_parallel⟩ hX fun j ⟨r, e⟩ => h j r e
    refine ⟨Option V, inferInstance, FiveMoreRays.more x X, Function.Embedding.some, none, ⟨hr.ne_zero, hr.not_parallel, fun c hc => ?_⟩, fun _ => rfl,
      ⟨1, one_ne_zero, (one_smul _ _).symm⟩, fun w => ?_⟩
    · obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := hx.uncolourable (some ⁻¹' c) fun v hv w hw n => hc _ hv _ hw fun e => n (Option.some.inj e)
      exact ⟨some u, some v, some w, fun e => uv (Option.some.inj e), fun e => uw (Option.some.inj e), fun e => vw (Option.some.inj e), o1, o2, o3, n1, n2, n3⟩
    · cases w with
      | none => exact Or.inl rfl
      | some v => exact Or.inr ⟨v, rfl⟩

lemma scale0 {a X X' : E} {r : ℝ} (hr : r ≠ 0) (e : X' = r • X) : ⟪a, X'⟫_ℝ = 0 ↔ ⟪a, X⟫_ℝ = 0 := by
  rw [e, real_inner_smul_right, mul_eq_zero]; exact or_iff_right hr

lemma scale_par {a X X' : E} {r : ℝ} (hr : r ≠ 0) (e : X' = r • X) : (∀ t : ℝ, a ≠ t • X') ↔ ∀ t : ℝ, a ≠ t • X := by
  refine ⟨fun h t => ?_, fun h t => ?_⟩
  · have := h (t * r⁻¹)
    rwa [e, smul_smul, mul_assoc, inv_mul_cancel₀ hr, mul_one] at this
  · rw [e, smul_smul]; exact h _

/-- Every member of `F` or of a leaf set is an old ray: the counts do not change ("this preserves all counts above"). -/
theorem transfer {W : Type} [Fintype W] {y : W → E} {X' Y' : E} {r t : ℝ} (hr : r ≠ 0) (ht : t ≠ 0) (eX : X' = r • X) (eY : Y' = t • Y) (i : V ↪ W)
    (hi : ∀ v, y (i v) = x v) (hC : ⟪X, Y⟫_ℝ ≠ 0) (hW : ∀ w, (∃ a : ℝ, y w = a • X) ∨ (∃ a : ℝ, y w = a • Y) ∨ ∃ v, i v = w) :
    (triples y X' Y').card ≤ (triples x X Y).card ∧ (pairs y Y' X').card ≤ (pairs x Y X).card ∧ (delta y X' Y' ≤ delta x X Y ∨ ∃ w, y w = 0) := by
  have oi : ∀ v, i v ∈ off y X' Y' ↔ v ∈ off x X Y := fun v => by
    simp only [mem_off, Active, hi, ne_eq, scale0 hr eX, scale0 ht eY]
    rw [← ne_eq, ← ne_eq]
    exact and_congr (and_congr_right' (scale_par hr eX)) (and_congr_right' (scale_par ht eY))
  have li : ∀ v, i v ∈ leaves y Y' X' ↔ v ∈ leaves x Y X := fun v => by simp only [mem_leaves, hi, ne_eq, scale0 hr eX, scale0 ht eY]
  have old : ∀ w, w ∈ off y X' Y' → ∃ v, i v = w := fun w hw => by
    obtain ⟨⟨-, h1⟩, -, h2⟩ := mem_off.1 hw
    rcases hW w with ⟨a, h⟩ | ⟨a, h⟩ | h
    exacts [absurd h ((scale_par hr eX).1 h1 a), absurd h ((scale_par ht eY).1 h2 a), h]
  have old' : ∀ w, w ∈ leaves y Y' X' → ∃ v, i v = w := fun w hw => by
    obtain ⟨h1, h2⟩ := mem_leaves.1 hw
    rw [scale0 ht eY] at h1
    rw [ne_eq, scale0 hr eX] at h2
    have w0 : y w ≠ 0 := fun h => h2 (by rw [h, inner_zero_left])
    rcases hW w with ⟨a, h⟩ | ⟨a, h⟩ | h
    · rw [h, real_inner_smul_left] at h1
      rcases mul_eq_zero.1 h1 with o | o
      exacts [absurd (by rw [h, o, zero_smul]) w0, absurd o hC]
    · rw [h, real_inner_smul_left] at h1
      rcases mul_eq_zero.1 h1 with o | o
      · exact absurd (by rw [h, o, zero_smul]) w0
      · exact absurd (by rw [h, inner_self_eq_zero.1 o, smul_zero]) w0
    · exact h
  have base : ∀ s : Finset W, s ∈ bases (orthGraph y) → (∀ w ∈ s, ∃ v, i v = w) → ∃ s' ∈ bases (orthGraph x), s'.map i = s := fun s hs h => by
    have e : (Finset.univ.filter fun v => i v ∈ s).map i = s := by
      ext w; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun hw => by obtain ⟨v, rfl⟩ := h w hw; exact ⟨v, hw, rfl⟩⟩
    refine ⟨_, mem_bases.2 ⟨fun v hv w hw n => ⟨n, ?_⟩, by rw [← Finset.card_map i, e]; exact (mem_bases.1 hs).2⟩, e⟩
    have := base_perp hs (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hw).2 (fun e => n (i.injective e))
    rwa [hi, hi] at this
  have inj : Function.Injective fun s : Finset V => s.map i := Finset.map_injective i
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.card_image_of_injective _ inj]
    refine Finset.card_le_card fun s hs => ?_
    obtain ⟨b, sub⟩ := mem_triples.1 hs
    obtain ⟨s', b', rfl⟩ := base s b fun w hw => old w (sub hw)
    exact Finset.mem_image.2 ⟨s', mem_triples.2 ⟨b', fun v hv => (oi v).1 (sub (Finset.mem_map_of_mem i hv))⟩, rfl⟩
  · rw [← Finset.card_image_of_injective _ inj]
    refine Finset.card_le_card fun s hs => ?_
    obtain ⟨b, l, ls, hl, sub⟩ := mem_pairs.1 hs
    rw [off_symm] at sub
    obtain ⟨s', b', rfl⟩ := base s b fun w hw => by
      by_cases e : w = l
      · rw [e]; exact old' l hl
      · exact old w (sub (Finset.mem_erase.2 ⟨e, hw⟩))
    obtain ⟨l', hl', rfl⟩ := Finset.mem_map.1 ls
    refine Finset.mem_image.2 ⟨s', mem_pairs.2 ⟨b', l', hl', (li l').1 hl, fun v hv => ?_⟩, rfl⟩
    obtain ⟨n, hv⟩ := Finset.mem_erase.1 hv
    rw [off_symm]
    exact (oi v).1 (sub (Finset.mem_erase.2 ⟨fun e => n (i.injective e), Finset.mem_map_of_mem i hv⟩))
  · by_cases h0 : ∃ w, y w = 0
    · exact Or.inr h0
    left
    unfold delta
    split_ifs with h1 h2 <;> try omega
    exfalso; apply h2
    push Not at h0
    obtain ⟨h, A, a, b, c, d⟩ := h1
    rw [scale0 hr eX] at a c
    rw [scale0 ht eY] at b
    have oldX : ∀ w, ⟪y w, X⟫_ℝ = 0 → (⟪y w, Y⟫_ℝ = 0 ∨ ⟪y w, y h⟫_ℝ = 0) → ∃ v, i v = w := fun w w1 w2 => by
      rcases hW w with ⟨a', e⟩ | ⟨a', e⟩ | e
      · rw [e, real_inner_smul_left] at w1
        rcases mul_eq_zero.1 w1 with o | o
        · exact absurd (by rw [e, o, zero_smul]) (h0 w)
        · exact absurd (by rw [e, inner_self_eq_zero.1 o, smul_zero]) (h0 w)
      · rw [e, real_inner_smul_left] at w1
        rcases mul_eq_zero.1 w1 with o | o
        exacts [absurd (by rw [e, o, zero_smul]) (h0 w), absurd (ip0 o) hC]
      · exact e
    obtain ⟨h', rfl⟩ := oldX h a (Or.inl b)
    obtain ⟨A', rfl⟩ := oldX A c (Or.inr d)
    rw [hi] at a b c d
    rw [hi] at d
    exact ⟨h', A', a, b, c, d⟩

/-- **Inequality (2)**: `t + b ≥ 4 - δ` for every uncolourable family and every two nonorthogonal directions, present or absent. -/
theorem two (hx : IsKS x) (S : Dirs x X Y) : 4 ≤ (triples x X Y).card + (pairs x Y X).card + delta x X Y := by
  obtain ⟨W, _, y, i, q, hy, hi, ⟨t, t0, et⟩, hW⟩ := adjoin hx S.Y0
  obtain ⟨Z, _, z, j, o, hz, hj, ⟨r, r0, er⟩, hZ⟩ := adjoin hy S.X0
  have eq : z (j q) = t • Y := by rw [hj, et]
  have S' : Dirs z (z o) (z (j q)) := by
    refine ⟨⟨hz.ne_zero, hz.not_parallel⟩, ?_, fun a h => ?_⟩
    · rw [er, eq, real_inner_smul_left, real_inner_smul_right]
      exact mul_ne_zero r0 (mul_ne_zero t0 S.C)
    · rw [eq, er, smul_smul] at h
      exact S.ne (t⁻¹ * (a * r)) (by rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ t0, one_smul])
  have h1 := two_present S' (ks_cannotBeZero hz o).2
  obtain ⟨h2, h3, h4⟩ := transfer (x := x) (X := X) (Y := Y) (y := z) r0 t0 er eq (i.trans j) (fun v => by
    show z (j (i v)) = x v; rw [hj, hi]) S.C fun w => by
      rcases hZ w with rfl | ⟨w, rfl⟩
      · exact Or.inl ⟨r, er⟩
      rcases hW w with rfl | ⟨v, rfl⟩
      · exact Or.inr (Or.inl ⟨t, eq⟩)
      · exact Or.inr (Or.inr ⟨v, rfl⟩)
  have h4 := h4.resolve_right fun ⟨w, h⟩ => hz.ne_zero w h
  omega

end OutsideTwoPlanes
