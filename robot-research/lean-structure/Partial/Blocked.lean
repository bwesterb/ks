import Cutting.Main
import Partial.Statement

/-!
# Blocked rays: definitions and statements of math-model 012

`F` is a finite list of bases that forces the ray `v` to 0 (`Cutting.Forces`).  `S` is any set of rays with
`v`, no two orthogonal (a *compatible partial selection*).  A base of `F` with no ray in `S` is *left over*.
A ray of a left-over base is *blocked* if it is orthogonal to a member of `S`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace Partial

variable {V : Type}

/-! ### Proofs -/

theorem mem_leftOver {F : Finset (Finset V)} {S : Set V} {t : Finset V} :
    t ∈ leftOver F S ↔ t ∈ F ∧ ∀ a ∈ t, a ∉ S := by simp [leftOver]

theorem mem_untouched {x : V → E} {F : Finset (Finset V)} {v : V} {t : Finset V} :
    t ∈ untouched x F v ↔ t ∈ F ∧ ∀ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0 := by simp [untouched]

theorem mem_raysOf {R : Finset (Finset V)} {a : V} : a ∈ raysOf R ↔ ∃ t ∈ R, a ∈ t := by simp [raysOf]

/-- No assignment on the left-over bases avoids all blocked rays. -/
theorem no_avoiding {x : V → E} {v : V} {F : Finset (Finset V)} {S : Set V} (hf : Forces x F v)
    (hv : v ∈ S) (hS : NoRightAngle x S) {c : Set V} (hc : NoRightAngle x c)
    (ha : ∀ a ∈ c, a ∉ blocked x (leftOver F S) S) : ∃ t ∈ leftOver F S, ∀ a ∈ t, a ∉ c := by
  by_contra hn
  push Not at hn
  have k : ∀ s ∈ S, ∀ a ∈ c ∩ {a | ∃ t ∈ leftOver F S, a ∈ t}, ⟪x s, x a⟫_ℝ ≠ 0 := fun s hs a hac h =>
    ha a hac.1 ⟨hac.2, s, hs, h⟩
  obtain ⟨t, ht, hm⟩ := hf (S ∪ (c ∩ {a | ∃ t ∈ leftOver F S, a ∈ t})) (by
    rintro a (ha | ha) b (hb | hb) hab
    · exact hS a ha b hb hab
    · exact k a ha b hb
    · rw [real_inner_comm]; exact k b hb a ha
    · exact hc a ha.1 b hb.1 hab) (Or.inl hv)
  have hl : t ∈ leftOver F S := mem_leftOver.2 ⟨ht, fun a hat haS => hm a hat (Or.inl haS)⟩
  obtain ⟨a, hat, hac⟩ := hn t hl
  exact hm a hat (Or.inr ⟨hac, t, hl, hat⟩)

/-- A direction `p` (a ray of the system or not) such that every assignment without a ray orthogonal to `p`
misses a base of `R`: `R` has at least `r - 1` rays. -/
theorem direction_price {r : ℕ} (hr : RayPrice r) {x : V → E} (hx : IsRays x) {R : Finset (Finset V)}
    (hR : ∀ t ∈ R, IsBase x t) {p : E} (hp : p ≠ 0)
    (h : ∀ c, NoRightAngle x c → (∀ a ∈ c, ⟪p, x a⟫_ℝ ≠ 0) → ∃ t ∈ R, ∀ a ∈ t, a ∉ c) :
    r ≤ (raysOf R).card + 1 := by
  classical
  -- general transfer: `y` on a finite type, `q` the vertex of `p`, `e` the other rays
  have main : ∀ (W : Type) (_ : Fintype W) (y : W → E) (q : W) (e : ∀ a ∈ raysOf R, W), IsRays y →
      (∀ a ha, y (e a ha) = x a) → (∃ s : ℝ, s ≠ 0 ∧ y q = s • p) → r ≤ Fintype.card W := by
    intro W _ y q e hy he ⟨s, hs, hq⟩
    have := hr y q Finset.univ hy (Finset.mem_univ _) ?_
    · simpa using this
    intro c hc hqc
    obtain ⟨t, ht, hm⟩ := h {a | ∃ ha : a ∈ raysOf R, e a ha ∈ c} (by
      rintro a ⟨ha, hac⟩ b ⟨hb, hbc⟩ hab
      rw [← he a ha, ← he b hb]
      refine hc.noRightAngle _ hac _ hbc fun i => hx.not_parallel a b hab 1 ?_
      rw [one_smul, ← he a ha, ← he b hb, i]) (by
      rintro a ⟨ha, hac⟩ h0
      by_cases i : q = e a ha
      · have : s • p = x a := by rw [← hq, i, he]
        rw [← this, inner_smul_right, real_inner_self_eq_norm_sq] at h0
        exact mul_ne_zero hs (pow_ne_zero 2 (norm_ne_zero_iff.2 hp)) h0
      · refine hc.noRightAngle q hqc _ hac i ?_
        rw [hq, he, inner_smul_left, h0, mul_zero])
    have mem : ∀ a ∈ t, a ∈ raysOf R := fun a ha => mem_raysOf.2 ⟨t, ht, ha⟩
    obtain ⟨a, b, d, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 (hR t ht)
    have A : a ∈ ({a, b, d} : Finset V) := by simp
    have B : b ∈ ({a, b, d} : Finset V) := by simp
    have D : d ∈ ({a, b, d} : Finset V) := by simp
    have adj : ∀ {a b : V} (ha hb), (orthGraph x).Adj a b → (orthGraph y).Adj (e a ha) (e b hb) := by
      intro a b ha hb hab
      refine ⟨fun i => hx.not_parallel a b hab.1 1 ?_, ?_⟩
      · rw [one_smul, ← he a ha, ← he b hb, i]
      · show ⟪y (e a ha), y (e b hb)⟫_ℝ = 0
        rw [he, he]; exact hab.2
    have T : IsBase y {e a (mem a A), e b (mem b B), e d (mem d D)} :=
      SimpleGraph.is3Clique_iff.2 ⟨_, _, _, adj _ _ h1, adj _ _ h2, adj _ _ h3, rfl⟩
    obtain ⟨w, ⟨hw, hwc⟩, -⟩ := hc.base _ T fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hm a A ⟨_, hwc⟩
    · exact hm b B ⟨_, hwc⟩
    · exact hm d D ⟨_, hwc⟩
  by_cases hpar : ∃ a ∈ raysOf R, ∃ s : ℝ, x a = s • p
  · obtain ⟨a, ha, s, hs⟩ := hpar
    have := main {a // a ∈ raysOf R} inferInstance (fun a => x a.1) ⟨a, ha⟩ (fun a ha => ⟨a, ha⟩)
      ⟨fun _ => hx.ne_zero _, fun a b hab => hx.not_parallel _ _ fun i => hab (Subtype.ext i)⟩
      (fun _ _ => rfl) ⟨s, by rintro rfl; exact hx.ne_zero a (by rw [hs, zero_smul]), hs⟩
    simp only [Fintype.card_coe] at this
    omega
  · push Not at hpar
    have := main (Option {a // a ∈ raysOf R}) inferInstance (fun a => a.elim p fun a => x a.1) none
      (fun a ha => some ⟨a, ha⟩)
      ⟨fun a => by cases a with
        | none => exact hp
        | some a => exact hx.ne_zero _,
       fun a b hab s => by
        cases a with
        | none => cases b with
          | none => exact absurd rfl hab
          | some b => exact hpar b.1 b.2 s
        | some a => cases b with
          | none =>
            intro (i : p = s • x a.1)
            have hs : s ≠ 0 := by rintro rfl; exact hp (by rw [i, zero_smul])
            exact hpar a.1 a.2 s⁻¹ (by rw [i, smul_smul, inv_mul_cancel₀ hs, one_smul])
          | some b => exact hx.not_parallel _ _ (fun i => hab (congrArg some (Subtype.ext i))) s⟩
      (fun _ _ => rfl) ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    simpa using this

theorem card_raysOf_le {x : V → E} {R : Finset (Finset V)} (hR : ∀ t ∈ R, IsBase x t) :
    (raysOf R).card ≤ 3 * R.card := by
  classical
  rw [mul_comm]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun t ht => (hR t ht).card_eq.le

/-- Blocked rays in a plane: the left-over bases have at least `r - 1` rays. -/
theorem planar_price {r : ℕ} (hr : RayPrice r) {x : V → E} (hx : IsRays x) {v : V}
    {F : Finset (Finset V)} {S : Set V} (hF : ∀ t ∈ F, IsBase x t) (hf : Forces x F v) (hv : v ∈ S)
    (hS : NoRightAngle x S) {p : E} (hp : p ≠ 0)
    (h : ∀ z ∈ blocked x (leftOver F S) S, ⟪p, x z⟫_ℝ = 0) : r ≤ (raysOf (leftOver F S)).card + 1 :=
  direction_price hr hx (fun t ht => hF t (mem_leftOver.1 ht).1) hp fun _ hc hca =>
    no_avoiding hf hv hS hc fun a ha hb => hca a ha (h a hb)

/-- A set of vectors of ℝ³ lies in a plane or contains three independent vectors. -/
theorem plane_or_three (x : V → E) (Z : Set V) : (∃ p : E, p ≠ 0 ∧ ∀ z ∈ Z, ⟪p, x z⟫_ℝ = 0) ∨
    ∃ z : Fin 3 → V, (∀ i, z i ∈ Z) ∧ LinearIndependent ℝ fun i => x (z i) := by
  by_cases h : Submodule.span ℝ (x '' Z) = ⊤
  · right
    obtain ⟨f, hf, -, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (x '' Z)
    have h3 : Module.finrank ℝ (Submodule.span ℝ (x '' Z)) = 3 := by
      rw [h, finrank_top, finrank_euclideanSpace, Fintype.card_fin]
    choose z hz e using hf
    refine ⟨fun i => z (Fin.cast h3.symm i), fun i => hz _, ?_⟩
    simp only [e]
    exact hi.comp _ (Fin.cast_injective h3.symm)
  · left
    have : (Submodule.span ℝ (x '' Z))ᗮ ≠ ⊥ := fun h' => h (Submodule.orthogonal_eq_bot_iff.1 h')
    obtain ⟨p, hp, p0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    exact ⟨p, p0, fun z hz => by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 hp _ (Submodule.subset_span ⟨z, hz, rfl⟩)⟩

theorem threeBlocked : ThreeBlocked := by
  intro r k hr hk V x v F S hx hF hf hv hS hc
  refine (plane_or_three x _).resolve_left ?_
  rintro ⟨p, hp, h⟩
  have := planar_price hr hx hF hf hv hS hp h
  have := card_raysOf_le (x := x) (R := leftOver F S) fun t ht => hF t (mem_leftOver.1 ht).1
  omega

theorem threeHit : ThreeHit := by
  classical
  intro hr V x v F S hx hF hf h9 hv hS h3
  refine threeBlocked (k := 6) hr (by norm_num) x v F S hx hF hf hv hS ?_
  have : leftOver F S ⊆ F := fun t ht => (mem_leftOver.1 ht).1
  have k := Finset.card_sdiff_add_card_eq_card this
  omega

/-- If everything blocked is one ray `z`, another ray `y` of a base through `z` is forced to 0. -/
theorem single_blocked {x : V → E} {v : V} {F : Finset (Finset V)} {S : Set V} (hf : Forces x F v)
    (hv : v ∈ S) (hS : NoRightAngle x S) {z y : V} (h : ∀ a ∈ blocked x (leftOver F S) S, a = z)
    (hyz : y ≠ z) (ho : ⟪x y, x z⟫_ℝ = 0) : Forces x (leftOver F S) y := fun c hc hy =>
  no_avoiding hf hv hS hc fun a ha hb => hc y hy a ha (by rw [h a hb]; exact hyz) (by rw [h a hb]; exact ho)

/-- Nothing blocked: the left-over bases have no colouring. -/
theorem none_blocked {k : ℕ} (hk : ColourPrice k) {x : V → E} (hx : IsRays x) {v : V}
    {F : Finset (Finset V)} {S : Set V} (hF : ∀ t ∈ F, IsBase x t) (hf : Forces x F v) (hv : v ∈ S)
    (hS : NoRightAngle x S) (h : ∀ a, a ∉ blocked x (leftOver F S) S) : k ≤ (leftOver F S).card := by
  by_contra hlt
  obtain ⟨c, hc, hm⟩ := hk x _ hx (fun t ht => hF t (mem_leftOver.1 ht).1) (not_le.1 hlt)
  obtain ⟨t, ht, hn⟩ := no_avoiding hf hv hS hc fun a _ => h a
  obtain ⟨a, ha, hac⟩ := hm t ht
  exact hn a ha hac

theorem leftOver_subset {x : V → E} {F : Finset (Finset V)} {v : V} {S : Set V}
    (hS : IsSelection x F v S) : leftOver F S ⊆ untouched x F v := fun t ht => by
  rw [mem_leftOver] at ht
  refine mem_untouched.2 ⟨ht.1, fun a ha h0 => ?_⟩
  obtain ⟨b, hb, hbS⟩ := hS.hits t ht.1 ⟨a, ha, h0⟩
  exact ht.2 b hb hbS

theorem blocked_mono {x : V → E} {R R' : Finset (Finset V)} {S : Set V} (h : R ⊆ R') :
    blocked x R S ⊆ blocked x R' S := fun _ ⟨⟨t, ht, hz⟩, hs⟩ => ⟨⟨t, h ht, hz⟩, hs⟩

theorem list012 (h10 : ColourPrice 10) : List012 := by
  intro hr V x v F S hx hF hf hS U
  have h7 : BasePrice 7 := price_of_rays hr
  have hsub := leftOver_subset hS
  have hcard : (leftOver F S).card ≤ U.card := Finset.card_le_card hsub
  have hb := blocked_mono (x := x) (S := S) hsub
  have hLO : ∀ t ∈ leftOver F S, IsBase x t := fun t ht => hF t (mem_leftOver.1 ht).1
  have hU : ∀ t ∈ U, IsBase x t := fun t ht => hF t (mem_untouched.1 ht).1
  -- the only blocked ray
  have only : ∀ z, (∀ a ∈ blocked x U S, a = z) → ∀ t ∈ U, z ∈ t → ∀ y ∈ t, y ≠ z →
      Forces x {s | s ∈ U ∧ y ∉ s} y ∧ 7 ≤ {s | s ∈ U ∧ y ∉ s}.ncard := by
    classical
    intro z hz t ht hzt y hy hyz
    have f1 := single_blocked hf hS.mem hS.noRightAngle (fun a ha => hz a (hb ha)) hyz
      (base_orth (hU t ht) hy hzt hyz)
    have f2 : Forces x {s | s ∈ U ∧ y ∉ s} y := (f1.mono (F' := (U : Set (Finset V)))
      (fun s hs => hsub hs)).off
    have e : {s | s ∈ U ∧ y ∉ s} = ((U.filter fun s => y ∉ s : Finset (Finset V)) : Set (Finset V)) := by
      ext s; simp
    refine ⟨f2, ?_⟩
    rw [e] at f2 ⊢
    rw [Set.ncard_coe_finset]
    exact h7 x y _ hx (fun s hs => ⟨hU s (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩) f2
  have some_blocked : U.card ≤ 9 → ∃ z, z ∈ blocked x U S := fun h => by
    by_contra hn
    push Not at hn
    have := none_blocked h10 hx hF hf hS.mem hS.noRightAngle fun a ha => hn a (hb ha)
    omega
  refine ⟨fun h6 => ?_, fun h => ⟨?_, ?_⟩, fun h => ?_, fun h e => ?_⟩
  · obtain ⟨z, hz, hi⟩ := threeBlocked (k := 6) hr (by norm_num) x v F S hx hF hf hS.mem hS.noRightAngle
      (hcard.trans h6)
    refine ⟨⟨z, fun i => hb (hz i), hi⟩, ?_⟩
    obtain ⟨-, s, hs, h0⟩ := hz 0
    have : ∃ i, ⟪x s, x (z i)⟫_ℝ ≠ 0 := by
      by_contra hn
      push Not at hn
      have hspan : Submodule.span ℝ (Set.range fun i => x (z i)) = ⊤ :=
        hi.span_eq_top_of_card_eq_finrank (by simp)
      have : x s ∈ (Submodule.span ℝ (Set.range fun i => x (z i)))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        induction hu using Submodule.span_induction with
        | mem u hu => obtain ⟨i, rfl⟩ := hu; rw [real_inner_comm]; exact hn i
        | zero => simp
        | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
        | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
      rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at this
      exact hx.ne_zero s this
    obtain ⟨i, hi0⟩ := this
    obtain ⟨-, s', hs', h0'⟩ := hz i
    exact ⟨s, hs, s', hs', fun e => hi0 (e ▸ h0'), ⟨_, hb (hz 0), h0⟩, _, hb (hz i), h0'⟩
  · obtain ⟨z, hz⟩ := some_blocked (by omega)
    by_contra hn
    push Not at hn
    have all : ∀ a ∈ blocked x U S, a = z := fun a ha => hn a ha z hz
    obtain ⟨⟨t, ht, hzt⟩, -⟩ := hz
    obtain ⟨y, hy, -, -, hyz, -⟩ := exists_mates (hU t ht) hzt
    have k := (only z all t ht hzt y hy hyz).2
    have : {s | s ∈ U ∧ y ∉ s}.ncard < (U : Set (Finset V)).ncard :=
      Set.ncard_lt_ncard ⟨fun s hs => hs.1, fun hs => (hs ht).2 hy⟩ (Finset.finite_toSet U)
    rw [Set.ncard_coe_finset] at this
    omega
  · rintro ⟨p, hp, hz⟩
    have k := planar_price hr hx hF hf hS.mem hS.noRightAngle hp fun z hz' => hz z (hb hz')
    have : raysOf (leftOver F S) ⊆ raysOf U := fun a ha => by
      obtain ⟨t, ht, hat⟩ := mem_raysOf.1 ha
      exact mem_raysOf.2 ⟨t, hsub ht, hat⟩
    have := Finset.card_le_card this
    omega
  · obtain ⟨z, hz⟩ := some_blocked (by omega)
    exact ⟨z, hz, fun e => only z fun a ha => by rw [e] at ha; exact ha⟩
  · obtain ⟨c, hc, hm⟩ := h10 x F hx hF (by omega)
    obtain ⟨t, ht, hn⟩ := hf (insert v (c ∩ {a | ∃ t ∈ F, a ∈ t})) (by
      have k : ∀ a ∈ c ∩ {a | ∃ t ∈ F, a ∈ t}, ⟪x v, x a⟫_ℝ ≠ 0 := by
        rintro a ⟨-, t, ht, hat⟩
        rw [← e] at ht
        exact (mem_untouched.1 ht).2 a hat
      rintro a (rfl | ha) b (rfl | hb) hab
      · exact absurd rfl hab
      · exact k b hb
      · rw [real_inner_comm]; exact k a ha
      · exact hc a ha.1 b hb.1 hab) (Or.inl rfl)
    obtain ⟨a, ha, hac⟩ := hm t ht
    exact hn a ha (Or.inr ⟨hac, t, ht, ha⟩)

end Partial
