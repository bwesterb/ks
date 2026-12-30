import ThreeExtraEnds.Statement
import ThreeExtraEnds.OneRay
import TwoExtraEnds.Main

/-!
# From lists of bases to graphs

`avoid`: two rays can be avoided by at most seven bases (from math-model 025b, by prescribing a ray orthogonal to both).
`two_of`: the situation `Two` for the graph of right angles, from "all extra ends are `(h, p)` or `(g, q)`".
`oneRay : OneRay` (math-model 041g): no hypothesis is left open.
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree TwoExtraEnds
open scoped InnerProductSpace

namespace ThreeExtraEnds

/-- A nonzero vector orthogonal to two given ones. -/
theorem exists_orth (a b : E) : ∃ n : E, n ≠ 0 ∧ ⟪n, a⟫_ℝ = 0 ∧ ⟪n, b⟫_ℝ = 0 := by
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set E)) ≤ 2 := by
    have := finrank_span_finset_le_card (R := ℝ) ({a, b} : Finset E)
    rw [Finset.coe_pair] at this
    exact this.trans Finset.card_le_two
  have h2 := (Submodule.span ℝ ({a, b} : Set E)).finrank_add_finrank_orthogonal
  have h3 : Module.finrank ℝ E = 3 := by simp
  have h4 : (Submodule.span ℝ ({a, b} : Set E))ᗮ ≠ ⊥ := fun e => by
    rw [e, finrank_bot] at h2; omega
  obtain ⟨n, hn, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h4
  rw [Submodule.mem_orthogonal'] at hn
  exact ⟨n, h0, hn a (Submodule.subset_span (by simp)), hn b (Submodule.subset_span (by simp))⟩

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- **Two rays avoided by at most seven bases.** -/
theorem avoid (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (p q : V) : ∀ F ⊆ T, F.card ≤ 7 →
    ∃ c : Set V, Ind (orthGraph x) c ∧ p ∉ c ∧ q ∉ c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c := fun F hF h7 => by
  obtain ⟨n, h0, hp, hq⟩ := exists_orth (x p) (x q)
  by_cases hex : ∃ v, ∃ r : ℝ, x v = r • n
  · obtain ⟨v, r, hr⟩ := hex
    have o : ∀ u, ⟪n, x u⟫_ℝ = 0 → ⟪x v, x u⟫_ℝ = 0 := fun u hu => by rw [hr, inner_smul_left, hu, mul_zero]
    have ne : ∀ u, ⟪n, x u⟫_ℝ = 0 → v ≠ u := fun u hu e => by
      subst e; exact hx.ne_zero v (inner_self_eq_zero.1 (o v hu))
    obtain ⟨c, hc, hvc, hm⟩ := fixed hx hT (F.filter fun t => v ∉ t) ((Finset.filter_subset _ _).trans hF) v
      (fun t ht => (Finset.mem_filter.1 ht).2) ((Finset.card_filter_le _ _).trans h7)
    refine ⟨c, hc, fun h => hc v hvc p h ⟨ne p hp, o p hp⟩, fun h => hc v hvc q h ⟨ne q hq, o q hq⟩, fun t ht => ?_⟩
    by_cases hv : v ∈ t
    · exact ⟨v, hv, hvc⟩
    · exact hm t (Finset.mem_filter.2 ⟨ht, hv⟩)
  · push Not at hex
    let y : Option V → E := fun o => o.elim n x
    have hy : IsRays y := ⟨fun o => by cases o with
        | none => exact h0
        | some v => exact hx.ne_zero v, fun a b hab r => by
      cases a with
      | none => cases b with
        | none => exact absurd rfl hab
        | some b => exact hex b r
      | some a => cases b with
        | some b => exact hx.not_parallel a b (fun e => hab (by rw [e])) r
        | none =>
          intro e
          change n = r • x a at e
          have hr : r ≠ 0 := fun h => h0 (by rw [e, h, zero_smul])
          exact hex a r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ hr, one_smul])⟩
    have hnot : ¬Forces y (F.image fun t => t.map Function.Embedding.some : Finset (Finset (Option V))) none := fun h => by
      have := SevenCaps.basePrice_eight y none _ hy (fun t ht => ?_) h
      · have := this.trans Finset.card_image_le; omega
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
        refine ⟨⟨fun a' ha' b' hb' hab => ?_, by rw [Finset.card_map]; exact (hT s (hF hs)).2⟩, by simp⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha')
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb')
        exact ⟨hab, ((hT s (hF hs)).1 ha hb fun e => hab (by rw [e])).2⟩
    unfold Forces at hnot
    push Not at hnot
    obtain ⟨c, hc, hnc, hm⟩ := hnot
    refine ⟨{v | some v ∈ c}, fun a ha b hb e => hc _ ha _ hb (fun h => e.1 (Option.some.inj h)) e.2, fun h => hc _ hnc _ h (by simp) hp,
      fun h => hc _ hnc _ h (by simp) hq, fun t ht => ?_⟩
    obtain ⟨a, ha, hac⟩ := hm _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨t, ht, rfl⟩))
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨b, hb, hac⟩

/-- A ray in three bases has three different extra ends. -/
theorem three_of_triple (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) {A B C : Finset V} (hA : A ∈ T) (hB : B ∈ T) (hC : C ∈ T) {v : V}
    (h1 : v ∈ A) (h2 : v ∈ B) (h3 : v ∈ C) (n1 : A ≠ B) (n2 : A ≠ C) (n3 : B ≠ C) :
    ∃ w₁ w₂ w₃, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧ IsEnd x T v w₁ ∧ IsEnd x T v w₂ ∧ IsEnd x T v w₃ := by
  obtain ⟨w₁, a1, w₂, a2, n, a3, a4, a5, a6⟩ := two_mates hT hC h3
  obtain ⟨w₃, b1, -, -, -, b3, -, b5, -⟩ := two_mates hT hA h1
  have c1 := share hx hT hC hA n2.symm a3.symm h3 a1 h1
  have c2 := share hx hT hC hA n2.symm a4.symm h3 a2 h1
  exact ⟨w₁, w₂, w₃, n, fun e => c1 (e ▸ b1), fun e => c2 (e ▸ b1),
    ⟨A, hA, B, hB, n1, h1, h2, ⟨C, hC, a1⟩, a5, c1, share hx hT hC hB n3.symm a3.symm h3 a1 h2⟩,
    ⟨A, hA, B, hB, n1, h1, h2, ⟨C, hC, a2⟩, a6, c2, share hx hT hC hB n3.symm a4.symm h3 a2 h2⟩,
    ⟨B, hB, C, hC, n3, h2, h3, ⟨A, hA, b1⟩, b5, share hx hT hA hB n1 b3.symm h1 b1 h2, share hx hT hA hC n2 b3.symm h1 b1 h3⟩⟩

theorem flat_of (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) {e₁ e₂ : V × V} (hends : ∀ v w, IsEnd x T v w → (v, w) = e₁ ∨ (v, w) = e₂) :
    ∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T, ∀ v, v ∈ A → v ∈ B → v ∈ C → A = B ∨ A = C ∨ B = C := fun A hA B hB C hC v h1 h2 h3 => by
  by_contra! hcon
  obtain ⟨w₁, w₂, w₃, n1, n2, n3, i1, i2, i3⟩ := three_of_triple hx hT hA hB hC h1 h2 h3 hcon.1 hcon.2.1 hcon.2.2
  have inj : ∀ {a b : V}, (v, a) = (v, b) → a = b := fun e => (Prod.mk.inj e).2
  rcases hends _ _ i1 with a | a <;> rcases hends _ _ i2 with b | b <;> rcases hends _ _ i3 with c | c <;>
    first
      | exact n1 (inj (a.trans b.symm))
      | exact n2 (inj (a.trans c.symm))
      | exact n3 (inj (b.trans c.symm))

/-- The far ray of an extra end is in no base through the near one. -/
theorem away_of (htwo : ∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T, ∀ v, v ∈ A → v ∈ B → v ∈ C → A = B ∨ A = C ∨ B = C) {h p : V} (e : IsEnd x T h p) :
    ∀ A ∈ T, h ∈ A → p ∉ A := fun A hA hh => by
  obtain ⟨A₀, hA0, B₀, hB0, n0, k1, k2, -, -, z1, z2⟩ := e
  rcases htwo A₀ hA0 B₀ hB0 A hA h k1 k2 hh with e | e | e
  · exact absurd e n0
  · exact e ▸ z1
  · exact e ▸ z2

theorem end_adj {h p : V} (e : IsEnd x T h p) : (orthGraph x).Adj h p := by
  obtain ⟨A₀, hA0, B₀, hB0, n0, k1, k2, -, o, z1, z2⟩ := e
  exact ⟨fun e => z1 (e ▸ k1), o⟩

/-- An extra end between two shared rays is one in both directions. -/
theorem end_symm (htwo : ∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T, ∀ v, v ∈ A → v ∈ B → v ∈ C → A = B ∨ A = C ∨ B = C) {h p : V} (e : IsEnd x T h p)
    (hp : Shared T p) : IsEnd x T p h := by
  have away := away_of htwo e
  obtain ⟨A, hA, B, hB, n, h1, h2⟩ := hp
  obtain ⟨A₀, hA0, B₀, hB0, n0, k1, k2, -, o, z1, z2⟩ := e
  exact ⟨A, hA, B, hB, n, h1, h2, ⟨A₀, hA0, k1⟩, by rw [real_inner_comm]; exact o, fun e => away A hA e h1, fun e => away B hB e h2⟩

/-- **The situation `Two`**, from the list. -/
theorem two_of (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (hn : (Partial.raysOf T).card ≤ 30) {h g p q : V}
    (hends : ∀ v w, IsEnd x T v w → (v, w) = (h, p) ∨ (v, w) = (g, q)) (e1 : IsEnd x T h p) (e2 : IsEnd x T g q) (hp : ¬Shared T p)
    (hq : ¬Shared T q) : Two (orthGraph x) T h g p q := by
  have two := flat_of hx hT hends
  exact
  { square := square hx
    three := fun t ht => (hT t ht).2
    clique := fun t ht a ha b hb n => (hT t ht).1 ha hb n
    two := two
    only := fun A hA B hB n v h1 h2 C hC w hw e => by
      by_contra! hcon
      rcases hends v w ⟨A, hA, B, hB, n, h1, h2, ⟨C, hC, hw⟩, e.2, hcon.1, hcon.2.1⟩ with h3 | h3
      · exact hcon.2.2.1 (Prod.mk.inj h3).1 (Prod.mk.inj h3).2
      · exact hcon.2.2.2 (Prod.mk.inj h3).1 (Prod.mk.inj h3).2
    away_h := away_of two e1
    away_g := away_of two e2
    priv_p := hp
    priv_q := hq
    adj_h := end_adj e1
    adj_g := end_adj e2
    ten := fun F hF h10 => by
      obtain ⟨c, hc, h⟩ := TenRequired.colourPrice x F hx (fun t ht => hT t (hF ht)) (by omega)
      exact colourable_of hc h
    fixed := fixed hx hT
    avoid := avoid hx hT
    card := by unfold Partial.raysOf at hn; convert hn }

theorem not_colourable (hu : SevenCaps.Uncolourable x T) : ¬Colourable (orthGraph x) T := fun ⟨c, h1, h2⟩ => by
  obtain ⟨t, ht, h3⟩ := hu c fun a ha b hb hab e => h1 a ha b hb ⟨hab, e⟩
  obtain ⟨a, ha, hac⟩ := h2 t ht
  exact h3 a ha hac

/-- **Math-model 041g.** -/
theorem oneRay : OneRay := fun {V} x T hx hT hn hu h p q => by
  by_contra! hcon
  have hends : ∀ v w, IsEnd x T v w → (v, w) = (h, p) ∨ (v, w) = (h, q) := fun v w e => by
    by_cases a : (v, w) = (h, p)
    · exact Or.inl a
    · exact Or.inr (hcon v w e a)
  obtain ⟨v, w, v', w', n, e, e'⟩ := twoEnds x T hx hT hn hu
  obtain ⟨e1, e2, npq⟩ : IsEnd x T h p ∧ IsEnd x T h q ∧ p ≠ q := by
    rcases hends _ _ e with a | a <;> rcases hends _ _ e' with b | b
    · exact absurd (a.trans b.symm) n
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj a
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj b
      exact ⟨e, e', fun h => n (by rw [h])⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj a
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj b
      exact ⟨e', e, fun h => n (by rw [h])⟩
    · exact absurd (a.trans b.symm) n
  have two := flat_of hx hT hends
  have pr : ∀ p, IsEnd x T h p → ¬Shared T p := fun r e hs => by
    have := end_symm two e hs
    rcases hends _ _ this with a | a <;> exact (end_adj e).1 (Prod.mk.inj a).1.symm
  exact not_colourable hu (one_ray (two_of hx hT hn hends e1 e2 (pr p e1) (pr q e2)))

end ThreeExtraEnds
