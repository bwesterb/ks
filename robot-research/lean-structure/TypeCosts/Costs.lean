import TypeCosts.Rays
import BowTies.Main

/-!
# Lower bounds and exact identities between costs (057c, section 2)
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace TypeCosts

/-! ### Colourings of a part -/

section Lift
variable {V V' : Type} {x : V → E} {x' : V' → E} {F : Finset (Finset V)} {φ : V → V'}

open Classical in
/-- The list of bases seen in a larger set of rays. -/
noncomputable def lift (φ : V → V') (F : Finset (Finset V)) : Finset (Finset V') := F.image fun t => t.image φ

theorem mem_lift {t : Finset V'} : t ∈ lift φ F ↔ ∃ s ∈ F, ∀ w, w ∈ t ↔ ∃ a ∈ s, φ a = w := by
  classical
  simp only [lift, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, fun w => by simp⟩
  · rintro ⟨s, hs, h⟩; exact ⟨s, hs, by ext w; rw [h w]; simp⟩

theorem card_lift (hφ : Function.Injective φ) : (lift φ F).card = F.card := by
  classical
  exact Finset.card_image_of_injective _ (Finset.image_injective hφ)

theorem adj_lift (hφ : Function.Injective φ) (hx : ∀ a, x' (φ a) = x a) {a b : V} :
    (orthGraph x').Adj (φ a) (φ b) ↔ (orthGraph x).Adj a b := by
  rw [adj_iff, adj_iff, hx, hx, hφ.ne_iff]

theorem base_lift (hφ : Function.Injective φ) (hx : ∀ a, x' (φ a) = x a) (hF : ∀ t ∈ F, IsBase x t) : ∀ t ∈ lift φ F, IsBase x' t := by
  classical
  intro t ht
  obtain ⟨s, hs, h⟩ := mem_lift.1 ht
  refine ⟨fun a ha b hb hab => ?_, ?_⟩
  · obtain ⟨a, ha', rfl⟩ := (h _).1 ha
    obtain ⟨b, hb', rfl⟩ := (h _).1 hb
    exact (adj_lift hφ hx).2 ((hF s hs).isClique ha' hb' fun e => hab (e ▸ rfl))
  · rw [show t = s.image φ by ext w; rw [h w]; simp, Finset.card_image_of_injective _ hφ, (hF s hs).card_eq]

theorem colours_down (hφ : Function.Injective φ) (hx : ∀ a, x' (φ a) = x a) {c : Set V'} (hc : Colours (orthGraph x') (lift φ F) c) :
    Colours (orthGraph x) F (φ ⁻¹' c) := by
  classical
  refine ⟨fun a ha b hb k => hc.indep _ ha _ hb ((adj_lift hφ hx).2 k), fun t ht => ?_⟩
  obtain ⟨w, hw, hwc⟩ := hc.meets (t.image φ) (Finset.mem_image_of_mem _ ht)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
  exact ⟨a, ha, hwc⟩

theorem colours_up (hφ : Function.Injective φ) (hx : ∀ a, x' (φ a) = x a) {c : Set V} (hc : Colours (orthGraph x) F c) :
    Colours (orthGraph x') (lift φ F) (φ '' c) := by
  refine ⟨?_, fun t ht => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ k
    exact hc.indep a ha b hb ((adj_lift hφ hx).1 k)
  · obtain ⟨s, hs, h⟩ := mem_lift.1 ht
    obtain ⟨a, ha, hac⟩ := hc.meets s hs
    exact ⟨φ a, (h _).2 ⟨a, ha, rfl⟩, a, hac, rfl⟩

theorem occurs_lift (hφ : Function.Injective φ) (hx : ∀ a, x' (φ a) = x a) {u v : V} {p q : Bool} :
    Occurs (orthGraph x') (lift φ F) (φ u) (φ v) p q ↔ Occurs (orthGraph x) F u v p q := by
  constructor
  · rintro ⟨c, h1, h2, h3⟩; exact ⟨_, colours_down hφ hx h1, h2, h3⟩
  · rintro ⟨c, h1, h2, h3⟩
    exact ⟨_, colours_up hφ hx h1, by rw [hφ.mem_set_image]; exact h2, by rw [hφ.mem_set_image]; exact h3⟩

end Lift

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {u v : V}

/-- One more ray. -/
def more (x : V → E) (n : E) : Option V → E := fun o => o.elim n x

theorem more_rays (hx : IsRays x) {n : E} (hn : n ≠ 0) (h : ¬∃ v, ∃ r : ℝ, x v = r • n) : IsRays (more x n) := by
  have h' : ∀ v (r : ℝ), n ≠ r • x v := fun v r e => by
    have r0 : r ≠ 0 := by rintro rfl; exact hn (by rw [e, zero_smul])
    exact h ⟨v, r⁻¹, by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul]⟩
  refine ⟨?_, ?_⟩
  · rintro (_ | v)
    · exact hn
    · exact hx.ne_zero v
  · rintro (_ | v) (_ | w) hvw r
    · exact absurd rfl hvw
    · exact fun e => h ⟨w, r, e⟩
    · exact h' v r
    · exact hx.not_parallel v w (fun e => hvw (e ▸ rfl)) r

/-- A ray along `n` can be assumed. -/
theorem exists_with (hx : IsRays x) {n : E} (hn : n ≠ 0) : ∃ (V' : Type) (x' : V' → E) (φ : V → V') (w : V'), Function.Injective φ ∧
    (∀ a, x' (φ a) = x a) ∧ IsRays x' ∧ ∃ r : ℝ, r ≠ 0 ∧ x' w = r • n := by
  by_cases h : ∃ v, ∃ r : ℝ, x v = r • n
  · obtain ⟨v, r, e⟩ := h
    exact ⟨V, x, id, v, Function.injective_id, fun _ => rfl, hx, r, by rintro rfl; exact hx.ne_zero v (by rw [e, zero_smul]), e⟩
  · exact ⟨Option V, more x n, some, none, Option.some_injective _, fun _ => rfl, more_rays hx hn h, 1, one_ne_zero, (one_smul _ _).symm⟩

/-- Two rays have a common perpendicular. -/
theorem exists_normal {u v : E} (hu : u ≠ 0) (h : ∀ r : ℝ, v ≠ r • u) : ∃ p : E, p ≠ 0 ∧ ⟪p, u⟫_ℝ = 0 ∧ ⟪p, v⟫_ℝ = 0 := by
  refine ⟨BowTies.cross u v, fun h0 => ?_, BowTies.cross_orth_left u v, BowTies.cross_orth_right u v⟩
  have e0 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [BowTies.cross] using congrArg (fun z : E => z 0) h0
  have e1 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [BowTies.cross] using congrArg (fun z : E => z 1) h0
  have e2 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [BowTies.cross] using congrArg (fun z : E => z 2) h0
  have : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hu; ext i; fin_cases i
    exacts [hn.1, hn.2.1, hn.2.2]
  rcases this with k | k | k
  · refine h (v 0 / u 0) ?_
    ext i; fin_cases i <;> simp <;> field_simp <;> linarith
  · refine h (v 1 / u 1) ?_
    ext i; fin_cases i <;> simp <;> field_simp <;> linarith
  · refine h (v 2 / u 2) ?_
    ext i; fin_cases i <;> simp <;> field_simp <;> linarith

/-! ### Lower bounds -/

open Classical in
/-- **First bullet**: a ray that is never 1 is missed by at least nine bases. -/
theorem zero_nine (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h : ∀ c, Colours (orthGraph x) F c → u ∉ c) :
    9 + (F.filter fun t => u ∈ t).card ≤ F.card := by
  have h1 := never_one hx hF (u := u) fun ⟨c, hc, hu⟩ => h c hc hu
  have := Finset.card_filter_add_card_filter_not (s := F) fun t => u ∈ t
  omega

open Classical in
/-- **Second bullet**, for any set `S` of rays in the plane at a right angle to `n`, not all 0 in any colouring: at least nine bases
miss the ray along `n`; at least nine bases in all if there is no such ray. -/
theorem forbid_zeros (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {S : Set V} {n : E} (hn : n ≠ 0) (hS : ∀ s ∈ S, ⟪n, x s⟫_ℝ = 0)
    (h : ∀ c, Colours (orthGraph x) F c → ∃ s ∈ S, s ∈ c) :
    (∀ w, ∀ r : ℝ, x w = r • n → 9 + (F.filter fun t => w ∈ t).card ≤ F.card) ∧ 9 ≤ F.card := by
  have h1 : ∀ w, ∀ r : ℝ, x w = r • n → 9 + (F.filter fun t => w ∈ t).card ≤ F.card := fun w r e => zero_nine hx hF fun c hc hw => by
    obtain ⟨s, hs, hsc⟩ := h c hc
    have o : ⟪x w, x s⟫_ℝ = 0 := by rw [e, real_inner_smul_left, hS s hs, mul_zero]
    exact hc.indep w hw s hsc ⟨by rintro rfl; exact hx.ne_zero _ (inner_self_eq_zero.1 o), o⟩
  refine ⟨h1, ?_⟩
  by_cases hw : ∃ v, ∃ r : ℝ, x v = r • n
  · obtain ⟨w, r, e⟩ := hw; have := h1 w r e; omega
  · have := zero_nine (u := none) (more_rays hx hn hw) (base_lift (φ := some) (x := x) (F := F) (Option.some_injective _) (fun _ => rfl) hF)
      fun c hc hw' => by
        obtain ⟨s, hs, hsc⟩ := h _ (colours_down (φ := some) (x := x) (Option.some_injective _) (fun _ => rfl) hc)
        exact hc.indep none hw' (some s) hsc ⟨by simp, hS s hs⟩
    rw [card_lift (Option.some_injective _)] at this
    omega

theorem no_zz (h : ¬Occurs (orthGraph x) F u v false false) {c : Set V} (hc : Colours (orthGraph x) F c) : ∃ s ∈ ({u, v} : Set V), s ∈ c := by
  by_contra hcon
  push Not at hcon
  exact h ⟨c, hc, by simpa using hcon u (by simp), by simpa using hcon v (by simp)⟩

/-- Forbidding 0, 0 takes nine bases. -/
theorem zz_nine (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hne : u ≠ v) (h : ¬Occurs (orthGraph x) F u v false false) : 9 ≤ F.card := by
  obtain ⟨n, h0, h1, h2⟩ := exists_normal (hx.ne_zero u) (hx.not_parallel u v hne)
  refine (forbid_zeros hx hF (S := {u, v}) h0 ?_ fun c hc => no_zz h hc).2
  rintro s (rfl | rfl)
  exacts [h1, h2]

open Classical in
/-- **At least ten if the pair lies in a base of the list**; more exactly nine plus the number of bases through the third ray. -/
theorem zz_ten (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h : ¬Occurs (orthGraph x) F u v false false) {t : Finset V} (ht : t ∈ F)
    {w : V} (h3 : Is3 t w u v) : 9 + (F.filter fun t => w ∈ t).card ≤ F.card ∧ 10 ≤ F.card := by
  have hS : ∀ s ∈ ({u, v} : Set V), ⟪x w, x s⟫_ℝ = 0 := by
    rintro s (rfl | rfl)
    · exact ((hF t ht).isClique h3.m.1 h3.m.2.1 h3.1).2
    · exact ((hF t ht).isClique h3.m.1 h3.m.2.2 h3.2.1).2
  have k := (forbid_zeros hx hF (hx.ne_zero w) hS fun c hc => no_zz h hc).1 w 1 (one_smul _ _).symm
  have : 0 < (F.filter fun t => w ∈ t).card := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, h3.m.1⟩⟩
  exact ⟨k, by omega⟩

open Classical in
/-- **Third bullet**: a ray `u` forced to 1 lies in a base of the list; for every ray `h` at a right angle to it `m ≥ 9 + r(h)`; `m ≥ 10`; at
`m = 10` every ray at a right angle to `u` lies in at most one base. -/
theorem one_ten (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h : ForcesOne (orthGraph x) F u) :
    (∃ t ∈ F, u ∈ t) ∧ (∀ w, (orthGraph x).Adj u w → 9 + (F.filter fun t => w ∈ t).card ≤ F.card) ∧ 10 ≤ F.card ∧
      (F.card = 10 → ∀ w, (orthGraph x).Adj u w → (F.filter fun t => w ∈ t).card ≤ 1) := by
  obtain ⟨⟨c, hc⟩, hall⟩ := h
  have occ : ∃ t ∈ F, u ∈ t := by
    by_contra hno
    push Not at hno
    have := hall (c \ {u}) ⟨fun a ha b hb => hc.indep a ha.1 b hb.1, fun t ht => by
      obtain ⟨a, ha, hac⟩ := hc.meets t ht
      exact ⟨a, ha, hac, by rintro rfl; exact hno t ht ha⟩⟩
    exact this.2 rfl
  have nb : ∀ w, (orthGraph x).Adj u w → 9 + (F.filter fun t => w ∈ t).card ≤ F.card := fun w hw =>
    zero_nine hx hF fun c hc hwc => hc.indep u (hall c hc) w hwc hw
  refine ⟨occ, nb, ?_, fun e w hw => by have := nb w hw; omega⟩
  obtain ⟨t, ht, hu⟩ := occ
  obtain ⟨a, b, h1, h2, h3, h4⟩ := triple_at (hF t ht) hu
  have ha : a ∈ t := (h4 a).2 (by simp)
  have := nb a ((hF t ht).isClique hu ha h1)
  have : 0 < (F.filter fun t => a ∈ t).card := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, ha⟩⟩
  omega

/-! ### The lower ends of the table -/

theorem HasType.not {G : SimpleGraph V} {T : Finset (Bool × Bool)} (h : HasType G F u v T) {p q : Bool} (hT : (p, q) ∉ T) : ¬Occurs G F u v p q :=
  fun k => hT ((h p q).1 k)

/-- A type without 1, 0 and 1, 1: `u` is never 1. -/
theorem HasType.zero {G : SimpleGraph V} {T : Finset (Bool × Bool)} (h : HasType G F u v T) (h1 : (true, false) ∉ T) (h2 : (true, true) ∉ T) :
    ∀ c, Colours G F c → u ∉ c := fun c hc hu => by
  by_cases hv : v ∈ c
  · exact h.not h2 ⟨c, hc, by simpa using hu, by simpa using hv⟩
  · exact h.not h1 ⟨c, hc, by simpa using hu, by simpa using hv⟩

/-- A nonempty type without 0, 0 and 1, 0: `v` is always 1. -/
theorem HasType.one {G : SimpleGraph V} {T : Finset (Bool × Bool)} (h : HasType G F u v T) (h0 : T.Nonempty) (h1 : (true, false) ∉ T)
    (h2 : (false, false) ∉ T) : ForcesOne G F v := by
  obtain ⟨⟨p, q⟩, hpq⟩ := h0
  obtain ⟨c, hc, -⟩ := (h p q).2 hpq
  refine ⟨⟨c, hc⟩, fun c hc => ?_⟩
  by_contra hv
  by_cases hu : u ∈ c
  · exact h.not h1 ⟨c, hc, by simpa using hu, by simpa using hv⟩
  · exact h.not h2 ⟨c, hc, by simpa using hu, by simpa using hv⟩

/-- **All lower ends of the table of 057c for two different rays**, except the first row (`none_eleven`) and the rows with lower end 0.
Rows for one ray: `zero_nine` and `one_ten`.  (`f, t` = 0, 1.) -/
theorem table_lower (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hne : u ≠ v) {T : Finset (Bool × Bool)} (h : HasType (orthGraph x) F u v T) :
    (⟪x u, x v⟫_ℝ ≠ 0 → T = {(false, false), (false, true), (true, false)} → 2 ≤ F.card) ∧
    (T = {(false, false), (false, true), (true, true)} → 3 ≤ F.card) ∧
    (T = {(false, true), (true, false), (true, true)} → 9 ≤ F.card) ∧
    (T = {(false, false), (true, true)} → 6 ≤ F.card) ∧
    (T = {(false, true), (true, false)} → 9 ≤ F.card) ∧
    (T = {(false, false), (false, true)} → 9 ≤ F.card) ∧
    (T = {(false, true), (true, true)} → 10 ≤ F.card) ∧
    (T = {(false, false)} → 9 ≤ F.card) ∧
    (T = {(false, true)} → 10 ≤ F.card) ∧
    (T = {(true, true)} → 10 ≤ F.card) := by
  classical
  have z := fun k => zero_nine (u := u) hx hF k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ho rfl; exact (row_one hx hF hne ho (h.not (by decide))).1
  · rintro rfl; exact (row_two hx hF hne (h.not (by decide))).1
  · rintro rfl; exact zz_nine hx hF hne (h.not (by decide))
  · rintro rfl; exact equality_needs_six hx hF hne (h.not (by decide)) (h.not (by decide))
  · rintro rfl; exact zz_nine hx hF hne (h.not (by decide))
  · rintro rfl; have := z (h.zero (by decide) (by decide)); omega
  · rintro rfl; exact (one_ten hx hF (h.one (by decide) (by decide) (by decide))).2.2.1
  · rintro rfl; have := z (h.zero (by decide) (by decide)); omega
  · rintro rfl; exact (one_ten hx hF (h.one (by decide) (by decide) (by decide))).2.2.1
  · rintro rfl; exact (one_ten hx hF (h.one (by decide) (by decide) (by decide))).2.2.1

/-- A type with 1, 1 is impossible at a right angle. -/
theorem no_oneOne (h : (orthGraph x).Adj u v) : ¬Occurs (orthGraph x) F u v true true :=
  fun ⟨_, hc, h1, h2⟩ => hc.indep u (h1.2 rfl) v (h2.2 rfl) h

/-! ### First identity -/

/-- Two rays `p, q` at a right angle in the plane at a right angle to `u`, at a right angle to no ray of a finite set except `u`. -/
theorem generic_pair {A : Type} [Finite A] {y : A → E} (hy : IsRays y) (u : A) : ∃ p q : E, p ≠ 0 ∧ q ≠ 0 ∧ ⟪p, q⟫_ℝ = 0 ∧
    ⟪y u, p⟫_ℝ = 0 ∧ ⟪y u, q⟫_ℝ = 0 ∧ ∀ a, a ≠ u → ⟪y a, p⟫_ℝ ≠ 0 ∧ ⟪y a, q⟫_ℝ ≠ 0 := by
  have hu := hy.ne_zero u
  obtain ⟨e, e0, ue⟩ := ThreeSquares.exists_perp (y u)
  have ne : ∀ r : ℝ, e ≠ r • y u := fun r h => by
    rw [h, real_inner_smul_right] at ue
    rcases mul_eq_zero.1 ue with k | k
    · exact e0 (by rw [h, k, zero_smul])
    · exact hu (inner_self_eq_zero.1 k)
  obtain ⟨f, f0, fu, fe⟩ := exists_normal hu ne
  have ef : ⟪e, f⟫_ℝ = 0 := by rw [real_inner_comm]; exact fe
  have uf : ⟪y u, f⟫_ℝ = 0 := by rw [real_inner_comm]; exact fu
  have ee : 0 < ⟪e, e⟫_ℝ := real_inner_self_pos.2 e0
  have ff : 0 < ⟪f, f⟫_ℝ := real_inner_self_pos.2 f0
  -- `p = e + s f`, `q = |e|² f - s |f|² e`
  let bad : Set ℝ := ⋃ a : {a : A // a ≠ u}, ({-⟪y a, e⟫_ℝ / ⟪y a, f⟫_ℝ} ∪ {⟪e, e⟫_ℝ * ⟪y a, f⟫_ℝ / (⟪f, f⟫_ℝ * ⟪y a, e⟫_ℝ)} ∪ {0})
  have hbad : (bad ∪ {0}).Finite := (Set.finite_iUnion fun a => by simp).union (Set.finite_singleton 0)
  obtain ⟨s, hs⟩ := hbad.infinite_compl.nonempty
  have s0 : s ≠ 0 := fun k => hs (Or.inr k)
  have hs' : ∀ a, a ≠ u → s ≠ -⟪y a, e⟫_ℝ / ⟪y a, f⟫_ℝ ∧ s ≠ ⟪e, e⟫_ℝ * ⟪y a, f⟫_ℝ / (⟪f, f⟫_ℝ * ⟪y a, e⟫_ℝ) := fun a ha =>
    ⟨fun k => hs (Or.inl (Set.mem_iUnion.2 ⟨⟨a, ha⟩, Or.inl (Or.inl k)⟩)), fun k => hs (Or.inl (Set.mem_iUnion.2 ⟨⟨a, ha⟩, Or.inl (Or.inr k)⟩))⟩
  have np : ⟪e + s • f, e + s • f⟫_ℝ = ⟪e, e⟫_ℝ + s ^ 2 * ⟪f, f⟫_ℝ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ef, fe]; ring
  have nq : ⟪⟪e, e⟫_ℝ • f - (s * ⟪f, f⟫_ℝ) • e, ⟪e, e⟫_ℝ • f - (s * ⟪f, f⟫_ℝ) • e⟫_ℝ = ⟪e, e⟫_ℝ ^ 2 * ⟪f, f⟫_ℝ + (s * ⟪f, f⟫_ℝ) ^ 2 * ⟪e, e⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, ef, fe]; ring
  refine ⟨e + s • f, ⟪e, e⟫_ℝ • f - (s * ⟪f, f⟫_ℝ) • e, fun k => ?_, fun k => ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  · rw [k, inner_zero_left] at np; nlinarith [mul_nonneg (sq_nonneg s) ff.le]
  · rw [k, inner_zero_left] at nq
    nlinarith [mul_pos (pow_pos ee 2) ff, mul_nonneg (sq_nonneg (s * ⟪f, f⟫_ℝ)) ee.le]
  · simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, ef, fe]; ring
  · rw [inner_add_right, real_inner_smul_right, ue, uf]; ring
  · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, ue, uf]; ring
  · have not0 : ¬(⟪y a, e⟫_ℝ = 0 ∧ ⟪y a, f⟫_ℝ = 0) := fun ⟨k1, k2⟩ => by
      obtain ⟨r, hr⟩ := BowTies.perp_unique e0 hu (fun r h => by
        rw [h, real_inner_smul_right] at ef
        rcases mul_eq_zero.1 ef with k | k
        · exact f0 (by rw [h, k, zero_smul])
        · exact ee.ne' k) ue uf k1 k2
      exact hy.not_parallel u a (Ne.symm ha) r hr
    obtain ⟨b1, b2⟩ := hs' a ha
    constructor
    · rw [inner_add_right, real_inner_smul_right]
      intro k
      by_cases hf : ⟪y a, f⟫_ℝ = 0
      · rw [hf, mul_zero, add_zero] at k; exact not0 ⟨k, hf⟩
      · exact b1 (by rw [eq_div_iff hf]; linarith)
    · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      intro k
      by_cases he : ⟪y a, e⟫_ℝ = 0
      · rw [he, mul_zero, sub_zero] at k
        exact not0 ⟨he, (mul_eq_zero.1 k).resolve_left ee.ne'⟩
      · exact b2 (by rw [eq_div_iff (mul_ne_zero ff.ne' he)]; linarith)

/-- Restriction to finitely many rays. -/
theorem restrict (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (u : V) : ∃ (A : Type) (_ : Finite A) (y : A → E) (φ : A → V)
    (F₀ : Finset (Finset A)) (a : A), Function.Injective φ ∧ (∀ a, x (φ a) = y a) ∧ IsRays y ∧ lift φ F₀ = F ∧ φ a = u ∧ ∀ t ∈ F₀, IsBase y t := by
  classical
  let A := {a // a ∈ rays F u u}
  let F₀ : Finset (Finset A) := F.image fun t => t.subtype fun a => a ∈ rays F u u
  have hl : lift (Subtype.val : A → V) F₀ = F := by
    ext t
    rw [mem_lift]
    have k : ∀ s ∈ F, ∀ w, w ∈ s ↔ ∃ a ∈ s.subtype (fun a => a ∈ rays F u u), (a : A).val = w := fun s hs w =>
      ⟨fun hw => ⟨⟨w, mem_rays.2 (Or.inr (Or.inr ⟨s, hs, hw⟩))⟩, by simpa using hw, rfl⟩, by rintro ⟨a, ha, rfl⟩; simpa using ha⟩
    constructor
    · rintro ⟨s, hs, h⟩
      obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 hs
      rwa [show t = s by ext w; rw [h w, k s hs' w]]
    · intro ht
      exact ⟨_, Finset.mem_image_of_mem _ ht, k t ht⟩
  refine ⟨A, inferInstance, fun a => x a, Subtype.val, F₀, ⟨u, mem_rays.2 (Or.inl rfl)⟩, Subtype.val_injective, fun _ => rfl,
    ⟨fun a => hx.ne_zero a, fun a b hab => hx.not_parallel a b fun e => hab (Subtype.ext e)⟩, hl, rfl, fun t ht => ?_⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
  refine ⟨fun a ha b hb hab => ?_, ?_⟩
  · have := (hF s hs).isClique (Finset.mem_subtype.1 ha : (a : V) ∈ s) (Finset.mem_subtype.1 hb : (b : V) ∈ s) fun e => hab (Subtype.ext e)
    exact ⟨hab, this.2⟩
  · rw [Finset.card_subtype, Finset.filter_true_of_mem fun a ha => mem_rays.2 (Or.inr (Or.inr ⟨s, hs, ha⟩)), (hF s hs).card_eq]

/-- A zero forced by `m` bases gives an exclusive-or pair in a base with `m + 1` bases. -/
theorem pair_of_zero {m : ℕ} (h : m ∈ ZeroCosts) : m + 1 ∈ BasePairCosts {(false, true), (true, false)} := by
  classical
  obtain ⟨V, x, F, u, hx, hF, ⟨⟨c, hc⟩, h0⟩, rfl⟩ := h
  obtain ⟨A, _, y, φ, F₀, a, hφ, hy, hyr, rfl, rfl, hF₀⟩ := restrict hx hF u
  replace hc := colours_down hφ hy hc
  replace h0 : ∀ c, Colours (orthGraph y) F₀ c → a ∉ c := fun c hc ha => h0 _ (colours_up hφ hy hc) ⟨a, ha, rfl⟩
  rw [card_lift hφ]
  set c₀ := φ ⁻¹' c
  obtain ⟨p, q, p0, q0, pq, up, uq, gen⟩ := generic_pair hyr a
  have par : ∀ (b : A) (z z' : E), z ≠ 0 → ⟪z', z⟫_ℝ = 0 → ⟪y a, z⟫_ℝ = 0 → (∀ b, b ≠ a → ⟪y b, z'⟫_ℝ ≠ 0) → ∀ r : ℝ, y b ≠ r • z := by
    intro b z z' z0 zz az hz' r e
    by_cases hb : b = a
    · subst hb
      rw [e, real_inner_smul_left] at az
      rcases mul_eq_zero.1 az with k | k
      · exact hyr.ne_zero _ (by rw [e, k, zero_smul])
      · exact z0 (inner_self_eq_zero.1 k)
    · exact hz' b hb (by rw [e, real_inner_smul_left, real_inner_comm, zz, mul_zero])
  have qp : ⟪q, p⟫_ℝ = 0 := by rw [real_inner_comm]; exact pq
  have r1 := more_rays hyr p0 fun ⟨b, r, e⟩ => par b p q p0 qp up (fun b hb => (gen b hb).2) r e
  have r2 := more_rays r1 q0 (by
    rintro ⟨_ | b, r, e⟩
    · change p = r • q at e
      have : r * ⟪q, q⟫_ℝ = 0 := by rw [← real_inner_smul_left, ← e]; exact pq
      rcases mul_eq_zero.1 this with k | k
      · exact p0 (by rw [e, k, zero_smul])
      · exact q0 (inner_self_eq_zero.1 k)
    · exact par b q p q0 pq uq (fun b hb => (gen b hb).1) r e)
  set x' := more (more y p) q
  let ψ : A → Option (Option A) := fun b => some (some b)
  have hψ : Function.Injective ψ := fun b b' h => Option.some_injective _ (Option.some_injective _ h)
  have hx' : ∀ b, x' (ψ b) = y b := fun _ => rfl
  let t₀ : Finset (Option (Option A)) := {ψ a, some none, none}
  have a1 : (orthGraph x').Adj (ψ a) (some none) := ⟨by simp [ψ], up⟩
  have a2 : (orthGraph x').Adj (ψ a) none := ⟨by simp [ψ], uq⟩
  have a3 : (orthGraph x').Adj (some none) none := ⟨by simp, pq⟩
  have bt : IsBase x' t₀ := SimpleGraph.is3Clique_iff.2 ⟨_, _, _, a1, a2, a3, rfl⟩
  have nt : t₀ ∉ lift ψ F₀ := fun h => by
    obtain ⟨s, -, h⟩ := mem_lift.1 h
    obtain ⟨b, -, hb⟩ := (h none).1 (by simp [t₀])
    simp [ψ] at hb
  -- the values
  have up' : ∀ c, Colours (orthGraph x') (insert t₀ (lift ψ F₀)) c → ψ a ∉ c := fun c hc ha =>
    h0 _ (colours_down hψ hx' ⟨hc.indep, fun t ht => hc.meets t (Finset.mem_insert_of_mem ht)⟩) ha
  have add : ∀ w : Option (Option A), w ∈ t₀ → w ≠ ψ a → (∀ b, b ≠ a → ¬(orthGraph x').Adj w (ψ b)) →
      Colours (orthGraph x') (insert t₀ (lift ψ F₀)) (insert w (ψ '' c₀)) := by
    intro w hw hwa hn
    have k := colours_up hψ hx' hc
    refine ⟨Ind.insert k.indep ?_, fun t ht => ?_⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact hn b (by rintro rfl; exact h0 _ hc hb)
    · rcases Finset.mem_insert.1 ht with rfl | ht
      · exact ⟨w, hw, by simp⟩
      · obtain ⟨z, hz, hzc⟩ := k.meets t ht; exact ⟨z, hz, Or.inr hzc⟩
  have k1 := add (some none) (by simp [t₀]) (by simp [ψ]) fun b hb k => (gen b hb).1 (by have := k.2; rw [real_inner_comm] at this; exact this)
  have k2 := add none (by simp [t₀]) (by simp [ψ]) fun b hb k => (gen b hb).2 (by have := k.2; rw [real_inner_comm] at this; exact this)
  refine ⟨_, x', insert t₀ (lift ψ F₀), some none, none, r2, ?_, by simp, ⟨t₀, by simp, by simp [t₀], by simp [t₀]⟩, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact bt
    · exact base_lift hψ hx' hF₀ t ht
  · intro p' q'
    cases p' <;> cases q'
    · refine iff_of_false ?_ (by decide)
      rintro ⟨c, hc, h1, h2⟩
      obtain ⟨z, hz, hzc⟩ := hc.meets t₀ (by simp)
      simp only [t₀, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact up' c hc hzc
      · simp [hzc] at h1
      · simp [hzc] at h2
    · exact iff_of_true ⟨_, k2, by simp [ψ], by simp⟩ (by decide)
    · exact iff_of_true ⟨_, k1, by simp, by simp [ψ]⟩ (by decide)
    · exact iff_of_false (no_oneOne a3) (by decide)
  · rw [Finset.card_insert_of_notMem nt, card_lift hψ]

/-- A pair in a base of a list of `m` bases with a colouring but never 0, 0: fewer than `m` bases force a zero. -/
theorem zero_of_pair (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (huv : u ≠ v) (hc : ∃ c, Colours (orthGraph x) F c)
    (h : ¬Occurs (orthGraph x) F u v false false) (ht : ∃ t ∈ F, u ∈ t ∧ v ∈ t) : ∃ z ∈ ZeroCosts, z + 1 ≤ F.card := by
  classical
  obtain ⟨t, ht, hu, hv⟩ := ht
  obtain ⟨w, hw, hwt⟩ : ∃ w, Is3 t w u v := by
    obtain ⟨a, b, h1, h2, h3, h4⟩ := triple_at (hF t ht) hu
    rcases (h4 v).1 hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact ⟨b, h2.symm, h3.symm, h1, fun w => by rw [h4 w]; tauto⟩
    · exact ⟨a, h1.symm, h3, h2, fun w => by rw [h4 w]; tauto⟩
  have h3 : Is3 t w u v := ⟨hw, hwt⟩
  have tw := h3.m.1
  refine ⟨(F.filter fun t => w ∉ t).card, ⟨V, x, _, w, hx, fun t ht => hF t (Finset.mem_filter.1 ht).1, ⟨?_, fun c hc hwc => ?_⟩, rfl⟩, ?_⟩
  · obtain ⟨c, hc⟩ := hc
    exact ⟨c, hc.indep, fun t ht => hc.meets t (Finset.mem_filter.1 ht).1⟩
  · have hc' : Colours (orthGraph x) F c := ⟨hc.indep, fun t ht => by
      by_cases k : w ∈ t
      · exact ⟨w, k, hwc⟩
      · exact hc.meets t (Finset.mem_filter.2 ⟨ht, k⟩)⟩
    obtain ⟨s, hs, hsc⟩ := no_zz h hc'
    rcases hs with rfl | rfl
    · exact hc.indep w hwc _ hsc ((hF t ht).isClique tw hu h3.1)
    · exact hc.indep w hwc _ hsc ((hF t ht).isClique tw hv h3.2.1)
  · have k := Finset.card_filter_add_card_filter_not (s := F) fun t => w ∈ t
    have : 0 < (F.filter fun t => w ∈ t).card := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, tw⟩⟩
    omega

/-- **First identity**: the least number of bases for "exactly one of the two is 1" at two rays of a base of the list is `Z + 1`. -/
theorem identity_one (Z : ℕ) : IsLeast ZeroCosts Z ↔ IsLeast (BasePairCosts {(false, true), (true, false)}) (Z + 1) := by
  have down : ∀ m ∈ BasePairCosts {(false, true), (true, false)}, ∃ z ∈ ZeroCosts, z + 1 ≤ m := by
    rintro _ ⟨V, x, F, u, v, hx, hF, hne, ht, hT, rfl⟩
    obtain ⟨c, hc, -⟩ := (hT true false).2 (by decide)
    exact zero_of_pair hx hF hne ⟨c, hc⟩ (hT.not (by decide)) ht
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨pair_of_zero h1, fun m hm => ?_⟩
    obtain ⟨z, hz, hle⟩ := down m hm
    have := h2 hz; omega
  · rintro ⟨h1, h2⟩
    have low : ∀ z ∈ ZeroCosts, Z ≤ z := fun z hz => by have := h2 (pair_of_zero hz); omega
    obtain ⟨z, hz, hle⟩ := down _ h1
    have := low z hz
    obtain rfl : z = Z := by omega
    exact ⟨hz, low⟩

/-! ### Second identity -/

/-- Deleting a base through a forced 1, or a base of a list without colourings such that the rest has one: both mates are forced to 0. -/
theorem perp_of_erase [DecidableEq (Finset V)] (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {t : Finset V} (ht : t ∈ F) {w a b : V} (h3 : Is3 t w a b)
    (hw : ∀ c, Colours (orthGraph x) F c → w ∈ c) (hc : ∃ c, Colours (orthGraph x) (F.erase t) c) :
    (F.erase t).card ∈ PerpCosts {(false, false)} := by
  have wa := (hF t ht).isClique h3.m.1 h3.m.2.1 h3.1
  have wb := (hF t ht).isClique h3.m.1 h3.m.2.2 h3.2.1
  have key : ∀ c, Colours (orthGraph x) (F.erase t) c → a ∉ c ∧ b ∉ c := by
    have full : ∀ c, Colours (orthGraph x) (F.erase t) c → ∀ z ∈ t, z ∈ c → Colours (orthGraph x) F c := fun c hc z hz hzc =>
      ⟨hc.indep, fun s hs => by
        by_cases e : s = t
        · exact ⟨z, e ▸ hz, hzc⟩
        · exact hc.meets s (Finset.mem_erase.2 ⟨e, hs⟩)⟩
    exact fun c hc => ⟨fun k => hc.indep w (hw c (full c hc a h3.m.2.1 k)) a k wa, fun k => hc.indep w (hw c (full c hc b h3.m.2.2 k)) b k wb⟩
  refine ⟨V, x, F.erase t, a, b, hx, fun s hs => hF s (Finset.mem_erase.1 hs).2, (hF t ht).isClique h3.m.2.1 h3.m.2.2 h3.2.2.1, fun p q => ?_, rfl⟩
  constructor
  · rintro ⟨c, hc, h1, h2⟩
    obtain ⟨k1, k2⟩ := key c hc
    cases p
    · cases q
      · decide
      · exact absurd (h2.2 rfl) k2
    · exact absurd (h1.2 rfl) k1
  · intro h
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨c, hc⟩ := hc
    obtain ⟨k1, k2⟩ := key c hc
    exact ⟨c, hc, by simpa using k1, by simpa using k2⟩

theorem perp_of_none (hx : IsRays x) : ∀ (n : ℕ) (F : Finset (Finset V)), F.card = n → (∀ t ∈ F, IsBase x t) → NoColours (orthGraph x) F →
    ∃ z ∈ PerpCosts {(false, false)}, z + 1 ≤ n := by
  classical
  intro n
  induction n with
  | zero =>
    intro F h0 _ h
    rw [Finset.card_eq_zero] at h0; subst h0
    exact (h ∅ ⟨by simp, by simp⟩).elim
  | succ n ih =>
    intro F hn hF h
    obtain ⟨t, ht⟩ : F.Nonempty := Finset.card_pos.1 (by omega)
    have e := Finset.card_erase_of_mem ht
    by_cases hc : ∃ c, Colours (orthGraph x) (F.erase t) c
    · obtain ⟨w, a, b, h1, h2, h3, h4⟩ := triple_eq (hF t ht)
      exact ⟨_, perp_of_erase hx hF ht ⟨h1, h2, h3, h4⟩ (fun c k => (h c k).elim) hc, by omega⟩
    · obtain ⟨z, hz, hle⟩ := ih (F.erase t) (by omega) (fun s hs => hF s (Finset.mem_erase.1 hs).2) fun c k => hc ⟨c, k⟩
      exact ⟨z, hz, by omega⟩

theorem perp_of_one {m : ℕ} (h : m ∈ OneOrNoneCosts) : ∃ z ∈ PerpCosts {(false, false)}, z + 1 ≤ m := by
  classical
  obtain ⟨V, x, F, hx, hF, h | h, rfl⟩ := h
  · obtain ⟨u, ⟨c, hc⟩, hu⟩ := h
    obtain ⟨t, ht, hut⟩ := (one_ten hx hF ⟨⟨c, hc⟩, hu⟩).1
    obtain ⟨a, b, h1, h2, h3, h4⟩ := triple_at (hF t ht) hut
    have e := Finset.card_erase_add_one ht
    exact ⟨_, perp_of_erase hx hF ht ⟨h1, h2, h3, h4⟩ hu ⟨c, hc.indep, fun s hs => hc.meets s (Finset.mem_erase.1 hs).2⟩, by omega⟩
  · exact perp_of_none hx _ F rfl hF h

theorem one_of_perp {m : ℕ} (h : m ∈ PerpCosts {(false, false)}) : ∃ z ∈ OneOrNoneCosts, z ≤ m + 1 := by
  classical
  obtain ⟨V, x, F, u, v, hx, hF, huv, hT, rfl⟩ := h
  obtain ⟨n, n0, nu, nv⟩ := exists_normal (hx.ne_zero u) (hx.not_parallel u v huv.ne)
  obtain ⟨V', x', φ, w, hφ, hx', hr, r, r0, hw⟩ := exists_with hx n0
  have wu : (orthGraph x').Adj w (φ u) := by
    have o : ⟪x' w, x' (φ u)⟫_ℝ = 0 := by rw [hw, hx', real_inner_smul_left, nu, mul_zero]
    exact ⟨by rintro rfl; exact hr.ne_zero _ (inner_self_eq_zero.1 o), o⟩
  have wv : (orthGraph x').Adj w (φ v) := by
    have o : ⟪x' w, x' (φ v)⟫_ℝ = 0 := by rw [hw, hx', real_inner_smul_left, nv, mul_zero]
    exact ⟨by rintro rfl; exact hr.ne_zero _ (inner_self_eq_zero.1 o), o⟩
  have uv' : (orthGraph x').Adj (φ u) (φ v) := (adj_lift hφ hx').2 huv
  let t₀ : Finset V' := {w, φ u, φ v}
  refine ⟨_, ⟨V', x', insert t₀ (lift φ F), hr, fun t ht => ?_, ?_, rfl⟩, (Finset.card_insert_le _ _).trans (by rw [card_lift hφ])⟩
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, wu, wv, uv', rfl⟩
    · exact base_lift hφ hx' hF t ht
  · have one : ∀ c, Colours (orthGraph x') (insert t₀ (lift φ F)) c → w ∈ c := by
      intro c hc
      have k := colours_down hφ hx' (F := F) ⟨hc.indep, fun t ht => hc.meets t (Finset.mem_insert_of_mem ht)⟩
      obtain ⟨z, hz, hzc⟩ := hc.meets t₀ (by simp)
      simp only [t₀, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hzc
      · by_cases kv : v ∈ φ ⁻¹' c
        · exact absurd ⟨_, k, by simpa using hzc, by simpa using kv⟩ (hT.not (p := true) (q := true) (by decide))
        · exact absurd ⟨_, k, by simpa using hzc, by simpa using kv⟩ (hT.not (p := true) (q := false) (by decide))
      · by_cases ku : u ∈ φ ⁻¹' c
        · exact absurd ⟨_, k, by simpa using ku, by simpa using hzc⟩ (hT.not (p := true) (q := true) (by decide))
        · exact absurd ⟨_, k, by simpa using ku, by simpa using hzc⟩ (hT.not (p := false) (q := true) (by decide))
    by_cases hc : ∃ c, Colours (orthGraph x') (insert t₀ (lift φ F)) c
    · exact Or.inl ⟨w, hc, one⟩
    · exact Or.inr fun c k => hc ⟨c, k⟩

/-- **Second identity**: the least number of bases for "both are 0" at two rays at a right angle is `min(F, K) - 1`. -/
theorem identity_two (m : ℕ) : IsLeast (PerpCosts {(false, false)}) m ↔ IsLeast OneOrNoneCosts (m + 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    have low : ∀ z ∈ OneOrNoneCosts, m + 1 ≤ z := fun z hz => by
      obtain ⟨y, hy, hle⟩ := perp_of_one hz; have := h2 hy; omega
    obtain ⟨z, hz, hle⟩ := one_of_perp h1
    have := low z hz
    obtain rfl : z = m + 1 := by omega
    exact ⟨hz, low⟩
  · rintro ⟨h1, h2⟩
    have low : ∀ z ∈ PerpCosts {(false, false)}, m ≤ z := fun z hz => by
      obtain ⟨y, hy, hle⟩ := one_of_perp hz; have := h2 hy; omega
    obtain ⟨z, hz, hle⟩ := perp_of_one h1
    have := low z hz
    obtain rfl : z = m := by omega
    exact ⟨hz, low⟩

end TypeCosts
