import BalancedCuts.Statement

/-! # Colourings of a set of rays: basic facts, small prescriptions (051c, 051e, 053), adding a common normal -/

open TriangleRules BowTies
open scoped InnerProductSpace

namespace BalancedCuts

variable {V : Type} {x : V → E} {S : Finset V} {c : Set V}

theorem orth_symm {a b : V} (h : Orth x a b) : Orth x b a := by rw [Orth, real_inner_comm]; exact h

theorem Base.rot {a b d : V} (h : Base x a b d) : Base x b a d := ⟨orth_symm h.1, h.2.2, h.2.1⟩
theorem Base.swap {a b d : V} (h : Base x a b d) : Base x a d b := ⟨h.2.1, h.1, orth_symm h.2.2⟩

theorem mkCol (sub : ∀ a ∈ c, a ∈ S) (apart : ∀ a ∈ c, ∀ b ∈ c, ¬Orth x a b) (meets : ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, Base x a b d → a ∈ c ∨ b ∈ c ∨ d ∈ c) : IsColouring x S c := by
  refine ⟨sub, fun a ha b hb _ => apart a ha b hb, fun T hT hS => ?_⟩
  rcases meets _ (hS 0) _ (hS 1) _ (hS 2) ⟨hT 0 1 (by decide), hT 0 2 (by decide), hT 1 2 (by decide)⟩ with h | h | h
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

theorem apart (hx : IsRays x) (h : IsColouring x S c) {a b : V} (ha : a ∈ c) (hb : b ∈ c) : ¬Orth x a b := fun o => h.not_orth a ha b hb (hx.ne_of_orth o) o

theorem meet (h : IsColouring x S c) {a b d : V} (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (B : Base x a b d) : a ∈ c ∨ b ∈ c ∨ d ∈ c := by
  obtain ⟨i, hi⟩ := h.meets ![a, b, d] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact B.1 | exact B.2.1 | exact B.2.2 | exact orth_symm B.1 | exact orth_symm B.2.1 | exact orth_symm B.2.2)
    (by intro i; fin_cases i <;> assumption)
  fin_cases i
  exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]

theorem normal_unique (hx : IsRays x) {a b w w' : V} (ab : a ≠ b) (h1 : Orth x w a) (h2 : Orth x w b) (h3 : Orth x w' a) (h4 : Orth x w' b) : w = w' := by
  by_contra h
  exact no_ring_of_four hx ab h (orth_symm h1) h2 (orth_symm h4) h3

/-! ### Smaller sets -/

theorem restrict {S' : Finset V} (hS : S' ⊆ S) (h : IsColouring x S c) : IsColouring x S' (c ∩ S') :=
  ⟨fun _ h => h.2, fun a ha b hb => h.not_orth a ha.1 b hb.1, fun T hT hT' => by
    obtain ⟨i, hi⟩ := h.meets T hT fun i => hS (hT' i)
    exact ⟨i, hi, hT' i⟩⟩

/-- Rays in no base of `S` can be added with the value 0. -/
theorem extend {S' : Finset V} (hS : S' ⊆ S) (hu : ∀ v ∈ S, v ∉ S' → ¬Covered x S v) (hx : IsRays x) (h : IsColouring x S' c) : IsColouring x S c := by
  refine mkCol (fun a ha => hS (h.subset ha)) (fun a ha b hb => apart hx h ha hb) fun a ha b hb d hd B => ?_
  have k : ∀ v ∈ S, Covered x S v → v ∈ S' := fun v hv hc => by by_contra k; exact hu v hv k hc
  exact meet h (k a ha ⟨b, hb, d, hd, B⟩) (k b hb ⟨a, ha, d, hd, B.rot⟩) (k d hd ⟨a, ha, b, hb, B.swap.rot⟩) B

theorem switch_off (hx : IsRays x) {v : V} (hv : ¬Covered x S v) (h : IsColouring x S c) : IsColouring x S (c \ {v}) := by
  refine mkCol (fun a ha => h.subset ha.1) (fun a ha b hb => apart hx h ha.1 hb.1) fun a ha b hb d hd B => ?_
  have k : ∀ w, Covered x S w → w ≠ v := fun w hw e => hv (e ▸ hw)
  have ka := k a ⟨b, hb, d, hd, B⟩
  have kb := k b ⟨a, ha, d, hd, B.rot⟩
  have kd := k d ⟨a, ha, b, hb, B.swap.rot⟩
  exact (meet h ha hb hd B).imp (fun h => ⟨h, ka⟩) fun h => h.imp (fun h => ⟨h, kb⟩) fun h => ⟨h, kd⟩

/-- A ray with only two rays `a`, `b` at a right angle, together a base, can be added. -/
theorem restore [DecidableEq V] (hx : IsRays x) {v a b : V} (hv : v ∉ S) (B : Base x v a b) (ha : a ∈ S) (hb : b ∈ S) (hn : ∀ w ∈ S, Orth x v w → w = a ∨ w = b) (h : IsColouring x S c) :
    ∃ c', IsColouring x (insert v S : Finset V) c' ∧ (∀ w ∈ S, w ∈ c' ↔ w ∈ c) ∧ (v ∈ c' ↔ a ∉ c ∧ b ∉ c) := by
  have vv : ¬Orth x v v := fun o => hx.ne_of_orth o rfl
  have nv : v ∉ c := fun k => hv (h.subset k)
  have e1 : ∀ w ∈ S, w ≠ v := fun w hw e => hv (e ▸ hw)
  refine ⟨{w | w ∈ c ∨ w = v ∧ a ∉ c ∧ b ∉ c}, mkCol ?_ ?_ ?_, fun w hw => ?_, ?_⟩
  · rintro w (hw | ⟨rfl, -⟩)
    exacts [Finset.mem_insert_of_mem (h.subset hw), Finset.mem_insert_self _ _]
  · rintro w (hw | ⟨rfl, h1, h2⟩) u (hu | ⟨rfl, h3, h4⟩) o
    · exact apart hx h hw hu o
    · rcases hn w (h.subset hw) (orth_symm o) with rfl | rfl
      exacts [h3 hw, h4 hw]
    · rcases hn u (h.subset hu) o with rfl | rfl
      exacts [h1 hu, h2 hu]
    · exact vv o
  · have key : ∀ p ∈ (insert v S : Finset V), ∀ q ∈ (insert v S : Finset V), Base x v p q → v ∈ {w | w ∈ c ∨ w = v ∧ a ∉ c ∧ b ∉ c} ∨ p ∈ {w | w ∈ c ∨ w = v ∧ a ∉ c ∧ b ∉ c} ∨ q ∈ {w | w ∈ c ∨ w = v ∧ a ∉ c ∧ b ∉ c} := by
      intro p hp q hq B'
      have hp := (Finset.mem_insert.1 hp).resolve_left (hx.ne_of_orth B'.1).symm
      have hq := (Finset.mem_insert.1 hq).resolve_left (hx.ne_of_orth B'.2.1).symm
      by_cases k : a ∉ c ∧ b ∉ c
      · exact Or.inl (Or.inr ⟨rfl, k⟩)
      · have pq := hx.ne_of_orth B'.2.2
        rcases hn p hp B'.1 with rfl | rfl <;> rcases hn q hq B'.2.1 with rfl | rfl
        · exact absurd rfl pq
        · by_cases k1 : p ∈ c
          exacts [Or.inr (Or.inl (Or.inl k1)), Or.inr (Or.inr (Or.inl (by tauto)))]
        · by_cases k1 : p ∈ c
          exacts [Or.inr (Or.inl (Or.inl k1)), Or.inr (Or.inr (Or.inl (by tauto)))]
        · exact absurd rfl pq
    intro p hp q hq r hr B'
    by_cases k1 : p = v
    · subst k1; exact key q hq r hr B'
    by_cases k2 : q = v
    · subst k2; have := key p hp r hr B'.rot; tauto
    by_cases k3 : r = v
    · subst k3; have := key p hp q hq B'.swap.rot; tauto
    exact (meet h ((Finset.mem_insert.1 hp).resolve_left k1) ((Finset.mem_insert.1 hq).resolve_left k2) ((Finset.mem_insert.1 hr).resolve_left k3) B').imp Or.inl fun h => h.imp Or.inl Or.inl
  · exact ⟨fun k => k.resolve_right fun k => e1 w hw k.1, Or.inl⟩
  · exact ⟨fun k => (k.resolve_left nv).2, fun k => Or.inr ⟨rfl, k⟩⟩

/-- An isolated ray can be added with the value 1. -/
theorem add_free [DecidableEq V] (hx : IsRays x) {v : V} (hn : ∀ w ∈ S, ¬Orth x v w) (h : IsColouring x (S.erase v) c) : IsColouring x S (c ∪ ({v} ∩ S)) := by
  refine mkCol ?_ ?_ fun a ha b hb d hd B => ?_
  · rintro a (ha | ⟨-, ha⟩)
    exacts [Finset.mem_of_mem_erase (h.subset ha), ha]
  · rintro a (ha | ⟨rfl, ha⟩) b (hb | ⟨rfl, hb⟩) o
    · exact apart hx h ha hb o
    · exact hn a (Finset.mem_of_mem_erase (h.subset ha)) (orth_symm o)
    · exact hn b (Finset.mem_of_mem_erase (h.subset hb)) o
    · exact hn _ hb o
  · have ea : a ≠ v := by rintro rfl; exact hn _ hb B.1
    have eb : b ≠ v := by rintro rfl; exact hn _ hd B.2.2
    have ed : d ≠ v := by rintro rfl; exact hn _ ha (orth_symm B.2.1)
    exact (meet h (Finset.mem_erase.2 ⟨ea, ha⟩) (Finset.mem_erase.2 ⟨eb, hb⟩) (Finset.mem_erase.2 ⟨ed, hd⟩) B).imp Or.inl fun h => h.imp Or.inl Or.inl

/-! ### A set of rays as a family of its own -/

theorem isRays_only (hx : IsRays x) (S : Finset V) : IsRays (only x S) := ⟨fun _ => hx.ne_zero _, fun _ _ h => hx.not_parallel _ _ fun e => h (Subtype.ext e)⟩

theorem col_image {c : Set S} (h : IsColouring (only x S) Set.univ c) : IsColouring x S (Subtype.val '' c) := by
  refine ⟨by rintro _ ⟨a, -, rfl⟩; exact a.2, ?_, fun T hT hA => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact h.not_orth a ha b hb fun e => hab (congrArg _ e)
  · obtain ⟨i, hi⟩ := h.meets (fun i => ⟨T i, hA i⟩) hT fun _ => trivial
    exact ⟨i, _, hi, rfl⟩

theorem col_only (h : IsColouring x S c) : IsColouring (only x S) Set.univ {v | v.1 ∈ c} :=
  ⟨fun _ _ => trivial, fun a ha b hb hab => h.not_orth a.1 ha b.1 hb fun e => hab (Subtype.ext e), fun T hT _ => h.meets (fun i => (T i).1) hT fun i => (T i).2⟩

/-! ### Prescriptions through nineteen rays -/

section
variable (h20 : ThreeLoose.ZeroNeeds 20) (hx : IsRays x) (hS : S.card ≤ 19)
include h20 hx hS

/-- Every ray can receive one (051e). -/
theorem one {a : V} (ha : a ∈ S) : ∃ c, IsColouring x S c ∧ a ∈ c := by
  by_contra h
  push Not at h
  have := h20 S (only x S) ⟨a, ha⟩ (isRays_only hx S) fun c hc k => h _ (col_image hc) ⟨_, k, rfl⟩
  rw [Fintype.card_coe] at this
  omega

theorem some_col : ∃ c, IsColouring x S c := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨∅, mkCol (by simp) (by simp) (by simp)⟩
  · obtain ⟨c, h, -⟩ := one h20 hx hS ha
    exact ⟨c, h⟩

end

/-- Every two rays, equal or not, can receive zero (051c). -/
theorem two_zero (h20 : ThreeLoose.ZeroNeeds 20) (h00 : OneCut.ZeroZeroNeeds 20) (hx : IsRays x) (hS : S.card ≤ 19) {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ c, IsColouring x S c ∧ a ∉ c ∧ b ∉ c := by
  by_cases e : a = b
  · subst e
    by_cases k : ∃ w ∈ S, Orth x a w
    · obtain ⟨w, hw, o⟩ := k
      obtain ⟨c, h1, h2⟩ := one h20 hx hS hw
      exact ⟨c, h1, fun k => apart hx h1 k h2 o, fun k => apart hx h1 k h2 o⟩
    · push Not at k
      obtain ⟨c, h1⟩ := some_col h20 hx hS
      have := switch_off hx (v := a) (fun ⟨w, hw, _, _, B⟩ => k w hw B.1) h1
      exact ⟨_, this, fun h => h.2 rfl, fun h => h.2 rfl⟩
  · by_contra h
    push Not at h
    have := h00 S (only x S) ⟨a, ha⟩ ⟨b, hb⟩ (isRays_only hx S) (fun k => e (congrArg Subtype.val k)) fun c hc => by
      by_cases k : (⟨a, ha⟩ : S) ∈ c
      · exact Or.inl k
      · right
        obtain ⟨w, hw, e⟩ := h _ (col_image hc) fun ⟨w, hw, e⟩ => k (by rwa [show w = ⟨a, ha⟩ from Subtype.ext e] at hw)
        rwa [show w = ⟨b, hb⟩ from Subtype.ext e] at hw
    rw [Fintype.card_coe] at this
    omega

/-- All rays at a right angle to one given ray can receive zero, on at most 18 rays (053). -/
theorem plane_zero (h : ThreeOnAPlane.Searches) (hx : IsRays x) (hS : S.card ≤ 18) (n : V) : ∃ c, IsColouring x S c ∧ ∀ w ∈ S, Orth x n w → w ∉ c := by
  obtain ⟨c, h1, h2⟩ := ThreeOnAPlane.eighteen h (isRays_only hx S) (by rwa [Fintype.card_coe]) (hx.ne_zero n)
  refine ⟨_, col_image h1, ?_⟩
  rintro w hw o ⟨u, hu, rfl⟩
  exact h2 u o hu

/-! ### Labels -/

theorem label_class {χ : V → Fin 3} (h : Proper x S χ) (i : Fin 3) : IsColouring x S {v | v ∈ S ∧ χ v = i} := by
  refine mkCol (fun a ha => ha.1) (fun a ha b hb o => h a ha.1 b hb.1 o (ha.2.trans hb.2.symm)) fun a ha b hb d hd B => ?_
  have h1 := h a ha b hb B.1
  have h2 := h a ha d hd B.2.1
  have h3 := h b hb d hd B.2.2
  have : χ a = i ∨ χ b = i ∨ χ d = i := by revert h1 h2 h3; generalize χ a = p; generalize χ b = q; generalize χ d = r; revert p q r i; decide
  exact this.imp (fun h => ⟨ha, h⟩) fun k => k.imp (fun h => ⟨hb, h⟩) fun h => ⟨hd, h⟩

theorem thrice_of_proper {χ : V → Fin 3} (h : Proper x S χ) {T M : Finset V} (hT : T ⊆ S) : Thrice x S T M :=
  ⟨fun i => {v | v ∈ S ∧ χ v = i}, label_class h, fun v hv => ⟨χ v, hT hv, rfl⟩, fun _ _ _ _ h1 h2 => h1.2.symm.trans h2.2⟩

/-! ### A common normal -/

/-- Two rays at a right angle have their common normal in the family, or it can be added. -/
theorem exists_normal (hx : IsRays x) {p q : V} (pq : Orth x p q) : ∃ (V' : Type) (x' : V' → E) (f : V ↪ V') (t : V'), IsRays x' ∧ (∀ v, x' (f v) = x v) ∧ Orth x' (f p) t ∧ Orth x' (f q) t := by
  obtain ⟨n, n0, np, nq⟩ := OneCut.exists_perp2 (hx.ne_zero p) (hx.not_parallel p q (hx.ne_of_orth pq))
  by_cases h : ∃ j, ∃ r : ℝ, x j = r • n
  · obtain ⟨j, r, hj⟩ := h
    refine ⟨V, x, Function.Embedding.refl V, j, hx, fun _ => rfl, ?_, ?_⟩
    · rw [Orth, hj, real_inner_comm, inner_smul_left]; simp [np]
    · rw [Orth, hj, real_inner_comm, inner_smul_left]; simp [nq]
  · push Not at h
    refine ⟨Option V, fun o => o.elim n x, Function.Embedding.some, none, ⟨fun o => ?_, fun o o' hne r => ?_⟩, fun _ => rfl, ?_, ?_⟩
    · cases o
      exacts [n0, hx.ne_zero _]
    · cases o <;> cases o'
      · exact absurd rfl hne
      · exact h _ r
      · rename_i j
        intro e
        have e : n = r • x j := e
        have r0 : r ≠ 0 := by rintro rfl; exact n0 (by rw [e, zero_smul])
        exact h j r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
      · exact hx.not_parallel _ _ (fun e => hne (congrArg some e)) r
    · rw [Orth, real_inner_comm]; exact np
    · rw [Orth, real_inner_comm]; exact nq

section pull
variable {V' : Type} {x' : V' → E} {f : V ↪ V'} (hf : ∀ v, x' (f v) = x v)
include hf

theorem orth_map {a b : V} : Orth x' (f a) (f b) ↔ Orth x a b := by rw [Orth, Orth, hf, hf]

/-- A colouring of the larger set is one of the smaller. -/
theorem pull [DecidableEq V'] {t : V'} {c : Set V'} (h : IsColouring x' (insert t (S.map f) : Finset V') c) : IsColouring x S {v | v ∈ S ∧ f v ∈ c} := by
  have m : ∀ a ∈ S, f a ∈ (insert t (S.map f) : Finset V') := fun a ha => Finset.mem_insert_of_mem (Finset.mem_map_of_mem f ha)
  refine ⟨fun a ha => ha.1, fun a ha b hb hab o => h.not_orth _ ha.2 _ hb.2 (fun e => hab (f.injective e)) ((orth_map hf).2 o), fun T hT hS => ?_⟩
  obtain ⟨i, hi⟩ := h.meets (fun i => f (T i)) (fun i j hij => (orth_map hf).2 (hT i j hij)) fun i => m _ (hS i)
  exact ⟨i, hS i, hi⟩

end pull

theorem card_normal {V' : Type} [DecidableEq V'] (f : V ↪ V') (t : V') (S : Finset V) : (insert t (S.map f)).card ≤ S.card + 1 := by
  simpa using Finset.card_insert_le t (S.map f)

end BalancedCuts
