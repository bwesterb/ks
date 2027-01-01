import ExceptionalBases.Statement

/-! # Rays, coordinates, the 25 old rays, generation -/

open TriangleRules BowTies BalancedCuts
open Exchange.Examples (vec dot ck z inner_vec)
open scoped InnerProductSpace

namespace ExceptionalBases

/-- Three rays of Conway and Kochen at right angles are a triangle of their graph. -/
theorem triple_clique {a b d : Fin 31} (h1 : (orthGraph ck).Adj a b) (h2 : (orthGraph ck).Adj a d) (h3 : (orthGraph ck).Adj b d) : (orthGraph ck).IsNClique 3 ({a, b, d} : Finset (Fin 31)) :=
  SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h2, h3⟩

theorem clique_mem {G : SimpleGraph (Fin 31)} {i : DecidableEq (Fin 31)} {j : DecidableRel G.Adj} {s : Finset (Fin 31)} (h : G.IsNClique 3 s) : s ∈ G.cliqueFinset 3 := SimpleGraph.mem_cliqueFinset_iff.2 h

theorem triple_out {i a b d : Fin 31} (h1 : a ≠ i) (h2 : b ≠ i) (h3 : d ≠ i) : i ∉ ({a, b, d} : Finset (Fin 31)) := by simp [h1.symm, h2.symm, h3.symm]

theorem triple_cases {j a b d : Fin 31} (h : j ∈ ({a, b, d} : Finset (Fin 31))) : j = a ∨ j = b ∨ j = d := by simpa using h

open Classical

theorem rays : IsRays ray := by
  refine ⟨fun v => v.rep_nonzero, fun v w n r h => n ?_⟩
  rw [← Projectivization.mk_rep v, ← Projectivization.mk_rep w, Projectivization.mk_eq_mk_iff']
  have r0 : r ≠ 0 := fun k => w.rep_nonzero (by have := h; rw [k, zero_smul] at this; exact this)
  refine ⟨r⁻¹, ?_⟩
  have h : w.rep = r • v.rep := h
  rw [h, smul_smul, inv_mul_cancel₀ r0, one_smul]

/-! ### Coordinates -/

variable {v w : Ray} {p q : ℤ × ℤ × ℤ} {X X' S S' t : Finset Ray}

theorem At.ne (h : At v p) : vec p ≠ 0 := fun k => by
  obtain ⟨c, -, e⟩ := h
  rw [k, smul_zero] at e
  exact rays.ne_zero v e

theorem at_point (h : vec p ≠ 0) : At (point p) p := by
  rw [point, dif_pos h]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ (vec p) h
  exact ⟨a, a.ne_zero, ha.symm⟩

theorem at_unique (h : At v p) (k : At w p) : v = w := by
  by_contra n
  obtain ⟨c, c0, e⟩ := h
  obtain ⟨d, -, e'⟩ := k
  exact rays.not_parallel v w n (d * c⁻¹) (by rw [e, e', smul_smul, mul_assoc, inv_mul_cancel₀ c0, mul_one])

theorem orth_at (h : At v p) (k : At w q) : Orth ray v w ↔ dot p q = 0 := by
  obtain ⟨c, c0, e⟩ := h
  obtain ⟨d, d0, e'⟩ := k
  rw [Orth, e, e', real_inner_smul_left, real_inner_smul_right, inner_vec]
  simp [c0, d0]

/-- The vector product of whole vectors. -/
def cross (p q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (p.2.1 * q.2.2 - p.2.2 * q.2.1, p.2.2 * q.1 - p.1 * q.2.2, p.1 * q.2.1 - p.2.1 * q.1)

theorem vec_zero : vec p = 0 ↔ p = (0, 0, 0) := by
  obtain ⟨a, b, c⟩ := p
  constructor
  · intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    have h2 := congrFun (congrArg WithLp.ofLp h) 2
    simp [vec] at h0 h1 h2
    simp [h0, h1, h2]
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    ext i; fin_cases i <;> simp [vec]

/-- Parallel whole vectors are one ray. -/
theorem eq_of_cross (h : At v p) (k : At w q) (c : cross p q = (0, 0, 0)) : v = w := by
  have p0 : p ≠ (0, 0, 0) := fun e => h.ne (vec_zero.2 e)
  have q0 : q ≠ (0, 0, 0) := fun e => k.ne (vec_zero.2 e)
  have same : ∃ m n : ℤ, n ≠ 0 ∧ m ≠ 0 ∧ m * p.1 = n * q.1 ∧ m * p.2.1 = n * q.2.1 ∧ m * p.2.2 = n * q.2.2 := by
    obtain ⟨a, b, d⟩ := p
    obtain ⟨a', b', d'⟩ := q
    simp only [cross, Prod.mk.injEq] at c
    simp only [ne_eq, Prod.mk.injEq] at p0 q0
    obtain ⟨c1, c2, c3⟩ := c
    have key : ∀ x x' : ℤ, x ≠ 0 → (x * b' = x' * b) → (x * a' = x' * a) → (x * d' = x' * d) → x' ≠ 0 := fun x x' hx h1 h2 h3 e => by
      subst e
      simp only [zero_mul, mul_eq_zero, hx, false_or] at h1 h2 h3
      exact q0 ⟨h2, h1, h3⟩
    by_cases a0 : a = 0
    · by_cases b0 : b = 0
      · have d0 : d ≠ 0 := fun e => p0 ⟨a0, b0, e⟩
        exact ⟨d', d, d0, key d d' d0 (by linarith) (by linarith) (by ring), by simp only; linarith, by simp only; linarith, by ring⟩
      · exact ⟨b', b, b0, key b b' b0 (by ring) (by linarith) (by linarith), by simp only; linarith, by ring, by simp only; linarith⟩
    · exact ⟨a', a, a0, key a a' a0 (by linarith) (by ring) (by linarith), by ring, by simp only; linarith, by simp only; linarith⟩
  obtain ⟨m, n, n0, m0, e1, e2, e3⟩ := same
  have n0' : (n : ℝ) ≠ 0 := by exact_mod_cast n0
  have m0' : (m : ℝ) ≠ 0 := by exact_mod_cast m0
  have e : (m : ℝ) • vec p = (n : ℝ) • vec q := by
    ext i
    fin_cases i <;> simp only [vec, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exacts [by exact_mod_cast e1, by exact_mod_cast e2, by exact_mod_cast e3]
  refine at_unique h ?_
  obtain ⟨d, d0, e'⟩ := k
  refine ⟨d * ((n : ℝ)⁻¹ * m), mul_ne_zero d0 (mul_ne_zero (inv_ne_zero n0') m0'), ?_⟩
  rw [e', mul_smul, mul_smul, e, smul_smul (n : ℝ)⁻¹, inv_mul_cancel₀ n0', one_smul]

/-- **The common normal** of two rational rays. -/
theorem rational_normal {a b : Ray} (ab : a ≠ b) (ha : Rational a) (hb : Rational b) (h1 : Orth ray v a) (h2 : Orth ray v b) : Rational v := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  have c0 : vec (cross p q) ≠ 0 := fun k => ab (eq_of_cross hp hq (vec_zero.1 k))
  have h := at_point c0
  have : v = point (cross p q) := normal_unique rays ab h1 h2 ((orth_at h hp).2 (by simp only [dot, cross]; ring)) ((orth_at h hq).2 (by simp only [dot, cross]; ring))
  exact ⟨_, this ▸ h⟩

/-! ### The old rays -/

theorem list_ne : ∀ p ∈ oldList, p ≠ (0, 0, 0) := by decide +kernel
theorem list_cross : ∀ p ∈ oldList, ∀ q ∈ oldList, p ≠ q → cross p q ≠ (0, 0, 0) := by decide +kernel
theorem list_near : ∀ p ∈ oldList, ∃ q ∈ yuList, dot p q = 0 := by decide +kernel
theorem list_card : oldList.toFinset.card = 25 := by decide +kernel
theorem yu_old : ∀ p ∈ yuList, p ∈ oldList := by decide +kernel

theorem at_old (h : p ∈ oldList) : At (point p) p := at_point fun k => list_ne p h (vec_zero.1 k)

theorem mem_Z : v ∈ Z ↔ ∃ p ∈ oldList, At v p := by
  simp only [Z, Finset.mem_image, List.mem_toFinset]
  exact ⟨fun ⟨p, h, e⟩ => ⟨p, h, e ▸ at_old h⟩, fun ⟨p, h, k⟩ => ⟨p, h, at_unique (at_old h) k⟩⟩

theorem mem_Y : v ∈ Y ↔ ∃ p ∈ yuList, At v p := by
  simp only [Y, Finset.mem_image, List.mem_toFinset]
  exact ⟨fun ⟨p, h, e⟩ => ⟨p, h, e ▸ at_old (yu_old p h)⟩, fun ⟨p, h, k⟩ => ⟨p, h, at_unique (at_old (yu_old p h)) k⟩⟩

theorem Y_sub : Y ⊆ Z := fun _ h => by
  obtain ⟨p, hp, k⟩ := mem_Y.1 h
  exact mem_Z.2 ⟨p, yu_old p hp, k⟩

theorem card_Z : Z.card = 25 := by
  rw [Z, Finset.card_image_of_injOn, list_card]
  intro p hp q hq e
  rw [Finset.mem_coe, List.mem_toFinset] at hp hq
  by_contra n
  have h := at_old hp
  rw [show point p = point q from e] at h
  have : ∀ {v}, At v p → At v q → cross p q = (0, 0, 0) := fun {v} ⟨c, c0, e⟩ ⟨d, d0, e'⟩ => by
    have h := e.symm.trans e'
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    have h2 := congrFun (congrArg WithLp.ofLp h) 2
    simp only [vec, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have z : ∀ a b a' b' : ℤ, c * a = d * a' → c * b = d * b' → a * b' - b * a' = 0 := fun a b a' b' h1 h2 => by
      have : c * d * ((a : ℝ) * b' - b * a') = 0 := by linear_combination d * b' * h1 - d * a' * h2
      have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero c0 d0)
      exact_mod_cast this
    simp only [cross, Prod.mk.injEq]
    exact ⟨z _ _ _ _ h1 h2, z _ _ _ _ h2 h0, z _ _ _ _ h0 h1⟩
  exact list_cross p hp q hq n (this h (at_old hq))

/-- Every old ray has a neighbour among the thirteen. -/
theorem old_near (h : v ∈ Z) : ∃ y ∈ Y, Orth ray v y := by
  obtain ⟨p, hp, k⟩ := mem_Z.1 h
  obtain ⟨q, hq, o⟩ := list_near p hp
  have hq' := at_old (yu_old q hq)
  exact ⟨point q, mem_Y.2 ⟨q, hq, hq'⟩, (orth_at k hq').2 o⟩

theorem rational_old (h : v ∈ Z) : Rational v := by
  obtain ⟨p, -, k⟩ := mem_Z.1 h
  exact ⟨p, k⟩

/-! ### Old and new rays, generation -/

theorem mem_old : v ∈ old X ↔ v ∈ X ∧ v ∈ Z := Finset.mem_inter
theorem mem_new : v ∈ new X ↔ v ∈ X ∧ v ∉ Z := Finset.mem_sdiff

theorem card_split (X : Finset Ray) : (old X).card + (new X).card = X.card := Finset.card_inter_add_card_sdiff _ _

theorem union_split {P K : Finset Ray} (hP : P ⊆ Z) (hK : ∀ v ∈ K, v ∉ Z) : old (P ∪ K) = P ∧ new (P ∪ K) = K := by
  constructor <;> ext v
  · rw [mem_old, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_right fun k => hK v k h.2, fun h => ⟨Or.inl h, hP h⟩⟩
  · rw [mem_new, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left fun k => h.2 (hP k), fun h => ⟨Or.inr h, hK v h⟩⟩

theorem Gen.mono (h : Gen X S v) (a : X ⊆ X') (b : S ⊆ S') : Gen X' S' v := by
  induction h with
  | base h => exact .base (b h)
  | step h n _ _ o o' k k' => exact .step (a h) n k k' o o'

theorem Gen.mem (h : Gen X S v) (a : S ⊆ X) : v ∈ X := by
  cases h with
  | base h => exact a h
  | step h => exact h

theorem Gen.rational (h : Gen X S v) (a : ∀ s ∈ S, Rational s) : Rational v := by
  induction h with
  | base h => exact a _ h
  | step _ n _ _ o o' k k' => exact rational_normal n k k' o o'

theorem Closed.rational (h : Closed X v) : Rational v := Gen.rational h fun _ k => rational_old (mem_old.1 k).2
theorem Closed.mem (h : Closed X v) : v ∈ X := Gen.mem h Finset.inter_subset_left
theorem Closed.mono (h : Closed X v) (a : X ⊆ X') : Closed X' v := Gen.mono h a (Finset.inter_subset_inter_right a)
theorem Supported.mono (h : Supported X v) (a : old X ⊆ old X') : Supported X' v := by
  obtain ⟨p, hp, o⟩ := h
  exact ⟨p, a hp, o⟩

theorem Uncol.mono (h : Uncol X) (a : X ⊆ X') : Uncol X' := fun ⟨_, hc⟩ => h ⟨_, restrict a hc⟩

/-! ### Bases -/

theorem IsBasis.at (h : IsBasis t) (hv : v ∈ t) : ∃ b c, Base ray v b c ∧ t = {v, b, c} := by
  obtain ⟨a, b, c, B, rfl⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨b, c, B, rfl⟩
  · exact ⟨a, c, B.rot, Finset.insert_comm _ _ _⟩
  · exact ⟨a, b, B.swap.rot, by ext w; simp; tauto⟩

theorem IsBasis.orth (h : IsBasis t) (hv : v ∈ t) (hw : w ∈ t) (n : v ≠ w) : Orth ray v w := by
  obtain ⟨b, c, B, rfl⟩ := h.at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  exacts [absurd rfl n, B.1, B.2.1]

theorem IsBasis.card (h : IsBasis t) : t.card = 3 := by
  obtain ⟨a, b, c, B, rfl⟩ := h
  exact Finset.card_eq_three.2 ⟨a, b, c, rays.ne_of_orth B.1, rays.ne_of_orth B.2.1, rays.ne_of_orth B.2.2, rfl⟩

/-- A ray at right angles to two rays of a base is the third. -/
theorem IsBasis.third (h : IsBasis t) {a b : Ray} (ha : a ∈ t) (hb : b ∈ t) (ab : a ≠ b) (h1 : Orth ray v a) (h2 : Orth ray v b) : v ∈ t := by
  obtain ⟨c, d, B, rfl⟩ := h.at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢
  rcases hb with rfl | rfl | rfl
  · exact absurd rfl ab
  · exact Or.inr (Or.inr (normal_unique rays ab h1 h2 (orth_symm B.2.1) (orth_symm B.2.2)))
  · exact Or.inr (Or.inl (normal_unique rays ab h1 h2 (orth_symm B.1) B.2.2))

/-- Two bases with two common rays are equal. -/
theorem IsBasis.eq {s : Finset Ray} (h : IsBasis t) (k : IsBasis s) (n : v ≠ w) (vt : v ∈ t) (wt : w ∈ t) (vs : v ∈ s) (ws : w ∈ s) : t = s :=
  Finset.eq_of_subset_of_card_le (fun u hu => by
    by_cases a : u = v
    · exact a ▸ vs
    by_cases b : u = w
    · exact b ▸ ws
    exact k.third vs ws n (h.orth hu vt a) (h.orth hu wt b)) (by rw [h.card, k.card])

/-! ### Needed rays -/

theorem agree_empty : FiveShared.Agree ray X ∅ ↔ ∃ c, IsColouring ray X c :=
  ⟨fun ⟨c, _, hc, _⟩ => ⟨c, hc⟩, fun ⟨c, hc⟩ => ⟨c, ∅, hc, mkCol (by simp) (by simp) (by simp), by simp⟩⟩

theorem needed_base (h : Uncol X) (k : ∃ c, IsColouring ray (X.erase v) c) : ∃ t, IsBasis t ∧ v ∈ t ∧ t ⊆ X := by
  have := FiveShared.covered_of rays (A := X) (B := ∅) (v := v) (fun a => h (agree_empty.1 a)) (by rw [Finset.erase_eq_of_notMem (Finset.notMem_empty v)]; exact agree_empty.2 k)
  rcases this with ⟨hv, a, ha, b, hb, B⟩ | ⟨hv, -⟩
  · refine ⟨{v, a, b}, ⟨v, a, b, B, rfl⟩, by simp, fun w hw => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · exact absurd hv (Finset.notMem_empty v)

theorem needed_degree (h : Uncol X) (hv : v ∈ X) (k : ∃ c, IsColouring ray (X.erase v) c) : ¬∃ a b, ∀ w ∈ X, Orth ray v w → w = a ∨ w = b := by
  rintro ⟨a, b, l⟩
  refine FiveShared.degree_of rays (A := X) (B := ∅) (v := v) (fun a => h (agree_empty.1 a)) (by rw [Finset.erase_eq_of_notMem (Finset.notMem_empty v)]; exact agree_empty.2 k) ⟨a, b, fun w hw => ?_⟩
  rcases hw.2 with q | q
  · exact l w q.2 hw.1
  · exact absurd q.1 (Finset.notMem_empty v)

/-! ### Conway and Kochen -/

/-- **Every ray of Conway and Kochen is needed**: a part without a colouring is the whole. -/
theorem IsCK.whole (h : IsCK X) (k : Uncol X') (s : X' ⊆ X) : X' = X := by
  obtain ⟨U, σ, inj, rfl, hσ⟩ := h
  refine Finset.Subset.antisymm s fun w hw => ?_
  by_contra n
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
  have orth : ∀ i j, Orth ray (σ i) (σ j) ↔ ⟪ck i, ck j⟫_ℝ = 0 := fun i j => by
    obtain ⟨c, c0, e⟩ := hσ i
    obtain ⟨d, d0, e'⟩ := hσ j
    rw [Orth, e, e', real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map]
    simp [c0, d0]
  obtain ⟨S, hS, h1, h2⟩ := ClosedNeighbourhood.Examples.ck_critical.needed i
  have idx : ∀ v ∈ X', ∃ j, j ≠ i ∧ σ j = v := fun v hv => by
    obtain ⟨j, -, e⟩ := Finset.mem_image.1 (s hv)
    exact ⟨j, fun k => n (by rw [← k, e]; exact hv), e⟩
  refine k ⟨{v | v ∈ X' ∧ ∃ j ∈ S, σ j = v}, mkCol (fun a ha => ha.1) ?_ fun a ha b hb d hd B => ?_⟩
  · rintro _ ⟨-, a, ha, rfl⟩ _ ⟨-, b, hb, rfl⟩ o
    exact h1 a ha b hb (orthGraph_adj.2 ⟨fun e => rays.ne_of_orth o (congrArg σ e), (orth a b).1 o⟩)
  · obtain ⟨a, ai, rfl⟩ := idx a ha
    obtain ⟨b, bi, rfl⟩ := idx b hb
    obtain ⟨d, di, rfl⟩ := idx d hd
    have adj : ∀ {a b}, Orth ray (σ a) (σ b) → (orthGraph ck).Adj a b := fun {a b} o => orthGraph_adj.2 ⟨fun e => rays.ne_of_orth o (congrArg σ e), (orth a b).1 o⟩
    obtain ⟨j, hj, jS⟩ := h2 _ (clique_mem (triple_clique (adj B.1) (adj B.2.1) (adj B.2.2))) (triple_out ai bi di)
    replace hj := triple_cases hj
    rcases hj with rfl | rfl | rfl
    exacts [Or.inl ⟨ha, _, jS, rfl⟩, Or.inr (Or.inl ⟨hb, _, jS, rfl⟩), Or.inr (Or.inr ⟨hd, _, jS, rfl⟩)]

theorem IsCK.card (h : IsCK X) : X.card = 31 := by
  obtain ⟨U, σ, inj, rfl, -⟩ := h
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

end ExceptionalBases
