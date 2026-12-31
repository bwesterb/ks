import RepairPaths.Private
import RepairPaths.Angles

/-! # Main theorems (math-model 075 and 075c) -/

open scoped InnerProductSpace
open TriangleRules Cutting

namespace RepairPaths

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S : Set V} {a : V}

/-- **075, section 1.**  `S` independent and `a` in every listed base that `S` misses: no colouring contains `a` and the members of `S` that are
not at a right angle to `a`, if and only if there is a path. -/
theorem repair_fails_iff (hx : IsRays x) (hT : Realizes x T) (hS : Indep x S) (ha : ∀ t ∈ T, (∀ v ∈ t, v ∉ S) → a ∈ t) :
    ¬Repairable x T S a ↔ Nonempty (Path x T S a) :=
  ⟨exists_path hx hT hS ha, fun ⟨p⟩ => p.not_repairable hT⟩

section Three
variable {F : Fin 3 → V} {p : ∀ i, Path x T S (F i)}

lemma card_steps (p : ∀ i, Path x T S (F i)) : Fintype.card (Steps p) = ∑ i, (p i).len := by simp

/-- **075, end of section 2**: `k₁ + k₂ + k₃` is at most the number of listed bases disjoint from `F`; here even with a blocker of an axis. -/
theorem OneMissed.sum_le_sides (h : OneMissed x T S F) (hp : ∀ i, (p i).Shortest) : ∑ i, (p i).len ≤ (sides x T S F).card := by
  rw [← card_steps, ← Finset.card_univ]
  exact Finset.card_le_card_of_injOn _ (fun s _ => h.step_away ((p s.1).step s.2 s.2.2)) (h.bases_differ hp).injOn

/-- **075c, the theorem**: `t ≥ K + 3`. -/
theorem OneMissed.three_more (h : OneMissed x T S F) (hp : ∀ i, (p i).Shortest) : ∑ i, (p i).len + 3 ≤ (away T F).card := by
  have := h.sum_le_sides hp; have := h.sides_add_three.1; omega

/-- **Equality `t = K + 3`** (end of section 2): every base with a blocker of an axis is on a path, and in a suitable frame along `F` the three
other bases are either three interior bases that omit the octants 1, 2, 3, or three bases with a ray of negative sign in the three planes. -/
theorem OneMissed.equality (h : OneMissed x T S F) (hp : ∀ i, (p i).Shortest) (he : (away T F).card = ∑ i, (p i).len + 3) :
    (∀ b ∈ sides x T S F, ∃ i, ∃ n < (p i).len, b = (p i).b n) ∧ ∃ e w, Kinds x T S F e w ∧ ∃ t : Fin 3 → Finset V,
      (∀ s, s ∈ away T F ∧ s ∉ sides x T S F ↔ ∃ i, s = t i) ∧
      ((∀ i, w (t i) = .inl i.succ) ∨ ∀ i, w (t i) = .inr (i, true)) := by
  classical
  have h1 := h.sum_le_sides hp; have h2 := h.sides_add_three
  refine ⟨fun b hb => ?_, h2.2 (by omega)⟩
  have e : Finset.univ.image (fun s : Steps p => (p s.1).b s.2) = sides x T S F := by
    refine Finset.eq_of_subset_of_card_le (fun b hb => ?_) ?_
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hb
      exact h.step_away ((p s.1).step s.2 s.2.2)
    · rw [Finset.card_image_of_injective _ (h.bases_differ hp), Finset.card_univ, card_steps]; omega
  rw [← e] at hb
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨s.1, s.2, s.2.2, rfl⟩

/-- **075c, the `K - 3` extra pairs**: their `2K - 6` rays are different; each is private, interior and at a right angle to one selected ray.
The pairs themselves: `OneMissed.link_pentagon`. -/
theorem OneMissed.extra_pairs (h : OneMissed x T S F) (hp : ∀ i, (p i).Shortest) :
    Fintype.card (Links p) + 3 = ∑ i, (p i).len ∧ Function.Injective (linkRay p) ∧
      ∀ l, Private T (linkRay p l) ∧ Interior x F (linkRay p l) ∧ OneBlocker x S (linkRay p l) := by
  refine ⟨?_, h.link_rays_differ hp, h.link_ray hp⟩
  have a := (p 0).pos; have b := (p 1).pos; have c := (p 2).pos
  simp only [Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_three]
  omega

theorem OneMissed.exists_shortest (h : OneMissed x T S F) : ∃ p : ∀ i, Path x T S (F i), ∀ i, (p i).Shortest :=
  ⟨fun i => (RepairPaths.exists_shortest (h.exists_path i)).choose, fun i => (RepairPaths.exists_shortest (h.exists_path i)).choose_spec⟩

lemma two_le_of_not_oneStep {q : Path x T S a} (h : ¬OneStep x T S a) : 2 ≤ q.len := by
  have := q.pos
  by_contra hh
  exact h ⟨q, by omega⟩

/-- **No obstruction of one step at any axis**: at least nine listed bases are disjoint from `F`, and at least six rays are private, interior and
have one selected neighbour. -/
theorem OneMissed.nine (h : OneMissed x T S F) (h1 : ∀ i, ¬OneStep x T S (F i)) : 9 ≤ (away T F).card ∧
    ∃ W : Finset V, 6 ≤ W.card ∧ ∀ v ∈ W, Private T v ∧ Interior x F v ∧ OneBlocker x S v := by
  classical
  obtain ⟨p, hp⟩ := h.exists_shortest
  have a := two_le_of_not_oneStep (q := p 0) (h1 0); have b := two_le_of_not_oneStep (q := p 1) (h1 1)
  have c := two_le_of_not_oneStep (q := p 2) (h1 2)
  have t := h.three_more hp
  obtain ⟨e1, e2, e3⟩ := h.extra_pairs hp
  rw [Fin.sum_univ_three] at t e1
  refine ⟨by omega, Finset.univ.image (linkRay p), ?_, fun v hv => ?_⟩
  · rw [Finset.card_image_of_injective _ e2, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]; omega
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hv; exact e3 l

/-- The bases that meet `F`: `F` itself and one for each shared axis. -/
theorem OneMissed.away_add_shared (h : OneMissed x T S F) (J : Finset (Fin 3)) (hJ : ∀ i ∈ J, Shared T (F i)) :
    (away T F).card + J.card + 1 ≤ T.card := by
  classical
  obtain ⟨f, hf, m⟩ := h.listed
  have ex : ∀ i, ∃ t, i ∈ J → t ∈ T ∧ t ≠ f ∧ F i ∈ t := by
    intro i
    by_cases hi : i ∈ J
    · obtain ⟨t, ht, t', ht', ne, h1, h2⟩ := hJ i hi
      by_cases e : t = f
      · exact ⟨t', fun _ => ⟨ht', fun e' => ne (e.trans e'.symm), h2⟩⟩
      · exact ⟨t, fun _ => ⟨ht, e, h1⟩⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose g hg using ex
  have inj : Set.InjOn g J := by
    intro i hi j hj e
    by_contra ij
    obtain ⟨a, b, c⟩ := hg i hi
    obtain ⟨-, -, c'⟩ := hg j hj
    rw [← e] at c'
    exact b (base_eq h.rays h.bases a hf (h.injective.ne ij) c c' ((m _).2 ⟨i, rfl⟩) ((m _).2 ⟨j, rfl⟩))
  have d : Disjoint (away T F) (insert f (J.image g)) := by
    rw [Finset.disjoint_left]
    intro t ht h'
    have hn := (mem_away.1 ht).2
    rcases Finset.mem_insert.1 h' with rfl | h'
    · exact hn 0 ((m _).2 ⟨0, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h'
      exact hn i (hg i hi).2.2
  have nf : f ∉ J.image g := fun h' => by
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h'
    exact (hg i hi).2.1 e
  have := Finset.card_le_card (Finset.union_subset (s := away T F) (t := insert f (J.image g)) (u := T) (fun t ht => (mem_away.1 ht).1) (by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact hf
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht; exact (hg i hi).1))
  rw [Finset.card_union_of_disjoint d, Finset.card_insert_of_notMem nf, Finset.card_image_of_injOn inj] at this
  omega

/-- **Twelve bases, three shared axes**: there is an obstruction of one step. -/
theorem OneMissed.twelve (h : OneMissed x T S F) (h12 : T.card ≤ 12) (hs : ∀ i, Shared T (F i)) : ∃ i, OneStep x T S (F i) := by
  by_contra hn
  push Not at hn
  have := (h.nine hn).1
  have := h.away_add_shared Finset.univ fun i _ => hs i
  simp at this; omega

/-- **Twelve bases, two shared axes and no obstruction of one step**: all shortest paths have two steps, `t = 9`, and the patterns are those of
`OneMissed.equality`. -/
theorem OneMissed.twelve_two (h : OneMissed x T S F) (h12 : T.card ≤ 12) {i j : Fin 3} (hij : i ≠ j) (hi : Shared T (F i))
    (hj : Shared T (F j)) (h1 : ∀ i, ¬OneStep x T S (F i)) (hp : ∀ i, (p i).Shortest) :
    (∀ i, (p i).len = 2) ∧ (away T F).card = 9 ∧ (away T F).card = ∑ i, (p i).len + 3 := by
  have a := two_le_of_not_oneStep (q := p 0) (h1 0); have b := two_le_of_not_oneStep (q := p 1) (h1 1)
  have c := two_le_of_not_oneStep (q := p 2) (h1 2)
  have t := h.three_more hp
  have s := h.away_add_shared {i, j} (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro _ (rfl | rfl) <;> assumption)
  rw [Finset.card_pair hij] at s
  rw [Fin.sum_univ_three] at t ⊢
  refine ⟨fun i => ?_, by omega, by omega⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- **A selection by a cap**: if the open 45 degree cap of a pole is independent (it always is) and misses only the listed base `F`, then all of
the above applies. -/
theorem oneMissed_of_cap (hx : IsRays x) (hT : Realizes x T) (hU : VectorUncolourable x T) {q : E} (hq : q ≠ 0) (hF : Function.Injective F)
    (hl : ∃ t ∈ T, ∀ v, v ∈ t ↔ ∃ i, v = F i) (hm : ∀ i, F i ∉ cap x q) (ho : ∀ t ∈ T, (∀ v ∈ t, v ∉ cap x q) → ∀ i, F i ∈ t) :
    OneMissed x T (cap x q) F :=
  ⟨hx, hT, hU, fun u hu v hv _ e => by
    have := cap_pos_pair hx hq hu hv; rw [e, mul_zero] at this; exact lt_irrefl _ this, cap_positive hx hq, hF, hl, hm, ho⟩

end Three

end RepairPaths
