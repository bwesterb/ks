import RepairPaths.Frame

/-! # Private rays between the steps (075c, section 1) -/

open scoped InnerProductSpace
open TriangleRules Cutting

namespace RepairPaths

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S : Set V} {F : Fin 3 → V} {a : V}

section One
variable {p : Path x T S a}

/-- Only the own blocker of the step is a selected neighbour of `P i`, before the last step. -/
lemma Path.Shortest.only_P (h : p.Shortest) (hx : IsRays x) (hT : Realizes x T) {i : ℕ} (hi : i + 1 < p.len) {v : V} (hv : v ∈ S)
    (e : ⟪x (p.P i), x v⟫_ℝ = 0) : v = p.y i := by
  by_cases ha : ⟪x a, x v⟫_ℝ = 0
  · exact (p.step i (by omega)).unique hx hT ha e
  · exact absurd e (h.not_end hi ⟨hv, ha⟩)

lemma Path.Shortest.only_Q (h : p.Shortest) (hx : IsRays x) (hT : Realizes x T) {i : ℕ} (hi : i + 1 < p.len) {v : V} (hv : v ∈ S)
    (e : ⟪x (p.Q (i + 1)), x v⟫_ℝ = 0) : v = p.y (i + 1) := by
  by_cases ha : ⟪x a, x v⟫_ℝ = 0
  · exact (p.step (i + 1) hi).symm.unique hx hT ha e
  · exact absurd (ip_zero_comm e) (h.not_start hi ⟨hv, ha⟩)

/-- An option of a step with the blocker of the step as only selected neighbour is in no other listed base, if `a` is in every missed base. -/
lemma IsStep.priv {b : Finset V} {y P Q : V} (s : IsStep x T S a b y P Q) (hx : IsRays x) (hT : Realizes x T) (hS : Indep x S)
    (hm : ∀ t ∈ T, (∀ v ∈ t, v ∉ S) → a ∈ t) (h : ∀ v ∈ S, ⟪x P, x v⟫_ℝ = 0 → v = y) : ∀ t, t ∈ T ∧ P ∈ t → t = b := by
  rintro t ⟨ht, hP⟩
  have nS : P ∉ S := fun hP' => s.yP (hS.unique hT s.listed s.mem_y s.mem_P s.blocker.1 hP')
  obtain ⟨v, hv, vS⟩ : ∃ v ∈ t, v ∈ S := by
    by_contra hn; push Not at hn
    have hat := hm t ht hn
    have : a ≠ P := fun e => s.avoids (e ▸ s.mem_P)
    exact s.ne_P hx hT ((hT t ht).2.2 a hat P hP this)
  have vP : v ≠ P := fun e => nS (e ▸ vS)
  have : v = y := h v vS ((hT t ht).2.2 P hP v hv vP.symm)
  subst this
  exact (base_eq hx hT s.listed ht vP s.mem_y s.mem_P hv hP).symm

end One

/-- An option of a step at an axis is interior. -/
lemma OneMissed.interior (h : OneMissed x T S F) {i : Fin 3} {b : Finset V} {y P Q : V} (s : IsStep x T S (F i) b y P Q) :
    Interior x F P := by
  have ne : ∀ j, ⟪x (F j), x P⟫_ℝ ≠ 0 := by
    intro j
    by_cases ij : i = j
    · subst ij; exact s.ne_P h.rays h.bases
    intro e
    obtain ⟨k, ik, jk⟩ : ∃ k, i ≠ k ∧ j ≠ k := (by decide : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k) i j
    have q := (h.tri ij ik jk).parseval (x y) (x P)
    rw [e, s.blocker.2, (s.tri h.bases).uv] at q
    simp only [zero_mul, mul_zero, zero_div, zero_add] at q
    have kk := ip_pos (h.rays.ne_zero (F k))
    have q' := q.symm
    rw [div_eq_zero_iff, mul_eq_zero] at q'
    rcases q' with (e' | e') | e'
    · exact h.blocker_ne ik s.blocker e'
    · have : P = F i := (h.tri jk (Ne.symm ij) (Ne.symm ik)).third h.rays e e'
      exact s.avoids (this ▸ s.mem_P)
    · exact kk.ne' e'
  refine fun j => ⟨ne j, fun e => ?_⟩
  obtain ⟨k, jk⟩ : ∃ k, k ≠ j := exists_ne j
  exact ne k (by rw [e]; exact h.orth jk)

/-- A base of a step at an axis is disjoint from `F`. -/
lemma OneMissed.step_away (h : OneMissed x T S F) {i : Fin 3} {b : Finset V} {y P Q : V} (s : IsStep x T S (F i) b y P Q) :
    b ∈ sides x T S F := by
  refine mem_sides.2 ⟨mem_away.2 ⟨s.listed, fun j hj => ?_⟩, i, y, s.mem_y, s.blocker⟩
  rcases mem_three (h.bases b s.listed).1 s.mem_y s.mem_P s.mem_Q s.yP s.yQ s.PQ hj with e | e | e
  · exact h.missed j (e ▸ s.blocker.1)
  · exact (h.interior s j).2 e.symm
  · exact (h.interior s.symm j).2 e.symm

/-- The three paths together. -/
abbrev Steps (p : ∀ i, Path x T S (F i)) := Σ i : Fin 3, Fin (p i).len

/-- Two consecutive steps of one of the three paths. -/
abbrev Links (p : ∀ i, Path x T S (F i)) := Σ i : Fin 3, Fin ((p i).len - 1)

/-- The two rays of a link: the forced option of a step (`false`) and the option that it blocks in the next step (`true`). -/
def linkRay (p : ∀ i, Path x T S (F i)) : Links p × Bool → V
  | (⟨i, n⟩, false) => (p i).P n
  | (⟨i, n⟩, true) => (p i).Q (n + 1)

section Three
variable {p : ∀ i, Path x T S (F i)}

/-- **The paths use different bases.** -/
theorem OneMissed.bases_differ (h : OneMissed x T S F) (hp : ∀ i, (p i).Shortest) :
    Function.Injective fun s : Steps p => (p s.1).b s.2 := by
  rintro ⟨i, n⟩ ⟨j, m⟩ e
  dsimp only at e
  have s := (p i).step n n.2
  have s' := (p j).step m m.2
  have hy : (p i).y n = (p j).y m := h.indep.unique h.bases s.listed s.mem_y (e ▸ s'.mem_y) s.blocker.1 s'.blocker.1
  have ij : i = j := by
    by_contra ij
    exact h.blocker_ne ij s.blocker (by rw [hy]; exact s'.blocker.2)
  subst ij
  have hC : Positive x (blockers x S (F i)) := by
    obtain ⟨o, ho⟩ := h.positive
    exact ⟨o, fun u hu v hv => ho u hu.1 v hv.1⟩
  have := (hp i).base_once h.rays h.bases h.indep hC n.2 m.2 e
  exact congrArg (Sigma.mk i) (Fin.ext this)

/-- The step whose base contains a ray of a link. -/
def linkStep (p : ∀ i, Path x T S (F i)) : Links p × Bool → Steps p
  | (⟨i, n⟩, false) => ⟨i, ⟨n, by omega⟩⟩
  | (⟨i, n⟩, true) => ⟨i, ⟨n + 1, by omega⟩⟩

/-- A ray of a link is only in the base of its step. -/
lemma OneMissed.link_base (h : OneMissed x T S F) (hp : ∀ i, (p i).Shortest) (l : Links p × Bool) :
    ∀ t, t ∈ T ∧ linkRay p l ∈ t ↔ t = (p (linkStep p l).1).b (linkStep p l).2 := by
  have hm : ∀ i, ∀ t ∈ T, (∀ v ∈ t, v ∉ S) → F i ∈ t := fun i t ht hn => h.only t ht hn i
  obtain ⟨⟨i, n⟩, c⟩ := l
  have hn := n.2
  intro t
  cases c
  · have s := (p i).step n (by omega)
    refine ⟨s.priv h.rays h.bases h.indep (hm i) (fun v hv => (hp i).only_P h.rays h.bases (by omega) hv) t, ?_⟩
    rintro rfl; exact ⟨s.listed, s.mem_P⟩
  · have s := (p i).step (n + 1) (by omega)
    refine ⟨s.symm.priv h.rays h.bases h.indep (hm i) (fun v hv => (hp i).only_Q h.rays h.bases (by omega) hv) t, ?_⟩
    rintro rfl; exact ⟨s.listed, s.mem_Q⟩

/-- **The links use different rays.** -/
theorem OneMissed.link_rays_differ (h : OneMissed x T S F) (hp : ∀ i, (p i).Shortest) : Function.Injective (linkRay p) := by
  intro l l' e
  have h1 := (h.link_base hp l _).2 rfl
  rw [e] at h1
  have h2 := h.bases_differ hp ((h.link_base hp l' _).1 h1)
  obtain ⟨⟨i, n⟩, c⟩ := l
  obtain ⟨⟨j, m⟩, c'⟩ := l'
  cases c <;> cases c'
  · simp only [linkStep, Sigma.mk.injEq] at h2
    obtain ⟨rfl, h2⟩ := h2
    simp only [heq_eq_eq, Fin.mk.injEq] at h2
    rw [Fin.ext h2]
  · exfalso
    simp only [linkStep, Sigma.mk.injEq] at h2
    obtain ⟨rfl, h2⟩ := h2
    simp only [heq_eq_eq, Fin.mk.injEq] at h2
    simp only [linkRay, h2] at e
    exact ((p i).step (m + 1) (by omega)).PQ e
  · exfalso
    simp only [linkStep, Sigma.mk.injEq] at h2
    obtain ⟨rfl, h2⟩ := h2
    simp only [heq_eq_eq, Fin.mk.injEq] at h2
    simp only [linkRay, h2] at e
    exact ((p i).step m (by omega)).PQ e.symm
  · simp only [linkStep, Sigma.mk.injEq] at h2
    obtain ⟨rfl, h2⟩ := h2
    simp only [heq_eq_eq, Fin.mk.injEq, Nat.add_right_cancel_iff] at h2
    rw [Fin.ext h2]

/-- **The rays of a link**: private, interior, with one selected neighbour. -/
theorem OneMissed.link_ray (h : OneMissed x T S F) (hp : ∀ i, (p i).Shortest) (l : Links p × Bool) :
    Private T (linkRay p l) ∧ Interior x F (linkRay p l) ∧ OneBlocker x S (linkRay p l) := by
  refine ⟨⟨_, (h.link_base hp l _).2 rfl, fun t ht => (h.link_base hp l t).1 ht⟩, ?_⟩
  obtain ⟨⟨i, n⟩, c⟩ := l
  have hn := n.2
  cases c
  · have s := (p i).step n (by omega)
    exact ⟨h.interior s, _, ⟨s.blocker.1, ip_zero_comm (s.tri h.bases).uv⟩, fun v hv => (hp i).only_P h.rays h.bases (by omega) hv.1 hv.2⟩
  · have s := (p i).step (n + 1) (by omega)
    exact ⟨h.interior s.symm, _, ⟨s.blocker.1, ip_zero_comm (s.tri h.bases).uw⟩,
      fun v hv => (hp i).only_Q h.rays h.bases (by omega) hv.1 hv.2⟩

/-- **The pentagon of a link** through the axis: the right angle between its two rays is in no listed base, and it is an edge of the pentagon
`F i, y, P, Q', y'`. -/
theorem OneMissed.link_pentagon (h : OneMissed x T S F) (hp : ∀ i, (p i).Shortest) (i : Fin 3) (n : Fin ((p i).len - 1)) :
    ⟪x (linkRay p (⟨i, n⟩, false)), x (linkRay p (⟨i, n⟩, true))⟫_ℝ = 0 ∧
    (¬∃ t ∈ T, linkRay p (⟨i, n⟩, false) ∈ t ∧ linkRay p (⟨i, n⟩, true) ∈ t) ∧
    Pentagon x ![F i, (p i).y n, linkRay p (⟨i, n⟩, false), linkRay p (⟨i, n⟩, true), (p i).y (n + 1)] := by
  have hn := n.2
  have s := (p i).step n (by omega)
  have s' := (p i).step (n + 1) (by omega)
  have l := (p i).link n (by omega)
  have yy : (p i).y n ≠ (p i).y (n + 1) := by
    intro e
    -- then `Q'` is at a right angle to `y` and `P`, so it is `Q`
    have : (p i).Q (n + 1) = (p i).Q n := (s.tri h.bases).third h.rays (by rw [e]; exact (s'.tri h.bases).uw) l
    have b := (h.link_base hp (⟨i, n⟩, true) ((p i).b n)).1 ⟨s.listed, by
      change (p i).Q (n + 1) ∈ _; rw [this]; exact s.mem_Q⟩
    have := h.bases_differ hp (a₁ := ⟨i, ⟨n, by omega⟩⟩) (a₂ := ⟨i, ⟨n + 1, by omega⟩⟩) b
    simp at this
  refine ⟨l, ?_, ?_⟩
  · rintro ⟨t, ht, h1, h2⟩
    have e1 := (h.link_base hp (⟨i, n⟩, false) t).1 ⟨ht, h1⟩
    have e2 := (h.link_base hp (⟨i, n⟩, true) t).1 ⟨ht, h2⟩
    have := h.bases_differ hp (e1.symm.trans e2)
    simp [linkStep] at this
  · have y1 := s.blocker; have y2 := s'.blocker
    intro j
    fin_cases j
    · exact ⟨y1.2, s.ne_P h.rays h.bases⟩
    · exact ⟨(s.tri h.bases).uv, fun e => yy ((hp i).only_Q h.rays h.bases (by omega) y1.1 (ip_zero_comm e))⟩
    · exact ⟨l, fun e => yy ((hp i).only_P h.rays h.bases (by omega) y2.1 e).symm⟩
    · exact ⟨ip_zero_comm (s'.tri h.bases).uw, fun e => s'.ne_Q h.rays h.bases (ip_zero_comm e)⟩
    · exact ⟨ip_zero_comm y2.2, h.indep _ y2.1 _ y1.1 yy.symm⟩

end Three

end RepairPaths
