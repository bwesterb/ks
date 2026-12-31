import OneFailure.Statement
import CosineField.General
import OneCut.Small

/-! # Three compulsory pairs, at any order (section 1), and the doubly blocked pair at a single blocker (section 2) -/

open scoped InnerProductSpace
open TriangleRules CosineField

namespace OneFailure

variable {V : Type} {G : SimpleGraph V} {S : Set V} {F : Fin 3 → V}

theorem Base.swap {a b c : V} (h : Base G a b c) : Base G a c b := ⟨h.2.1, h.1, h.2.2.symm⟩
theorem Base.rot {a b c : V} (h : Base G a b c) : Base G b a c := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- The third index. -/
theorem third_index : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l = i ∨ l = j ∨ l = k := by decide

/-- No colouring, in terms of bases. -/
def NoColouring (G : SimpleGraph V) : Prop := ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) → ∃ a b d, Base G a b d ∧ a ∉ c ∧ b ∉ c ∧ d ∉ c

theorem noColouring_of_ks {x : V → E} (hx : IsKS x) : NoColouring (orthGraph x) := fun c hc => by
  obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx.uncolourable c fun v hv w hw e o => hc v hv w hw ⟨e, o⟩
  exact ⟨u, v, w, ⟨⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩⟩, h7, h8, h9⟩

theorem square_of_ks {x : V → E} (hx : IsKS x) : OneCut.NoSquare (orthGraph x) := OneCut.noSquare_orthGraph ⟨hx.ne_zero, hx.not_parallel⟩

section Graph
variable (sq : OneCut.NoSquare G) (h : IsOneFailure G S F)
include sq h

/-- A member of `S` blocks at most one axis (it would be the third axis). -/
theorem blocker_one {s : V} (hs : s ∈ S) {i j : Fin 3} (hij : i ≠ j) (h1 : G.Adj (F i) s) : ¬G.Adj (F j) s := fun h2 => by
  obtain ⟨k, ki, kj, -⟩ := third_index i j hij
  exact sq s (F i) (F k) (F j) (fun e => h.out k (e ▸ hs)) (h.base i j hij).ne h1.symm (h.base i k ki.symm) (h.base k j kj) h2

/-- A base with a blocker of an axis that does not contain this axis is disjoint from `F`. -/
theorem base_disjoint {i : Fin 3} {s y z : V} (hs : s ∈ S) (hi : G.Adj (F i) s) (hb : Base G s y z) (hy : F i ≠ y) (hz : F i ≠ z) :
    ∀ j, F j ≠ s ∧ F j ≠ y ∧ F j ≠ z := fun j => by
  refine ⟨fun e => h.out j (e ▸ hs), fun e => ?_, fun e => ?_⟩ <;> by_cases hij : i = j
  · exact hy (hij ▸ e)
  · exact blocker_one sq h hs hij hi (e ▸ hb.1.symm)
  · exact hz (hij ▸ e)
  · exact blocker_one sq h hs hij hi (e ▸ hb.2.1.symm)

/-- The two other rays of such a base are interior. -/
theorem interior_left {i : Fin 3} {s y z : V} (hi : G.Adj (F i) s) (hb : Base G s y z) (hd : ∀ j, F j ≠ s ∧ F j ≠ y ∧ F j ≠ z) :
    Interior G F y := fun j => by
  refine ⟨(hd j).2.1.symm, fun a => ?_⟩
  by_cases hij : i = j
  · subst hij
    exact sq (F i) s z y (hd i).2.2 hb.1.ne hi hb.2.1 hb.2.2.symm a
  · exact sq s (F i) (F j) y (hd j).1.symm (hd i).2.1 hi.symm (h.base i j hij) a.symm hb.1.symm

/-- **The exchange behind sections 1 and 2.**  A set `M` that contains a leaf of every base at a blocker of `F i` disjoint from `F`, has no two joined
members, and is joined neither to the axis nor to the members of `S` that do not block it: it would give a colouring. -/
theorem no_picks (hu : NoColouring G) (i : Fin 3) {M : Set V}
    (pick : ∀ s y z, s ∈ S → G.Adj (F i) s → Base G s y z → (∀ j, F j ≠ s ∧ F j ≠ y ∧ F j ≠ z) → y ∈ M ∨ z ∈ M)
    (indep : ∀ v ∈ M, ∀ w ∈ M, ¬G.Adj v w) (axis : ∀ v ∈ M, ¬G.Adj v (F i)) (free : ∀ v ∈ M, ¬BlockedOff G S (F i) v) : False := by
  let c : Set V := {v | v = F i ∨ (v ∈ S ∧ ¬G.Adj (F i) v) ∨ v ∈ M}
  obtain ⟨a, b, d, hb, ha', hb', hd'⟩ := hu c (by
    rintro v (rfl | ⟨hv, nv⟩ | hv) w (rfl | ⟨hw, nw⟩ | hw) a
    · exact G.loopless.irrefl _ a
    · exact nw a
    · exact axis w hw a.symm
    · exact nv a.symm
    · exact h.indep v hv w hw a
    · exact free w hw ⟨v, hv, nv, a.symm⟩
    · exact axis v hv a
    · exact free v hv ⟨w, hw, nw, a⟩
    · exact indep v hv w hw a)
  have key : ∀ s y z, Base G s y z → s ∉ c → y ∉ c → z ∉ c → s ∉ S := fun s y z hb h1 h2 h3 hs => by
    have hi : G.Adj (F i) s := by by_contra hn; exact h1 (Or.inr (Or.inl ⟨hs, hn⟩))
    have hd := base_disjoint sq h hs hi hb (fun e => h2 (Or.inl e.symm)) fun e => h3 (Or.inl e.symm)
    rcases pick s y z hs hi hb hd with m | m
    exacts [h2 (Or.inr (Or.inr m)), h3 (Or.inr (Or.inr m))]
  rcases h.met a b d hb with m | m | m | m
  · exact key a b d hb ha' hb' hd' m
  · exact key b a d hb.rot hb' ha' hd' m
  · exact key d a b hb.swap.rot hd' ha' hb' m
  · rcases m i with e | e | e
    exacts [ha' (Or.inl e.symm), hb' (Or.inl e.symm), hd' (Or.inl e.symm)]

/-- **Every axis has a blocker** (else it could be added). -/
theorem blockers_nonempty (hu : NoColouring G) (i : Fin 3) : (blockers G S (F i)).Nonempty := by
  by_contra hn
  exact no_picks sq h hu i (M := ∅) (fun s _ _ hs hi _ _ => (hn ⟨s, hs, hi⟩).elim) (by simp) (by simp) (by simp)

/-- **A single blocker: some pair has both leaves blocked by the others.** -/
theorem both_blocked (hu : NoColouring G) {i : Fin 3} {s : V} (hs : ∀ a, a ∈ blockers G S (F i) ↔ a = s) :
    ∃ y z, Base G s y z ∧ (∀ j, F j ≠ s ∧ F j ≠ y ∧ F j ≠ z) ∧ BlockedOff G S (F i) y ∧ BlockedOff G S (F i) z := by
  classical
  by_contra hcon
  push Not at hcon
  have hsS := (hs s).2 rfl
  -- one free leaf in every base at `s`
  let U : Finset V → Prop := fun t => ∃ y z, t = {s, y, z} ∧ Base G s y z ∧ ∀ j, F j ≠ s ∧ F j ≠ y ∧ F j ≠ z
  have ex : ∀ t, U t → ∃ m m', t = {s, m, m'} ∧ Base G s m m' ∧ (∀ j, F j ≠ s ∧ F j ≠ m ∧ F j ≠ m') ∧ ¬BlockedOff G S (F i) m := by
    rintro t ⟨y, z, rfl, hb, hd⟩
    by_cases c : BlockedOff G S (F i) y
    · exact ⟨z, y, by ext w; simp; tauto, hb.swap, fun j => ⟨(hd j).1, (hd j).2.2, (hd j).2.1⟩, hcon y z hb hd c⟩
    · exact ⟨y, z, rfl, hb, hd, c⟩
  choose m m' e1 e2 e3 e4 using ex
  refine no_picks sq h hu i (M := {v | ∃ t ht, v = m t ht}) ?_ ?_ ?_ ?_
  · intro r y z hr hi hb hd
    obtain rfl := (hs r).1 ⟨hr, hi⟩
    have ht : U {r, y, z} := ⟨y, z, rfl, hb, hd⟩
    have : m _ ht ∈ ({r, y, z} : Finset V) := (Finset.ext_iff.1 (e1 _ ht) _).2 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e | e
    · exact absurd e.symm (e2 _ ht).1.ne
    · exact Or.inl ⟨_, ht, e.symm⟩
    · exact Or.inr ⟨_, ht, e.symm⟩
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ a
    -- the leaves of two bases at `s` that are joined are the two leaves of one base
    have h1 : m' t ht = m t' ht' := by
      by_contra ne
      exact sq (m' t ht) (m t ht) (m t' ht') s ne (e2 t ht).1.symm.ne (e2 t ht).2.2.symm a (e2 t' ht').1.symm (e2 t ht).2.1
    have h2 : m' t' ht' = m t ht := by
      by_contra ne
      exact sq (m' t' ht') (m t' ht') (m t ht) s ne (e2 t' ht').1.symm.ne (e2 t' ht').2.2.symm a.symm (e2 t ht).1.symm (e2 t' ht').2.1
    have : t = t' := by rw [e1 t ht, e1 t' ht', h1, h2]; ext w; simp; tauto
    subst this
    exact G.loopless.irrefl _ a
  · rintro _ ⟨t, ht, rfl⟩ a
    exact (interior_left sq h hsS.2 (e2 t ht) (e3 t ht) i).2 a
  · rintro _ ⟨t, ht, rfl⟩
    exact e4 t ht

end Graph

/-! ### Geometry -/

/-- Inner products from the coordinates in a base (the vectors need not have length 1). -/
theorem parseval {a b c : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) (p q : E) :
    ⟪p, q⟫_ℝ = ⟪p, a⟫_ℝ * ⟪a, q⟫_ℝ / ⟪a, a⟫_ℝ + ⟪p, b⟫_ℝ * ⟪b, q⟫_ℝ / ⟪b, b⟫_ℝ + ⟪p, c⟫_ℝ * ⟪c, q⟫_ℝ / ⟪c, c⟫_ℝ := by
  have he : IsAxes ![a, b, c] := by
    refine ⟨fun i => by fin_cases i <;> assumption, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | rwa [real_inner_comm]
  obtain ⟨B, hB⟩ := he.basis
  have := B.sum_inner_mul_inner p q
  rw [Fin.sum_univ_three, hB, hB, hB] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, real_inner_smul_left, real_inner_smul_right] at this
  rw [← this]
  simp only [real_inner_self_eq_norm_sq]
  field_simp

/-- The squared overlaps with a base add up to 1. -/
theorem base_sum {p a b c : E} (hp : p ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) :
    cosSq p a + cosSq p b + cosSq p c = 1 := by
  have := parseval ha hb hc hab hac hbc p p
  rw [real_inner_comm p a, real_inner_comm p b, real_inner_comm p c] at this
  have h0 := (real_inner_self_pos.2 hp).ne'
  unfold cosSq
  simp only [← real_inner_self_eq_norm_sq]
  have e : ∀ t u : ℝ, t ^ 2 / (⟪p, p⟫_ℝ * u) = (t * t / u) / ⟪p, p⟫_ℝ := fun t u => by rw [div_div, mul_comm u, sq]
  rw [e, e, e, ← add_div, ← add_div, div_eq_one_iff_eq h0]
  exact this.symm

/-- If `m`, `m'` are at a right angle and their squared overlaps with `f` add up to at least 1, then `f` is in their plane; so a common perpendicular `s` of `f`
and `m` is at a right angle to `m'` too, if `f` and `m'` are not at a right angle. -/
theorem plane_of_half {f m m' s : E} (f0 : f ≠ 0) (m0 : m ≠ 0) (m0' : m' ≠ 0) (o : ⟪m, m'⟫_ℝ = 0) (hc : 1 ≤ cosSq f m + cosSq f m') (sf : ⟪s, f⟫_ℝ = 0)
    (sm : ⟪s, m⟫_ℝ = 0) (hf : ⟪f, m'⟫_ℝ ≠ 0) : ⟪s, m'⟫_ℝ = 0 := by
  have nf : (0 : ℝ) < ⟪f, f⟫_ℝ := real_inner_self_pos.2 f0
  have nm : (0 : ℝ) < ⟪m, m⟫_ℝ := real_inner_self_pos.2 m0
  have nm' : (0 : ℝ) < ⟪m', m'⟫_ℝ := real_inner_self_pos.2 m0'
  set p := f - (⟪f, m⟫_ℝ / ⟪m, m⟫_ℝ) • m - (⟪f, m'⟫_ℝ / ⟪m', m'⟫_ℝ) • m' with hp
  have o' : ⟪m', m⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
  have e : ⟪p, p⟫_ℝ = ⟪f, f⟫_ℝ * (1 - (cosSq f m + cosSq f m')) := by
    simp only [hp, cosSq, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, o, o', ← real_inner_self_eq_norm_sq]
    rw [real_inner_comm f m, real_inner_comm f m']
    field_simp
    ring
  have p0 : p = 0 := inner_self_eq_zero.1 (le_antisymm (by rw [e]; exact mul_nonpos_of_nonneg_of_nonpos nf.le (by linarith)) real_inner_self_nonneg)
  have := congrArg (fun q => ⟪s, q⟫_ℝ) p0
  simp only [hp, inner_sub_right, real_inner_smul_right, sf, sm, inner_zero_right, mul_zero, zero_sub, sub_zero, neg_eq_zero, mul_eq_zero, div_eq_zero_iff] at this
  rcases this with (h | h) | h
  exacts [absurd h hf, absurd h nm'.ne', h]

section Space
variable {x : V → E} (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F)
include hx h

/-- **Three compulsory pairs, at any order (section 1).**  For each axis `F i` of the missed base some base `{s, y, z}`, `s` a blocker of `F i`, disjoint
from `F`, in which *every* maximizer of the overlap with `F i` is blocked by a member of `S` that does not block `F i`.  No bound on the number of rays, no
criticality; `S` need not be maximal. -/
theorem compulsory (i : Fin 3) : ∃ s y z, Compulsory x S F i s y z := by
  classical
  have sq := square_of_ks hx
  by_contra hcon
  push Not at hcon
  let U : Finset V → Prop := fun t => ∃ s y z, t = {s, y, z} ∧ (s ∈ S ∧ (orthGraph x).Adj (F i) s) ∧ Base (orthGraph x) s y z ∧ ∀ j, F j ≠ s ∧ F j ≠ y ∧ F j ≠ z
  have ex : ∀ t, U t → ∃ s m m', t = {s, m, m'} ∧ (s ∈ S ∧ (orthGraph x).Adj (F i) s) ∧ Base (orthGraph x) s m m' ∧ (∀ j, F j ≠ s ∧ F j ≠ m ∧ F j ≠ m') ∧
      cosSq (x (F i)) (x m') ≤ cosSq (x (F i)) (x m) ∧ ¬BlockedOff (orthGraph x) S (F i) m := by
    rintro t ⟨s, y, z, rfl, hs, hb, hd⟩
    have hd' : ∀ j, F j ≠ s ∧ F j ≠ z ∧ F j ≠ y := fun j => ⟨(hd j).1, (hd j).2.2, (hd j).2.1⟩
    have sw : ({s, y, z} : Finset V) = {s, z, y} := by ext w; simp; tauto
    by_contra hn
    push Not at hn
    exact hcon s y z ⟨hs, hb, hd, ⟨interior_left sq h hs.2 hb hd, interior_left sq h hs.2 hb.swap hd'⟩,
      ⟨fun hy => h.indep s hs.1 y hy hb.1, fun hz => h.indep s hs.1 z hz hb.2.1⟩, hn s y z rfl hs hb hd, hn s z y sw hs hb.swap hd'⟩
  choose s m m' e1 e2 e3 e4 e5 e6 using ex
  have f0 := hx.ne_zero (F i)
  -- the chosen leaf has squared overlap at least 1/2
  have half : ∀ t ht, 1 / 2 ≤ cosSq (x (F i)) (x (m t ht)) := fun t ht => by
    have := base_sum f0 (hx.ne_zero (s t ht)) (hx.ne_zero (m t ht)) (hx.ne_zero (m' t ht)) (e3 t ht).1.2 (e3 t ht).2.1.2 (e3 t ht).2.2.2
    have h0 := (cosSq_eq_zero f0 (hx.ne_zero (s t ht))).2 (e2 t ht).2.2
    linarith [e5 t ht]
  have nz : ∀ t ht, ⟪x (F i), x (m t ht)⟫_ℝ ≠ 0 := fun t ht o => by
    have := half t ht
    rw [(cosSq_eq_zero f0 (hx.ne_zero _)).2 o] at this; norm_num at this
  -- two chosen leaves at a right angle: the centre of the first is joined to both
  have both : ∀ t ht t' ht', (orthGraph x).Adj (m t ht) (m t' ht') → (orthGraph x).Adj (s t ht) (m t' ht') := fun t ht t' ht' a => by
    have o := plane_of_half f0 (hx.ne_zero _) (hx.ne_zero _) a.2 (by linarith [half t ht, half t' ht']) (by rw [real_inner_comm]; exact (e2 t ht).2.2)
      (e3 t ht).1.2 (nz t' ht')
    refine ⟨fun e => nz t' ht' ?_, o⟩
    rw [← e]; exact (e2 t ht).2.2
  have opp : ∀ t ht t' ht', (orthGraph x).Adj (m t ht) (m t' ht') → m' t ht = m t' ht' := fun t ht t' ht' a => by
    by_contra ne
    exact sq (m' t ht) (m t ht) (m t' ht') (s t ht) ne (e3 t ht).1.symm.ne (e3 t ht).2.2.symm a (both t ht t' ht' a).symm (e3 t ht).2.1
  refine no_picks sq h (noColouring_of_ks hx) i (M := {v | ∃ t ht, v = m t ht}) ?_ ?_ ?_ ?_
  · intro r y z hr hi hb hd
    have ht : U {r, y, z} := ⟨r, y, z, rfl, ⟨hr, hi⟩, hb, hd⟩
    have : m _ ht ∈ ({r, y, z} : Finset V) := (Finset.ext_iff.1 (e1 _ ht) _).2 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e | e
    · exact absurd (by rw [e]; exact hi.2) (nz _ ht)
    · exact Or.inl ⟨_, ht, e.symm⟩
    · exact Or.inr ⟨_, ht, e.symm⟩
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ a
    have h1 := opp t ht t' ht' a
    have h2 := opp t' ht' t ht a.symm
    have h3 : s t ht = s t' ht' := by
      by_contra ne
      exact sq (s t ht) (m t ht) (s t' ht') (m t' ht') ne a.ne (e3 t ht).1 (both t' ht' t ht a.symm).symm (e3 t' ht').1 (both t ht t' ht' a).symm
    have : t = t' := by rw [e1 t ht, e1 t' ht', h1, h2, h3]; ext w; simp; tauto
    subst this
    exact (orthGraph x).loopless.irrefl _ a
  · rintro _ ⟨t, ht, rfl⟩ a
    exact nz t ht (by rw [real_inner_comm]; exact a.2)
  · rintro _ ⟨t, ht, rfl⟩
    exact e6 t ht

end Space

end OneFailure
