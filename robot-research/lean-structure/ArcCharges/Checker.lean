import ArcCharges.Main
import ArcCharges.Data

/-! # The two tests as programs, and that they are right -/

open scoped InnerProductSpace
open TriangleRules FrameRings

namespace ArcCharges

section
variable {V : Type*} [DecidableEq V]

/-- The conditions on a charge, for a list `R` of right angles. -/
def validB (R : V → V → Bool) (c : Charge V) : Bool :=
  decide (c.len % 2 = 1) && (decide (c.kind ≠ .B) || decide (c.len = 5)) && (decide (c.kind ≠ .H) || decide (5 ≤ c.len)) &&
    (List.range c.len).all (fun i => R (c.at i) (c.at (i + 1))) &&
      (decide (c.kind = .A) || (List.range c.len).all fun i => decide (c.at i ≠ c.at (i + 2)))

/-- The arcs on the loop of `v` with their multiplicities. -/
def arcsAt (C : Book V) (v : V) : List (ℕ × Turn V) := C.flatMap fun p => (p.2.turns.filter fun τ => decide (τ.pivot = v)).map fun τ => (p.1, τ)

/-- The marked neighbours. -/
def ends (T : List (ℕ × Turn V)) : List V := (T.flatMap fun q => [q.2.left, q.2.right]).dedup

/-- The load from the list of arcs. -/
def sumAt (T : List (ℕ × Turn V)) (b : V → Bool) : ℕ := (T.map fun q => if q.2.hit b then q.1 else 0).sum

/-- The bit test on one loop: `S` is the set of the marks with bit 1. -/
def bitB (R : V → V → Bool) (D : ℕ) (T : List (ℕ × Turn V)) (N : List V) : Bool :=
  N.sublists.all fun S => (N.any fun a => N.any fun a' => R a a' && decide (a ∈ S) == decide (a' ∈ S)) || decide (sumAt T (fun a => decide (a ∈ S)) ≤ D)

/-- The sign test on one loop. -/
def signB (s : V → V → SignType) (D : ℕ) (T : List (ℕ × Turn V)) (N : List V) : Bool :=
  N.all fun c => decide (sumAt T (fun a => decide (0 ≤ s c a) && decide (a ≠ c)) ≤ D)

variable {C : Book V} {v : V}

theorem load_eq (C : Book V) (v : V) (b : V → Bool) : load C v b = sumAt (arcsAt C v) b := by
  unfold load sumAt arcsAt
  induction C with
  | nil => rfl
  | cons p C ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.map_append, List.sum_append]
    congr 1
    unfold Charge.uses
    induction p.2.turns with
    | nil => rfl
    | cons τ T ih =>
      rw [List.countP_cons, Nat.mul_add, ih]
      by_cases hv : τ.pivot = v <;> by_cases hh : τ.hit b <;> simp [hv, hh, Nat.add_comm]

theorem mem_ends {a : V} : a ∈ ends (arcsAt C v) ↔ Marks C v a := by
  unfold ends arcsAt Marks
  simp only [List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨q, ⟨p, hp, τ, ⟨h1, h2⟩, rfl⟩, h⟩; exact ⟨p, hp, τ, h1, h2, h⟩
  · rintro ⟨p, hp, τ, h1, h2, h⟩; exact ⟨_, ⟨p, hp, τ, ⟨h1, h2⟩, rfl⟩, h⟩

theorem sumAt_congr {b b' : V → Bool} (h : ∀ a, Marks C v a → b a = b' a) : sumAt (arcsAt C v) b = sumAt (arcsAt C v) b' := by
  unfold sumAt
  congr 1
  refine List.map_congr_left fun q hq => ?_
  have : ∀ a ∈ [q.2.left, q.2.right], b a = b' a := fun a ha => h a (mem_ends.1 (by
    unfold ends; rw [List.mem_dedup, List.mem_flatMap]; exact ⟨q, hq, ha⟩))
  unfold Turn.hit
  rw [this _ (by simp), this _ (by simp)]

theorem bitB_sound {R : V → V → Bool} {D : ℕ} (h : bitB R D (arcsAt C v) (ends (arcsAt C v)) = true) (b : V → Bool)
    (hb : ∀ a a', Marks C v a → Marks C v a' → R a a' = true → b a ≠ b a') : load C v b ≤ D := by
  unfold bitB at h
  rw [List.all_eq_true] at h
  have h := h ((ends (arcsAt C v)).filter b) (List.mem_sublists.2 List.filter_sublist)
  have e : ∀ a, Marks C v a → decide (a ∈ (ends (arcsAt C v)).filter b) = b a := fun a ha => by
    have := mem_ends.2 ha
    cases k : b a <;> simp [this, k]
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨a, ha, h⟩ := List.any_eq_true.1 h
    obtain ⟨a', ha', h⟩ := List.any_eq_true.1 h
    rw [e a (mem_ends.1 ha), e a' (mem_ends.1 ha')] at h
    exfalso
    have n := hb a a' (mem_ends.1 ha) (mem_ends.1 ha')
    cases hr : R a a' <;> cases h1 : b a <;> cases h2 : b a' <;> simp_all
  · rw [load_eq, ← sumAt_congr e]; exact of_decide_eq_true h

theorem signB_sound {s : V → V → V → SignType} {D : ℕ} (h : signB (s v) D (arcsAt C v) (ends (arcsAt C v)) = true) (c : V)
    (hc : Marks C v c) : load C v (after s v c) ≤ D := by
  unfold signB at h
  rw [List.all_eq_true] at h
  rw [load_eq]
  exact of_decide_eq_true (h c (mem_ends.2 hc))

theorem validB_sound {R : V → V → Bool} {x : V → E} (hx : Rays x) (hR : ∀ a b, R a b = true → ⟪x a, x b⟫_ℝ = 0) {c : Charge V}
    (h : validB R c = true) : c.Valid x := by
  unfold validB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have pos : 0 < c.len := by omega
  have md : ∀ i k, c.at (i + k) = c.at (i % c.len + k) := fun i k => by unfold Charge.at; rw [Nat.mod_add_mod]
  refine ⟨fun i => hx.ne_zero _, fun i => ?_, Nat.odd_iff.2 h1, fun k => ?_, fun k => ?_, fun k i => ?_⟩
  · have := hR _ _ (h4 (i % c.len) (Nat.mod_lt _ pos))
    rwa [← md i 1, ← show c.at i = c.at (i % c.len) from md i 0] at this
  · exact h2.resolve_left fun n => n k
  · exact h3.resolve_left fun n => n k
  · have := h5.resolve_left k (i % c.len) (Nat.mod_lt _ pos)
    rw [← md i 2, ← show c.at i = c.at (i % c.len) from md i 0] at this
    exact hx.apart _ _ this

/-- All conditions of the bit test. -/
def bitCheck (R : V → V → Bool) (C : Book V) (P : List V) (D : ℕ) : Bool :=
  C.all (fun p => validB R p.2 && decide (0 < p.1) && p.2.turns.all fun τ => decide (τ.pivot ∈ P)) &&
    P.all fun v => bitB R D (arcsAt C v) (ends (arcsAt C v))

/-- All conditions of the sign test. -/
def signCheck (R : V → V → Bool) (s : V → V → V → SignType) (C : Book V) (P : List V) (D : ℕ) : Bool :=
  C.all (fun p => validB R p.2 && decide (0 < p.1) && p.2.turns.all fun τ => decide (τ.pivot ∈ P)) &&
    P.all fun v => signB (s v) D (arcsAt C v) (ends (arcsAt C v))

theorem first_part {R : V → V → Bool} {C : Book V} {P : List V} {x : V → E} (hx : Rays x) (hR : ∀ a b, R a b = true → ⟪x a, x b⟫_ℝ = 0)
    (h : (C.all fun p => validB R p.2 && decide (0 < p.1) && p.2.turns.all fun τ => decide (τ.pivot ∈ P)) = true) :
    (∀ p ∈ C, p.2.Valid x) ∧ (∀ p ∈ C, 0 < p.1) ∧ PivotsIn C P.toFinset := by
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨fun p hp => validB_sound hx hR (h p hp).1.1, fun p hp => (h p hp).1.2, fun p hp τ hτ => List.mem_toFinset.2 ((h p hp).2 τ hτ)⟩

/-- The marks lie in the plane of the pivot. -/
theorem marks_orth {R : V → V → Bool} {C : Book V} (h : ∀ p ∈ C, validB R p.2 = true) {v a : V} (ha : Marks C v a) :
    R v a = true ∨ R a v = true := by
  obtain ⟨p, hp, τ, hτ, rfl, ha⟩ := ha
  obtain ⟨far, i, rfl⟩ := turns_cases hτ
  have h := h p hp
  unfold validB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have pos : 0 < p.2.len := by omega
  have md : ∀ i k, p.2.at (i + k) = p.2.at (i % p.2.len + k) := fun i k => by unfold Charge.at; rw [Nat.mod_add_mod]
  have all : ∀ i, R (p.2.at i) (p.2.at (i + 1)) = true := fun i => by
    have := h4 (i % p.2.len) (Nat.mod_lt _ pos)
    rwa [← md i 1, ← show p.2.at i = p.2.at (i % p.2.len) from md i 0] at this
  rcases ha with rfl | rfl
  · right
    have := all (i + (p.2.len - 1))
    rwa [show i + (p.2.len - 1) + 1 = i + p.2.len by omega, p.2.at_add_len] at this
  · exact Or.inl (all i)

/-- **The program for section 3 is right**: every gap of every system with the listed right angles has load at most `D`. -/
theorem bitCheck_load {R : V → V → Bool} {C : Book V} {P : List V} {D : ℕ} (h : bitCheck R C P D = true) {x : V → E} (hx : Rays x)
    (hR : ∀ a b, R a b = true → ⟪x a, x b⟫_ℝ = 0) : (∀ p ∈ C, p.2.Valid x) ∧ (∀ p ∈ C, 0 < p.1) ∧ PivotsIn C P.toFinset ∧
      ∀ v ∈ P.toFinset, ∀ f g, Generic x C v f g → load C v (fun a => bit f g (x a)) ≤ D := by
  unfold bitCheck at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := first_part hx hR h.1
  refine ⟨h1, h2, h3, fun v hv f g hg => ?_⟩
  refine bitB_sound (List.all_eq_true.1 h.2 v (List.mem_toFinset.1 hv)) _ fun a a' ma ma' r => ?_
  have hv : ∀ b, Marks C v b → ⟪x v, x b⟫_ℝ = 0 := by
    rintro b ⟨p, hp, τ, hτ, rfl, hb⟩
    have := (h1 p hp).onLoop hτ
    rcases hb with rfl | rfl
    exacts [this.left_orth, this.right_orth]
  exact bits_split h1 hg a a' ⟨ma, hv a ma⟩ ⟨ma', hv a' ma'⟩ ⟨ma', hR _ _ r⟩

/-- **The program for section 4 is right.** -/
theorem signCheck_load {R : V → V → Bool} {s : V → V → V → SignType} {C : Book V} {P : List V} {D : ℕ} (h : signCheck R s C P D = true) {x : V → E}
    (hx : Rays x) (hR : ∀ a b, R a b = true → ⟪x a, x b⟫_ℝ = 0)
    (hs : ∀ v, ∃ e : SignType, e ≠ 0 ∧ ∀ a b, (R v a = true ∨ R a v = true) → (R v b = true ∨ R b v = true) →
      SignType.sign (side (x v) (x a) (x b)) = e * s v a b) : (∀ p ∈ C, p.2.Valid x) ∧ (∀ p ∈ C, 0 < p.1) ∧ PivotsIn C P.toFinset ∧
      ∀ v ∈ P.toFinset, ∀ f g, Generic x C v f g → load C v (fun a => bit f g (x a)) ≤ D := by
  unfold signCheck at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := first_part hx hR h.1
  have h0 : ∀ p ∈ C, validB R p.2 = true := fun p hp => by
    have := List.all_eq_true.1 h.1 p hp
    rw [Bool.and_eq_true, Bool.and_eq_true] at this; exact this.1.1
  refine ⟨h1, h2, h3, fun v hv f g hg => ?_⟩
  obtain ⟨e, he, hs⟩ := hs v
  rcases load_after h1 hg (fun a b _ _ => hx.apart a b) he (fun a b ma mb => hs a b (marks_orth h0 ma) (marks_orth h0 mb)) with n | ⟨c, hc, n⟩
  · rw [load_zero n]; exact Nat.zero_le _
  · rw [n]; exact signB_sound (List.all_eq_true.1 h.2 v (List.mem_toFinset.1 hv)) c hc

/-- Is the load exactly `D` just after every mark, and is there a mark? -/
def exactB (s : V → V → SignType) (D : ℕ) (T : List (ℕ × Turn V)) (N : List V) : Bool :=
  decide (0 < N.length) && N.all fun c => decide (sumAt T (fun a => decide (0 ≤ s c a) && decide (a ≠ c)) = D)

/-- **Exact loads**: every gap of every system with the listed right angles and signs has load `D`. -/
theorem exact_load {R : V → V → Bool} {s : V → V → V → SignType} {C : Book V} {D : ℕ} (h0 : ∀ p ∈ C, validB R p.2 = true) {v : V}
    (h : exactB (s v) D (arcsAt C v) (ends (arcsAt C v)) = true) {x : V → E} (hx : Rays x) (hR : ∀ a b, R a b = true → ⟪x a, x b⟫_ℝ = 0)
    (hs : ∃ e : SignType, e ≠ 0 ∧ ∀ a b, (R v a = true ∨ R a v = true) → (R v b = true ∨ R b v = true) →
      SignType.sign (side (x v) (x a) (x b)) = e * s v a b) {f g : E} (hg : Generic x C v f g) : load C v (fun a => bit f g (x a)) = D := by
  unfold exactB at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨e, he, hs⟩ := hs
  rcases load_after (fun p hp => validB_sound hx hR (h0 p hp)) hg (fun a b _ _ => hx.apart a b) he
    (fun a b ma mb => hs a b (marks_orth h0 ma) (marks_orth h0 mb)) with n | ⟨c, hc, n⟩
  · obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos h.1
    exact absurd (mem_ends.1 ha) (n a)
  · rw [n, load_eq]; exact of_decide_eq_true (List.all_eq_true.1 h.2 c (mem_ends.2 hc))

end

end ArcCharges
