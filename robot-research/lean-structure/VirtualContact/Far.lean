import PentagonCut.Octants

/-!
# One more far base

`far_four`: if two different rays are 1 in every colouring of `F`, then for EVERY ray `v` at least four bases of `F` avoid `v` and all rays at a right angle
to `v` (055c has three, and four at the two rays themselves).

Suppose there are three.  In general position the four selections of 055c about the axis `v` are then the three classes missed by the three
bases, and one colouring, which contains a forced ray `y` not at a right angle to `v`.  Number the classes around the axis by `ZMod 4`: the labels of the nine
rays of the three bases add up to the label of `y` (`total`).  Turn the axes past the azimuth of one of the nine rays: the label of `y` is unchanged,
and one, two or three of the nine labels go up by one.  Contradiction.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open PentagonCut (Coords Sel sgn ForcedAt)

namespace VirtualContact

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {v : V}

/-- The number of the class with the signs of `p`, `q`. -/
noncomputable def lb (p q : ℝ) : ZMod 4 := if 0 < p then (if 0 < q then 0 else 3) else if 0 < q then 1 else 2

/-- The number of a class. -/
def lk (k : Bool × Bool) : ZMod 4 := if k.1 then (if k.2 then 0 else 3) else if k.2 then 1 else 2

lemma lk_inj : Function.Injective lk := by unfold Function.Injective; decide

open Classical in
/-- The bases that avoid `v` and its neighbours. -/
noncomputable def farB (x : V → E) (F : Finset (Finset V)) (v : V) : Finset (Finset V) := {t ∈ F | v ∉ t ∧ ∀ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0}

lemma mem_farB {t : Finset V} : t ∈ farB x F v ↔ t ∈ F ∧ v ∉ t ∧ ∀ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0 := by unfold farB; simp

lemma lb_of {A B C : V → ℝ} {N : ℝ} (H : Coords x v A B C N) {a : V} (hA : A a ≠ 0) {k : Bool × Bool} (h : a ∈ Sel v A B C k) :
    lb (A a * B a) (A a * C a) = lk k := by
  obtain ⟨hne, h1, h2, -⟩ := h
  have p0 := mul_ne_zero hA (H.gen a hne).1
  have q0 := mul_ne_zero hA (H.gen a hne).2
  obtain ⟨s, t⟩ := k
  have u : ∀ (s : Bool) (r : ℝ), r ≠ 0 → 0 ≤ sgn s * r → (0 < r ↔ s = true) := fun s r hr h => by
    cases s
    · simp only [sgn] at h; constructor
      · intro h'; norm_num at h; linarith
      · intro h'; cases h'
    · simp only [sgn, ite_true, one_mul] at h; exact ⟨fun _ => rfl, fun _ => lt_of_le_of_ne h hr.symm⟩
  unfold lb lk
  simp only [u s _ p0 h1, u t _ q0 h2]

lemma sum_lk (k : Bool × Bool) : ∑ l ∈ Finset.univ.erase k, lk l = 2 - lk k := by revert k; decide

open Classical in
/-- **The labels add up.** -/
theorem total {A B C : V → ℝ} {N : ℝ} (H : Coords x v A B C N) (hF : ∀ t ∈ F, IsBase x t) (h3 : (farB x F v).card = 3) {y : V} (hy : ForcedAt x F y)
    (yv : y ≠ v) (hA : A y ≠ 0) : ∑ t ∈ farB x F v, ∑ r ∈ t, lb (A r * B r) (A r * C r) = lb (A y * B y) (A y * C y) := by
  obtain ⟨k0, h0⟩ := H.some_class yv hA
  -- every other class is missed by a far base
  have ex : ∀ k ∈ (Finset.univ : Finset (Bool × Bool)).erase k0, ∃ t ∈ farB x F v, ∀ a ∈ t, a ∉ Sel v A B C k := by
    intro k hk
    have hn : ¬∀ t ∈ F, ∃ a ∈ t, a ∈ Sel v A B C k := fun hc =>
      (Finset.mem_erase.1 hk).1 (H.one_class hA (hy _ ⟨H.indep k, hc⟩) h0)
    push Not at hn
    obtain ⟨t, ht, hn⟩ := hn
    have hv : v ∉ t := fun hv => by
      obtain ⟨p, q, h1, h2, h3, rfl⟩ := tri_mem (hF t ht) hv
      rcases H.level h1.ne.symm h2.ne.symm ((H.perp_iff p).1 h1.2) ((H.perp_iff q).1 h2.2) h3.2 k with h | h
      · exact hn p (by simp) h
      · exact hn q (by simp) h
    refine ⟨t, mem_farB.2 ⟨ht, hv, fun h hh h0 => ?_⟩, hn⟩
    obtain ⟨p, q, h1, h2, h3, rfl⟩ := tri_mem (hF t ht) hh
    have n : ∀ r ∈ ({h, p, q} : Finset V), r ≠ v := fun r hr e => hv (e ▸ hr)
    rcases H.tilted (n h (by simp)) (n p (by simp)) (n q (by simp)) ((H.perp_iff h).1 h0) h1.2 h2.2 h3.2 k with h | h | h
    · exact hn _ (by simp) h
    · exact hn _ (by simp) h
    · exact hn _ (by simp) h
  choose! M hM hM' using ex
  -- the three rays of a far base are in three different classes
  have cl : ∀ t ∈ farB x F v, ∀ k, (∀ a ∈ t, a ∉ Sel v A B C k) → ∃ f : V → Bool × Bool, Set.InjOn f (t : Set V) ∧
      t.image f = Finset.univ.erase k ∧ ∀ a ∈ t, lb (A a * B a) (A a * C a) = lk (f a) := by
    intro t ht k hk
    obtain ⟨tF, h1, h2⟩ := mem_farB.1 ht
    have hb := hF t tF
    have a0 : ∀ a ∈ t, A a ≠ 0 := fun a ha h => h2 a ha ((H.perp_iff a).2 h)
    have : ∀ a ∈ t, ∃ m, a ∈ Sel v A B C m := fun a ha => H.some_class (fun h => h1 (h ▸ ha)) (a0 a ha)
    choose! f hf using this
    have inj : Set.InjOn f (t : Set V) := fun a ha b hb' h => by
      by_contra hab
      have h1 := hf a ha
      rw [h] at h1
      exact H.indep _ a h1 b (hf b hb') hab (hb.isClique ha hb' hab).2
    refine ⟨f, inj, Finset.eq_of_subset_of_card_le (fun m hm => ?_) ?_, fun a ha => lb_of H (a0 a ha) (hf a ha)⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hm
      exact Finset.mem_erase.2 ⟨fun h => hk a ha (h ▸ hf a ha), Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injOn inj, hb.card_eq, Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
  have sm : ∀ t ∈ farB x F v, ∀ k, (∀ a ∈ t, a ∉ Sel v A B C k) → ∑ r ∈ t, lb (A r * B r) (A r * C r) = 2 - lk k := fun t ht k hk => by
    obtain ⟨f, j1, j2, j3⟩ := cl t ht k hk
    rw [← sum_lk, ← j2, Finset.sum_image j1]
    exact Finset.sum_congr rfl j3
  have inj : Set.InjOn M ((Finset.univ.erase k0 : Finset (Bool × Bool)) : Set (Bool × Bool)) := fun k hk l hl e => by
    have s1 := sm _ (hM k hk) k (hM' k hk)
    have s2 := sm _ (hM k hk) l (by rw [e]; exact hM' l hl)
    rw [s1] at s2
    exact lk_inj (sub_right_injective s2)
  have im : (Finset.univ.erase k0).image M = farB x F v := by
    refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht; exact hM k hk
    · rw [h3, Finset.card_image_of_injOn inj, Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
  rw [← im, Finset.sum_image inj, lb_of H hA h0]
  rw [Finset.sum_congr rfl fun k hk => sm _ (hM k hk) k (hM' k hk)]
  have : ∀ k0 : Bool × Bool, ∑ k ∈ Finset.univ.erase k0, (2 - lk k) = lk k0 := by decide
  exact this k0

/-! ### Turning the axes -/

/-- Coordinates with `v` on the first axis, not necessarily general. -/
structure Axes (x : V → E) (v : V) (A B C : V → ℝ) (N : ℝ) : Prop where
  pos : 0 < N
  ip : ∀ a b, N * ⟪x a, x b⟫_ℝ = N * (A a * A b) + B a * B b + C a * C b
  first : A v ≠ 0
  second : B v = 0
  third : C v = 0
  off : ∀ a, a ≠ v → B a ≠ 0 ∨ C a ≠ 0

namespace Axes
variable {A B C : V → ℝ} {N : ℝ}

/-- A turn (and scaling) of the second and third axis. -/
lemma turn (H : Axes x v A B C N) {p q : ℝ} (h : 0 < p ^ 2 + q ^ 2) :
    Axes x v A (fun r => p * B r + q * C r) (fun r => -q * B r + p * C r) ((p ^ 2 + q ^ 2) * N) := by
  refine ⟨mul_pos h H.pos, fun a b => ?_, H.first, by simp [H.second, H.third], by simp [H.second, H.third], fun a ha => ?_⟩
  · have := H.ip a b; linear_combination (p ^ 2 + q ^ 2) * this
  · by_contra hn
    push Not at hn
    obtain ⟨h1, h2⟩ := hn
    have e1 : (p ^ 2 + q ^ 2) * B a = 0 := by linear_combination p * h1 - q * h2
    have e2 : (p ^ 2 + q ^ 2) * C a = 0 := by linear_combination q * h1 + p * h2
    rcases H.off a ha with h' | h'
    · exact h' ((mul_eq_zero.1 e1).resolve_left h.ne')
    · exact h' ((mul_eq_zero.1 e2).resolve_left h.ne')

/-- In a base that avoids `v` and its neighbours at most one ray lies in the two coordinate planes through `v`. -/
lemma one_flat (H : Axes x v A B C N) {t : Finset V} (ht : IsBase x t) (hA : ∀ a ∈ t, A a ≠ 0) {r s : V} (hr : r ∈ t) (hs : s ∈ t)
    (fr : B r = 0 ∨ C r = 0) (fs : B s = 0 ∨ C s = 0) : r = s := by
  classical
  by_contra hne
  have N0 := H.pos
  obtain ⟨u, hu, ur, us⟩ : ∃ u ∈ t, u ≠ r ∧ u ≠ s := by
    by_contra hn
    push Not at hn
    have h1 : (t.erase r).card ≤ 1 := Finset.card_le_one.2 fun p hp q hq => by
      obtain ⟨p1, p2⟩ := Finset.mem_erase.1 hp
      obtain ⟨q1, q2⟩ := Finset.mem_erase.1 hq
      rw [hn p p2 p1, hn q q2 q1]
    rw [Finset.card_erase_of_mem hr, ht.card_eq] at h1; omega
  have o : ∀ {p q}, p ∈ t → q ∈ t → p ≠ q → N * (A p * A q) + B p * B q + C p * C q = 0 := fun hp hq h => by
    rw [← H.ip, (ht.isClique hp hq h).2, mul_zero]
  have o1 := o hr hs hne
  have o2 := o hu hr ur
  have o3 := o hu hs us
  have ar := hA r hr
  have as := hA s hs
  have au := hA u hu
  have n1 : N * (A r * A s) ≠ 0 := mul_ne_zero N0.ne' (mul_ne_zero ar as)
  have key : ∀ b c b' : ℝ, N * (A r * A s) + b * b' = 0 → N * (A u * A r) + c * b = 0 → N * (A u * A s) + c * b' = 0 → False := by
    intro b c b' h1 h2 h3
    -- `b / A r = b' / A s`
    have k1 : c * (b * A s - b' * A r) = 0 := by linear_combination A s * h2 - A r * h3
    have c0 : c ≠ 0 := by rintro rfl; apply mul_ne_zero N0.ne' (mul_ne_zero au ar); linarith
    have k2 : b * A s = b' * A r := by have := (mul_eq_zero.1 k1).resolve_left c0; linarith
    have k3 : N * (A r * A s) ^ 2 + (b * A s) ^ 2 = 0 := by linear_combination (A r * A s) * h1 + b * A s * k2
    have : 0 < N * (A r * A s) ^ 2 := by have := mul_ne_zero ar as; positivity
    nlinarith [sq_nonneg (b * A s)]
  rcases fr with fr | fr <;> rcases fs with fs | fs
  · exact key (C r) (C u) (C s) (by rw [fr] at o1; linarith) (by rw [fr] at o2; linarith) (by rw [fs] at o3; linarith)
  · rw [fr, fs] at o1; apply n1; linarith
  · rw [fr, fs] at o1; apply n1; linarith
  · exact key (B r) (B u) (B s) (by rw [fr] at o1; linarith) (by rw [fr] at o2; linarith) (by rw [fs] at o3; linarith)

/-- A small turn: general position, and what happens to the labels. -/
lemma small [Finite V] (_ : Axes x v A B C N) : ∃ ε : ℝ, 0 < ε ∧ ∀ a, (B a ≠ 0 → ε * |C a| < |B a|) ∧ (C a ≠ 0 → ε * |B a| < |C a|) := by
  have : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ a, (B a ≠ 0 → ε * |C a| < |B a|) ∧ (C a ≠ 0 → ε * |B a| < |C a|) := by
    rw [Filter.eventually_all]
    intro a
    have lim : ∀ c : ℝ, Filter.Tendsto (fun ε : ℝ => ε * c) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) := fun c => by
      have : Filter.Tendsto (fun ε : ℝ => ε * c) (nhds 0) (nhds (0 * c)) := (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine Filter.Eventually.and ?_ ?_
    · by_cases h : B a = 0
      · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
      · filter_upwards [(lim |C a|).eventually_lt_const (abs_pos.2 h)] with ε h' _ using h'
    · by_cases h : C a = 0
      · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
      · filter_upwards [(lim |B a|).eventually_lt_const (abs_pos.2 h)] with ε h' _ using h'
  obtain ⟨ε, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

/-- `b` large against `c`: the sign of `b + c`. -/
lemma sign_add {b c : ℝ} (h : |c| < |b|) : b + c ≠ 0 ∧ ∀ A : ℝ, A ≠ 0 → (0 < A * (b + c) ↔ 0 < A * b) := by
  have key : 0 < b * (b + c) := by
    have h1 : |b * c| < b * b := by rw [abs_mul, ← abs_mul_abs_self b]; exact mul_lt_mul_of_pos_left h ((abs_nonneg c).trans_lt h)
    have := (abs_lt.1 h1).1
    linarith
  refine ⟨fun h0 => by rw [h0, mul_zero] at key; exact lt_irrefl _ key, fun A hA => ?_⟩
  have b0 : b ≠ 0 := by rintro rfl; simp at key
  have e : (A * b) * (A * (b + c)) = A ^ 2 * (b * (b + c)) := by ring
  have : 0 < (A * b) * (A * (b + c)) := by rw [e]; have : 0 < A ^ 2 := by positivity
                                           positivity
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact iff_of_true h2 h1
  · exact iff_of_false (not_lt.2 h2.le) (not_lt.2 h1.le)

lemma coords (H : Axes x v A B C N) {δ : ℝ} (hδ : δ ≠ 0) (h : ∀ a, (B a ≠ 0 → |δ| * |C a| < |B a|) ∧ (C a ≠ 0 → |δ| * |B a| < |C a|)) :
    Coords x v A (fun r => 1 * B r + δ * C r) (fun r => -δ * B r + 1 * C r) ((1 ^ 2 + δ ^ 2) * N) := by
  have T := H.turn (p := 1) (q := δ) (by positivity)
  refine ⟨T.pos, T.ip, T.first, T.second, T.third, fun a ha => ⟨?_, ?_⟩⟩
  · show 1 * B a + δ * C a ≠ 0
    by_cases h0 : B a = 0
    · rw [h0, mul_zero, zero_add]; exact mul_ne_zero hδ ((H.off a ha).resolve_left (by simpa using h0))
    · rw [one_mul]; exact (sign_add (by rw [abs_mul]; exact (h a).1 h0)).1
  · show -δ * B a + 1 * C a ≠ 0
    by_cases h0 : C a = 0
    · rw [h0, mul_zero, add_zero]; exact mul_ne_zero (neg_ne_zero.2 hδ) ((H.off a ha).resolve_right (by simpa using h0))
    · rw [one_mul, add_comm]; exact (sign_add (by rw [abs_mul, abs_neg]; exact (h a).2 h0)).1

open Classical in
/-- The label before and after the turn. -/
lemma label (H : Axes x v A B C N) {ε : ℝ} (hε : 0 < ε) (h : ∀ a, (B a ≠ 0 → ε * |C a| < |B a|) ∧ (C a ≠ 0 → ε * |B a| < |C a|)) {a : V} (ha : a ≠ v)
    (hA : A a ≠ 0) : lb (A a * (1 * B a + -ε * C a)) (A a * (- -ε * B a + 1 * C a)) =
      lb (A a * (1 * B a + ε * C a)) (A a * (-ε * B a + 1 * C a)) + if B a = 0 ∨ C a = 0 then 1 else 0 := by
  by_cases hB : B a = 0
  · have hC := (H.off a ha).resolve_left (by simpa using hB)
    rw [ite_eq_left (Or.inl hB), hB]
    have e1 : A a * (1 * 0 + -ε * C a) = -(ε * (A a * C a)) := by ring
    have e2 : A a * (1 * 0 + ε * C a) = ε * (A a * C a) := by ring
    have e3 : A a * (- -ε * 0 + 1 * C a) = A a * C a := by ring
    have e4 : A a * (-ε * 0 + 1 * C a) = A a * C a := by ring
    rw [e1, e2, e3, e4]
    rcases lt_or_gt_of_ne (mul_ne_zero hA hC) with h' | h'
    · have h1 : 0 < -(ε * (A a * C a)) := by nlinarith
      have h2 : ¬0 < ε * (A a * C a) := by linarith
      unfold lb; rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (not_lt.2 h'.le), ite_eq_right (not_lt.2 h'.le)]; decide
    · have h1 : 0 < ε * (A a * C a) := by positivity
      have h2 : ¬0 < -(ε * (A a * C a)) := by linarith
      unfold lb; rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h', ite_eq_left h']; decide
  by_cases hC : C a = 0
  · rw [ite_eq_left (Or.inr hC), hC]
    have e1 : A a * (- -ε * B a + 1 * 0) = ε * (A a * B a) := by ring
    have e2 : A a * (-ε * B a + 1 * 0) = -(ε * (A a * B a)) := by ring
    have e3 : A a * (1 * B a + -ε * 0) = A a * B a := by ring
    have e4 : A a * (1 * B a + ε * 0) = A a * B a := by ring
    rw [e1, e2, e3, e4]
    rcases lt_or_gt_of_ne (mul_ne_zero hA hB) with h' | h'
    · have h1 : 0 < -(ε * (A a * B a)) := by nlinarith
      have h2 : ¬0 < ε * (A a * B a) := by linarith
      unfold lb; rw [ite_eq_right (not_lt.2 h'.le), ite_eq_right (not_lt.2 h'.le), ite_eq_right h2, ite_eq_left h1]; decide
    · have h1 : 0 < ε * (A a * B a) := by positivity
      have h2 : ¬0 < -(ε * (A a * B a)) := by linarith
      unfold lb; rw [ite_eq_left h', ite_eq_left h', ite_eq_left h1, ite_eq_right h2]; decide
  · rw [ite_eq_right (by tauto), add_zero]
    have b1 := (sign_add (b := B a) (c := -ε * C a) (by rw [abs_mul, abs_neg, abs_of_pos hε]; exact (h a).1 hB)).2 _ hA
    have b2 := (sign_add (b := B a) (c := ε * C a) (by rw [abs_mul, abs_of_pos hε]; exact (h a).1 hB)).2 _ hA
    have c1 := (sign_add (b := C a) (c := - -ε * B a) (by rw [abs_mul, neg_neg, abs_of_pos hε]; exact (h a).2 hC)).2 _ hA
    have c2 := (sign_add (b := C a) (c := -ε * B a) (by rw [abs_mul, abs_neg, abs_of_pos hε]; exact (h a).2 hC)).2 _ hA
    unfold lb
    simp only [one_mul, b1, b2, add_comm (- -ε * B a), add_comm (-ε * B a), c1, c2]

end Axes

open Classical in
/-- **Four far bases for every ray.** -/
theorem far_four [Fintype V] (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {a b : V} (hab : a ≠ b) (ha : ForcedAt x F a) (hb : ForcedAt x F b) (v : V) :
    4 ≤ (farB x F v).card := by
  by_contra hlt
  have o : 3 ≤ (farB x F v).card ∧ (v = a ∨ v = b → 4 ≤ (farB x F v).card) := by
    unfold farB; convert PentagonCut.octants hx hF hab ha hb v
  have h3 : (farB x F v).card = 3 := by have := o.1; omega
  have nv : ¬(v = a ∨ v = b) := fun h => by have := o.2 h; omega
  push Not at nv
  obtain ⟨A, B, C, N, H, sep⟩ := PentagonCut.exists_coords hx v a b
  -- a forced ray that is not at a right angle to `v`
  obtain ⟨y, hy, yv, hA⟩ : ∃ y, ForcedAt x F y ∧ y ≠ v ∧ A y ≠ 0 := by
    by_contra hn
    push Not at hn
    have a0 := hn a ha nv.1.symm
    have b0 := hn b hb nv.2.symm
    have s := sep nv.1.symm nv.2.symm hab a0 b0
    have hf : (Finset.univ.filter fun k => ¬∀ t ∈ F, ∃ a ∈ t, a ∈ Sel v A B C k).card ≤ (farB x F v).card := by
      unfold farB; convert H.failing hF
    rw [Finset.filter_true_of_mem, Finset.card_univ] at hf
    · have e : Fintype.card (Bool × Bool) = 4 := rfl; omega
    · intro k _ hk
      have m1 := (ha _ ⟨H.indep k, hk⟩).2.2.2
      have m2 := (hb _ ⟨H.indep k, hk⟩).2.2.2
      have h3 := mul_pos m1 m2
      have e : sgn k.1 * sgn k.2 * (B a * C a) * (sgn k.1 * sgn k.2 * (B b * C b)) =
        (sgn k.1 * sgn k.1) * (sgn k.2 * sgn k.2) * ((B a * C a) * (B b * C b)) := by ring
      rw [e, PentagonCut.sgn_sq, PentagonCut.sgn_sq, one_mul, one_mul] at h3
      exact absurd h3 (not_lt.2 s.le)
  have H0 : Axes x v A B C N := ⟨H.pos, H.ip, H.first, H.second, H.third, fun a ha => Or.inl (H.gen a ha).1⟩
  have farA : ∀ t ∈ farB x F v, IsBase x t ∧ (∀ r ∈ t, r ≠ v) ∧ ∀ r ∈ t, A r ≠ 0 := fun t ht => by
    obtain ⟨tF, h1, h2⟩ := mem_farB.1 ht
    exact ⟨hF t tF, fun r hr h => h1 (h ▸ hr), fun r hr h => h2 r hr ((H.perp_iff r).2 h)⟩
  have sqp : ∀ {B C : V → ℝ} {N : ℝ}, Axes x v A B C N → ∀ r, r ≠ v → 0 < B r ^ 2 + C r ^ 2 := fun {B C N} H r hr => by
    rcases H.off r hr with h | h <;> positivity
  -- axes along `y`
  have H1 := H0.turn (sqp H0 y yv)
  set B1 := fun r => B y * B r + C y * C r with hB1
  set C1 := fun r => -C y * B r + B y * C r with hC1
  have y1 : B1 y ≠ 0 := by have := sqp H0 y yv; simp only [hB1]; nlinarith
  have y2 : C1 y = 0 := by simp only [hC1]; ring
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (by rw [h3]; norm_num : 0 < (farB x F v).card)
  obtain ⟨tb, tv, tA⟩ := farA t ht
  -- a ray of a far base outside the two planes
  obtain ⟨r, hr, r1, r2⟩ : ∃ r ∈ t, B1 r ≠ 0 ∧ C1 r ≠ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by rw [tb.card_eq]; norm_num : 1 < t.card)
    exact hpq (H1.one_flat tb tA hp hq (by by_cases h : B1 p = 0; exacts [Or.inl h, Or.inr (hn p hp h)])
      (by by_cases h : B1 q = 0; exacts [Or.inl h, Or.inr (hn q hq h)]))
  -- axes along `r`
  have H2 := H1.turn (sqp H1 r (tv r hr))
  set B2 := fun s => B1 r * B1 s + C1 r * C1 s with hB2
  set C2 := fun s => -C1 r * B1 s + B1 r * C1 s with hC2
  have r3 : C2 r = 0 := by simp only [hC2]; ring
  have y3 : B2 y ≠ 0 := by simp only [hB2]; rw [y2, mul_zero, add_zero]; exact mul_ne_zero r1 y1
  have y4 : C2 y ≠ 0 := by simp only [hC2]; rw [y2, mul_zero, add_zero]; exact mul_ne_zero (neg_ne_zero.2 r2) y1
  obtain ⟨ε, e0, he⟩ := H2.small
  have t1 := total (H2.coords e0.ne' (by rw [abs_of_pos e0]; exact he)) hF h3 hy yv hA
  have t2 := total (H2.coords (neg_ne_zero.2 e0.ne') (by rw [abs_neg, abs_of_pos e0]; exact he)) hF h3 hy yv hA
  have ly := H2.label e0 he yv hA
  rw [ite_eq_right (by tauto), add_zero] at ly
  rw [ly, ← t1] at t2
  have s : ∑ t ∈ farB x F v, ∑ r ∈ t, lb (A r * (1 * B2 r + -ε * C2 r)) (A r * (- -ε * B2 r + 1 * C2 r)) =
      ∑ t ∈ farB x F v, ∑ r ∈ t, lb (A r * (1 * B2 r + ε * C2 r)) (A r * (-ε * B2 r + 1 * C2 r)) +
        ((∑ t ∈ farB x F v, (t.filter fun r => B2 r = 0 ∨ C2 r = 0).card : ℕ) : ZMod 4) := by
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨-, tv, tA⟩ := farA t ht
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [H2.label e0 he (tv r hr) (tA r hr)]; push_cast; rfl
  rw [s] at t2
  have z : ((∑ t ∈ farB x F v, (t.filter fun r => B2 r = 0 ∨ C2 r = 0).card : ℕ) : ZMod 4) = 0 := by simpa using t2
  rw [ZMod.natCast_eq_zero_iff] at z
  have up : ∑ t ∈ farB x F v, (t.filter fun r => B2 r = 0 ∨ C2 r = 0).card ≤ 3 := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun t ht => ?_).trans (by rw [h3]; norm_num)
    obtain ⟨tb, tv, tA⟩ := farA t ht
    refine Finset.card_le_one.2 fun p hp q hq => ?_
    obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
    obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
    exact H2.one_flat tb tA p1 q1 p2 q2
  have low : 1 ≤ ∑ t ∈ farB x F v, (t.filter fun r => B2 r = 0 ∨ C2 r = 0).card := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun t => (t.filter fun r => B2 r = 0 ∨ C2 r = 0).card) (fun _ _ => Nat.zero_le _) ht)
    exact Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨hr, Or.inr r3⟩⟩
  have := Nat.le_of_dvd (by omega) z
  omega

end VirtualContact
