import FiveBowties.Main

/-! # Three fixed centres force the regular tournament (math-model 057zzab, sections 1 and 2) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting LinkedWings

namespace FiveBowties

namespace Bowties

variable {V ι : Type} {W : ι → Type} {x : V → E} {p : ι → V} {m : ∀ i, W i → Bool → V} (H : Bowties x p m)
include H

/-- **The second simultaneous move**: `z` has no arrows; the mate `m i w s` points to `z` only; all arrows from the other wings at `i` come from one mate, the
one opposite to `m i w₁ s₁`. -/
theorem move_other {z i : ι} (hzi : z ≠ i) {w : W i} {s : Bool} (hz : ⟪x (m i w s), x (p z)⟫_ℝ = 0) (single : ∀ j, j ≠ i → ⟪x (m i w s), x (p j)⟫_ℝ = 0 → j = z)
    (none : ∀ j, ¬Arr x p m z j) {w₁ : W i} {s₁ : Bool}
    (rest : ∀ w' s' j, w' ≠ w → j ≠ i → ⟪x (m i w' s'), x (p j)⟫_ℝ = 0 → w' = w₁ ∧ s' = !s₁) : Omits x p m i := by
  obtain ⟨f, h, f1, hfh⟩ : ∃ (f : {w' : W i // w' ≠ w} → Bool) (h : W z → Bool), (∀ hw : w₁ ≠ w, f ⟨w₁, hw⟩ = s₁) ∧
      ∀ a b, ⟪x (m i a.1 (f a)), x (m z b (h b))⟫_ℝ ≠ 0 := by
    by_cases hw : w₁ = w
    · by_cases ne : Nonempty {w' : W i // w' ≠ w}
      · obtain ⟨a₀⟩ := ne
        obtain ⟨f, h, -, -, k⟩ := choose_two (A := {w' : W i // w' ≠ w}) (B := W z) (a := fun w s => x (m i w.1 s)) (b := fun w s => x (m z w s))
          (H.apart i z hzi.symm) (H.dp hzi.symm) (H.rays.ne_zero (m i w s)) (H.mate' ..) hz (fun _ _ => H.mate ..) (fun _ _ => H.mate ..)
          (fun j _ => differ H.rays fun k => j.2 (H.slot_eq k).1.symm) (fun _ _ => differ H.rays (H.mate_ne hzi.symm _ _ _ _)) (fun _ _ => H.opp ..)
          (fun _ _ => H.opp ..) (i₁ := a₀) (s₁ := false) (i₂ := a₀) (s₂ := false) (inner_self_ne_zero.2 (H.rays.ne_zero _)) (fun hb => by
            have := hb.2
            have k1 : 0 ≤ ⟪x (m i a₀.1 false), x (m i a₀.1 false)⟫_ℝ := real_inner_self_nonneg
            linarith [mul_nonneg k1 (mul_self_nonneg ⟪x (m i a₀.1 false), x (m i w s)⟫_ℝ)])
        exact ⟨f, h, fun h' => absurd hw h', k⟩
      · exact ⟨fun _ => false, fun _ => false, fun h' => absurd hw h', fun a => absurd ⟨a⟩ ne⟩
    · obtain ⟨f, h, f1, -, k⟩ := choose_two (A := {w' : W i // w' ≠ w}) (B := W z) (a := fun w s => x (m i w.1 s)) (b := fun w s => x (m z w s))
        (H.apart i z hzi.symm) (H.dp hzi.symm) (H.rays.ne_zero (m i w s)) (H.mate' ..) hz (fun _ _ => H.mate ..) (fun _ _ => H.mate ..)
        (fun j _ => differ H.rays fun k => j.2 (H.slot_eq k).1.symm) (fun _ _ => differ H.rays (H.mate_ne hzi.symm _ _ _ _)) (fun _ _ => H.opp ..)
        (fun _ _ => H.opp ..) (i₁ := ⟨w₁, hw⟩) (s₁ := s₁) (i₂ := ⟨w₁, hw⟩) (s₂ := s₁) (inner_self_ne_zero.2 (H.rays.ne_zero _)) (fun hb => by
          have := hb.2
          have k1 : 0 ≤ ⟪x (m i w₁ s₁), x (m i w₁ s₁)⟫_ℝ := real_inner_self_nonneg
          linarith [mul_nonneg k1 (mul_self_nonneg ⟪x (m i w₁ s₁), x (m i w s)⟫_ℝ)])
      exact ⟨f, h, fun _ => f1, k⟩
  classical
  let F : ∀ j, W j → Bool := fun j => if hj : j = i then hj ▸ (fun w' => if hw : w' = w then s else f ⟨w', hw⟩) else if hj : j = z then hj ▸ h else fun _ => false
  have Fi : ∀ w', F i w' = if hw : w' = w then s else f ⟨w', hw⟩ := fun w' => by simp [F]
  have Fz : ∀ w', F z w' = h w' := fun w' => by simp [F, hzi]
  have iz : ∀ w' w'', ⟪x (m i w'' (F i w'')), x (m z w' (h w'))⟫_ℝ ≠ 0 := fun w' w'' => by
    rw [Fi]
    split_ifs with hw
    · subst hw
      intro k
      exact H.mate_ne hzi _ _ _ _ (parallel_eq H.rays (H.rays.ne_zero _) (differ H.rays (H.other z z w' (h w'))) (H.mate' z w' (!h w')) (sw (H.opp ..))
        hz k)
    · exact hfh ⟨w'', hw⟩ w'
  obtain ⟨c, hc, hP⟩ := H.selection_of (P := fun j => j ≠ i ∧ j ≠ z) (f := F) (fun j k hj hk w' h0 => by
    by_cases e : j = i
    · subst e
      rw [Fi] at h0
      split_ifs at h0 with hw
      · subst hw; exact hk.2 (single k hk.1 h0)
      · obtain ⟨rfl, h1⟩ := rest _ _ k hw hk.1 h0
        rw [f1 hw] at h1; cases s₁ <;> simp at h1
    · obtain rfl : j = z := by by_contra h; exact hj ⟨e, h⟩
      exact none k ⟨hk.2, _, _, h0⟩) (fun j k hjk hj hk w' w'' => by
    have cs : ∀ {l}, ¬(l ≠ i ∧ l ≠ z) → l = i ∨ l = z := fun h => by by_contra k; push Not at k; exact h k
    rcases cs hj with rfl | rfl <;> rcases cs hk with rfl | rfl
    · exact absurd rfl hjk
    · rw [Fz]; exact iz _ _
    · rw [Fz]; exact fun k => iz _ _ (sw k)
    · exact absurd rfl hjk)
  exact ⟨c, hc, fun h => ((hP i).1 h).1 rfl, z, fun j hj hj' => (hP j).2 ⟨hj, hj'⟩⟩

/-- Two targets of one mate have no arrow between them. -/
theorem no_double {i j k : ι} {w : W i} {s : Bool} (hj : j ≠ i) (h1 : ⟪x (m i w s), x (p j)⟫_ℝ = 0) (h2 : ⟪x (m i w s), x (p k)⟫_ℝ = 0) : ¬Arr x p m j k := by
  rintro ⟨hkj, w', s', h⟩
  exact H.mate_ne hj w' s' w s (parallel_eq H.rays (H.rays.ne_zero _) (H.dp hkj.symm) (H.mate' ..) h h1 h2)

variable [Fintype ι]

/-- **The second switch of section 1**: a fixed `i` with three arrows; in a fully blocked wing a mate points to `z`, which has no arrow.  Then this mate has a
second target. -/
theorem second {i z k : ι} (hf : ¬Omits x p m i) (h3 : deg x p m i = 3) (none : ∀ j, ¬Arr x p m z j) (hzi : z ≠ i) (hk : k ≠ i) {w : W i} {s : Bool}
    (hz : ⟪x (m i w s), x (p z)⟫_ℝ = 0) (hk' : ⟪x (m i w (!s)), x (p k)⟫_ℝ = 0) : ∃ l, l ≠ i ∧ l ≠ z ∧ ⟪x (m i w s), x (p l)⟫_ℝ = 0 := by
  classical
  by_contra hn; push Not at hn
  have single : ∀ j, j ≠ i → ⟪x (m i w s), x (p j)⟫_ℝ = 0 → j = z := fun j h h' => by by_contra h''; exact hn j h h'' h'
  have zk : z ≠ k := by rintro rfl; have := (H.slot hzi.symm hz hk').2; cases s <;> simp at this
  by_cases ha : ∃ w₁ s₁ j, w₁ ≠ w ∧ j ≠ i ∧ ⟪x (m i w₁ s₁), x (p j)⟫_ℝ = 0
  · obtain ⟨w₁, s₁, j, hw, hj, h1⟩ := ha
    refine hf (H.move_other hzi hz single none (w₁ := w₁) (s₁ := !s₁) fun w' s' l hw' hl h2 => ?_)
    have zj : z ≠ j := by rintro rfl; exact hw (H.slot hzi.symm h1 hz).1
    have kj : k ≠ j := by rintro rfl; exact hw (H.slot hk.symm h1 hk').1
    have zl : l ≠ z := by rintro rfl; exact hw' (H.slot hzi.symm h2 hz).1
    have kl : l ≠ k := by rintro rfl; exact hw' (H.slot hk.symm h2 hk').1
    have e : ({z, k, j} : Finset ι) = Finset.univ.filter (Arr x p m i) := by
      refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [Finset.card_eq_three.2 ⟨z, k, j, zk, zj, kj, rfl⟩]; exact h3.le)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases ha with rfl | rfl | rfl
      exacts [⟨hzi, w, s, hz⟩, ⟨hk, w, _, hk'⟩, ⟨hj, w₁, s₁, h1⟩]
    have hm : l ∈ ({z, k, j} : Finset ι) := by rw [e]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, w', s', h2⟩
    have : l = j := by simpa [zl, kl] using hm
    subst this
    rw [Bool.not_not]; exact H.slot hl.symm h2 h1
  · push Not at ha
    exact hf (H.move_other hzi hz single none (w₁ := w) (s₁ := s) fun w' s' l hw' hl h2 => absurd h2 (ha w' s' l hw' hl))

/-- A fixed centre `i` that points exactly to `n`, `z`, `y`; `n` points to `z` and `y`, and `z` to nothing.  Either a mate of `i` points to both `z` and `y`, or
the two mates of a wing point to `n` and `y`, and (1) holds. -/
theorem high {i n z y : ι} (hf : ¬Omits x p m i) (h3 : deg x p m i = 3) (hn : Arr x p m i n) (hz : Arr x p m i z) (hy : Arr x p m i y) (nz : Arr x p m n z)
    (ny : n ≠ y) (none : ∀ j, ¬Arr x p m z j) (zy : z ≠ y) :
    (∃ w s, ⟪x (m i w s), x (p z)⟫_ℝ = 0 ∧ ⟪x (m i w s), x (p y)⟫_ℝ = 0) ∨
      (Proj (x (p y)) (x (p n)) (x (p i)) ∧ ∃ w s, ⟪x (m i w s), x (p y)⟫_ℝ = 0 ∧ ∃ k, k ≠ i ∧ ⟪x (m i w (!s)), x (p k)⟫_ℝ = 0) := by
  classical
  have e : ({n, z, y} : Finset ι) = Finset.univ.filter (Arr x p m i) := by
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [Finset.card_eq_three.2 ⟨n, z, y, nz.1.symm, ny, zy, rfl⟩]; exact h3.le)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases ha with rfl | rfl | rfl <;> assumption
  have mem : ∀ {l}, Arr x p m i l → l = n ∨ l = z ∨ l = y := fun {l} hl => by
    have : l ∈ ({n, z, y} : Finset ι) := by rw [e]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩
    simpa using this
  obtain ⟨w, j, k, hjk, hj, hk, h1, h2⟩ := H.fixed_wing hf
  -- a mate of this wing that points to `z` also points to `y`
  have dbl : ∀ s, ⟪x (m i w s), x (p z)⟫_ℝ = 0 → (∃ k, k ≠ i ∧ ⟪x (m i w (!s)), x (p k)⟫_ℝ = 0) → ⟪x (m i w s), x (p y)⟫_ℝ = 0 := fun s hs ⟨k, hk, hk'⟩ => by
    obtain ⟨l, hl, hlz, h⟩ := H.second hf h3 none hz.1 hk hs hk'
    rcases mem ⟨hl, w, s, h⟩ with rfl | rfl | rfl
    · exact absurd nz (H.no_double hl h hs)
    · exact absurd rfl hlz
    · exact h
  rcases mem ⟨hj, w, _, h1⟩ with rfl | rfl | rfl <;> rcases mem ⟨hk, w, _, h2⟩ with rfl | rfl | rfl
  · exact absurd rfl hjk
  · exact Or.inl ⟨w, true, h2, dbl true h2 ⟨_, hj, h1⟩⟩
  · exact Or.inr ⟨(H.proj hj hk h1 h2).symm, w, true, h2, _, hj, h1⟩
  · exact Or.inl ⟨w, false, h1, dbl false h1 ⟨_, hk, h2⟩⟩
  · exact absurd rfl hjk
  · exact Or.inl ⟨w, false, h1, dbl false h1 ⟨_, hk, h2⟩⟩
  · exact Or.inr ⟨H.proj hj hk h1 h2, w, false, h1, _, hk, h2⟩
  · exact Or.inl ⟨w, true, h2, dbl true h2 ⟨_, hj, h1⟩⟩
  · exact absurd rfl hjk

/-- **The case of three high centres** cannot occur: `a → b → c → a`, all three fixed, with three arrows, pointing to `z` and `y`; `z` has no arrow, and `y` has
none or points to `z`. -/
theorem no_triangle {a b c z y : ι} (fa : ¬Omits x p m a) (fb : ¬Omits x p m b) (fc : ¬Omits x p m c) (da : deg x p m a = 3) (db : deg x p m b = 3)
    (dc : deg x p m c = 3) (ab : Arr x p m a b) (bc : Arr x p m b c) (ca : Arr x p m c a) (az : Arr x p m a z) (bz : Arr x p m b z) (cz : Arr x p m c z)
    (ay : Arr x p m a y) (by' : Arr x p m b y) (cy : Arr x p m c y) (none : ∀ j, ¬Arr x p m z j) (zy : z ≠ y)
    (hy : (∀ j, ¬Arr x p m y j) ∨ Arr x p m y z) : False := by
  have ka := H.high fa da ab az ay bz by'.1.symm none zy
  have kb := H.high fb db bc bz by' cz cy.1.symm none zy
  have kc := H.high fc dc ca cz cy az ay.1.symm none zy
  rcases hy with hy | hy
  · -- `y` has no arrow: a mate pointing to `z` and `y` at `a` and at `b`
    have dbl : ∀ {i n}, ¬Omits x p m i → deg x p m i = 3 → Arr x p m i n → Arr x p m i z → Arr x p m i y → Arr x p m n y → Arr x p m n z →
        ((∃ w s, ⟪x (m i w s), x (p z)⟫_ℝ = 0 ∧ ⟪x (m i w s), x (p y)⟫_ℝ = 0) ∨
          (Proj (x (p y)) (x (p n)) (x (p i)) ∧ ∃ w s, ⟪x (m i w s), x (p y)⟫_ℝ = 0 ∧ ∃ k, k ≠ i ∧ ⟪x (m i w (!s)), x (p k)⟫_ℝ = 0)) →
        ∃ w s, ⟪x (m i w s), x (p z)⟫_ℝ = 0 ∧ ⟪x (m i w s), x (p y)⟫_ℝ = 0 := fun {i n} hf h3 hn iz iy ny nz k => by
      rcases k with k | ⟨-, w, s, h1, k, hk, h2⟩
      · exact k
      · obtain ⟨l, hl, hly, h⟩ := H.second hf h3 hy iy.1 hk h1 h2
        classical
        have e : ({n, z, y} : Finset ι) = Finset.univ.filter (Arr x p m i) := by
          refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [Finset.card_eq_three.2 ⟨n, z, y, nz.1.symm, ny.1.symm, zy, rfl⟩]; exact h3.le)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rcases ha with rfl | rfl | rfl <;> assumption
        have : l ∈ ({n, z, y} : Finset ι) := by rw [e]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, w, s, h⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact absurd ny (H.no_double hl h h1)
        · exact ⟨w, s, h, h1⟩
        · exact absurd rfl hly
    obtain ⟨w, s, h1, h2⟩ := dbl fa da ab az ay by' bz ka
    obtain ⟨w', s', h3, h4⟩ := dbl fb db bc bz by' cy cz kb
    exact H.mate_ne ab.1.symm w s w' s' (parallel_eq H.rays (H.rays.ne_zero _) (H.dp zy) h1 h2 h3 h4)
  · -- `y → z`: no mate points to both, and the overlap with `y` decreases along the triangle
    have no : ∀ {i}, Arr x p m i y → ¬∃ w s, ⟪x (m i w s), x (p z)⟫_ℝ = 0 ∧ ⟪x (m i w s), x (p y)⟫_ℝ = 0 := fun {i} iy ⟨w, s, h1, h2⟩ =>
      H.no_double iy.1 h2 h1 hy
    have n := fun i => H.rays.ne_zero (p i)
    have k1 := (ka.resolve_left (no ay)).1.lt (n a) (H.dp ab.1.symm) (H.apart _ _ ay.1) (n b)
    have k2 := (kb.resolve_left (no by')).1.lt (n b) (H.dp bc.1.symm) (H.apart _ _ by'.1) (n c)
    have k3 := (kc.resolve_left (no cy)).1.lt (n c) (H.dp ca.1.symm) (H.apart _ _ cy.1) (n a)
    linarith

end Bowties

/-! ### Five centres -/

theorem two_more : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → ∃ y z, a ≠ y ∧ a ≠ z ∧ b ≠ y ∧ b ≠ z ∧ c ≠ y ∧ c ≠ z ∧ y ≠ z := by decide +kernel

theorem sum_five {a b c y z : Fin 5} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ay : a ≠ y) (az : a ≠ z) (b_y : b ≠ y) (bz : b ≠ z) (cy : c ≠ y) (cz : c ≠ z)
    (yz : y ≠ z) (f : Fin 5 → ℕ) : ∑ j, f j = f a + (f b + (f c + (f y + f z))) := by
  have e : ({a, b, c, y, z} : Finset (Fin 5)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [*]), Finset.card_insert_of_notMem (by simp [*]), Finset.card_insert_of_notMem (by simp [*]), Finset.card_pair yz]
    rfl
  rw [← e, Finset.sum_insert (by simp [*]), Finset.sum_insert (by simp [*]), Finset.sum_insert (by simp [*]), Finset.sum_pair yz]

variable {V : Type} {W : Fin 5 → Type} {x : V → E} {p : Fin 5 → V} {m : ∀ i, W i → Bool → V}

/-- With three fixed centres, every centre has exactly two arrows. -/
theorem all_two (H : Bowties x p m) {a b c : Fin 5} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (fa : ¬Omits x p m a) (fb : ¬Omits x p m b)
    (fc : ¬Omits x p m c) (i : Fin 5) : deg x p m i = 2 := by
  classical
  obtain ⟨y, z, ay, az, b_y, bz, cy, cz, yz⟩ := two_more a b c ab ac bc
  let e : Fin 5 → Fin 5 → ℕ := fun i j => if Arr x p m i j then 1 else 0
  have e1 : ∀ i j, e i j = 1 → Arr x p m i j := fun i j h => by by_contra k; simp [e, k] at h
  have e0 : ∀ i j, Arr x p m i j → e i j = 1 := fun i j h => by simp [e, h]
  have ds : ∀ i, deg x p m i = e i a + (e i b + (e i c + (e i y + e i z))) := fun i => by
    rw [deg_sum]; exact sum_five ab ac bc ay az b_y bz cy cz yz _
  have k : ∀ i j, e i j + e j i ≤ 1 := fun i j => by have := @Bowties.asymm _ _ _ _ _ _ H i j; simp only [e]; split_ifs <;> simp_all
  have low : ∀ i j, ¬Omits x p m i → deg x p m i = 2 → deg x p m j ≤ 1 → e i j = 0 := fun i j h h2 h1 => by
    by_contra h0
    exact H.small h h2 (by by_contra k; exact h0 (by simp [e, k])) h1
  have none : ∀ i, deg x p m i = 0 → ∀ j, ¬Arr x p m i j := fun i h j hj => by
    rw [deg, Finset.card_eq_zero] at h
    have : j ∈ (∅ : Finset (Fin 5)) := by rw [← h]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
    simp at this
  have tri : ∀ {a b c y z : Fin 5}, ¬Omits x p m a → ¬Omits x p m b → ¬Omits x p m c → deg x p m a = 3 → deg x p m b = 3 → deg x p m c = 3 → e a b = 1 →
      e b c = 1 → e c a = 1 → e a z = 1 → e b z = 1 → e c z = 1 → e a y = 1 → e b y = 1 → e c y = 1 → z ≠ y → deg x p m z = 0 →
      (deg x p m y = 0 ∨ e y z = 1) → False := fun fa fb fc da db dc h1 h2 h3 h4 h5 h6 h7 h8 h9 zy hz hy =>
    H.no_triangle fa fb fc da db dc (e1 _ _ h1) (e1 _ _ h2) (e1 _ _ h3) (e1 _ _ h4) (e1 _ _ h5) (e1 _ _ h6) (e1 _ _ h7) (e1 _ _ h8) (e1 _ _ h9)
      (none _ hz) zy (hy.imp (none _) (e1 _ _))
  have a2 := H.two_le fa; have b2 := H.two_le fb; have c2 := H.two_le fc
  have la := low a y fa; have la' := low a z fa; have lb := low b y fb; have lb' := low b z fb; have lc := low c y fc; have lc' := low c z fc
  have ta := tri (a := a) (b := b) (c := c) (y := y) (z := z) fa fb fc
  have tb := tri (a := a) (b := b) (c := c) (y := z) (z := y) fa fb fc
  have tc := tri (a := a) (b := c) (c := b) (y := y) (z := z) fa fc fb
  have td := tri (a := a) (b := c) (c := b) (y := z) (z := y) fa fc fb
  have sa := ds a; have sb := ds b; have sc := ds c; have sy := ds y; have sz := ds z
  have kaa := k a a; have kbb := k b b; have kcc := k c c; have kyy := k y y; have kzz := k z z
  have kab := k a b; have kac := k a c; have kay := k a y; have kaz := k a z; have kbc := k b c; have kby := k b y; have kbz := k b z
  have kcy := k c y; have kcz := k c z; have kyz := k y z
  have fin : deg x p m a = 2 ∧ deg x p m b = 2 ∧ deg x p m c = 2 ∧ deg x p m y = 2 ∧ deg x p m z = 2 := by
    clear_value e
    generalize deg x p m a = Da at *
    generalize deg x p m b = Db at *
    generalize deg x p m c = Dc at *
    generalize deg x p m y = Dy at *
    generalize deg x p m z = Dz at *
    by_cases hy : 2 ≤ Dy
    · by_cases hz : 2 ≤ Dz
      · clear ta tb tc td la la' lb lb' lc lc'; omega
      · clear ta tb tc td la lb lc; exfalso; omega
    · by_cases hz : 2 ≤ Dz
      · clear ta tb tc td la' lb' lc'; exfalso; omega
      · exfalso
        have q : Da = 3 ∧ Db = 3 ∧ Dc = 3 := by clear ta tb tc td; omega
        clear la la' lb lb' lc lc'
        obtain ⟨rfl, rfl, rfl⟩ := q
        have q' : e a y = 1 ∧ e a z = 1 ∧ e b y = 1 ∧ e b z = 1 ∧ e c y = 1 ∧ e c z = 1 := by clear ta tb tc td; omega
        obtain ⟨q1, q2, q3, q4, q5, q6⟩ := q'
        have o : (e a b = 1 ∧ e b c = 1 ∧ e c a = 1) ∨ (e a c = 1 ∧ e c b = 1 ∧ e b a = 1) := by clear ta tb tc td; omega
        have o' : (Dz = 0 ∧ (Dy = 0 ∨ e y z = 1)) ∨ (Dy = 0 ∧ (Dz = 0 ∨ e z y = 1)) := by clear ta tb tc td; omega
        rcases o with ⟨o1, o2, o3⟩ | ⟨o1, o2, o3⟩ <;> rcases o' with ⟨u1, u2⟩ | ⟨u1, u2⟩
        · exact ta rfl rfl rfl o1 o2 o3 q2 q4 q6 q1 q3 q5 yz.symm u1 u2
        · exact tb rfl rfl rfl o1 o2 o3 q1 q3 q5 q2 q4 q6 yz u1 u2
        · exact tc rfl rfl rfl o1 o2 o3 q2 q6 q4 q1 q5 q3 yz.symm u1 u2
        · exact td rfl rfl rfl o1 o2 o3 q1 q5 q3 q2 q6 q4 yz u1 u2
  have : i ∈ ({a, b, c, y, z} : Finset (Fin 5)) := by
    have e : ({a, b, c, y, z} : Finset (Fin 5)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem (by simp [*]), Finset.card_insert_of_notMem (by simp [*]), Finset.card_insert_of_notMem (by simp [*]), Finset.card_pair yz]
      rfl
    rw [e]; exact Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  obtain ⟨f1, f2, f3, f4, f5⟩ := fin
  rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **The theorem of 057zzab**: if three of the five centres are fixed (they cannot be omitted while keeping three others), the arrows are the regular tournament:
in a suitable cyclic order each centre points exactly to its two successors.  At each fixed centre the two arrows come from the two mates of one wing, no other
mate has an arrow, and (1) holds for the two successors. -/
theorem three_fixed (H : Bowties x p m) {a b c : Fin 5} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (fa : ¬Omits x p m a) (fb : ¬Omits x p m b)
    (fc : ¬Omits x p m c) : ∃ σ : Equiv.Perm (Fin 5), (∀ i j, Arr x p m (σ i) (σ j) ↔ j = i + 1 ∨ j = i + 2) ∧
      ∀ i, ¬Omits x p m (σ i) → Proj (x (p (σ (i + 1)))) (x (p (σ (i + 2)))) (x (p (σ i))) ∧
        ∃ w s, ⟪x (m (σ i) w s), x (p (σ (i + 1)))⟫_ℝ = 0 ∧ ⟪x (m (σ i) w (!s)), x (p (σ (i + 2)))⟫_ℝ = 0 ∧
          ∀ w' s' j, j ≠ σ i → ⟪x (m (σ i) w' s'), x (p j)⟫_ℝ = 0 → w' = w := by
  classical
  have hd := all_two H ab ac bc fa fb fc
  obtain ⟨q, r, s, t, zq, zr, qr, qs, rs, rt, st, sz, tz, tq⟩ := lists (R := Arr x p m) (fun i h => h.1 rfl) (fun i j => H.asymm)
    (fun i => by have := hd i; rw [deg] at this; convert this) 0
  have dist : [0, q, r, s, t].Nodup := by
    have h1 := zq.1; have h2 := zr.1; have h3 := qr.1; have h4 := qs.1; have h5 := rs.1; have h6 := rt.1; have h7 := st.1; have h8 := sz.1
    have h9 := tz.1; have h10 := tq.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨h1.symm, h2.symm, h8, h9⟩, ⟨h3.symm, h4.symm, h10⟩, ⟨h5.symm, h6.symm⟩, h7.symm⟩
  let g : Fin 5 → Fin 5 := ![0, q, r, s, t]
  have gi : Function.Injective g := List.nodup_ofFn.1 (by simpa [List.ofFn_succ, g] using dist)
  have ga : ∀ i, Arr x p m (g i) (g (i + 1)) ∧ Arr x p m (g i) (g (i + 2)) := by
    intro i; fin_cases i
    exacts [⟨zq, zr⟩, ⟨qr, qs⟩, ⟨rs, rt⟩, ⟨st, sz⟩, ⟨tz, tq⟩]
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 gi)
  have sa : ∀ i, Arr x p m (σ i) (σ (i + 1)) ∧ Arr x p m (σ i) (σ (i + 2)) := ga
  clear_value σ
  have cyc : ∀ i j : Fin 5, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2 := by decide
  refine ⟨σ, fun i j => ⟨fun h => ?_, ?_⟩, fun i hi => ?_⟩
  · rcases cyc i j with rfl | h' | h' | rfl | rfl
    · exact absurd rfl h.1
    · exact Or.inl h'
    · exact Or.inr h'
    · exact absurd h (H.asymm (sa j).1)
    · exact absurd h (H.asymm (sa j).2)
  · rintro (rfl | rfl)
    exacts [(sa i).1, (sa i).2]
  · have ne : σ (i + 1) ≠ σ (i + 2) := σ.injective.ne ((by decide : ∀ i : Fin 5, i + 1 ≠ i + 2) i)
    refine ⟨H.proj_two hi (hd _) (sa i).1 (sa i).2 ne, ?_⟩
    obtain ⟨w, s, h1, only⟩ := H.pointing hi (hd _) (sa i).1
    obtain ⟨hne, w', s', h2⟩ := (sa i).2
    obtain ⟨rfl, hs⟩ := only w' s' _ hne h2
    have : s' = !s := by
      by_contra h
      exact ne (hs (by cases s <;> cases s' <;> simp_all)).symm
    subst this
    exact ⟨w', s, h1, h2, fun w'' s'' j hj h => (only w'' s'' j hj h).1⟩

end FiveBowties
