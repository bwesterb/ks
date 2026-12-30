import FiveUntouched.Sweep

/-!
# Four untouched bases are one orbit under quarter-turns (in the plane)
-/

open Classical Ring

namespace FiveUntouched

def Ray (d z : P2) : Prop := 0 < pd z d ∧ pd z (J d) = 0
def Opn (d z : P2) : Prop := 0 < pd z d ∧ 0 < pd z (J d)
/-- `z` is on the line of `d` or on that of `J d`. -/
def Cross (d z : P2) : Prop := pd z d = 0 ∨ pd z (J d) = 0

/-- `J` applied `q` times. -/
def rot (q : Fin 4) (z : P2) : P2 := match q with
  | 0 => z
  | 1 => J z
  | 2 => -z
  | 3 => -J z

theorem J_rot (q : Fin 4) (z : P2) : J (rot q z) = rot (q + 1) z := by
  fin_cases q
  · rfl
  · exact J_J z
  · exact J_neg z
  · show J (-J z) = z; rw [J_neg, J_J, neg_neg]

theorem pd_rot (q : Fin 4) (z z' : P2) : pd (rot q z) (rot q z') = pd z z' := by
  fin_cases q
  · rfl
  · exact pd_J_J z z'
  · show pd (-z) (-z') = _; rw [pd_neg_left, pd_neg_right, neg_neg]
  · show pd (-J z) (-J z') = _; rw [pd_neg_left, pd_neg_right, neg_neg, pd_J_J]

theorem cross_count {z d : P2} (hz : z ≠ 0) (hd : d ≠ 0) : (if Cross d z then 1 else 0 : ℕ) =
    (if Ray d z then 1 else 0) + (if Ray (J d) z then 1 else 0) + (if Ray (J (J d)) z then 1 else 0) +
      (if Ray (J (J (J d))) z then 1 else 0) := by
  have h := ne_or hz hd
  have h0 : Cross d z ↔ pd z d = 0 ∨ pd z (J d) = 0 := Iff.rfl
  have h1 : Ray d z ↔ 0 < pd z d ∧ pd z (J d) = 0 := Iff.rfl
  have h2 : Ray (J d) z ↔ 0 < pd z (J d) ∧ pd z d = 0 := by
    unfold Ray; rw [J_J, pd_neg_right, neg_eq_zero]
  have h3 : Ray (J (J d)) z ↔ pd z d < 0 ∧ pd z (J d) = 0 := by
    unfold Ray; rw [J_J, J_neg, pd_neg_right, pd_neg_right, neg_eq_zero, Left.neg_pos_iff]
  have h4 : Ray (J (J (J d))) z ↔ pd z (J d) < 0 ∧ pd z d = 0 := by
    unfold Ray; rw [J_J (J d), J_neg, J_J, pd_neg_right, neg_neg, Left.neg_pos_iff]
  generalize pd z d = α at *
  generalize pd z (J d) = β at *
  rcases lt_trichotomy α 0 with a | a | a <;> rcases lt_trichotomy β 0 with b | b | b
  · simp [h0, h1, h2, h3, h4, a.ne, b.ne]
  · simp [h0, h1, h2, h3, h4, a.not_gt, a, b, a.ne]
  · simp [h0, h1, h2, h3, h4, a.ne, b.ne']
  · simp [h0, h1, h2, h3, h4, a, b, b.not_gt, b.ne]
  · tauto
  · simp [h0, h1, h2, h3, h4, a, b, b.not_gt, b.ne']
  · simp [h0, h1, h2, h3, h4, a.ne', b.ne]
  · simp [h0, h1, h2, h3, h4, a.not_gt, a, b, a.ne']
  · simp [h0, h1, h2, h3, h4, a.ne', b.ne']

namespace Flat
variable {V : Type} (F : Flat V)

/-- The set of rays `t` is an untouched base. -/
def Unt (t : Finset V) : Prop :=
  t.card = 3 ∧ (∀ u ∈ t, F.z u = 1) ∧ ∀ u ∈ t, ∀ w ∈ t, u ≠ w → pd (F.p u) (F.p w) = -1

variable {F}

theorem Base.unt {u v w : V} (h : F.Base u v w) (hu : F.z u = 1) (hv : F.z v = 1) (hw : F.z w = 1) :
    F.Unt {u, v, w} := by
  have k : ∀ {a b}, F.Orth a b → F.z a = 1 → F.z b = 1 → pd (F.p a) (F.p b) = -1 := by
    intro a b h1 h2 h3; unfold Orth at h1; rw [h2, h3] at h1; linarith
  refine ⟨Finset.card_eq_three.2 ⟨u, v, w, h.uv, h.uw, h.vw, rfl⟩, ?_, ?_⟩
  · intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hab
        | exact k h.ouv ‹_› ‹_›
        | exact k h.ouw ‹_› ‹_›
        | exact k h.ovw ‹_› ‹_›
        | exact k h.ouv.symm ‹_› ‹_›
        | exact k h.ouw.symm ‹_› ‹_›
        | exact k h.ovw.symm ‹_› ‹_›

theorem Unt.third {t : Finset V} (h : F.Unt t) (u w : V) : ∃ y ∈ t, y ≠ u ∧ y ≠ w := by
  by_contra hc
  push Not at hc
  have : t ⊆ {u, w} := fun y hy => by
    by_cases e : y = u
    · simp [e]
    · simp [hc y hy e]
  have := (Finset.card_le_card this).trans Finset.card_le_two
  have := h.1
  omega

theorem Unt.ne {t : Finset V} (h : F.Unt t) {u : V} (hu : u ∈ t) : F.p u ≠ 0 := by
  obtain ⟨y, hy, h1, -⟩ := h.third u u
  have := h.2.2 u hu y hy h1.symm
  intro e; rw [e] at this; simp [pd] at this

theorem Unt.cross {t : Finset V} (h : F.Unt t) {d : P2} (d0 : d ≠ 0) :
    ∀ u ∈ t, ∀ w ∈ t, Cross d (F.p u) → Cross d (F.p w) → u = w := by
  intro u hu w hw cu cw
  by_contra hne
  have e := h.2.2 u hu w hw hne
  obtain ⟨y, hy, yu, yw⟩ := h.third u w
  have e1 := h.2.2 u hu y hy yu.symm
  have e2 := h.2.2 w hw y hy yw.symm
  have dd := pd_pos d0
  have k := pd2' (F.p u) (F.p w) d
  have par : ∀ f : P2, (∃ s : ℝ, F.p u = s • f) → (∃ s : ℝ, F.p w = s • f) → False := by
    rintro f ⟨s, hs⟩ ⟨r, hr⟩
    rw [hs, pd_smul_left] at e1
    rw [hr, pd_smul_left] at e2
    have f0 : pd f (F.p y) ≠ 0 := by intro h0; rw [h0] at e1; simp at e1
    have : s = r := mul_right_cancel₀ f0 (e1.trans e2.symm)
    rw [hs, hr, this, pd_smul_smul] at e
    nlinarith [mul_nonneg (mul_self_nonneg r) (pd_self_nonneg f)]
  rcases cu with cu | cu <;> rcases cw with cw | cw
  · exact par (J d) ⟨_, orth_J d0 cu⟩ ⟨_, orth_J d0 cw⟩
  · rw [cu, cw, e] at k; linarith
  · rw [cu, cw, e] at k; linarith
  · exact par d ⟨_, par_of_J d0 cu⟩ ⟨_, par_of_J d0 cw⟩

variable [Fintype V] (F)

/-- The untouched bases. -/
noncomputable def U : Finset (Finset V) := {t | F.Unt t}

theorem mem_U {t : Finset V} : t ∈ F.U ↔ F.Unt t := by simp [U]

/-- The number of slopes with a property, counted once for each untouched base. -/
noncomputable def cnt (S : P2 → Prop) : ℕ := ∑ t ∈ F.U, (t.filter fun u => S (F.p u)).card

variable {F}

theorem cnt_le (h4 : F.U.card = 4) {Q : P2 → Prop} (hQ : Sector Q) : F.cnt Q ≤ 3 := by
  obtain ⟨u, v, w, hb, zu, zv, zw, hu, hv, hw⟩ := F.miss hQ
  have ht := F.mem_U.2 (hb.unt zu zv zw)
  have h1 : ∀ t ∈ F.U, (t.filter fun u => Q (F.p u)).card ≤ 1 := by
    intro t ht
    have ht := F.mem_U.1 ht
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    rw [Finset.mem_filter] at ha hb
    by_contra hne
    have := hQ.pos _ _ ha.2 hb.2
    rw [ht.2.2 a ha.1 b hb.1 hne] at this; norm_num at this
  unfold cnt
  rw [← Finset.sum_erase_add _ _ ht]
  have h0 : (({u, v, w} : Finset V).filter fun u => Q (F.p u)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  rw [h0, add_zero]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun t ht => h1 t (Finset.mem_of_mem_erase ht)).trans ?_
  rw [Finset.card_erase_of_mem ht, h4]; norm_num

theorem cnt_eq (h4 : F.U.card = 4) {Q : P2 → Prop} (hQ : Sector Q) : F.cnt Q = 3 := by
  have a1 := cnt_le h4 hQ
  have a2 := cnt_le h4 hQ.turn
  have a3 := cnt_le h4 hQ.turn.turn
  have a4 := cnt_le h4 hQ.turn.turn.turn
  simp only [J_J, J_neg] at a3 a4
  have : F.cnt Q + F.cnt (fun z => Q (J z)) + F.cnt (fun z => Q (-z)) + F.cnt (fun z => Q (-J z)) = 12 := by
    unfold cnt
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl (g := fun _ => 3), Finset.sum_const, h4]
    · rfl
    intro t ht
    have ht := F.mem_U.1 ht
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, ht.1]
    · rfl
    exact fun u hu => hQ.count (ht.ne hu)
  have e3 : F.cnt (fun z => Q (J (J z))) = F.cnt fun z => Q (-z) := by simp only [J_J]
  have e4 : F.cnt (fun z => Q (J (J (J z)))) = F.cnt fun z => Q (-J z) := by simp only [J_J, J_neg]
  omega

theorem cnt_split {A B C : P2 → Prop} (h : ∀ z, C z ↔ A z ∨ B z) (hd : ∀ z, ¬(A z ∧ B z)) :
    F.cnt C = F.cnt A + F.cnt B := by
  unfold cnt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_or]
  · congr 1; ext u; simp [h]
  · rw [Finset.disjoint_filter]; exact fun u _ h1 h2 => hd _ ⟨h1, h2⟩

/-- As many slopes along `d` as along `J d`. -/
theorem cnt_ray (h4 : F.U.card = 4) {d : P2} (d0 : d ≠ 0) : F.cnt (Ray d) = F.cnt (Ray (J d)) := by
  have a := cnt_eq h4 (sector_HQ d0)
  have b := cnt_eq h4 (sector_HQ' d0)
  rw [cnt_split (A := Ray d) (B := Opn d)] at a
  · rw [cnt_split (A := Ray (J d)) (B := Opn d)] at b
    · omega
    · intro z; unfold HQ' Ray Opn; rw [J_J, pd_neg_right, neg_eq_zero]
      constructor
      · rintro ⟨h1, h2⟩; rcases h1.lt_or_eq with h | h
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl ⟨h2, h.symm⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h2.ge, h1⟩
        · exact ⟨h1.le, h2⟩
    · intro z; unfold Ray Opn; rw [J_J, pd_neg_right, neg_eq_zero]; rintro ⟨⟨_, h1⟩, h2, _⟩; linarith
  · intro z; unfold HQ Ray Opn
    constructor
    · rintro ⟨h1, h2⟩; rcases h2.lt_or_eq with h | h
      · exact Or.inr ⟨h1, h⟩
      · exact Or.inl ⟨h1, h.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.ge⟩
      · exact ⟨h1, h2.le⟩
  · intro z; unfold Ray Opn; rintro ⟨⟨_, h1⟩, _, h2⟩; linarith

/-- Every untouched base has a slope on the cross of every slope of an untouched base. -/
theorem on_cross (h4 : F.U.card = 4) {t t' : Finset V} (ht : F.Unt t) (ht' : F.Unt t') {u : V} (hu : u ∈ t) :
    ∃ w ∈ t', Cross (F.p u) (F.p w) := by
  set d := F.p u with hd
  have d0 : d ≠ 0 := ht.ne hu
  have dd := pd_pos d0
  have r1 := cnt_ray h4 d0
  have r2 := cnt_ray h4 (J_ne d0)
  have r3 := cnt_ray h4 (J_ne (J_ne d0))
  have pos : 1 ≤ F.cnt (Ray d) := by
    unfold cnt
    refine le_trans ?_ (Finset.single_le_sum (f := fun t => (t.filter fun u => Ray d (F.p u)).card)
      (fun _ _ => Nat.zero_le _) (F.mem_U.2 ht))
    exact Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, dd, pd_J_self _⟩⟩
  have tot : F.cnt (Cross d) = F.cnt (Ray d) + F.cnt (Ray (J d)) + F.cnt (Ray (J (J d))) +
      F.cnt (Ray (J (J (J d)))) := by
    have ne : ∀ t ∈ F.U, ∀ u ∈ t, F.p u ≠ 0 := fun t ht u hu => (F.mem_U.1 ht).ne hu
    unfold cnt
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    exact cross_count (ne t ht y hy) d0
  have four : 4 ≤ F.cnt (Cross d) := by omega
  by_contra hno
  push Not at hno
  have ht'U := F.mem_U.2 ht'
  unfold cnt at four
  rw [← Finset.sum_erase_add _ _ ht'U] at four
  have h0 : (t'.filter fun u => Cross d (F.p u)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun a ha => hno a ha
  rw [h0, add_zero] at four
  have := Finset.sum_le_card_nsmul (F.U.erase t') (fun t => (t.filter fun u => Cross d (F.p u)).card) 1
    fun t ht => by
      have ht := F.mem_U.1 (Finset.mem_of_mem_erase ht)
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      rw [Finset.mem_filter] at ha hb
      exact ht.cross d0 a ha.1 b hb.1 ha.2 hb.2
  rw [Finset.card_erase_of_mem ht'U, h4] at this
  simp at this; omega

end Flat

/-! ### The orbit lemma in the plane -/

theorem mixed_plane {P Q R : P2} {t r r' : ℝ} (hPQ : pd P Q = -1) (hPR : pd P R = -1) (hQR : pd Q R = -1)
    (h1 : pd (t • J P) (r • Q) = -1) (h2 : pd (t • J P) (r' • R) = -1) (h3 : r * r' = 1) : False := by
  have k := pd2' Q R P
  rw [pd_comm Q P, pd_comm R P, hPQ, hPR, hQR, pd_comm Q (J P), pd_comm R (J P)] at k
  rw [pd_smul_smul] at h1 h2
  have : t ^ 2 * (r * r') * (pd (J P) Q * pd (J P) R) = 1 := by
    linear_combination (t * r' * pd (J P) R) * h1 - h2
  rw [h3, mul_one] at this
  have h := pd_self_nonneg P
  have h' : pd (J P) Q * pd (J P) R = -pd P P - 1 := by linarith
  rw [h'] at this
  nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) h]

/-- Two triples of slopes with products `-1`, the second on the crosses of the first: a quarter-turn. -/
theorem orbit_plane {P Q : Fin 3 → P2} (hP : ∀ i j, i ≠ j → pd (P i) (P j) = -1)
    (hQ : ∀ i j, i ≠ j → pd (Q i) (Q j) = -1) (hc : ∀ i, Cross (P i) (Q i)) :
    ∃ q, ∀ i, Q i = rot q (P i) := by
  have P0 : ∀ i, P i ≠ 0 := fun i h => by
    have := hP i (i + 1) (by fin_cases i <;> decide)
    rw [h] at this; simp [pd] at this
  have kind : ∀ i, (∃ t : ℝ, Q i = t • P i) ∨ ∃ t : ℝ, Q i = t • J (P i) := fun i =>
    (hc i).elim (fun h => Or.inr ⟨_, orth_J (P0 i) h⟩) fun h => Or.inl ⟨_, par_of_J (P0 i) h⟩
  have mul : ∀ (i j : Fin 3) (s t : ℝ), i ≠ j → Q i = s • P i → Q j = t • P j → s * t = 1 := by
    intro i j s t hij h1 h2
    have := hQ i j hij; rw [h1, h2, pd_smul_smul, hP i j hij] at this; linarith
  have mul' : ∀ (i j : Fin 3) (s t : ℝ), i ≠ j → Q i = s • J (P i) → Q j = t • J (P j) → s * t = 1 := by
    intro i j s t hij h1 h2
    have := hQ i j hij; rw [h1, h2, pd_smul_smul, pd_J_J, hP i j hij] at this; linarith
  have mix : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (∃ t : ℝ, Q i = t • J (P i)) →
      (∃ t : ℝ, Q j = t • P j) → (∃ t : ℝ, Q k = t • P k) → False := by
    rintro i j k ij ik jk ⟨t, ht⟩ ⟨r, hr⟩ ⟨r', hr'⟩
    exact mixed_plane (hP i j ij) (hP i k ik) (hP j k jk) (by rw [← ht, ← hr]; exact hQ i j ij)
      (by rw [← ht, ← hr']; exact hQ i k ik) (mul j k r r' jk hr hr')
  have mix' : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (∃ t : ℝ, Q i = t • P i) →
      (∃ t : ℝ, Q j = t • J (P j)) → (∃ t : ℝ, Q k = t • J (P k)) → False := by
    rintro i j k ij ik jk ⟨t, ht⟩ ⟨r, hr⟩ ⟨r', hr'⟩
    refine mixed_plane (t := -t) (hP i j ij) (hP i k ik) (hP j k jk) ?_ ?_ (mul' j k r r' jk hr hr')
    · rw [← hQ i j ij, ht, hr, pd_smul_smul, pd_smul_smul, pd_J_right]; ring
    · rw [← hQ i k ik, ht, hr', pd_smul_smul, pd_smul_smul, pd_J_right]; ring
  have signs : ∀ t : Fin 3 → ℝ, (∀ i j, i ≠ j → t i * t j = 1) → (∀ i, t i = 1) ∨ ∀ i, t i = -1 := by
    intro t h
    have a := h 0 1 (by decide); have b := h 0 2 (by decide); have c := h 1 2 (by decide)
    have t0 : t 0 ≠ 0 := by rintro h; rw [h] at a; norm_num at a
    have h12 : t 1 = t 2 := mul_left_cancel₀ t0 (by rw [a, b])
    have t1 : t 1 ≠ 0 := by rintro h; rw [h] at a; norm_num at a
    have h02 : t 0 = t 1 := mul_right_cancel₀ (b := t 2) (by rw [← h12]; exact t1) (by rw [b, c])
    have sq : t 0 * t 0 = 1 := by rw [← h02] at a; exact a
    rcases mul_self_eq_one_iff.1 sq with h | h
    · refine Or.inl fun i => ?_
      fin_cases i
      · exact h
      · show t 1 = 1; rw [← h02]; exact h
      · show t 2 = 1; rw [← h12, ← h02]; exact h
    · refine Or.inr fun i => ?_
      fin_cases i
      · exact h
      · show t 1 = -1; rw [← h02]; exact h
      · show t 2 = -1; rw [← h12, ← h02]; exact h
  have allsame : (∀ i, ∃ t : ℝ, Q i = t • P i) ∨ ∀ i, ∃ t : ℝ, Q i = t • J (P i) := by
    rcases kind 0 with a | a <;> rcases kind 1 with b | b <;> rcases kind 2 with c | c
    · exact Or.inl fun i => by fin_cases i <;> assumption
    · exact (mix 2 0 1 (by decide) (by decide) (by decide) c a b).elim
    · exact (mix 1 0 2 (by decide) (by decide) (by decide) b a c).elim
    · exact (mix' 0 1 2 (by decide) (by decide) (by decide) a b c).elim
    · exact (mix 0 1 2 (by decide) (by decide) (by decide) a b c).elim
    · exact (mix' 1 0 2 (by decide) (by decide) (by decide) b a c).elim
    · exact (mix' 2 0 1 (by decide) (by decide) (by decide) c a b).elim
    · exact Or.inr fun i => by fin_cases i <;> assumption
  rcases allsame with h | h <;> choose t ht using h
  · rcases signs t (fun i j hij => mul i j _ _ hij (ht i) (ht j)) with s | s
    · exact ⟨0, fun i => by rw [ht, s, one_smul]; rfl⟩
    · exact ⟨2, fun i => by rw [ht, s, neg_smul, one_smul]; rfl⟩
  · rcases signs t (fun i j hij => mul' i j _ _ hij (ht i) (ht j)) with s | s
    · exact ⟨1, fun i => by rw [ht, s, one_smul]; rfl⟩
    · exact ⟨3, fun i => by rw [ht, s, neg_smul, one_smul]; rfl⟩

theorem rot_inj {q q' : Fin 4} {z : P2} (hz : z ≠ 0) (h : rot q z = rot q' z) : q = q' := by
  have hp := pd_pos hz
  have k : ∀ q : Fin 4, pd (rot q z) z = ![pd z z, 0, -pd z z, 0] q ∧
      pd (rot q z) (J z) = ![0, pd z z, 0, -pd z z] q := by
    intro q
    fin_cases q
    · exact ⟨rfl, pd_J_self z⟩
    · exact ⟨pd_self_J z, pd_J_J z z⟩
    · exact ⟨pd_neg_left z z, by show pd (-z) (J z) = 0; rw [pd_neg_left, pd_J_self, neg_zero]⟩
    · exact ⟨by show pd (-J z) z = 0; rw [pd_neg_left, pd_self_J, neg_zero],
        by show pd (-J z) (J z) = -pd z z; rw [pd_neg_left, pd_J_J]⟩
  have a := k q; have b := k q'
  rw [h, b.1, b.2] at a
  fin_cases q <;> fin_cases q' <;> simp at a ⊢ <;> first | (exfalso; linarith [a.1, a.2]) | linarith

namespace Flat
variable {V : Type} [Fintype V] {F : Flat V}

/-- **The single orbit**, in the plane. -/
theorem single_orbit (h4 : F.U.card = 4) : ∃ (P : Fin 3 → P2) (w : Fin 4 → Fin 3 → V),
    (∀ i j, i ≠ j → pd (P i) (P j) = -1) ∧ (∀ q i, F.z (w q i) = 1) ∧ (∀ q i, F.p (w q i) = rot q (P i)) ∧
    ∀ t, F.Unt t ↔ ∃ q, t = {w q 0, w q 1, w q 2} := by
  obtain ⟨t0, ht0⟩ : F.U.Nonempty := Finset.card_pos.1 (by omega)
  have ht0 := F.mem_U.1 ht0
  obtain ⟨e0, e1, e2, h01, h02, h12, rfl⟩ := Finset.card_eq_three.1 ht0.1
  let e : Fin 3 → V := ![e0, e1, e2]
  have he : ∀ i, e i ∈ ({e0, e1, e2} : Finset V) := by intro i; fin_cases i <;> simp [e]
  have ei : ∀ i j, i ≠ j → e i ≠ e j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [e, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  have hP : ∀ i j, i ≠ j → pd (F.p (e i)) (F.p (e j)) = -1 := fun i j hij =>
    ht0.2.2 _ (he i) _ (he j) (ei i j hij)
  have e0' : ∀ i, F.p (e i) ≠ 0 := fun i => ht0.ne (he i)
  -- every untouched base is a turned `e`
  have main : ∀ t ∈ F.U, ∃ (q : Fin 4) (f : Fin 3 → V), t = {f 0, f 1, f 2} ∧ ∀ i, F.p (f i) = rot q (F.p (e i)) := by
    intro t ht
    have ht := F.mem_U.1 ht
    choose f hf hc using fun i => on_cross h4 ht0 ht (he i)
    have fi : ∀ i j, i ≠ j → f i ≠ f j := by
      intro i j hij hfe
      -- `f i` on both crosses: then `e j` is on the cross of `e i`
      have c1 := hc i; have c2 := hc j
      rw [← hfe] at c2
      refine ei i j hij (ht0.cross (ht.ne (hf i)) _ (he i) _ (he j) ?_ ?_)
      · rcases c1 with c | c
        · left; rw [pd_comm]; exact c
        · right; rw [pd_J_right] at c ⊢; rw [pd_comm, pd_J_right]; linarith
      · rcases c2 with c | c
        · left; rw [pd_comm]; exact c
        · right; rw [pd_J_right] at c ⊢; rw [pd_comm, pd_J_right]; linarith
    obtain ⟨q, hq⟩ := orbit_plane hP (fun i j hij => ht.2.2 _ (hf i) _ (hf j) (fi i j hij)) hc
    refine ⟨q, f, ?_, hq⟩
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> exact hf _
    · rw [ht.1, Finset.card_eq_three.2 ⟨f 0, f 1, f 2, fi 0 1 (by decide), fi 0 2 (by decide), fi 1 2 (by decide), rfl⟩]
  have : Nonempty V := ⟨e0⟩
  choose! q f hf hq using main
  have qi : Set.InjOn q F.U := by
    intro t ht t' ht' h
    have hz : ∀ t ∈ F.U, ∀ i, F.z (f t i) = 1 := by
      intro t ht i
      refine (F.mem_U.1 ht).2.1 _ ?_
      have h3 : f t i ∈ ({f t 0, f t 1, f t 2} : Finset V) := by fin_cases i <;> simp
      rwa [← hf t ht] at h3
    have : ∀ i, f t i = f t' i := fun i =>
      F.eq_of_p (hz t ht i) (hz t' ht' i) (by rw [hq t ht, hq t' ht', h])
    rw [hf t ht, hf t' ht', this 0, this 1, this 2]
  have surj : ∀ k, ∃ t ∈ F.U, q t = k := by
    have : F.U.image q = Finset.univ := by
      apply Finset.eq_univ_of_card; rw [Finset.card_image_of_injOn qi, h4]; rfl
    intro k
    have hk := Finset.mem_univ k
    rw [← this, Finset.mem_image] at hk; exact hk
  choose b hb hbq using surj
  refine ⟨fun i => F.p (e i), fun k => f (b k), hP, ?_, ?_, ?_⟩
  · intro k i
    refine (F.mem_U.1 (hb k)).2.1 _ ?_
    have h3 : f (b k) i ∈ ({f (b k) 0, f (b k) 1, f (b k) 2} : Finset V) := by fin_cases i <;> simp
    rwa [← hf _ (hb k)] at h3
  · intro k i; rw [hq _ (hb k), hbq]
  · intro t
    constructor
    · intro ht
      have htU := F.mem_U.2 ht
      refine ⟨q t, ?_⟩
      have : b (q t) = t := qi (hb _) htU (hbq _)
      show t = {f (b (q t)) 0, f (b (q t)) 1, f (b (q t)) 2}
      rw [this]; exact hf t htU
    · rintro ⟨k, rfl⟩; rw [← hf _ (hb k)]; exact F.mem_U.1 (hb k)

end Flat
end FiveUntouched
