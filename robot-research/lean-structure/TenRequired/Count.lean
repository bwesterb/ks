import TenRequired.Marks

/-! # The sum of all penalties, and the total -/

namespace TenRequired

open Real Classical
open TriangleRules (E)
open scoped InnerProductSpace

section list
variable {n : ℕ} {b : Fin n → Fin 3 → E} (hb : ∀ i, Orthonormal ℝ (b i))

/-- The gaps with a positive penalty: a quarter and two neighbouring marks. -/
noncomputable def gaps (b : Fin n → Fin 3 → E) : Finset (Qu n × (ℝ × ℝ)) :=
  (Finset.univ.sigma fun t : Qu n => cons (marks b t)).image (fun s => (s.1, s.2)) |>.filter fun g => 0 < pen g.2

lemma mem_gaps {g : Qu n × (ℝ × ℝ)} : g ∈ gaps b ↔ g.2 ∈ cons (marks b g.1) ∧ 0 < pen g.2 := by
  unfold gaps
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨t, q⟩, h, rfl⟩, h2⟩; exact ⟨(Finset.mem_sigma.1 h).2, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨⟨g.1, g.2⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩, h2⟩

lemma gaps_sum : ∑ t : Qu n, ∑ q ∈ cons (marks b t), pen q = ∑ g ∈ gaps b, pen g.2 := by
  unfold gaps
  rw [Finset.sum_filter, Finset.sum_image, Finset.sum_sigma]
  · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ => ?_
    split
    · rfl
    · next h => exact le_antisymm (not_lt.1 h) (bump_nonneg _)
  · rintro ⟨t, q⟩ - ⟨t', q'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl

/-- `z` supplies the mark `θ` in the quarter `t`. -/
def Supp (b : Fin n → Fin 3 → E) (t : Qu n) (θ : ℝ) (z : Fin n × Fin 3) : Prop :=
  Sup (b t.1) (b z.1) t.2.1 t.2.2 z.2 ∧ ang (b t.1) (b z.1) t.2.1 t.2.2 z.2 = θ

/-- A chosen supplier. -/
noncomputable def supp (b : Fin n → Fin 3 → E) (t : Qu n) (θ : ℝ) : Fin n × Fin 3 :=
  if h : θ ∈ marks b t then (mem_marks.1 h).choose else (t.1, 0)

lemma supp_spec {t : Qu n} {θ : ℝ} (h : θ ∈ marks b t) : Supp b t θ (supp b t θ) := by
  unfold supp; rw [dite_eq_left h]; exact (mem_marks.1 h).choose_spec

noncomputable def z₁ (b : Fin n → Fin 3 → E) (g : Qu n × (ℝ × ℝ)) : Fin n × Fin 3 := supp b g.1 g.2.1
noncomputable def z₂ (b : Fin n → Fin 3 → E) (g : Qu n × (ℝ × ℝ)) : Fin n × Fin 3 := supp b g.1 g.2.2

/-- The unordered pair of the two marks with their suppliers, the supplier with the smaller number first. -/
noncomputable def key (b : Fin n → Fin 3 → E) (g : Qu n × (ℝ × ℝ)) : (Fin n × Fin 3) × (Fin n × Fin 3) :=
  if (z₁ b g).1 < (z₂ b g).1 then (z₁ b g, z₂ b g) else (z₂ b g, z₁ b g)

/-- The value of a key. -/
noncomputable def val (b : Fin n → Fin 3 → E) (k : (Fin n × Fin 3) × (Fin n × Fin 3)) : ℝ :=
  bump (⟪b k.1.1 k.1.2, b k.2.1 k.2.2⟫_ℝ ^ 2)

lemma s1 {g : Qu n × (ℝ × ℝ)} (h : g ∈ gaps b) : Supp b g.1 g.2.1 (z₁ b g) := supp_spec (mem_cons.1 (mem_gaps.1 h).1).1.1
lemma s2 {g : Qu n × (ℝ × ℝ)} (h : g ∈ gaps b) : Supp b g.1 g.2.2 (z₂ b g) := supp_spec (mem_cons.1 (mem_gaps.1 h).1).1.2
lemma lt12 {g : Qu n × (ℝ × ℝ)} (h : g ∈ gaps b) : g.2.1 < g.2.2 := (mem_cons.1 (mem_gaps.1 h).1).2.1

include hb

lemma pen_eq {g : Qu n × (ℝ × ℝ)} (h : g ∈ gaps b) :
    pen g.2 = bump (⟪b (z₁ b g).1 (z₁ b g).2, b (z₂ b g).1 (z₂ b g).2⟫_ℝ ^ 2) := by
  have h1 := s1 h; have h2 := s2 h
  rw [two_marks (hb _) (hb _) (hb _) h1.1 h2.1, h1.2, h2.2]; rfl

lemma pen_val {g : Qu n × (ℝ × ℝ)} (h : g ∈ gaps b) : pen g.2 = val b (key b g) := by
  rw [pen_eq hb h]; unfold val key
  split
  · rfl
  · rw [real_inner_comm]

/-- The two suppliers are different bases. -/
lemma supp_ne {g : Qu n × (ℝ × ℝ)} (h : g ∈ gaps b) : (z₁ b g).1 ≠ (z₂ b g).1 := by
  intro e
  have h1 := s1 h; have h2 := s2 h
  have l := lt12 h
  rw [← h1.2, ← h2.2] at l
  obtain ⟨h1, -⟩ := h1
  obtain ⟨h2, -⟩ := h2
  generalize z₁ b g = x at *
  generalize z₂ b g = y at *
  obtain ⟨j, q⟩ := x
  obtain ⟨j', q'⟩ := y
  simp only at e; subst e
  obtain ⟨-, -, e⟩ := Sup.unique (hb _) (hb _) h1 h2
  simp only at e; subst e
  exact lt_irrefl _ l

lemma key_carry {g : Qu n × (ℝ × ℝ)} (h : g ∈ gaps b) : (key b g).1.1 < (key b g).2.1 ∧
    Carry (b (key b g).1.1) (b (key b g).2.1) (key b g).1.2 (key b g).2.2 := by
  have h1 := (s1 h).1; have h2 := (s2 h).1
  have ne := supp_ne hb h
  have p := (mem_gaps.1 h).2
  rw [pen_eq hb h] at p
  unfold key
  split
  · next l => exact ⟨l, carry (hb _) (hb _) (hb _) h1.1.1 h2.1.1 h1.2.1 h2.2.1 p⟩
  · next l =>
    refine ⟨lt_of_le_of_ne (not_lt.1 l) ne.symm, carry (hb _) (hb _) (hb _) h2.1.1 h1.1.1 h2.2.1 h1.2.1 ?_⟩
    rw [real_inner_comm]; exact p

/-- The key and the base determine the gap; two bases with the same key share the ray. -/
lemma key_ray {g g' : Qu n × (ℝ × ℝ)} (h : g ∈ gaps b) (h' : g' ∈ gaps b) (e : key b g = key b g') :
    ⟪b g.1.1 g.1.2.1, b g'.1.1 g'.1.2.1⟫_ℝ ^ 2 = 1 := by
  have h1 := (s1 h).1; have h2 := (s2 h).1
  have h1' := (s1 h').1; have h2' := (s2 h').1
  have p := (mem_gaps.1 h).2
  rw [pen_eq hb h] at p
  have z1 : ⟪b (z₁ b g).1 (z₁ b g).2, b (z₂ b g).1 (z₂ b g).2⟫_ℝ ^ 2 < 1 := by
    by_contra hc; rw [bump_high (by linarith [not_lt.1 hc])] at p; exact lt_irrefl _ p
  have both : ⟪b (z₁ b g).1 (z₁ b g).2, b g'.1.1 g'.1.2.1⟫_ℝ = 0 ∧ ⟪b (z₂ b g).1 (z₂ b g).2, b g'.1.1 g'.1.2.1⟫_ℝ = 0 := by
    have a := h1'.2.1; have c := h2'.2.1
    rw [real_inner_comm] at a c
    unfold key at e
    split at e <;> split at e <;> simp only [Prod.mk.injEq] at e <;> rw [e.1, e.2] <;> simp [a, c]
  exact perp_unique (hb _) ((hb _).1 _) ((hb _).1 _) ((hb _).1 _) h1.2.1 h2.2.1 z1 both.1 both.2

lemma key_inj {g g' : Qu n × (ℝ × ℝ)} (h : g ∈ gaps b) (h' : g' ∈ gaps b) (e : key b g = key b g')
    (ei : g.1.1 = g'.1.1) : g = g' := by
  have r := key_ray hb h h' e
  have l := lt12 h; have l' := lt12 h'
  obtain ⟨h1, a1⟩ := s1 h; obtain ⟨h2, a2⟩ := s2 h
  obtain ⟨h1', a1'⟩ := s1 h'; obtain ⟨h2', a2'⟩ := s2 h'
  obtain ⟨⟨i, p, σ⟩, x, y⟩ := g
  obtain ⟨⟨i', p', σ'⟩, x', y'⟩ := g'
  simp only at ei; subst ei
  simp only at *
  have pp : p = p' := by
    by_contra ne; rw [(hb i).2 ne] at r; norm_num at r
  subst pp
  unfold key at e
  have same : z₁ b ((i, p, σ), x, y) = z₁ b ((i, p, σ'), x', y') → z₂ b ((i, p, σ), x, y) = z₂ b ((i, p, σ'), x', y') →
      (((i, p, σ), x, y) : Qu n × (ℝ × ℝ)) = ((i, p, σ'), x', y') := by
    intro e1 e2
    rw [e1] at h1 a1; rw [e2] at h2 a2
    obtain ⟨-, rfl, -⟩ := Sup.unique (hb _) (hb _) h1 h1'
    rw [a1] at a1'; rw [a2] at a2'
    rw [a1', a2']
  have cross : z₁ b ((i, p, σ), x, y) = z₂ b ((i, p, σ'), x', y') → z₂ b ((i, p, σ), x, y) = z₁ b ((i, p, σ'), x', y') → False := by
    intro e1 e2
    rw [e1] at h1 a1; rw [e2] at h2 a2
    obtain ⟨-, rfl, -⟩ := Sup.unique (hb _) (hb _) h1 h2'
    rw [a1] at a2'; rw [a2] at a1'
    linarith
  split at e <;> split at e <;> simp only [Prod.mk.injEq] at e
  · exact same e.1 e.2
  · exact (cross e.1 e.2).elim
  · exact (cross e.2 e.1).elim
  · exact same e.2 e.1

/-- The first copy of its key. -/
def First (b : Fin n → Fin 3 → E) (g : Qu n × (ℝ × ℝ)) : Prop := ∀ g' ∈ gaps b, key b g' = key b g → g.1.1 ≤ g'.1.1

lemma first_sum : ∑ g ∈ gaps b with First b g, pen g.2 ≤ ∑ i, ∑ j, if i < j then wc (b i) (b j) else 0 := by
  have inj : Set.InjOn (key b) (↑((gaps b).filter (First b)) : Set (Qu n × (ℝ × ℝ))) := by
    intro g hg g' hg' e
    rw [Finset.mem_coe, Finset.mem_filter] at hg hg'
    exact key_inj hb hg.1 hg'.1 e (le_antisymm (hg.2 g' hg'.1 e.symm) (hg'.2 g hg.1 e))
  have e1 : ∑ g ∈ gaps b with First b g, pen g.2 = ∑ k ∈ ((gaps b).filter (First b)).image (key b), val b k := by
    rw [Finset.sum_image inj]
    exact Finset.sum_congr rfl fun g hg => pen_val hb (Finset.mem_filter.1 hg).1
  let W : (Fin n × Fin 3) × (Fin n × Fin 3) → ℝ := fun k =>
    if k.1.1 < k.2.1 ∧ Carry (b k.1.1) (b k.2.1) k.1.2 k.2.2 then val b k else 0
  have W0 : ∀ k, 0 ≤ W k := fun k => by
    simp only [W]; split
    · exact bump_nonneg _
    · exact le_rfl
  have e2 : ∑ k ∈ ((gaps b).filter (First b)).image (key b), val b k ≤ ∑ k, W k := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => W0 k)
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hk
    simp only [W]; rw [ite_eq_left (key_carry hb (Finset.mem_filter.1 hg).1)]
  rw [e1]
  refine e2.trans (le_of_eq ?_)
  simp only [Fintype.sum_prod_type, W, val, wc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp [h]
  · simp [h]

lemma later_sum (hn : n ≤ 10) : ∑ g ∈ gaps b with ¬First b g, pen g.2 ≤
    ∑ i, ∑ j, if i < j then (if Disj (b i) (b j) then 0 else 9 * (acc / 64)) else 0 := by
  have a0 := acc0
  -- the first copy
  have ex : ∀ g : Qu n × (ℝ × ℝ), ∃ i, g ∈ gaps b → ¬First b g → i < g.1.1 ∧ ¬Disj (b i) (b g.1.1) := by
    intro g
    by_cases h : g ∈ gaps b ∧ ¬First b g
    · obtain ⟨h1, h2⟩ := h
      unfold First at h2; push Not at h2
      obtain ⟨g', hg', e, l⟩ := h2
      exact ⟨g'.1.1, fun _ _ => ⟨l, fun d => d _ _ (key_ray hb hg' h1 e)⟩⟩
    · exact ⟨g.1.1, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose f hf using ex
  let N : Finset (Qu n × (ℝ × ℝ)) := (gaps b).filter fun g => ¬First b g
  let c : Qu n × (ℝ × ℝ) → Fin n × Fin n × Fin n := fun g => (f g, g.1.1, (z₁ b g).1)
  let S : Finset (Fin n × Fin n × Fin n) := Finset.univ.filter fun s => (s.1 < s.2.1 ∧ ¬Disj (b s.1) (b s.2.1)) ∧ s.2.2 ≠ s.2.1
  have cS : ∀ g ∈ N, c g ∈ S := by
    intro g hg
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hg
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hf g h1 h2, fun e => ?_⟩
    have := (s1 h1).1.1.1
    simp only [c] at e
    rw [e] at this
    exact not_disj_self (hb _) this
  have inj : Set.InjOn c (↑N : Set (Qu n × (ℝ × ℝ))) := by
    intro g hg g' hg' e
    have h := (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).1
    have h' := (Finset.mem_filter.1 (Finset.mem_coe.1 hg')).1
    simp only [c, Prod.mk.injEq] at e
    obtain ⟨-, e1, e2⟩ := e
    obtain ⟨u, a⟩ := s1 h; obtain ⟨u', a'⟩ := s1 h'
    have m := mem_cons.1 (mem_gaps.1 h).1
    have m' := mem_cons.1 (mem_gaps.1 h').1
    obtain ⟨⟨i, p, σ⟩, x, y⟩ := g
    obtain ⟨⟨i', p', σ'⟩, x', y'⟩ := g'
    generalize z₁ b ((i, p, σ), x, y) = z at *
    generalize z₁ b ((i', p', σ'), x', y') = z' at *
    obtain ⟨j, q⟩ := z
    obtain ⟨j', q'⟩ := z'
    simp only at e1 e2 u a u' a' m m'
    subst e1; subst e2
    obtain ⟨rfl, rfl, rfl⟩ := Sup.unique (hb _) (hb _) u u'
    rw [a] at a'; subst a'
    have : y = y' := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with l | l
      · exact m'.2.2 y m.1.2 ⟨m.2.1, l⟩
      · exact m.2.2 y' m'.1.2 ⟨m'.2.1, l⟩
    rw [this]
  have card : (N.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card_of_injOn c cS inj
  have le : ∑ g ∈ N, pen g.2 ≤ N.card * (acc / 64) := by
    rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ fun g _ => bump_le _
  refine (le.trans (mul_le_mul_of_nonneg_right card (by positivity))).trans ?_
  have sc : (S.card : ℝ) * (acc / 64) = ∑ i, ∑ j, ∑ l, if ((i < j ∧ ¬Disj (b i) (b j)) ∧ l ≠ j) then acc / 64 else 0 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    simp only [Fintype.sum_prod_type]
  rw [sc]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h1 : i < j
  · by_cases h2 : Disj (b i) (b j)
    · simp [h2]
    · simp only [h1, h2, not_false_eq_true, and_self, true_and, ite_true, ite_false]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (Finset.univ.filter fun l : Fin n => l ≠ j).card = n - 1 := by
        rw [Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [this]
      exact_mod_cast (show n - 1 ≤ 9 by omega)
  · simp [h1]

omit hb in
lemma double (f : Fin n → Fin n → ℝ) : ∑ i, ∑ j, f i j = ∑ i, f i i + ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
  have e : ∀ i j, f i j = (if i = j then f i j else 0) + ((if i < j then f i j else 0) + if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have e2 : ∑ i, ∑ j, (if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f j i else 0 := Finset.sum_comm
  calc _ = ∑ i, ∑ j, ((if i = j then f i j else 0) + ((if i < j then f i j else 0) + if j < i then f i j else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [e2]
        congr 1
        · simp
        · simp only [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split <;> simp

/-- **The total** is less than 1 for at most ten bases. -/
theorem total (hn : n ≤ 10) : ∑ t : Qu n, qcost (marks b t) < 1 := by
  have e0 : 0 ≤ eps := by
    unfold eps; have := acc0; positivity
  obtain ⟨num, -, a0, d0, p0⟩ := numbers
  -- the marks
  have m := marks_le (b := b) (fun θ => -Gf θ + eps) fun θ h => by have := Gf_nonpos h; linarith
  rw [double] at m
  have diag : ∀ i, zc (fun θ => -Gf θ + eps) (b i) (b i) = 0 := fun i => zc_none _ fun h => not_disj_self (hb i) h.1
  simp only [diag, Finset.sum_const_zero, zero_add] at m
  -- the penalties
  have g : ∑ t : Qu n, ∑ q ∈ cons (marks b t), pen q ≤ ∑ i, ∑ j,
      if i < j then wc (b i) (b j) + (if Disj (b i) (b j) then 0 else 9 * (acc / 64)) else 0 := by
    rw [gaps_sum, ← Finset.sum_filter_add_sum_filter_not (gaps b) (First b)]
    refine (add_le_add (first_sum hb) (later_sum hb hn)).trans (le_of_eq ?_)
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split <;> simp
  -- the sum of `J`
  have ps := J_psd (fun _ => 1) b hb
  simp only [one_mul] at ps
  rw [double] at ps
  simp only [J_self (hb _), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ps
  -- pair by pair
  have pr : ∑ i, ∑ j, (if i < j then zc (fun θ => -Gf θ + eps) (b i) (b j) + zc (fun θ => -Gf θ + eps) (b j) (b i) else 0) +
      ∑ i, ∑ j, (if i < j then wc (b i) (b j) + (if Disj (b i) (b j) then 0 else 9 * (acc / 64)) else 0) +
      ∑ i, ∑ j, (if i < j then J (b i) (b j) + J (b j) (b i) else 0) ≤ ∑ i : Fin n, ∑ j : Fin n, if i < j then P0 + 2 * eps else 0 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split
    · have := pair_cost (hb i) (hb j)
      rw [J_symm (b j) (b i)]; linarith
    · simp
  have pc : ∑ i : Fin n, ∑ j : Fin n, (if i < j then P0 + 2 * eps else 0) ≤ 45 * (P0 + 2 * eps) := by
    have c : ∀ n ≤ 10, ∑ i : Fin n, ∑ j : Fin n, (if i < j then 1 else 0 : ℕ) ≤ 45 := by decide +kernel
    have c' : (∑ i : Fin n, ∑ j : Fin n, (if i < j then 1 else 0 : ℝ)) ≤ 45 := by exact_mod_cast c n hn
    calc _ = (∑ i : Fin n, ∑ j : Fin n, (if i < j then 1 else 0 : ℝ)) * (P0 + 2 * eps) := by
          simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right c' (by linarith)
  have q : ∑ t : Qu n, qcost (marks b t) = 6 * n * (qv 240 - 1 / 3 + eps) + ∑ t : Qu n, ∑ θ ∈ marks b t, (-Gf θ + eps) +
      ∑ t : Qu n, ∑ q ∈ cons (marks b t), pen q := by
    have c : (6 * n : ℝ) * (qv 240 - 1 / 3 + eps) = ∑ _t : Qu n, (qv 240 - 1 / 3 + eps) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    rw [c, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold qcost
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have n10 : (n : ℝ) ≤ 10 := by exact_mod_cast hn
  have a1 := mul_le_mul_of_nonneg_right n10 (show 0 ≤ qv 240 - 1 / 3 + eps by linarith)
  have a2 := mul_le_mul_of_nonneg_right n10 d0
  rw [q]
  linarith

end list

end TenRequired
