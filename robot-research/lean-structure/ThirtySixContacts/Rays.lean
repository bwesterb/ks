import ThirtySixContacts.Rows
import ThirtySixContacts.Loss
import ExceptionalTurn.Rays
import TwoAverages.Main

/-! # From the rays to the angles: the local estimates of `ExceptionalTurn` -/

open MeasureTheory Set Real
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThirtySixContacts

open Turns (nx nx_norm nx_zero nx_sq cosSq cosTwoSq)
open TurnsHarmonic (Fend Fend_eq)
open TwoAverages (Cand partners marks mates mark_geo mark_angle nx_inj unique_angle Ang mem_Ang BeatA BothA h0 h0_num)
open ExceptionalTurn (price score Wb Cb SameQ Perp LocalAt rew sT tT uT tanNear ang)
open Mates (at')
open Polygon (Frame)
open PatternRule (dir)
open TwoWinners (gapF)

/-! ### 1. The four rows for lists -/

lemma QQ_one (t : ℝ) : QQ 37000 EE [t] = Q1 t := by
  unfold QQ Q1
  rw [ite_eq_right (List.cons_ne_nil _ _)]
  simp [gapSum]

lemma QQ_two (s t : ℝ) : QQ 37000 EE [s, t] = Q2 s (π / 2 - t) := by
  unfold QQ Q2
  rw [ite_eq_right (List.cons_ne_nil _ _), EE_sym, show π / 2 - s - (π / 2 - t) = t - s by ring]
  simp [gapSum]; ring

/-- The bound for a quarter with `k` marks. -/
noncomputable def bd : ℕ → ℝ
  | 0 => 0
  | 1 => 15990
  | n + 2 => 22610 + 8200 * n

theorem QQ_bd : ∀ n (xs : List ℝ), Marks xs → xs.length = n → QQ 37000 EE xs ≤ bd n
  | 0, xs, _, h => by rw [List.length_eq_zero_iff.1 h]; simp [QQ, bd]
  | 1, xs, hx, h => by
      obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 h
      rw [QQ_one]; exact fourRows.one t (hx.2 t (by simp)).1 (hx.2 t (by simp)).2
  | 2, xs, hx, h => by
      obtain ⟨s, t, rfl⟩ := List.length_eq_two.1 h
      have a := hx.2 s (by simp); have b := hx.2 t (by simp)
      have l : s < t := (List.pairwise_cons.1 hx.1).1 t (by simp)
      rw [QQ_two]
      have := fourRows.two s (π / 2 - t) a.1 (by linarith) (by linarith)
      simpa [bd] using this
  | n + 3, xs, hx, h => by
      obtain ⟨ys, sub, l, q⟩ := deletion 37000 (by norm_num) EE 3125 EE_le xs hx (by omega)
      have := QQ_bd (n + 2) ys ⟨hx.1.sublist sub, fun t ht => hx.2 t (sub.subset ht)⟩ (by omega)
      have s := mark_step
      simp only [bd] at this ⊢
      push_cast at this ⊢
      linarith

/-! ### 2. The angles of the marks -/

/-- The angle in the plane of the mates. -/
noncomputable def an {V : Type} (τ : V → ℝ) (σ : V → Prop) (y : V) : ℝ := if σ y then π / 2 + τ y else τ y

section
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {A : Finset V} {v : V}

/-- The mates `b`, `c` and, for each mark, its quarter `σ` and its angle `τ` in the quarter. -/
structure Loc (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v b c : V) (τ : V → ℝ) (σ : V → Prop) : Prop where
  eA : A = {v, b, c}
  bv : b ≠ v
  cv : c ≠ v
  bc : b ≠ c
  fr : Frame (nx x v) (nx x b) (nx x c)
  ran : ∀ y ∈ marks x T A v, 0 < τ y ∧ τ y < π / 2
  pt : ∀ y ∈ marks x T A v, nx x y = at' (nx x b) (nx x c) (an τ σ y) ∨ nx x y = -at' (nx x b) (nx x c) (an τ σ y)

lemma inner_atat {a b c : E} (h : Frame a b c) (s t : ℝ) : ⟪at' b c s, at' b c t⟫_ℝ = cos (s - t) := by
  have bb := Polygon.inner_self_one h.nb
  have cc := Polygon.inner_self_one h.nc
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
  unfold at'
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, bb, cc, cb, h.bc]
  rw [cos_sub]; ring

variable (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
include hx hT

theorem exists_loc (hA : A ∈ T) (hv : v ∈ A) : ∃ b c τ σ, Loc x T A v b c τ σ := by
  obtain ⟨b, c, eA, bv, cv, bc, fr⟩ := mates hx hT hA hv
  have hb : b ∈ A := by rw [eA]; simp
  have hc : c ∈ A := by rw [eA]; simp
  have ex : ∀ y, ∃ t, y ∈ marks x T A v → ((0 < t ∧ t < π / 2) ∨ (π / 2 < t ∧ t < π)) ∧
      (nx x y = at' (nx x b) (nx x c) t ∨ nx x y = -at' (nx x b) (nx x c) t) := fun y => by
    by_cases hy : y ∈ marks x T A v
    · have g := mark_geo hx hT hA hv hy
      obtain ⟨t, ht⟩ := mark_angle fr (nx_norm hx.ne_zero y) g.1 (g.2 b hb bv) (g.2 c hc cv)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose θ hθ using ex
  refine ⟨b, c, fun y => if π / 2 < θ y then θ y - π / 2 else θ y, fun y => π / 2 < θ y, eA, bv, cv, bc, fr, fun y hy => ?_, fun y hy => ?_⟩
  · rcases (hθ y hy).1 with h | h
    · simp only [ite_eq_right (not_lt.2 h.2.le)]; exact h
    · simp only [ite_eq_left h.1]; constructor <;> linarith
  · have e : an (fun y => if π / 2 < θ y then θ y - π / 2 else θ y) (fun y => π / 2 < θ y) y = θ y := by
      unfold an; by_cases h : π / 2 < θ y
      · simp only [ite_eq_left h]; ring
      · simp only [ite_eq_right h]
    rw [e]; exact (hθ y hy).2

omit hT in
lemma Fend_unit (h0 : ∀ v, x v ≠ 0) {B : Finset V} (hB : (orthGraph x).IsNClique 3 B) {y v : V} (hy : y ∈ B) (h : ⟪x y, x v⟫_ℝ = 0) :
    0 ≤ Fend x B y v ∧ Fend x B y v ≤ 1 := by
  obtain ⟨f, hf, hfy⟩ := Finset.exists_mem_ne (by rw [hB.card_eq]; norm_num) y
  rw [Fend_eq h0 hB hy hf hfy h]
  unfold Turns.cosTwoSq
  have a : 0 ≤ cosSq x v f := by unfold Turns.cosSq; positivity
  have b : cosSq x v f ≤ 1 := by
    rw [← nx_sq, sq_le_one_iff_abs_le_one]
    have := abs_real_inner_le_norm (nx x v) (nx x f)
    rwa [nx_norm h0, nx_norm h0, one_mul] at this
  exact ⟨sq_nonneg _, by rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith⟩

omit hx hT in
lemma price_le {X Y : ℝ} (x1 : X ≤ 1) (y0 : 0 ≤ Y) : price X Y ≤ price X 0 := by
  unfold ExceptionalTurn.price ExceptionalTurn.JXY
  have := mul_le_mul_of_nonneg_right x1 y0
  linarith [sq_nonneg Y]

namespace Loc
variable {b c : V} {τ : V → ℝ} {σ : V → Prop} (L : Loc x T A v b c τ σ)
include L

omit hx hT in
lemma sq_eq {y : V} (hy : y ∈ marks x T A v) (p : E) : ⟪p, nx x y⟫_ℝ ^ 2 = ⟪p, at' (nx x b) (nx x c) (an τ σ y)⟫_ℝ ^ 2 := by
  rcases L.pt y hy with h | h <;> rw [h]
  rw [inner_neg_right, neg_sq]

omit hT in
lemma inj {y z : V} (hy : y ∈ marks x T A v) (hz : z ∈ marks x T A v) (h : an τ σ y = an τ σ z) : y = z := by
  have a := L.pt y hy; have b := L.pt z hz
  rw [h] at a
  refine nx_inj hx ?_
  rcases a with a | a <;> rcases b with b | b
  · exact Or.inl (a.trans b.symm)
  · exact Or.inr (by rw [a, b, neg_neg])
  · exact Or.inr (by rw [a, b])
  · exact Or.inl (a.trans b.symm)

omit hT in
lemma Fend_mark (hA : (orthGraph x).IsNClique 3 A) {y : V} (hy : y ∈ marks x T A v) : Fend x A v y = XX (τ y) := by
  have hv : v ∈ A := by rw [L.eA]; simp
  have hb : b ∈ A := by rw [L.eA]; simp
  have o := (Finset.mem_filter.1 hy).2.1.2
  have bb := L.fr
  rw [Fend_eq hx.ne_zero hA hv hb L.bv o]
  unfold Turns.cosTwoSq XX
  have e : ⟪at' (nx x b) (nx x c) (an τ σ y), nx x b⟫_ℝ = cos (an τ σ y) := by
    have := inner_atat bb (an τ σ y) 0
    rwa [show at' (nx x b) (nx x c) 0 = nx x b by simp [at'], sub_zero] at this
  rw [← nx_sq, real_inner_comm, L.sq_eq hy, real_inner_comm, e, cos_two_mul]
  unfold an
  split_ifs
  · rw [add_comm, cos_add_pi_div_two, neg_sq, sin_sq]; ring
  · ring

/-- The marks of the two quarters. -/
noncomputable def _root_.ThirtySixContacts.q1 (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) (τ : V → ℝ) (σ : V → Prop) : List ℝ :=
  (((marks x T A v).filter fun y => ¬σ y).image τ).sort (· ≤ ·)

omit L hx hT in
noncomputable def _root_.ThirtySixContacts.q2 (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) (τ : V → ℝ) (σ : V → Prop) : List ℝ :=
  (((marks x T A v).filter fun y => σ y).image τ).sort (· ≤ ·)

omit hx hT in
lemma marks_list {S : Finset V} (hS : S ⊆ marks x T A v) : Marks ((S.image τ).sort (· ≤ ·)) :=
  ⟨(S.image τ).sortedLT_sort.pairwise, fun t ht => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ((Finset.mem_sort _).1 ht)
    exact L.ran y (hS hy)⟩

omit hx hT L in
lemma list_sum {S : Finset V} (inj : Set.InjOn τ S) (e : ℝ → ℝ) : (((S.image τ).sort (· ≤ ·)).map e).sum = ∑ y ∈ S, e (τ y) := by
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset, Finset.sum_image inj]

omit hT in
lemma inj1 : Set.InjOn τ ((marks x T A v).filter fun y => ¬σ y) := fun y hy z hz e => by
  obtain ⟨a, a'⟩ := Finset.mem_filter.1 hy
  obtain ⟨b, b'⟩ := Finset.mem_filter.1 hz
  exact L.inj hx a b (by unfold an; rw [ite_eq_right a', ite_eq_right b', e])

omit hT in
lemma inj2 : Set.InjOn τ ((marks x T A v).filter fun y => σ y) := fun y hy z hz e => by
  obtain ⟨a, a'⟩ := Finset.mem_filter.1 hy
  obtain ⟨b, b'⟩ := Finset.mem_filter.1 hz
  exact L.inj hx a b (by unfold an; rw [ite_eq_left a', ite_eq_left b', e])

omit hx hT L in
lemma mem_ang (t : ℝ) : t ∈ Ang (q1 x T A v τ σ).toFinset (q2 x T A v τ σ).toFinset ↔ ∃ y ∈ marks x T A v, an τ σ y = t := by
  unfold q1 q2
  rw [Finset.sort_toFinset, Finset.sort_toFinset, mem_Ang]
  simp only [Finset.mem_image, Finset.mem_filter, an]
  constructor
  · rintro (⟨y, ⟨h1, h2⟩, rfl⟩ | ⟨z, ⟨y, ⟨h1, h2⟩, rfl⟩, rfl⟩)
    · exact ⟨y, h1, ite_eq_right h2⟩
    · exact ⟨y, h1, ite_eq_left h2⟩
  · rintro ⟨y, h1, rfl⟩
    by_cases h : σ y
    · right; exact ⟨τ y, ⟨y, ⟨h1, h⟩, rfl⟩, ite_eq_left h⟩
    · left; exact ⟨y, ⟨h1, h⟩, (ite_eq_right h).symm⟩

omit hx hT in
/-- The two events of the score. -/
lemma events : dir.real (Wb x T A v) ≤ dir.real (BeatA (nx x v) (nx x b) (nx x c) (Ang (q1 x T A v τ σ).toFinset (q2 x T A v τ σ).toFinset)) ∧
    dir.real (BothA (nx x v) (nx x b) (nx x c) (Ang (q1 x T A v τ σ).toFinset (q2 x T A v τ σ).toFinset)) ≤ dir.real (Cb x T A v) := by
  have hb : b ∈ A := by rw [L.eA]; simp
  have hc : c ∈ A := by rw [L.eA]; simp
  constructor
  · refine measureReal_mono ?_
    rintro p ⟨h1, B, hB, y, hy, e, h2, -⟩
    obtain ⟨hBT, d, -⟩ := Finset.mem_filter.1 hB
    have hm : y ∈ marks x T A v := Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨B, hBT, hy⟩, e, B, hBT, d, hy⟩
    exact ⟨h1 b hb L.bv, h1 c hc L.cv, an τ σ y, (mem_ang _).2 ⟨y, hm, rfl⟩, by rwa [← L.sq_eq hm]⟩
  · refine measureReal_mono ?_
    rintro p ⟨h1, h2, t, ht, h3⟩
    obtain ⟨y, hy, rfl⟩ := (mem_ang _).1 ht
    refine ⟨h1, ?_, y, hy, ?_⟩
    · rcases h2 with h | h
      · exact ⟨b, hb, L.bv, h⟩
      · exact ⟨c, hc, L.cv, h⟩
    · unfold TwoAverages.Cand at h3 ⊢; rwa [L.sq_eq hy]

/-- The number of partners at a mark. -/
noncomputable def _root_.ThirtySixContacts.mult (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v y : V) : ℕ :=
  ((partners x T A v).filter fun B => y ∈ B).card

omit hx hT L in
lemma swap (f : V → ℝ) : ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, f y = ∑ y ∈ marks x T A v, mult x T A v y * f y := by
  have e : ∀ B ∈ partners x T A v, (B.filter fun y => (orthGraph x).Adj v y) = (marks x T A v).filter fun y => y ∈ B := fun B hB => by
    obtain ⟨hBT, d, -⟩ := Finset.mem_filter.1 hB
    ext y
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨B, hBT, h.1⟩, h.2, B, hBT, d, h.1⟩, h.1⟩,
      fun h => ⟨h.2, (Finset.mem_filter.1 h.1).2.1⟩⟩
  rw [Finset.sum_congr rfl fun B hB => by rw [e B hB, Finset.sum_filter], Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl

omit L in
lemma mult_sum (hA : A ∈ T) (hv : v ∈ A) : ∑ y ∈ marks x T A v, mult x T A v y = (partners x T A v).card := by
  have := swap (x := x) (T := T) (A := A) (v := v) fun _ => 1
  have one : ∀ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, (1:ℝ) = 1 := fun B hB => by
    obtain ⟨hBT, d, y, hy, e⟩ := Finset.mem_filter.1 hB
    have : (B.filter fun y => (orthGraph x).Adj v y) = {y} := by
      ext z
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => (unique_angle hx hT hA hBT d hv hv h.1 hy h.2 e).2, fun h => h ▸ ⟨hy, e⟩⟩
    rw [this]; simp
  rw [Finset.sum_congr rfl one] at this
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this.symm

omit hx hT L in
lemma mult_pos {y : V} (hy : y ∈ marks x T A v) : 1 ≤ mult x T A v y := by
  obtain ⟨-, e, B, hB, d, h⟩ := Finset.mem_filter.1 hy
  exact Finset.card_pos.2 ⟨B, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hB, d, y, h, e⟩, h⟩⟩

/-- **The score in quarters**, with the duplicates. -/
theorem score_le (hA : A ∈ T) (hv : v ∈ A) : score x T A v ≤ QQ 37000 EE (q1 x T A v τ σ) + QQ 37000 EE (q2 x T A v τ σ) +
    ∑ y ∈ marks x T A v, ((mult x T A v y : ℝ) - 1) * (37000 * h0 + EE (τ y)) := by
  have Q := quarterBound 37000 (by norm_num) EE _ _ _ L.fr (q1 x T A v τ σ) (q2 x T A v τ σ) (L.marks_list (Finset.filter_subset _ _))
    (L.marks_list (Finset.filter_subset _ _))
  obtain ⟨e1, e2⟩ := L.events
  have s : ((q1 x T A v τ σ).map EE).sum + ((q2 x T A v τ σ).map EE).sum = ∑ y ∈ marks x T A v, EE (τ y) := by
    unfold q1 q2
    rw [list_sum (L.inj1 hx), list_sum (L.inj2 hx), add_comm, Finset.sum_filter_add_sum_filter_not]
  have l : (q1 x T A v τ σ).length + (q2 x T A v τ σ).length = (marks x T A v).card := by
    unfold q1 q2
    rw [Finset.length_sort, Finset.length_sort, Finset.card_image_of_injOn (L.inj1 hx), Finset.card_image_of_injOn (L.inj2 hx), add_comm,
      Finset.card_filter_add_card_filter_not]
  rw [s, l] at Q
  have P : ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, price (Fend x A v y) (Fend x B y v) ≤
      ∑ y ∈ marks x T A v, mult x T A v y * EE (τ y) := by
    rw [← swap]
    refine Finset.sum_le_sum fun B hB => Finset.sum_le_sum fun y hy => ?_
    obtain ⟨hBT, d, -⟩ := Finset.mem_filter.1 hB
    obtain ⟨hyB, e⟩ := Finset.mem_filter.1 hy
    have hm : y ∈ marks x T A v := Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨B, hBT, hyB⟩, e, B, hBT, d, hyB⟩
    have u := Fend_unit hx hx.ne_zero (hT B hBT) hyB (v := v) (by rw [real_inner_comm]; exact e.2)
    rw [L.Fend_mark hx (hT A hA) hm]
    refine price_le ?_ u.1
    unfold XX; rw [sq_le_one_iff_abs_le_one]; exact abs_cos_le_one _
  have m := mult_sum hx hT hA hv
  have m' : ((partners x T A v).card : ℝ) = ∑ y ∈ marks x T A v, (mult x T A v y : ℝ) := by rw [← m]; push_cast; rfl
  have D : ∑ y ∈ marks x T A v, ((mult x T A v y : ℝ) - 1) * (37000 * h0 + EE (τ y)) =
      ((partners x T A v).card - (marks x T A v).card) * (37000 * h0) + (∑ y ∈ marks x T A v, mult x T A v y * EE (τ y) - ∑ y ∈ marks x T A v, EE (τ y)) := by
    rw [m', ← Finset.sum_sub_distrib, sub_mul, Finset.sum_mul, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [D]
  unfold ExceptionalTurn.score
  linarith

/-- Duplicates at `6450`. -/
theorem score_bd (hA : A ∈ T) (hv : v ∈ A) : score x T A v ≤ QQ 37000 EE (q1 x T A v τ σ) + QQ 37000 EE (q2 x T A v τ σ) +
    6450 * ((partners x T A v).card - (marks x T A v).card) := by
  refine (L.score_le hx hT hA hv).trans ?_
  have m := mult_sum hx hT hA hv
  have m' : ((partners x T A v).card : ℝ) = ∑ y ∈ marks x T A v, (mult x T A v y : ℝ) := by rw [← m]; push_cast; rfl
  have : ∑ y ∈ marks x T A v, ((mult x T A v y : ℝ) - 1) * (37000 * h0 + EE (τ y)) ≤ ∑ y ∈ marks x T A v, ((mult x T A v y : ℝ) - 1) * 6450 :=
    Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (dup_step _) (sub_nonneg.2 (by exact_mod_cast mult_pos hy))
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← m'] at this
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  linarith

omit hT in
lemma len : (q1 x T A v τ σ).length = ((marks x T A v).filter fun y => ¬σ y).card ∧ (q2 x T A v τ σ).length = ((marks x T A v).filter fun y => σ y).card := by
  unfold q1 q2
  rw [Finset.length_sort, Finset.length_sort, Finset.card_image_of_injOn (L.inj1 hx), Finset.card_image_of_injOn (L.inj2 hx)]
  exact ⟨rfl, rfl⟩

/-! ### 3. Quarters and signs -/

omit hT in
lemma sign {y : V} (hy : y ∈ marks x T A v) : (σ y → ⟪x y, x b⟫_ℝ * ⟪x y, x c⟫_ℝ < 0) ∧ (¬σ y → 0 < ⟪x y, x b⟫_ℝ * ⟪x y, x c⟫_ℝ) := by
  obtain ⟨t0, t1⟩ := L.ran y hy
  have sp := sin_pos_of_pos_of_lt_pi t0 (by linarith)
  have cp := cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  have n : ∀ u, 0 < ‖x u‖ := fun u => norm_pos_iff.2 (hx.ne_zero u)
  have k : ∀ u w, ⟪x u, x w⟫_ℝ = ‖x u‖ * ‖x w‖ * ⟪nx x u, nx x w⟫_ℝ := fun u w => by
    have := (n u).ne'; have := (n w).ne'
    unfold Turns.nx; rw [real_inner_smul_left, real_inner_smul_right]; field_simp
  have e1 : ⟪at' (nx x b) (nx x c) (an τ σ y), nx x b⟫_ℝ = cos (an τ σ y) := by
    have := inner_atat L.fr (an τ σ y) 0
    rwa [show at' (nx x b) (nx x c) 0 = nx x b by simp [at'], sub_zero] at this
  have e2 : ⟪at' (nx x b) (nx x c) (an τ σ y), nx x c⟫_ℝ = sin (an τ σ y) := by
    have := inner_atat L.fr (an τ σ y) (π / 2)
    rwa [show at' (nx x b) (nx x c) (π / 2) = nx x c by simp [at'], cos_sub_pi_div_two] at this
  have key : ⟪x y, x b⟫_ℝ * ⟪x y, x c⟫_ℝ = ‖x y‖ ^ 2 * ‖x b‖ * ‖x c‖ * (cos (an τ σ y) * sin (an τ σ y)) := by
    rw [k y b, k y c]
    rcases L.pt y hy with h | h <;> rw [h]
    · rw [e1, e2]; ring
    · rw [inner_neg_left, inner_neg_left, e1, e2]; ring
  have pos : 0 < ‖x y‖ ^ 2 * ‖x b‖ * ‖x c‖ := by have := n y; have := n b; have := n c; positivity
  rw [key]
  constructor <;> intro h
  · refine mul_neg_of_pos_of_neg pos ?_
    unfold an; rw [ite_eq_left h, add_comm, cos_add_pi_div_two, sin_add_pi_div_two]; linarith [mul_pos sp cp]
  · refine mul_pos pos ?_
    unfold an; rw [ite_eq_right h]; exact mul_pos cp sp

omit hT in
lemma same_iff : SameQ x T A v ↔ ∃ y ∈ marks x T A v, ∃ z ∈ marks x T A v, y ≠ z ∧ (σ y ↔ σ z) := by
  have hb : b ∈ A := by rw [L.eA]; simp
  have hc : c ∈ A := by rw [L.eA]; simp
  have key : ∀ y ∈ marks x T A v, ∀ z ∈ marks x T A v,
      (0 < ⟪x y, x b⟫_ℝ * ⟪x y, x c⟫_ℝ * (⟪x z, x b⟫_ℝ * ⟪x z, x c⟫_ℝ) ↔ (σ y ↔ σ z)) := fun y hy z hz => by
    have h1 := L.sign hx hy; have h2 := L.sign hx hz
    by_cases a : σ y <;> by_cases b : σ z <;> simp only [a, b, iff_true, iff_false, not_true, not_false_iff, true_iff]
    · exact mul_pos_of_neg_of_neg (h1.1 a) (h2.1 b)
    · exact not_lt.2 (mul_neg_of_neg_of_pos (h1.1 a) (h2.2 b)).le
    · exact not_lt.2 (mul_neg_of_pos_of_neg (h1.2 a) (h2.1 b)).le
    · exact mul_pos (h1.2 a) (h2.2 b)
  constructor
  · rintro ⟨y, hy, z, hz, ne, a, ha, a', ha', av, av', aa, h⟩
    refine ⟨y, hy, z, hz, ne, (key y hy z hz).1 ?_⟩
    rw [L.eA] at ha ha'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
    rcases ha with rfl | rfl | rfl <;> rcases ha' with rfl | rfl | rfl
    · exact absurd rfl av
    · exact absurd rfl av
    · exact absurd rfl av
    · exact absurd rfl av'
    · exact absurd rfl aa
    · exact h
    · exact absurd rfl av'
    · convert h using 1; ring
    · exact absurd rfl aa
  · rintro ⟨y, hy, z, hz, ne, h⟩
    exact ⟨y, hy, z, hz, ne, b, hb, c, hc, L.bv, L.cv, L.bc, (key y hy z hz).2 h⟩

omit hT in
/-- Two marks in different quarters. -/
lemma split_two (h2 : (marks x T A v).card = 2) (hs : ¬SameQ x T A v) : ∃ y z, y ≠ z ∧ marks x T A v = {y, z} ∧ ¬σ y ∧ σ z ∧
    q1 x T A v τ σ = [τ y] ∧ q2 x T A v τ σ = [τ z] := by
  obtain ⟨y, z, ne, e⟩ := Finset.card_eq_two.1 h2
  have d : ¬(σ y ↔ σ z) := fun h => hs ((L.same_iff hx).2 ⟨y, by rw [e]; simp, z, by rw [e]; simp, ne, h⟩)
  have key : ∀ y z, marks x T A v = {y, z} → ¬σ y → σ z → q1 x T A v τ σ = [τ y] ∧ q2 x T A v τ σ = [τ z] := fun y z e a b => by
    unfold q1 q2
    rw [e, Finset.filter_insert, ite_eq_left a, Finset.filter_singleton, ite_eq_right (not_not.2 b), Finset.filter_insert, ite_eq_right a,
      Finset.filter_singleton, ite_eq_left b]
    simp
  by_cases a : σ y <;> by_cases b : σ z
  · exact absurd (iff_of_true a b) d
  · have e' : marks x T A v = {z, y} := by rw [e, Finset.pair_comm]
    exact ⟨z, y, ne.symm, e', b, a, key z y e' b a⟩
  · exact ⟨y, z, ne, e, a, b, key y z e a b⟩
  · exact absurd (iff_of_false a b) d

end Loc
end

end ThirtySixContacts
