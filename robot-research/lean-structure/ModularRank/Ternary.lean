import ModularRank.Sparse
import ModularRank.Kernel
import ModularRank.Rank

/-!
# Lifts of a dependence modulo a prime (057zzav, section 1; the common step of 057zzaw, section 4)

`descent`: if the lifted sum of rows is `p u` and `u` is a signed sum of at most three geometric bases, then the rows were dependent over ℝ (with `EqualAbs`).
`pattern_of`, `four_odd`: the signs modulo 3, and at least four rays of odd multiplicity.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)

namespace ModularRank

open EvenBases

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

/-- Unit vectors on the same lines, with the same projectors. -/
theorem exists_unit_pr (hx : RealRays x) : ∃ y : V → E, (∀ v, ‖y v‖ = 1) ∧ RealRays y ∧ orthGraph y = orthGraph x ∧ ∀ v (w w' : E), pr y w w' v = ⟪w, x v⟫_ℝ * ⟪x v, w'⟫_ℝ / ‖x v‖ ^ 2 := by
  have n : ∀ v, ‖x v‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (hx.1 v)
  refine ⟨fun v => ‖x v‖⁻¹ • x v, fun v => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (n v)], ⟨fun v => smul_ne_zero (inv_ne_zero (n v)) (hx.1 v), fun v w vw r e => hx.2 v w vw (‖x w‖ * (r * ‖x v‖⁻¹)) ?_⟩, ?_, fun v w w' => ?_⟩
  · have := congrArg (fun z => ‖x w‖ • z) e
    simpa only [smul_inv_smul₀ (n w), smul_smul] using this
  · ext v w
    change v ≠ w ∧ _ ↔ v ≠ w ∧ _
    rw [real_inner_smul_left, real_inner_smul_right]
    simp [n]
  · simp only [pr, real_inner_smul_left, real_inner_smul_right]; field_simp

theorem unit_of' {y : V → E} (h1 : ∀ v, ‖y v‖ = 1) (h2 : RealRays y) (h3 : orthGraph y = orthGraph x) (hT : Bases x T) : Unit y T := ⟨h1, h2.2, fun t ht => by rw [h3]; exact hT t ht⟩

theorem used_mono {S : Finset (Finset V)} (sub : S ⊆ T) : used S ⊆ used T := fun v hv => by obtain ⟨t, ht, k⟩ := mem_used.1 hv; exact mem_used.2 ⟨t, sub ht, k⟩

/-- **The frame identity of a weighted sum of rows.** -/
theorem frame_rel (h : Unit x T) (c : Finset V → ℝ) (w w' : E) : ∑ v ∈ used T, rel T c v * pr x w w' v = (∑ t ∈ T, c t) * ⟪w, w'⟫_ℝ := by
  rw [sum_rel, sum_mul]; exact sum_congr rfl fun t ht => by rw [← sum_base' h ht w w']

theorem rel_cast (c : Finset V → ℤ) (v : V) : ((rel T c v : ℤ) : ℝ) = rel T (fun t => (c t : ℝ)) v := by unfold rel; push_cast; rfl

theorem identity (h : Unit x T) {c : Finset V → ℤ} {u : V → ℤ} {p : ℤ} (p0 : p ≠ 0) (e : ∀ v, rel T c v = p * u v) (w w' : E) :
    ∑ v ∈ used T, (u v : ℝ) * pr x w w' v = ((∑ t ∈ T, c t : ℤ) : ℝ) / p * ⟪w, w'⟫_ℝ := by
  have q0 : (p : ℝ) ≠ 0 := by exact_mod_cast p0
  have := frame_rel h (fun t => (c t : ℝ)) w w'
  rw [sum_congr rfl fun v _ => (by rw [← rel_cast, e]; push_cast; ring : _ = (p : ℝ) * ((u v : ℝ) * pr x w w' v)), ← mul_sum] at this
  have k : ∑ v ∈ used T, (u v : ℝ) * pr x w w' v = (∑ t ∈ T, (c t : ℝ)) * ⟪w, w'⟫_ℝ / p := by rw [← this]; field_simp
  rw [k]; push_cast; ring

/-- `Σ u = 3 Σ c / p`. -/
theorem three_sum (h : Unit x T) {c : Finset V → ℤ} {u : V → ℤ} {p : ℤ} (p0 : p ≠ 0) (e : ∀ v, rel T c v = p * u v) : p * ∑ v ∈ used T, u v = 3 * ∑ t ∈ T, c t := by
  have q0 : (p : ℝ) ≠ 0 := by exact_mod_cast p0
  have := trace_unit h (used T) (fun v => (u v : ℝ)) (identity h p0 e)
  have k : (p : ℝ) * ∑ v ∈ used T, (u v : ℝ) = 3 * ((∑ t ∈ T, c t : ℤ) : ℝ) := by rw [this]; field_simp
  exact_mod_cast k

/-! ### The common step -/

/-- The coefficient of a triple in a list of signed bases. -/
def coef (L : List (ℤ × Finset V)) (t : Finset V) : ℤ := (L.map fun p => if p.2 = t then p.1 else 0).sum

theorem sum_coef (S : Finset (Finset V)) (L : List (ℤ × Finset V)) (hL : ∀ p ∈ L, p.2 ∈ S) (v : V) : rel S (coef L) v = (L.map fun p => if v ∈ p.2 then p.1 else 0).sum := by
  induction L with
  | nil => simp [rel, coef]
  | cons p L ih =>
    have ih := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have hp := hL p List.mem_cons_self
    have : ∀ t, coef (p :: L) t = (if p.2 = t then p.1 else 0) + coef L t := fun t => by simp [coef]
    simp only [rel, this, sum_add_distrib] at ih ⊢
    rw [ih, List.map_cons, List.sum_cons, sum_ite_eq]
    simp [hp]

/-- **Subtract `p` times the geometric bases.** -/
theorem descent (eq : EqualAbs) (hx : RealRays x) (hT : Bases x T) (n31 : (used T).card ≤ 31) (ne : T.Nonempty) (ind : Indep ℝ T) {c : Finset V → ℤ} {u : V → ℤ} {p : ℤ}
    (nd : ∀ t ∈ T, ¬p ∣ c t) (e : ∀ v, rel T c v = p * u v) (s : SignedSum x T u) : False := by
  obtain ⟨L, -, hL, eL⟩ := s
  let S := T ∪ (L.map Prod.snd).toFinset
  have LS : ∀ q ∈ L, q.2 ∈ S := fun q hq => mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨q, hq, rfl⟩))
  have inS : ∀ t ∈ S, t ∈ T ∨ t ⊆ used T ∧ (orthGraph x).IsNClique 3 t := fun t ht => (mem_union.1 ht).imp_right fun k => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 k); exact (hL q hq).2
  have hS : Bases x S := fun t ht => (inS t ht).elim (hT t) And.right
  have uS : used S = used T := Subset.antisymm (fun v hv => by
    obtain ⟨t, ht, k⟩ := mem_used.1 hv
    exact (inS t ht).elim (fun a => mem_used.2 ⟨t, a, k⟩) fun a => a.1 k) (used_mono subset_union_left)
  let d : Finset V → ℤ := fun t => (if t ∈ T then c t else 0) - p * coef L t
  have r1 : ∀ v, rel S (fun t => if t ∈ T then c t else 0) v = rel T c v := fun v => by
    unfold rel
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext t; simp only [mem_filter]; exact ⟨fun k => ⟨k.2, k.1.2⟩, fun k => ⟨⟨subset_union_left k.1, k.2⟩, k.1⟩⟩
  have rd : ∀ v, rel S d v = 0 := fun v => by
    have a := r1 v; have b := sum_coef S L LS v
    rw [← eL v] at b
    unfold rel at a b ⊢
    rw [sum_sub_distrib, ← mul_sum, a, b]
    have := e v; unfold rel at this; rw [this, sub_self]
  have rdR : ∀ v, rel S (fun t => (d t : ℝ)) v = 0 := fun v => by rw [← rel_cast, rd, Int.cast_zero]
  have dT : ∀ t ∈ T, ¬p ∣ d t := fun t ht k => nd t ht (by
    simp only [d, ite_eq_left ht] at k
    simpa using dvd_add k (dvd_mul_right p (coef L t)))
  obtain ⟨t, ht⟩ := ne
  have dt : d t ≠ 0 := fun k => dT t ht (k ▸ dvd_zero p)
  by_cases out : ∃ s ∈ S, s ∉ T ∧ d s ≠ 0
  · obtain ⟨s, hs, sT, ds⟩ := out
    have := eq V x S hx hS (uS ▸ n31) (fun t => (d t : ℝ)) rdR s hs t (subset_union_left ht) (by exact_mod_cast ds) (by exact_mod_cast dt)
    have k : |d s| = |d t| := by exact_mod_cast this
    have ps : p ∣ d s := by simp only [d, ite_eq_right sT, zero_sub]; exact (dvd_mul_right _ _).neg_right
    exact dT t ht ((dvd_abs _ _).1 (k ▸ (dvd_abs _ _).2 ps))
  · push Not at out
    have := ind (fun t => (d t : ℝ)) (fun v => ?_) t ht
    · exact dt (by exact_mod_cast this)
    · refine Eq.trans ?_ (rdR v)
      refine sum_subset (filter_subset_filter _ subset_union_left) fun s hs k => ?_
      rw [mem_filter] at hs k
      exact_mod_cast out s hs.1 fun a => k ⟨a, hs.2⟩

/-! ### Signs modulo three -/

theorem rel_plus {c : Finset V → ℤ} (s : ∀ t ∈ T, c t = 1 ∨ c t = -1) (v : V) : rel T c v = 2 * plus T c v - mult T v := by
  unfold rel plus mult
  rw [← filter_filter, card_filter, card_eq_sum_ones]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  rcases s t (mem_filter.1 ht).1 with k | k <;> simp [k]

theorem plus_le (c : Finset V → ℤ) (v : V) : plus T c v ≤ mult T v := card_le_card fun t ht => by rw [mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.1⟩

theorem two_le_signs {c : Finset V → ℤ} (s : Signs T c) {v : V} (hv : v ∈ used T) : 2 ≤ mult T v := by
  have := mult_pos.1 hv; have := rel_plus s.unit v; have := s.div v; have := plus_le (T := T) c v; omega

/-- **The pattern of signs.** -/
theorem pattern_of (h : Unit x T) (n31 : (used T).card ≤ 31) {c : Finset V → ℤ} (s : Signs T c) {v : V} (hv : v ∈ used T) : Pattern T c v := by
  have := star_two h (fun v hv => two_le_signs s hv) hv
  have := two_le_signs s hv
  have e := rel_plus s.unit v; have d := s.div v; have := plus_le (T := T) c v
  rw [e] at d
  unfold Pattern
  have : mult T v = 2 ∨ mult T v = 3 ∨ mult T v = 4 ∨ mult T v = 5 := by omega
  rcases this with k | k | k | k <;> rw [k] at d ⊢ <;> omega

/-- A unit vector at right angles to at most two given rays. -/
theorem normal_two (x : V → E) (Q : Finset V) (h : Q.card ≤ 2) : ∃ w : E, ‖w‖ = 1 ∧ ∀ q ∈ Q, ⟪w, x q⟫_ℝ = 0 := by
  have : Q.card = 0 ∨ Q.card = 1 ∨ Q.card = 2 := by omega
  rcases this with k | k | k
  · obtain ⟨n, hn, -⟩ := exists_normal 0 0
    rw [card_eq_zero] at k; subst k; exact ⟨n, hn, by simp⟩
  · obtain ⟨p, rfl⟩ := card_eq_one.1 k
    obtain ⟨n, hn, a, -⟩ := exists_normal (x p) 0
    exact ⟨n, hn, by simpa using a⟩
  · obtain ⟨p, q, -, rfl⟩ := card_eq_two.1 k
    obtain ⟨n, hn, a, b⟩ := exists_normal (x p) (x q)
    exact ⟨n, hn, by simp [a, b]⟩

/-- The rank argument: a positive multiple of the identity needs three positive terms. -/
theorem three_positive (S : Finset V) (f : V → ℤ) {a : ℝ} (id : ∀ w w' : E, ∑ u ∈ S, (f u : ℝ) * pr x w w' u = a * ⟪w, w'⟫_ℝ) (pos : 0 < a) : 3 ≤ (S.filter fun u => 0 < f u).card := by
  by_contra k
  obtain ⟨w, hw, o⟩ := normal_two x (S.filter fun u => 0 < f u) (by omega)
  have := id w w
  rw [self_one hw, mul_one] at this
  have le : ∑ u ∈ S, (f u : ℝ) * pr x w w u ≤ 0 := sum_nonpos fun u hu => by
    by_cases c : 0 < f u
    · simp [pr, o u (mem_filter.2 ⟨hu, c⟩)]
    · refine mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 c) ?_
      rw [pr, real_inner_comm w (x u)]; exact mul_self_nonneg _
  linarith

theorem three_dvd (h : Unit x T) (S : Finset V) (f : V → ℤ) {a : ℝ} (id : ∀ w w' : E, ∑ u ∈ S, (f u : ℝ) * pr x w w' u = a * ⟪w, w'⟫_ℝ) (small : ∑ u ∈ S, |f u| ≤ 3) : (3 : ℤ) ∣ ∑ u ∈ S, f u := by
  have main : ∀ (f : V → ℤ) (a : ℝ), (∀ w w' : E, ∑ u ∈ S, (f u : ℝ) * pr x w w' u = a * ⟪w, w'⟫_ℝ) → ∑ u ∈ S, |f u| ≤ 3 → 0 < ∑ u ∈ S, f u → ∑ u ∈ S, f u = 3 := fun f a id small pos => by
    have tr := trace_unit h S (fun u => (f u : ℝ)) id
    have a0 : 0 < a := by have : (0 : ℝ) < ∑ u ∈ S, (f u : ℝ) := by exact_mod_cast pos
                          linarith
    have c := three_positive S f id a0
    have low : ((S.filter fun u => 0 < f u).card : ℤ) + ((S.filter fun u => 0 < f u).card : ℤ) ≤ ∑ u ∈ S, (|f u| + f u) := by
      rw [card_filter, Nat.cast_sum, ← sum_add_distrib]
      refine sum_le_sum fun u _ => ?_
      split_ifs with k
      · rw [abs_of_pos k]; push_cast; omega
      · push_cast; rcases abs_cases (f u) with j | j <;> omega
    have up : ∑ u ∈ S, f u ≤ ∑ u ∈ S, |f u| := sum_le_sum fun u _ => le_abs_self _
    rw [sum_add_distrib] at low
    omega
  rcases lt_trichotomy (∑ u ∈ S, f u) 0 with k | k | k
  · have := main (fun u => -f u) (-a) (fun w w' => by have := id w w'; push_cast; simp only [neg_mul, sum_neg_distrib, this]) (by simpa using small) (by rw [sum_neg_distrib]; omega)
    rw [sum_neg_distrib] at this; omega
  · rw [k]; exact dvd_zero _
  · rw [main f a id small k]

/-- **At least four rays of odd multiplicity.** -/
theorem four_odd (eq : EqualAbs) (hx : RealRays x) (h : Unit x T) (n31 : (used T).card ≤ 31) (ne : T.Nonempty) (ind : Indep ℝ T) {c : Finset V → ℤ} (s : Signs T c) :
    4 ≤ ((used T).filter fun v => Odd (mult T v)).card := by
  by_contra k
  choose u hu using s.div
  have three : (3 : ℤ) ≠ 0 := by norm_num
  have lo : ∀ v ∈ used T, 2 ≤ mult T v := fun v hv => two_le_signs s hv
  have val : ∀ v ∈ used T, |u v| = if Odd (mult T v) then 1 else 0 := fun v hv => by
    have p := pattern_of h n31 s hv; have e := rel_plus s.unit v; rw [hu] at e
    unfold Pattern at p
    split_ifs with o
    · rw [Nat.odd_iff] at o; have : u v = 1 ∨ u v = -1 := by omega
      rcases this with k | k <;> rw [k] <;> rfl
    · rw [Nat.odd_iff] at o; have : u v = 0 := by omega
      rw [this]; rfl
  have small : ∑ v ∈ used T, |u v| ≤ 3 := by
    rw [sum_congr rfl val, ← Nat.cast_ofNat (n := 3)]
    have : ((used T).filter fun v => Odd (mult T v)).card ≤ 3 := by omega
    rw [card_filter] at this
    exact_mod_cast this
  have id := identity h three hu
  obtain ⟨a, ha⟩ := three_dvd h (used T) u id small
  have tr := three_sum h three hu
  have aa : ∑ t ∈ T, c t = 3 * a := by omega
  refine descent eq hx h.base n31 ne ind (p := 3) (fun t ht => ?_) hu (sparse_unit h lo n31 u (fun w hw => ?_) a (fun w w' => ?_) (by omega))
  · rcases s.unit t ht with k | k <;> rw [k] <;> decide
  · by_cases k : w ∈ used T
    · have := val w k
      split_ifs at this with o
      · have := lo w k; rw [Nat.odd_iff] at o; omega
      · exact absurd (abs_eq_zero.1 this) hw
    · have := hu w; rw [rel_unused c k] at this; exact absurd (by omega) hw
  · rw [id, aa]; push_cast; ring

/-- The signs from a dependence modulo three. -/
theorem exists_signs {c : Finset V → ZMod 3} (c0 : ∀ t ∈ T, c t ≠ 0) (hc : ∀ v, rel T c v = 0) : Signs T fun t => (c t).valMinAbs where
  unit t ht := by
    have := c0 t ht
    have all : ∀ a : ZMod 3, a ≠ 0 → a.valMinAbs = 1 ∨ a.valMinAbs = -1 := by decide
    exact all _ this
  div v := by
    refine (CharP.intCast_eq_zero_iff (ZMod 3) 3 _).1 (Eq.trans ?_ (hc v))
    unfold rel; push_cast; rfl

end ModularRank
