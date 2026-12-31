import FiveClasses.Model
import FiveClasses.FourLabels
import Mathlib.NumberTheory.Niven

/-!
# At least five square classes, at least four with an irrational turn

Main theorems of `math-model/turn-fields/081` (sections 1 to 4) and `081b` (sections 1 to 3).
`x : V → E` is a Kochen-Specker system, finite or infinite.  No hypothesis stands for an outside result.
-/

open scoped InnerProductSpace
open TriangleRules CosineField

namespace FiveClasses

variable {V : Type}

/-! ### Whole-number directions -/

theorem intRay_inner (z w : Fin 3 → ℤ) : ⟪intRay z, intRay w⟫_ℝ = (dot z w : ℤ) := by
  simp [intRay, PiLp.inner_apply, Fin.sum_univ_three, dot]; ring

theorem normSq_pos {z : Fin 3 → ℤ} (h : z ≠ 0) : 0 < normSq z := by
  have := B_pos (p := 1) (q := 1) one_pos one_pos (u := rv z) (fun e => h (funext fun i => by simpa [rv] using congrFun e i))
  rw [B_rv, dot_self] at this; exact_mod_cast this

/-- **Rational directions, for a list of classes**: whole-number vectors without a colouring (they may be parallel).  If every
squared length is a square times a number of the list `S`, then `S` has at least five members. -/
theorem five_of_cover (z : V → Fin 3 → ℤ) (h0 : ∀ v, z v ≠ 0) (hn : NoCol fun v w => dot (z v) (z w) = 0)
    (S : Finset ℕ) (hS : ∀ v, ∃ s ∈ S, ∃ t : ℤ, normSq (z v) = s * t ^ 2) : 5 ≤ S.card := by
  classical
  refine (five_labels one_pos one_pos (fun v => rv (z v)) (fun v e => h0 v (funext fun i => by simpa [rv] using congrFun e i))
    (by simpa only [B_rv, Int.cast_eq_zero] using hn) (S.image fun s : ℕ => cls s) (fun v => ?_)).trans Finset.card_image_le
  obtain ⟨s, hs, t, e⟩ := hS v
  refine Finset.mem_image.2 ⟨s, hs, ?_⟩
  have t0 : (t : ℚ) ≠ 0 := by
    intro k; have k : t = 0 := by exact_mod_cast k
    have := normSq_pos (h0 v)
    rw [e, k] at this; simp at this
  rw [lab_rv, e]; push_cast; rw [cls_mul_sq t0]

theorem nocol_of_isKS {z : V → Fin 3 → ℤ} (hz : IsKS fun v => intRay (z v)) :
    (∀ v, z v ≠ 0) ∧ NoCol fun v w => dot (z v) (z w) = 0 := by
  refine ⟨fun v e => hz.ne_zero v (by rw [e]; ext i; simp [intRay]), fun c hc => ?_⟩
  obtain ⟨u, v, w, -, -, -, uv, uw, vw, h⟩ := hz.uncolourable c (fun v hv w hw _ k =>
    hc v hv w hw (by rw [intRay_inner] at k; exact_mod_cast k))
  rw [intRay_inner] at uv uw vw
  exact ⟨u, v, w, by exact_mod_cast uv, by exact_mod_cast uw, by exact_mod_cast vw, h⟩

/-- **081 for ordinary rational directions.**  The squared lengths of a Kochen-Specker system of whole-number vectors
have at least five different squarefree parts. -/
theorem five_normClasses (z : V → Fin 3 → ℤ) (hz : IsKS fun v => intRay (z v)) : 5 ≤ (normClasses z).encard := by
  obtain ⟨h0, hn⟩ := nocol_of_isKS hz
  by_contra hlt
  push Not at hlt
  have fin : (normClasses z).Finite := Set.finite_of_encard_le_coe (k := 5) hlt.le
  have h5 := five_of_cover z h0 hn fin.toFinset fun v => by
    have p := normSq_pos (h0 v)
    obtain ⟨s, t, h, hs⟩ := Nat.sq_mul_squarefree (normSq (z v)).toNat
    have e : normSq (z v) = s * (t : ℤ) ^ 2 := by
      have : ((normSq (z v)).toNat : ℤ) = normSq (z v) := Int.toNat_of_nonneg p.le
      rw [← this, ← h]; push_cast; ring
    exact ⟨s, fin.mem_toFinset.2 ⟨hs, v, t, e⟩, t, e⟩
  rw [fin.encard_eq_coe_toFinset_card] at hlt
  have : fin.toFinset.card < 5 := by exact_mod_cast hlt
  omega

/-- **Arbitrary square factors on the squared lengths 1, 2, 3, 6 do not suffice.** -/
theorem not_1236 (z : V → Fin 3 → ℤ) (hz : IsKS fun v => intRay (z v)) :
    ¬∀ v, ∃ s ∈ ({1, 2, 3, 6} : Finset ℕ), ∃ t : ℤ, normSq (z v) = s * t ^ 2 := fun h => by
  obtain ⟨h0, hn⟩ := nocol_of_isKS hz
  exact absurd (five_of_cover z h0 hn _ h) (by decide)

/-! ### Rational squared cosines -/

/-- **081, main theorem.**  If all squared cosines are rational, the numbers `tan² θ` of the turns lie in at least five
different square classes. -/
theorem five_turnClasses {x : V → E} (hx : IsKS x) (hr : RationalSquaredCosines x) : 5 ≤ (turnClasses x).encard := by
  classical
  obtain ⟨p, q, X, k, M⟩ := exists_model hx hr
  obtain ⟨s, T⟩ := exists_part hx
  by_contra hlt
  push Not at hlt
  have fin : (turnClasses x).Finite := Set.finite_of_encard_le_coe (k := 5) hlt.le
  have h5 := five_labels M.hp M.hq (fun v : s => X v) (fun v => M.ne v) (by simpa only [M.orth] using T.nocol)
    (fin.toFinset.image fun s : ℕ => cls s) fun v => by
      obtain ⟨y, z, vy, vz, yz, nyz⟩ := T.turn v
      have ht : IsTurn x v y z := ⟨vy, vz, fun e => yz (Subtype.ext e), nyz⟩
      obtain ⟨m, hm, hc, hl⟩ := M.exists_class hx ht
      exact Finset.mem_image.2 ⟨m, fin.mem_toFinset.2 ⟨hm, v, y, z, ht, hc⟩, hl⟩
  have h6 := h5.trans Finset.card_image_le
  rw [fin.encard_eq_coe_toFinset_card] at hlt
  have : fin.toFinset.card < 5 := by exact_mod_cast hlt
  omega

/-- **081, section 2**: if rational coordinates `X v` of the rays use a form (with square determinant) that is not the ordinary
one, i.e. no two orthogonal rational vectors have square values, then `tan² θ` has at least five classes other than 1.
By `Model.ordinary` (`Metric.lean`) the hypothesis `hQ` never holds for a Kochen-Specker system: the case is empty. -/
theorem five_other_classes {x : V → E} (hx : IsKS x) {p q : ℚ} {X : V → Q3} {k : V → ℝ} (M : Model x p q X k)
    (hQ : ¬∃ u v : Q3, u ≠ 0 ∧ v ≠ 0 ∧ B p q u v = 0 ∧ (∃ r, B p q u u = r ^ 2) ∧ ∃ r, B p q v v = r ^ 2) :
    5 ≤ (turnClasses x \ {1}).encard := by
  classical
  obtain ⟨s, T⟩ := exists_part hx
  by_contra hlt
  push Not at hlt
  have fin : (turnClasses x \ {1}).Finite := Set.finite_of_encard_le_coe (k := 5) hlt.le
  rw [fin.encard_eq_coe_toFinset_card] at hlt
  have h4 : fin.toFinset.card < 5 := by exact_mod_cast hlt
  set S := fin.toFinset.image fun s : ℕ => cls s with hS
  have h1 := ordinary_of_card M.hp M.hq (fun v : s => X v) (fun v => M.ne v) (by simpa only [M.orth] using T.nocol)
    (insert 1 S) (fun v => by
      obtain ⟨y, z, vy, vz, yz, nyz⟩ := T.turn v
      have ht : IsTurn x v y z := ⟨vy, vz, fun e => yz (Subtype.ext e), nyz⟩
      obtain ⟨m, hm, hc, hl⟩ := M.exists_class hx ht
      by_cases h : m = 1
      · refine Finset.mem_insert.2 (Or.inl ?_)
        rw [← hl, h, Nat.cast_one, cls_one]
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨m, fin.mem_toFinset.2 ⟨⟨hm, v, y, z, ht, hc⟩, h⟩, hl⟩))
    ((Finset.card_le_card (Finset.erase_insert_subset 1 S)).trans (Finset.card_image_le.trans (by omega)))
  obtain ⟨u, v, hu, hv, huv, h1, h2⟩ := h1
  exact hQ ⟨u, v, hu, hv, huv, (cls_eq_one (B_pos M.hp M.hq hu).ne').1 h1, (cls_eq_one (B_pos M.hp M.hq hv).ne').1 h2⟩

/-! ### Irrational turns -/

/-- **081b, section 1**: the squared cosine of a rational angle, if rational, is 0, 1/4, 1/2, 3/4 or 1. -/
theorem rational_angle {θ : ℝ} (h : RationalAngle θ) {c : ℚ} (hc : Real.cos θ ^ 2 = c) :
    c = 0 ∨ c = 1 / 4 ∨ c = 1 / 2 ∨ c = 3 / 4 ∨ c = 1 := by
  obtain ⟨r, hr⟩ := h
  have e : Real.cos (2 * θ) = 2 * c - 1 := by rw [Real.cos_two_mul, hc]
  have n := niven (θ := 2 * θ) ⟨2 * r, by rw [hr]; push_cast; ring⟩ ⟨2 * c - 1, by rw [e]; push_cast; ring⟩
  rw [e] at n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at n
  have k : ∀ a : ℚ, (2 * (c : ℝ) - 1 = 2 * (a : ℝ) - 1) → c = a := fun a h => by
    have : (c : ℝ) = a := by linarith
    exact_mod_cast this
  rcases n with n | n | n | n | n
  · exact Or.inl (k 0 (by rw [n]; norm_num))
  · exact Or.inr (Or.inl (k _ (by rw [n]; norm_num)))
  · exact Or.inr (Or.inr (Or.inl (k _ (by rw [n]; norm_num))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (k _ (by rw [n]; norm_num)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (k _ (by rw [n]; norm_num)))))

/-- A turn that is rational in units of `π` has a pivot of label 1 (and is 45 degrees) or 3. -/
theorem Model.rational_turn {x : V → E} {p q : ℚ} {X : V → Q3} {k : V → ℝ} (M : Model x p q X k) (hx : IsKS x)
    {v y z : V} (h : IsTurn x v y z) (hr : RationalAngle (turnAngle x y z)) :
    (lab p q (X v) = 1 ∧ lab p q (X y) * lab p q (X z) = cls 2) ∨
    (lab p q (X v) = cls 3 ∧ (lab p q (X y) * lab p q (X z) = 1 ∨ lab p q (X y) * lab p q (X z) = cls 3)) := by
  obtain ⟨t, t0, ht, hl⟩ := M.tan_class hx h
  have hc := M.cosSq_eq y z
  rw [← cos_angle_sq] at hc
  change Real.cos (turnAngle x y z) ^ 2 = _ at hc
  generalize B p q (X y) (X z) ^ 2 / (B p q (X y) (X y) * B p q (X z) (X z)) = c at hc
  obtain ⟨c0, hcl⟩ := M.cos_class h hc
  have cn : Real.cos (turnAngle x y z) ≠ 0 := by
    intro e; rw [e] at hc
    exact c0 (by have : (c : ℝ) = 0 := by rw [← hc]; ring
                 exact_mod_cast this)
  have tc : t = c⁻¹ - 1 := by
    have := tan_sq_of cn
    rw [ht, hc] at this
    exact_mod_cast this
  have f2 : cls (1 / 2) = cls 2 := (cls_eq (by norm_num) (by norm_num)).2 ⟨1, by norm_num⟩
  have f4 : cls (1 / 4) = 1 := (cls_eq_one (by norm_num)).2 ⟨1 / 2, by norm_num⟩
  have f3 : cls (3 / 4) = cls 3 := (cls_eq (by norm_num) (by norm_num)).2 ⟨3 / 2, by norm_num⟩
  have f3' : cls (1 / 3) = cls 3 := (cls_eq (by norm_num) (by norm_num)).2 ⟨1, by norm_num⟩
  rw [← hl, ← hcl]
  rcases rational_angle hr hc with rfl | rfl | rfl | rfl | rfl
  · exact (c0 rfl).elim
  · right; norm_num at tc; rw [tc, f4]; exact ⟨rfl, Or.inl rfl⟩
  · left; norm_num at tc; rw [tc, f2]; exact ⟨cls_one, rfl⟩
  · right; norm_num at tc; rw [tc, f3, f3']; exact ⟨rfl, Or.inr rfl⟩
  · norm_num at tc; exact (t0.ne' tc).elim

/-- **081b, sections 1 to 3.**  If all squared cosines are rational, the turns that are irrational in units of `π` have
`tan² θ` in at least four different square classes. -/
theorem four_irrationalTurnClasses {x : V → E} (hx : IsKS x) (hr : RationalSquaredCosines x) :
    4 ≤ (irrationalTurnClasses x).encard := by
  classical
  obtain ⟨p, q, X, k, M⟩ := exists_model hx hr
  obtain ⟨s, T⟩ := exists_part hx
  by_contra hlt
  push Not at hlt
  have fin : (irrationalTurnClasses x).Finite := Set.finite_of_encard_le_coe (k := 4) hlt.le
  rw [fin.encard_eq_coe_toFinset_card] at hlt
  have h3 : fin.toFinset.card < 4 := by exact_mod_cast hlt
  set S := fin.toFinset.image fun s : ℕ => cls s with hS
  have S3 : S.card ≤ 3 := Finset.card_image_le.trans (by omega)
  -- an irrational turn has its label in `S`
  have irr : ∀ v y z, IsTurn x v y z → ¬RationalAngle (turnAngle x y z) → lab p q (X v) ∈ S := by
    intro v y z ht hi
    obtain ⟨m, hm, hc, hl⟩ := M.exists_class hx ht
    exact Finset.mem_image.2 ⟨m, fin.mem_toFinset.2 ⟨hm, v, y, z, ht, hi, hc⟩, hl⟩
  have tn : ∀ v y z : s, ⟪x v, x y⟫_ℝ = 0 → ⟪x v, x z⟫_ℝ = 0 → y ≠ z → ¬⟪x y, x z⟫_ℝ = 0 → IsTurn x v y z :=
    fun v y z a b c d => ⟨a, b, fun e => c (Subtype.ext e), d⟩
  set L := Finset.univ.image fun v : s => lab p q (X v) with hL
  have mem : ∀ v : s, lab p q (X v) ∈ L := fun v => Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have sub : L ⊆ insert 1 (insert (cls 3) S) := by
    intro g hg
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨y, z, vy, vz, yz, nyz⟩ := T.turn v
    have ht := tn v y z vy vz yz nyz
    simp only [Finset.mem_insert]
    by_cases hi : RationalAngle (turnAngle x y z)
    · rcases M.rational_turn hx ht hi with h | h
      exacts [Or.inl h.1, Or.inr (Or.inl h.1)]
    · exact Or.inr (Or.inr (irr v y z ht hi))
  have hn : NoCol fun v w : s => B p q (X v) (X w) = 0 := by simpa only [M.orth] using T.nocol
  have L5 := five_labels M.hp M.hq (fun v : s => X v) (fun v => M.ne v) hn L mem
  have c1 := Finset.card_insert_le 1 (insert (cls 3) S)
  have c2 := Finset.card_insert_le (cls 3) S
  have c3 := Finset.card_le_card sub
  have eL : L = insert 1 (insert (cls 3) S) := Finset.eq_of_subset_of_card_le sub (by omega)
  have L1 : (1 : G) ∈ L := by rw [eL]; simp
  have L3 : cls 3 ∈ L := by rw [eL]; simp
  have n1 : (1 : G) ∉ S := fun h => by
    have := Finset.card_insert_of_mem (Finset.mem_insert_of_mem (b := cls 3) h); omega
  have n3 : cls 3 ∉ S := fun h => by
    have := Finset.card_insert_of_mem h; omega
  -- the metric is the ordinary one
  have ord := ordinary_of_card M.hp M.hq (fun v : s => X v) (fun v => M.ne v) hn L mem
    (by rw [Finset.card_erase_of_mem L1]; omega)
  obtain ⟨z, hz, hl, hR⟩ := exists_whole M.hp M.hq ord (fun v : s => X v) (fun v => M.ne v)
  have hRR : (fun v w : s => B 1 1 (rv (z v)) (rv (z w)) = 0) = fun v w : s => ⟪x v, x w⟫_ℝ = 0 := by
    funext v w; rw [hR, M.orth]
  have P := par z hz
  have R' : ∀ v w : s, B 1 1 (rv (z v)) (rv (z w)) = 0 ↔ ⟪x v, x w⟫_ℝ = 0 := fun v w => by rw [hR, M.orth]
  refine P.no_five (by rw [hRR]; exact T) (fun v p q n a b c d e => Subtype.ext (uniq hx ((R' _ _).1 a) ((R' _ _).1 b)
    ((R' _ _).1 c) ((R' _ _).1 d) ((R' _ _).1 e))) L (fun v => by rw [hl]; exact mem v) (fun g hg => ?_) (by omega) L1 L3 ?_ ?_
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨v, hl v⟩
  · intro v y w a b c d e
    rw [R'] at a b d
    rw [hl] at e ⊢; rw [hl]
    have ht := tn v y w a b c d
    by_cases hi : RationalAngle (turnAngle x y w)
    · rcases M.rational_turn hx ht hi with h | h
      · exact h.2
      · exact (P.c31 (h.1.symm.trans e)).elim
    · exact (n1 (by rw [← e]; exact irr v y w ht hi)).elim
  · intro v y w a b c d e
    rw [R'] at a b d
    rw [hl] at e ⊢; rw [hl]
    have ht := tn v y w a b c d
    by_cases hi : RationalAngle (turnAngle x y w)
    · rcases M.rational_turn hx ht hi with h | h
      · exact (P.c31 (e.symm.trans h.1)).elim
      · exact h.2
    · exact (n3 (by rw [← e]; exact irr v y w ht hi)).elim

end FiveClasses
