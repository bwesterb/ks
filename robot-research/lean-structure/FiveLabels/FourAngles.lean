import FiveLabels.Main
import FiveLabels.Six
import FiveLabels.Numbers

/-!
# Four independent angles force the labels 1, 2, 3, 6, a (081d)

No hypothesis stands for an outside result.
-/

open scoped InnerProductSpace
open TriangleRules CosineField FiveClasses

namespace FiveLabels

variable {V : Type}

/-! ### Section 1: ranks add across labels -/

/-- **The rank of all turns modulo `π` is the sum of the ranks at the labels** (any Kochen-Specker system with rational squared
cosines, finite or infinite). -/
theorem turnRank_eq_sum {x : V → E} (hx : IsKS x) (hr : RationalSquaredCosines x) :
    turnRank x = Cardinal.sum fun s : turnClasses x => turnRankAt x s := by
  obtain ⟨p, q, X, k, M⟩ := exists_model hx hr
  let S : turnClasses x → Set ℝ := fun s =>
    {θ | ∃ v y z, IsTurn x v y z ∧ InClass (s : ℕ) (Real.tan (turnAngle x y z) ^ 2) ∧ θ = turnAngle x y z}
  have s0 : ∀ s : turnClasses x, (0 : ℚ) < (s : ℕ) := fun s => by exact_mod_cast Nat.pos_of_ne_zero s.2.1.ne_zero
  have ind := iSupIndep_aspan (fun s : turnClasses x => ((s : ℕ) : ℚ)) s0
    (fun i j ij e => ij (Subtype.ext (sqf_inj i.2.1 j.2.1 e))) S (by
      rintro s _ ⟨v, y, z, ht, hc, rfl⟩
      obtain ⟨t, t0, h1, h2⟩ := M.tan_class hx ht
      have hc' := M.cosSq_eq y z
      rw [← cos_angle_sq] at hc'
      exact ⟨_, ang_of (s0 s) t0 h1 hc' (by
        rw [h2]; exact (M.inClass hx ht (s0 s).ne').1 (by exact_mod_cast hc))⟩)
  have r := rank_iSup _ ind
  change turnRank x = Cardinal.sum fun s : turnClasses x => Module.rank ℚ (aspan (S s))
  rw [← r]
  have e : aspan {θ | ∃ v y z, IsTurn x v y z ∧ θ = turnAngle x y z} = ⨆ s, aspan (S s) := by
    unfold aspan
    rw [← Submodule.span_iUnion, ← Set.image_iUnion]
    congr 2
    ext θ
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨v, y, z, ht, rfl⟩
      obtain ⟨s, h1, h2, -⟩ := M.exists_class hx ht
      have h2 : InClass (s : ℕ) (Real.tan (turnAngle x y z) ^ 2) := by exact_mod_cast h2
      exact ⟨⟨s, h1, v, y, z, ht, h2⟩, v, y, z, ht, h2, rfl⟩
    · rintro ⟨s, v, y, z, ht, -, h⟩; exact ⟨v, y, z, ht, h⟩
  exact congrArg (fun M : Submodule ℚ (ℝ ⧸ Submodule.span ℚ {Real.pi}) => Module.rank ℚ M) e

/-- An irrational turn of class `s` makes the rank at `s` positive. -/
theorem one_le_rankAt {x : V → E} {s : ℕ} (h : s ∈ irrationalTurnClasses x) : 1 ≤ turnRankAt x s := by
  obtain ⟨-, v, y, z, ht, hi, hc⟩ := h
  rw [Cardinal.one_le_iff_ne_zero]
  intro h0
  have b := Submodule.rank_eq_zero.1 h0
  have m : (Submodule.span ℚ {Real.pi}).mkQ (turnAngle x y z) ∈ Submodule.span ℚ ((Submodule.span ℚ {Real.pi}).mkQ ''
      {θ | ∃ v y z, IsTurn x v y z ∧ InClass s (Real.tan (turnAngle x y z) ^ 2) ∧ θ = turnAngle x y z}) :=
    Submodule.subset_span ⟨_, ⟨v, y, z, ht, hc, rfl⟩, rfl⟩
  rw [b, Submodule.mem_bot] at m
  exact hi ((rational_iff _).2 m)

/-- If the rank is 4 there are exactly four classes with irrational turns. -/
theorem encard_of_rank {x : V → E} (hx : IsKS x) (hr : RationalSquaredCosines x) (h : turnRank x = 4) :
    (irrationalTurnClasses x).encard = 4 := by
  refine le_antisymm ?_ (four_irrationalTurnClasses hx hr)
  by_contra hlt
  push Not at hlt
  have := le_turnRank hx hr 5 (by have := Order.add_one_le_of_lt hlt; exact_mod_cast this)
  rw [h] at this
  exact absurd (by exact_mod_cast this : 5 ≤ 4) (by decide)

/-- **If the rank is 4, each label with irrational turns has rank one.** -/
theorem rank_each {x : V → E} (hx : IsKS x) (hr : RationalSquaredCosines x) (h : turnRank x = 4) (fin : (turnClasses x).Finite)
    {s : ℕ} (hs : s ∈ irrationalTurnClasses x) : turnRankAt x s = 1 := by
  classical
  have sub : irrationalTurnClasses x ⊆ turnClasses x := fun s ⟨h, v, y, z, a, _, c⟩ => ⟨h, v, y, z, a, c⟩
  have : Fintype (turnClasses x) := fin.fintype
  have e := turnRank_eq_sum hx hr
  have le : ∀ i : turnClasses x, turnRankAt x i ≤ 4 := fun i => by
    rw [← h, e]; exact Cardinal.le_sum (fun s : turnClasses x => turnRankAt x s) i
  have ex : ∀ i : turnClasses x, ∃ n : ℕ, turnRankAt x i = n := fun i =>
    Cardinal.lt_aleph0.1 ((le i).trans_lt (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 4)))
  choose n hn using ex
  have tot : ∑ i, n i = 4 := by
    have : (4 : Cardinal) = ((∑ i, n i : ℕ) : Cardinal) := by
      rw [← h, e]
      calc Cardinal.sum (fun i : turnClasses x => turnRankAt x i) = Cardinal.sum fun i : turnClasses x => Cardinal.mk (Fin (n i)) := by
            congr 1; funext i; rw [hn, Cardinal.mk_fin]
        _ = Cardinal.mk (Σ i, Fin (n i)) := (Cardinal.mk_sigma _).symm
        _ = _ := by rw [Cardinal.mk_fintype, Fintype.card_sigma]; simp
    exact_mod_cast this.symm
  set J : Finset (turnClasses x) := Finset.univ.filter fun i => (i : ℕ) ∈ irrationalTurnClasses x with hJ
  have cJ : J.card = 4 := by
    have : (irrationalTurnClasses x).encard = J.card := by
      rw [← Set.encard_coe_eq_coe_finsetCard, ← Subtype.val_injective.encard_image]
      congr 1; ext s
      simp only [hJ, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨s, sub h⟩, h, rfl⟩, fun ⟨i, h, e⟩ => e ▸ h⟩
    rw [encard_of_rank hx hr h] at this; exact_mod_cast this.symm
  have one : ∀ i ∈ J, 1 ≤ n i := fun i hi => by
    have := one_le_rankAt (Finset.mem_filter.1 hi).2
    rw [hn] at this; exact_mod_cast this
  have key : n ⟨s, sub hs⟩ = 1 := by
    have m : (⟨s, sub hs⟩ : turnClasses x) ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩
    by_contra ne
    have lt : 1 < n ⟨s, sub hs⟩ := lt_of_le_of_ne (one _ m) (Ne.symm ne)
    have a := Finset.sum_lt_sum one ⟨_, m, lt⟩
    have b := Finset.sum_le_sum_of_subset (f := n) (Finset.subset_univ J)
    rw [Finset.sum_const, cJ] at a
    simp only [smul_eq_mul] at a
    omega
  have := hn ⟨s, sub hs⟩
  rw [key] at this; exact_mod_cast this

/-! ### Sections 1 to 3: exactly four labels with irrational turns -/

/-- **081d, sections 1 to 3**: if just four labels have irrational turns, there are five labels, 3 is one of them, and all turns
at 3 are rational in units of `π`. -/
theorem five_of_four {x : V → E} (hx : RayCritical x) (hr : RationalSquaredCosines x) (h4 : (irrationalTurnClasses x).encard = 4) :
    (turnClasses x).encard = 5 ∧ 3 ∈ turnClasses x ∧ 3 ∉ irrationalTurnClasses x := by
  classical
  obtain ⟨z, hz⟩ := exists_wholeCoordinates hx.1 hr
  obtain ⟨k, M⟩ := hz.model
  have := hx.finite
  have : Fintype V := Fintype.ofFinite V
  have T := tightR hx hz
  have O := orth_iff hz
  have hi := fun v s => hasLabel_iff hx hz v s
  set P := par8 z hz.1 with hP
  have fin : (irrationalTurnClasses x).Finite := Set.finite_of_encard_eq_coe (k := 4) h4
  set S := fin.toFinset.image fun s : ℕ => (cls s : G) with hS
  have cS : S.card = 4 := by
    rw [Finset.card_image_of_injOn]
    · rw [fin.encard_eq_coe_toFinset_card] at h4; exact_mod_cast h4
    · intro s hs t ht h
      exact sqf_inj (fin.mem_toFinset.1 hs).1 (fin.mem_toFinset.1 ht).1 h
  set A := Finset.univ.image (L z) with hA
  have mem : ∀ v, L z v ∈ A := fun v => Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have eA : (turnClasses x).encard = A.card := by
    rw [encard_labels hx hz, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.encard_coe_eq_coe_finsetCard]
  have irr : ∀ v y w, IsTurn x v y w → ¬RationalAngle (turnAngle x y w) → L z v ∈ S := by
    intro v y w ht hi
    obtain ⟨m, hm, hc, hl⟩ := M.exists_class hx.1 ht
    exact Finset.mem_image.2 ⟨m, fin.mem_toFinset.2 ⟨hm, v, y, w, ht, hi, by exact_mod_cast hc⟩, hl⟩
  have subS : S ⊆ A := by
    intro g hg
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨h, v, y, w, a, -, c⟩ := fin.mem_toFinset.1 hs
    rw [((hi v s).1 ⟨h, y, w, a, c⟩).2]; exact mem v
  have rat : ∀ v, L z v ∉ S → L z v = 1 ∨ L z v = cls 3 := by
    intro v hv
    obtain ⟨y, w, vy, vw, yw, h⟩ := hx.tight.turn v
    have ht : IsTurn x v y w := ⟨vy, vw, yw, h⟩
    by_cases r : RationalAngle (turnAngle x y w)
    · exact (M.rational_turn hx.1 ht r).imp And.left And.left
    · exact (hv (irr v y w ht r)).elim
  have sub : A ⊆ insert 1 (insert (cls 3) S) := by
    intro g hg
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hg
    simp only [Finset.mem_insert]
    by_cases h : L z v ∈ S
    · exact Or.inr (Or.inr h)
    · exact (rat v h).imp id Or.inl
  have A5 : 5 ≤ A.card := P.toPar.five T.nocol A mem
  have c1 := Finset.card_insert_le 1 (insert (cls 3) S)
  have c2 := Finset.card_insert_le (cls 3) S
  have c3 := Finset.card_le_card sub
  have A6 : A.card ≠ 6 := by
    intro h6
    have eL : A = insert 1 (insert (cls 3) S) := Finset.eq_of_subset_of_card_le sub (by omega)
    have n1 : (1 : G) ∉ S := fun h => by
      have := Finset.card_insert_of_mem (Finset.mem_insert_of_mem (b := cls 3) h); omega
    have n3 : cls 3 ∉ S := fun h => by
      have := Finset.card_insert_of_mem h; omega
    refine P.no_six T (uniqR hx hz) A mem (fun g hg => ?_) h6 (by rw [eL]; simp) (by rw [eL]; simp) ?_ ?_
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hg; exact ⟨v, rfl⟩
    · intro v y w a b c d e
      have ht : IsTurn x v y w := ⟨(O _ _).1 a, (O _ _).1 b, c, fun k => d ((O _ _).2 k)⟩
      by_cases r : RationalAngle (turnAngle x y w)
      · rcases M.rational_turn hx.1 ht r with h | h
        · exact h.2
        · exact (P.c31 (h.1.symm.trans e)).elim
      · exact (n1 (by rw [← e]; exact irr v y w ht r)).elim
    · intro v y w a b c d e
      have ht : IsTurn x v y w := ⟨(O _ _).1 a, (O _ _).1 b, c, fun k => d ((O _ _).2 k)⟩
      by_cases r : RationalAngle (turnAngle x y w)
      · rcases M.rational_turn hx.1 ht r with h | h
        · exact (P.c31 (e.symm.trans h.1)).elim
        · exact h.2
      · exact (n3 (by rw [← e]; exact irr v y w ht r)).elim
  have cA : A.card = 5 := by omega
  have h5 : (turnClasses x).encard = 5 := by rw [eA, cA]; rfl
  obtain ⟨a, c, d, b, hp⟩ := pattern hx hr h5
  have one : (1 : G) ∈ S := Finset.mem_image.2 ⟨1, fin.mem_toFinset.2 (irrational_at_one hx hr hp), by rw [Nat.cast_one, cls_one]⟩
  obtain ⟨g, gA, gS⟩ : ∃ g ∈ A, g ∉ S := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (show A ⊆ S from h); omega
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 gA
  have v3 := (rat v gS).resolve_left fun h => gS (h ▸ one)
  have l3 : HasLabel x v 3 := (hi _ _).2 ⟨Nat.prime_three.prime.squarefree, by rw [v3]; rfl⟩
  refine ⟨h5, mem_turnClasses.2 ⟨v, l3⟩, fun h => gS ?_⟩
  rw [v3]; exact Finset.mem_image.2 ⟨3, fin.mem_toFinset.2 h, rfl⟩

/-! ### Section 4: the fifth label -/

/-- A vector in the class of `a` has a multiple of squared length `a`. -/
theorem rescale {x : Q3} (hx : x ≠ 0) {a : ℚ} (a0 : a ≠ 0) (h : cls a = lab 1 1 x) : ∃ r : ℚ, r ≠ 0 ∧ B 1 1 (r • x) (r • x) = a := by
  have n := (B_pos one_pos one_pos hx).ne'
  obtain ⟨r, hr⟩ := (cls_eq a0 n).1 h
  have r0 : r ≠ 0 := by rintro rfl; exact mul_ne_zero a0 n (by simpa using hr)
  refine ⟨r / B 1 1 x x, div_ne_zero r0 n, ?_⟩
  rw [B_smul, B_smul']; field_simp; linear_combination -hr

/-- **The arithmetic of 081d, section 4**: if the W label is 3 and `c` is 2 or `2a`, the labels are `1, 2, 3, 6, a` with the stated `a`. -/
theorem fifth_label {x : V → E} (hx : RayCritical x) (hr : RationalSquaredCosines x) {a c d : ℕ} (hp : Pattern x a c d 3)
    (hc : c = 2 ∨ c = 2 * a) : c = 2 ∧ d = 6 ∧ a % 24 = 5 ∧ ∀ p, p.Prime → p ∣ a → p % 24 = 1 ∨ p % 24 = 5 := by
  obtain ⟨z, hz⟩ := exists_wholeCoordinates hx.1 hr
  have O := orth_iff hz
  have hi := fun v s => hasLabel_iff hx hz v s
  have hs : ∀ s, s ∈ turnClasses x → Squarefree s := fun s h => h.1
  have sa := hs a (by rw [hp.labels]; simp)
  have sd := hs d (by rw [hp.labels]; simp)
  have a0 : (a : ℚ) ≠ 0 := by exact_mod_cast sa.ne_zero
  have a8 := hp.a8
  obtain ⟨s, t, hst⟩ := hp.sum_a
  have a3 := not_three_dvd sa hst
  have c0 : (c : ℚ) ≠ 0 := by
    have := hp.c8
    have : c ≠ 0 := by omega
    exact_mod_cast this
  have ne : ∀ v, rv (z v) ≠ 0 := fun v => rv_ne (hz.1 v)
  -- the class of `d` is `3c`
  have cd : (cls d : G) = cls 3 * cls c := by
    obtain ⟨u, v, w, hb, h1, h2, h3⟩ := hp.wcd
    have m := lab_base one_pos one_pos (ne u) (ne v) (ne w) ((O _ _).2 hb.uv) ((O _ _).2 hb.uw) ((O _ _).2 hb.vw)
    rw [((hi _ _).1 h3).2]
    change L z u * L z v = L z w at m
    rw [← m]
    rw [← ((hi _ _).1 h1).2, ← ((hi _ _).1 h2).2]; rfl
  -- equation (1)
  obtain ⟨X, Y, h6⟩ : ∃ X Y : ℚ, (6 : ℚ) = X ^ 2 + a * Y ^ 2 := by
    obtain ⟨v, w, vw, hv, hw, -⟩ := hp.bd
    obtain ⟨r, r0, hr⟩ := rescale (ne v) a0 ((hi _ _).1 hv).2
    have o : B 1 1 (r • rv (z v)) (rv (z w)) = 0 := by rw [B_smul', (O _ _).2 vw, mul_zero]
    obtain ⟨p, q, e⟩ := plane_a a0 hst hr o
    have w0 := (B_pos one_pos one_pos (ne w)).ne'
    have dw := ((hi _ _).1 hw).2
    rw [cd] at dw
    rcases hc with rfl | rfl
    · have : (cls 6 : G) = lab 1 1 (rv (z w)) := by
        rw [show (6 : ℚ) = 3 * (2 : ℕ) by norm_num, cls_mul (by norm_num) (by norm_num)]; exact dw
      obtain ⟨k, k0, hk⟩ := rescale (ne w) (by norm_num) this
      rw [B_smul, B_smul', e] at hk
      exact ⟨k * p, k * q, by rw [← hk]; ring⟩
    · have : (cls (6 * a) : G) = lab 1 1 (rv (z w)) := by
        rw [show (6 * a : ℚ) = 3 * (2 * a : ℕ) by push_cast; ring, cls_mul (by norm_num) c0]; exact dw
      obtain ⟨k, k0, hk⟩ := rescale (ne w) (mul_ne_zero (by norm_num) a0) this
      rw [B_smul, B_smul', e] at hk
      refine ⟨k * q, k * p / a, ?_⟩
      field_simp
      linear_combination -hk
  have a32 := two_mod_three a3 h6
  have c2 : c = 2 := by
    rcases hc with h | rfl
    · exact h
    exfalso
    obtain ⟨u, v, w, hb, h1, h2, -⟩ := hp.wcd
    obtain ⟨r, r0, hr⟩ := rescale (ne u) (a := 3) (by norm_num) (by exact_mod_cast ((hi _ _).1 h1).2)
    obtain ⟨p, q, e⟩ := plane_3 hr (w := rv (z v)) (by rw [B_smul', (O _ _).2 hb.uv, mul_zero])
    obtain ⟨k, k0, hk⟩ := rescale (ne v) c0 ((hi _ _).1 h2).2
    rw [B_smul, B_smul', e] at hk
    push_cast at hk
    exact not_one_three a32 (u := k * p) (v := k * q) (by linear_combination -(1 / 2 : ℚ) * hk)
  subst c2
  refine ⟨rfl, ?_, by omega, fun p pp hd => prime_factor sa (by omega) a3 hst h6 pp hd⟩
  have s6 : Squarefree 6 := by
    rw [show 6 = 2 * 3 from rfl, Nat.squarefree_mul (by norm_num)]
    exact ⟨Nat.prime_two.prime.squarefree, Nat.prime_three.prime.squarefree⟩
  refine sqf_inj sd s6 ?_
  rw [cd, show ((6 : ℕ) : ℚ) = 3 * (2 : ℕ) by norm_num, cls_mul (by norm_num) (by norm_num)]

/-- **081d, main theorem.**  A critical Kochen-Specker system with rational squared cosines whose turns have rational rank 4 modulo `π`,
the least possible value: the labels are `1, 2, 3, 6, a` with `a` squarefree, `a ≡ 5` modulo 24, each prime factor of `a` is 1 or 5
modulo 24, all turns at label 3 are rational in units of `π`, and at each other label the turns have rank one. -/
theorem four_angles {x : V → E} (hx : RayCritical x) (hr : RationalSquaredCosines x) (h : turnRank x = 4) :
    ∃ a, turnClasses x = {1, 2, 3, 6, a} ∧ Squarefree a ∧ a % 24 = 5 ∧ (∀ p, p.Prime → p ∣ a → p % 24 = 1 ∨ p % 24 = 5) ∧
      (∀ v y z, IsTurn x v y z → InClass (3 : ℕ) (Real.tan (turnAngle x y z) ^ 2) → RationalAngle (turnAngle x y z)) ∧
      (∀ s, s = 1 ∨ s = 2 ∨ s = 6 ∨ s = a → turnRankAt x s = 1) ∧ Pattern x a 2 6 3 := by
  have h4 := encard_of_rank hx.1 hr h
  obtain ⟨h5, m3, n3⟩ := five_of_four hx hr h4
  obtain ⟨a, c, d, b, hp⟩ := pattern hx hr h5
  have fin : (turnClasses x).Finite := Set.finite_of_encard_eq_coe (k := 5) h5
  have a8 := hp.a8; have c8 := hp.c8; have d8 := hp.d8; have b8 := hp.b8
  obtain rfl : b = 3 := by
    rw [hp.labels] at m3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m3
    omega
  have r1 := rank_each hx.1 hr h fin (irrational_at_one hx hr hp)
  obtain ⟨rfl, rfl, a24, pr⟩ := fifth_label hx hr hp (rank_one hx hr hp r1.le).1
  have sub : irrationalTurnClasses x ⊆ turnClasses x \ {3} := fun s hs =>
    ⟨by obtain ⟨h, v, y, z, a, _, c⟩ := hs; exact ⟨h, v, y, z, a, c⟩, fun e => n3 (by rw [← show s = 3 from e]; exact hs)⟩
  have eq : irrationalTurnClasses x = turnClasses x \ {3} := by
    refine (fin.subset fun s h => (sub h).1).eq_of_subset_of_encard_le sub ?_
    have := Set.encard_diff_singleton_add_one m3
    rw [h5] at this
    rw [h4]
    have k : (turnClasses x \ {3}).encard + 1 = 4 + 1 := this
    exact (WithTop.add_right_cancel ENat.one_ne_top k).le
  refine ⟨a, ?_, ?_, a24, pr, fun v y z ht hc => ?_, fun s hs => ?_, hp⟩
  · rw [hp.labels]; ext s; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · have : a ∈ turnClasses x := by rw [hp.labels]; simp
    exact this.1
  · by_contra hi
    exact n3 ⟨Nat.prime_three.prime.squarefree, v, y, z, ht, hi, hc⟩
  · refine rank_each hx.1 hr h fin ?_
    rw [eq, hp.labels]
    refine ⟨by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto, ?_⟩
    rw [Set.mem_singleton_iff]; omega

/-- Two linearly independent turns at one label, or an irrational turn at 3, rule out rank 4. -/
theorem not_four {x : V → E} (hx : RayCritical x) (hr : RationalSquaredCosines x)
    (h : (∃ s, Squarefree s ∧ 2 ≤ turnRankAt x s) ∨ 3 ∈ irrationalTurnClasses x) : 5 ≤ turnRank x := by
  classical
  have lt : (4 : Cardinal) < turnRank x := by
    refine lt_of_le_of_ne (four_le_turnRank hx.1 hr) fun e => ?_
    have h4 := encard_of_rank hx.1 hr e.symm
    obtain ⟨h5, m3, n3⟩ := five_of_four hx hr h4
    rcases h with ⟨s, hsq, hs⟩ | h
    swap
    · exact n3 h
    have fin : (turnClasses x).Finite := Set.finite_of_encard_eq_coe (k := 5) h5
    by_cases m : s ∈ irrationalTurnClasses x
    · rw [rank_each hx.1 hr e.symm fin m] at hs
      exact absurd (by exact_mod_cast hs : 2 ≤ 1) (by decide)
    · have z : turnRankAt x s = 0 := by
        unfold turnRankAt
        rw [Submodule.rank_eq_zero, Submodule.span_eq_bot]
        rintro _ ⟨_, ⟨v, y, z, ht, hc, rfl⟩, rfl⟩
        rw [← rational_iff]
        by_contra hi
        exact m ⟨hsq, v, y, z, ht, hi, hc⟩
      rw [z] at hs
      exact absurd (by exact_mod_cast hs : 2 ≤ 0) (by decide)
  by_contra h5
  push Not at h5
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (h5.trans (Cardinal.natCast_lt_aleph0 (n := 5)))
  rw [hn] at lt h5
  have : 4 < n := by exact_mod_cast lt
  have : n < 5 := by exact_mod_cast h5
  omega

/-- **For labels at most 28**: rank 4 forces the labels of Conway and Kochen's 31 rays. -/
theorem small_labels {x : V → E} (hx : RayCritical x) (hr : RationalSquaredCosines x) (h : turnRank x = 4)
    (h28 : ∀ s ∈ turnClasses x, s ≤ 28) : turnClasses x = {1, 2, 3, 5, 6} := by
  obtain ⟨a, e, -, a24, -⟩ := four_angles hx hr h
  have := h28 a (by rw [e]; simp)
  obtain rfl : a = 5 := by omega
  rw [e]; ext s; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

end FiveLabels
