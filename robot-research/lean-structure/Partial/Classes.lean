import Partial.Average
import Partial.Statement

/-! # Classes of phases over a real field (018, the splitting theorem without geometry) -/

open Complex Polynomial

namespace Partial

theorem SameClass.refl {K : Subfield ℝ} (a : ℝ) : SameClass K a a := ⟨1, K.one_mem, one_ne_zero, by ring⟩

theorem SameClass.symm {K : Subfield ℝ} {a b : ℝ} : SameClass K a b → SameClass K b a := by
  rintro ⟨k, hK, hk, h⟩; exact ⟨k⁻¹, K.inv_mem hK, inv_ne_zero hk, by rw [h]; field_simp⟩

theorem SameClass.trans {K : Subfield ℝ} {a b c : ℝ} : SameClass K a b → SameClass K b c → SameClass K a c := by
  rintro ⟨k, hK, hk, h⟩ ⟨l, lK, hl, h'⟩
  exact ⟨l * k, K.mul_mem lK hK, mul_ne_zero hl hk, by rw [h, h']; ring⟩

/-- `(1 + i s) / (1 - i s)`: twice the angle whose tangent is `s`, as a complex number of modulus one. -/
noncomputable def turn2 (s : ℝ) : ℂ := (1 + I * s) / (1 - I * s)

theorem den_ne (s : ℝ) : (1 : ℂ) - I * s ≠ 0 := by
  intro h
  have := congrArg re h
  simp at this

theorem sq1 {R : Type*} [CommRing R] [IsDomain R] {a : R} : a ^ 2 = 1 ↔ a = 1 ∨ a = -1 := by
  have := sq_eq_sq_iff_eq_or_eq_neg (a := a) (b := 1)
  rwa [one_pow] at this

variable {K : Subfield ℝ} {ι : Type*} [Fintype ι] {d s : ι → ℝ}

theorem algMap (k : K) : algebraMap K ℂ k = ((k : ℝ) : ℂ) := rfl

open Classical in
/-- Within each class the product is a root of unity of order a power of two. -/
theorem class_pow_two (hd : ∀ e, d e ∈ K) (h0 : ∀ e, 0 < d e) (hs : ∀ e, s e ^ 2 = d e) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) (h : ∏ e, turn2 (s e) = ε) (b : ι) :
    ∃ n : ℕ, (∏ e with SameClass K (d e) (d b), turn2 (s e)) ^ 2 ^ n = 1 := by
  let a : ι → K := fun e => -⟨d e, hd e⟩
  let P : K[X] := ∏ e, (X ^ 2 - C (a e))
  have ha : ∀ e, algebraMap K ℂ (a e) = -(d e : ℂ) := fun e => by rw [algMap]; simp [a]
  have hSq : ∀ e, (I * s e) ^ 2 = algebraMap K ℂ (a e) := fun e => by
    rw [ha, mul_pow, I_sq, ← ofReal_pow, hs]; ring
  have P0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun e _ => X_pow_sub_C_ne_zero two_pos _
  let L := IntermediateField.adjoin K (P.rootSet ℂ)
  have root : ∀ x : ℂ, x ∈ P.rootSet ℂ ↔ ∃ e, x ^ 2 = algebraMap K ℂ (a e) := fun x => by
    rw [mem_rootSet_of_ne P0, map_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  have : P.IsSplittingField K L :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional K L := IsSplittingField.finiteDimensional L P
  have : Normal K L := Normal.of_isSplittingField P
  have : IsGalois K L := {}
  let S : ι → L := fun e => ⟨I * s e, IntermediateField.subset_adjoin K _ ((root _).2 ⟨e, hSq e⟩)⟩
  have hS : ∀ e, S e ^ 2 = algebraMap K L (a e) := fun e => Subtype.ext (hSq e)
  have s0 : ∀ e, s e ≠ 0 := fun e h => by have := h0 e; rw [← hs, h] at this; simp at this
  have S0 : ∀ e, S e ≠ 0 := fun e h => by
    have := congrArg (Subtype.val : L → ℂ) h
    change I * (s e : ℂ) = 0 at this
    simp [I_ne_zero, s0 e] at this
  have a1 : ∀ e, a e ≠ 1 := fun e h => by
    have := congrArg (Subtype.val : K → ℝ) h
    change -d e = 1 at this
    have := h0 e; linarith
  have coeR : ∀ e, (((1 + S e) / (1 - S e) : L) : ℂ) = turn2 (s e) := fun e => rfl
  have coeP : ∀ T : Finset ι, ((∏ e ∈ T, (1 + S e) / (1 - S e) : L) : ℂ) = ∏ e ∈ T, turn2 (s e) := fun T =>
    map_prod (algebraMap L ℂ) _ _
  have hT : ∃ δ : L, (δ = 1 ∨ δ = -1) ∧ ∏ e, (1 + S e) / (1 - S e) = δ := by
    rcases hε with rfl | rfl
    · exact ⟨1, Or.inl rfl, Subtype.ext ((coeP _).trans h)⟩
    · exact ⟨-1, Or.inr rfl, Subtype.ext ((coeP _).trans h)⟩
  obtain ⟨δ, hδ, hT⟩ := hT
  have main := class_root (K := K) (L := L) two_ne_zero S0 hS a1 Finset.univ hδ hT b
  have two : IsPGroup 2 (L ≃ₐ[K] L) := by
    intro g
    refine ⟨1, ?_⟩
    have : ((g ^ 2 ^ 1 : L ≃ₐ[K] L) : L →ₐ[K] L) = ((1 : L ≃ₐ[K] L) : L →ₐ[K] L) := by
      refine IntermediateField.algHom_ext_of_eq_adjoin K (S := L) (s := P.rootSet ℂ) rfl ?_
      intro x hx
      obtain ⟨e, he⟩ := (root x).1 hx
      set y : L := ⟨x, IntermediateField.subset_adjoin K _ hx⟩
      have hy : y ^ 2 = algebraMap K L (a e) := Subtype.ext he
      have : g y = y ∨ g y = -y := by
        apply sq_eq_sq_iff_eq_or_eq_neg.1
        rw [← map_pow, hy, AlgEquiv.commutes]
      change (g ^ 2 ^ 1) y = y
      rw [pow_one, pow_two, AlgEquiv.mul_apply]
      rcases this with i | i <;> simp [i]
    ext x
    exact congrArg Subtype.val (DFunLike.congr_fun this x)
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2)).1 two
  refine ⟨n + 1, ?_⟩
  rw [Nat.card_eq_fintype_card] at hn
  rw [hn, ← pow_succ'] at main
  have cl : ∀ e, SqClass (a e) (a b) ↔ SameClass K (d e) (d b) := fun e => by
    constructor
    · rintro ⟨k, hk, hh⟩
      have := congrArg (Subtype.val : K → ℝ) hh
      change -d e = -d b * (k : ℝ) ^ 2 at this
      exact ⟨k, k.2, fun i => hk (Subtype.ext i), by linarith⟩
    · rintro ⟨k, hK, hk, hh⟩
      refine ⟨⟨k, hK⟩, fun i => hk (congrArg Subtype.val i), Subtype.ext ?_⟩
      change -d e = -d b * k ^ 2
      rw [hh]; ring
  simp only [cl] at main
  rw [← coeP]
  exact congrArg (Subtype.val : L → ℂ) main

/-- Elements `A + B i t` with `A`, `B` in `K`. -/
def InSpan (K : Subfield ℝ) (t : ℝ) (z : ℂ) : Prop := ∃ A ∈ K, ∃ B ∈ K, z = A + B * (I * t)

theorem InSpan.mul {t : ℝ} (ht : t ^ 2 ∈ K) {z w : ℂ} : InSpan K t z → InSpan K t w → InSpan K t (z * w) := by
  rintro ⟨A, hA, B, hB, rfl⟩ ⟨A', hA', B', hB', rfl⟩
  refine ⟨A * A' - B * B' * t ^ 2, K.sub_mem (K.mul_mem hA hA') (K.mul_mem (K.mul_mem hB hB') ht),
    A * B' + B * A', K.add_mem (K.mul_mem hA hB') (K.mul_mem hB hA'), ?_⟩
  push_cast
  linear_combination (B * B' * t ^ 2 : ℂ) * I_sq

theorem InSpan.pow {t : ℝ} (ht : t ^ 2 ∈ K) {z : ℂ} (h : InSpan K t z) (n : ℕ) : InSpan K t (z ^ n) := by
  induction n with
  | zero => exact ⟨1, K.one_mem, 0, K.zero_mem, by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul ht h

theorem inSpan_turn {t u : ℝ} (ht : t ^ 2 ∈ K) (h : ∃ k ∈ K, u = k * t) : InSpan K t (turn2 u) := by
  obtain ⟨k, hk, rfl⟩ := h
  have p : (1 : ℝ) + k ^ 2 * t ^ 2 ≠ 0 := by positivity
  have m : (1 + k ^ 2 * t ^ 2) ∈ K := K.add_mem K.one_mem (K.mul_mem (K.pow_mem hk 2) ht)
  refine ⟨(1 - k ^ 2 * t ^ 2) / (1 + k ^ 2 * t ^ 2),
    K.div_mem (K.sub_mem K.one_mem (K.mul_mem (K.pow_mem hk 2) ht)) m, 2 * k / (1 + k ^ 2 * t ^ 2),
    K.div_mem (K.mul_mem (by exact_mod_cast natCast_mem K 2) hk) m, ?_⟩
  have p' : (1 : ℂ) + k ^ 2 * t ^ 2 ≠ 0 := by exact_mod_cast p
  have q := den_ne (k * t)
  unfold turn2
  rw [div_eq_iff q]
  push_cast
  field_simp
  linear_combination (2 * (k * t) ^ 2 : ℂ) * I_sq

/-- A root of unity of 2-power order in `K(i t)` is `±1`, unless `t` is in `K`. -/
theorem root_real {t : ℝ} (ht : t ^ 2 ∈ K) {z : ℂ} (hz : InSpan K t z) {n : ℕ} (h : z ^ 2 ^ n = 1) :
    z ^ 2 = 1 ∨ t ∈ K := by
  induction n with
  | zero => left; rw [pow_zero, pow_one] at h; rw [h]; ring
  | succ n ih =>
    have : (z ^ 2 ^ n) ^ 2 = 1 := by rw [← pow_mul, ← pow_succ]; exact h
    rcases sq1.1 this with i | i
    · exact ih i
    · cases n with
      | zero => left; rw [pow_zero, pow_one] at i; rw [i]; ring
      | succ m =>
        right
        rw [pow_succ, pow_mul] at i
        obtain ⟨A, hA, B, hB, e⟩ := hz.pow ht (2 ^ m)
        rw [e] at i
        have r := congrArg re i
        have j := congrArg im i
        simp [pow_two] at r j
        have j : A * (B * t) = 0 := by linarith
        rcases mul_eq_zero.1 j with a | a
        · rw [a] at r
          have b0 : B ≠ 0 := by rintro rfl; norm_num at r
          have : (B * t) ^ 2 = 1 := by linarith
          rcases sq1.1 this with u | u
          · have : t = B⁻¹ := by field_simp; linarith
            rw [this]; exact K.inv_mem hB
          · have : t = -B⁻¹ := by field_simp; linarith
            rw [this]; exact K.neg_mem (K.inv_mem hB)
        · rw [a] at r; nlinarith

open Classical in
/-- **018, the splitting theorem without geometry.**  `d e > 0` in the real field `K`, `s e` a square root of `d e`,
and the product of all `turn2 (s e)` is `1` or `-1`.  Then the product within every class is `1` or `-1`. -/
theorem class_sign (hd : ∀ e, d e ∈ K) (h0 : ∀ e, 0 < d e) (hs : ∀ e, s e ^ 2 = d e) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) (h : ∏ e, turn2 (s e) = ε) (b : ι) :
    ∏ e with SameClass K (d e) (d b), turn2 (s e) = 1 ∨
      ∏ e with SameClass K (d e) (d b), turn2 (s e) = -1 := by
  let P : ι → ℂ := fun b => ∏ e with SameClass K (d e) (d b), turn2 (s e)
  have ms : ∀ e, s e ^ 2 ∈ K := fun e => by rw [hs]; exact hd e
  -- all classes but the one of the squares
  have A : ∀ b, P b ^ 2 = 1 ∨ s b ∈ K := fun b => by
    obtain ⟨n, hn⟩ := class_pow_two hd h0 hs hε h b
    refine root_real (ms b) (z := P b) ?_ hn
    refine Finset.prod_induction _ (InSpan K (s b)) (fun _ _ => InSpan.mul (ms b))
      ⟨1, K.one_mem, 0, K.zero_mem, by simp⟩ fun e he => ?_
    obtain ⟨k, hK, hk, hh⟩ := (Finset.mem_filter.1 he).2
    refine inSpan_turn (ms b) ?_
    have : s e ^ 2 = (k * s b) ^ 2 := by rw [mul_pow, hs, hs, hh]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with i | i
    · exact ⟨k, hK, i⟩
    · exact ⟨-k, K.neg_mem hK, by rw [i]; ring⟩
  suffices P b ^ 2 = 1 from sq1.1 this
  rcases A b with i | hb
  · exact i
  · -- the class of the squares: the rest of the product has square 1
    let R : Setoid ι := ⟨fun e f => SameClass K (d e) (d f), fun _ => .refl _, .symm, .trans⟩
    have part := Finset.prod_partition (s := (Finset.univ : Finset ι)) (f := fun e => turn2 (s e)) R
    have fib : ∀ c : ι, ∏ y with (⟦y⟧ : Quotient R) = ⟦c⟧, turn2 (s y) = P c := fun c =>
      Finset.prod_congr (Finset.filter_congr fun y _ => by rw [Quotient.eq]; rfl) fun _ _ => rfl
    have mem : (⟦b⟧ : Quotient R) ∈ (Finset.univ : Finset ι).image (Quotient.mk R) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [h, ← Finset.mul_prod_erase _ _ mem] at part
    have rest : (∏ q ∈ ((Finset.univ : Finset ι).image (Quotient.mk R)).erase ⟦b⟧,
        ∏ y with (⟦y⟧ : Quotient R) = q, turn2 (s y)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_eq_one fun q hq => ?_
      obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hq
      rw [fib]
      refine (A c).resolve_right fun hc => hne (Quotient.sound ?_)
      have nz : ∀ e, s e ≠ 0 := fun e h => by have := h0 e; rw [← hs, h] at this; simp at this
      change SameClass K (d c) (d b)
      exact ⟨s c / s b, K.div_mem hc hb, div_ne_zero (nz c) (nz b), by
        rw [← hs, ← hs]; have := nz b; field_simp⟩
    rw [fib] at part
    have := congrArg (· ^ 2) part
    simp only [mul_pow, rest, mul_one] at this
    rw [← this]
    rcases hε with rfl | rfl <;> ring

theorem turn2_ne (t : ℝ) (ht : t ≠ 0) : turn2 t ≠ 1 ∧ turn2 t ≠ -1 := by
  have q := den_ne t
  constructor <;> intro h <;> unfold turn2 at h <;> rw [div_eq_iff q] at h
  · have := congrArg im h; simp at this; apply ht; linarith
  · have := congrArg re h; simp at this; norm_num at this

/-- Two phases whose product is `±1` have equal or reciprocal squares of tangents. -/
theorem turn2_pair {t u : ℝ} (h : turn2 t * turn2 u = 1 ∨ turn2 t * turn2 u = -1) :
    t ^ 2 = u ^ 2 ∨ t ^ 2 * u ^ 2 = 1 := by
  have q := den_ne t
  have r := den_ne u
  unfold turn2 at h
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero q r), div_eq_iff (mul_ne_zero q r)] at h
  rcases h with h | h
  · left
    have := congrArg im h
    simp at this
    have : t = -u := by linarith
    rw [this]; ring
  · right
    have := congrArg re h
    simp at this
    have : t * u = 1 := by linarith
    rw [← mul_pow, this, one_pow]

end Partial
