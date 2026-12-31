import AlmostAllContacts.Statement
import SevenFrames.Frames

/-!
# Families of bases, tables of slots, and inner products

A table `t` belongs to a family of `n` disjoint bases if `t i j < 3` is the slot in base `i` of the contact with base `j`, and
`t i j = 3` if there is no contact (`Fam`, `Real`).  `World` lists what is used of the inner products `G x y` of the unit vectors
of the rays `x`, `y` (ray `3 i + a` is the ray in slot `a` of base `i`).
-/

open scoped InnerProductSpace
open TriangleRules
open BowTies (sym0 inner_coord)
open scoped Matrix
open SevenFrames

namespace AlmostAllContacts

/-- `n` disjoint bases without an external triangle, with the table `t` of the contacts. -/
structure Fam (n : ℕ) (B : ℕ → Fin 3 → E) (t : ℕ → ℕ → ℕ) : Prop where
  base : ∀ i, i < n → IsBase (B i)
  apart : ∀ i j, i < n → j < n → i ≠ j → Apart (B i) (B j)
  nomix : ∀ i j k, i < n → j < n → k < n → i ≠ j → i ≠ k → j ≠ k → ∀ a b c,
    ¬(⟪B i a, B j b⟫_ℝ = 0 ∧ ⟪B i a, B k c⟫_ℝ = 0 ∧ ⟪B j b, B k c⟫_ℝ = 0)
  con : ∀ i j, i < n → j < n → i ≠ j → ∀ a b : Fin 3, ⟪B i a, B j b⟫_ℝ = 0 ↔ t i j = a.val ∧ t j i = b.val
  le : ∀ i j, i < n → j < n → i ≠ j → t i j ≤ 3
  mis : ∀ i j, i < n → j < n → i ≠ j → t i j = 3 → t j i = 3

/-- `t` is the table of some family of `n` disjoint bases without an external triangle. -/
def Real' (n : ℕ) (t : ℕ → ℕ → ℕ) : Prop := ∃ B, Fam n B t

/-- What is used of the inner products. -/
structure World (n : ℕ) (G : ℕ → ℕ → ℝ) (t : ℕ → ℕ → ℕ) : Prop where
  symm : ∀ x y, G x y = G y x
  one : ∀ i a b, i < n → a < 3 → b < 3 → G (ry i a) (ry i b) = if a = b then 1 else 0
  /-- equation (1) of 057e -/
  par : ∀ x y j, x < 3 * n → y < 3 * n → j < n →
    G x (ry j 0) * G (ry j 0) y + G x (ry j 1) * G (ry j 1) y + G x (ry j 2) * G (ry j 2) y = G x y
  /-- an entry is its complementary minor -/
  cof : ∀ x y, x < 3 * n → y < 3 * n → bs x ≠ bs y →
    G x y = G (rot x) (rot y) * G (rot (rot x)) (rot (rot y)) - G (rot x) (rot (rot y)) * G (rot (rot x)) (rot y)
  zero : ∀ i j a b, i < n → j < n → i ≠ j → a < 3 → b < 3 → (G (ry i a) (ry j b) = 0 ↔ t i j = a ∧ t j i = b)
  small : ∀ x y, x < 3 * n → y < 3 * n → bs x ≠ bs y → |G x y| < 1
  tri : ∀ i j k, i < n → j < n → k < n → i ≠ j → i ≠ k → j ≠ k → t i j < 3 → t i k < 3 → t j k < 3 →
    ¬(t i j = t i k ∧ t j i = t j k)
  quad : ∀ i j k l, i < n → j < n → k < n → l < n → i ≠ j → j ≠ k → k ≠ l → l ≠ i → i ≠ k → j ≠ l →
    t i j < 3 → t j k < 3 → t k l < 3 → t l i < 3 → ¬(t i j = t i l ∧ t j i = t j k ∧ t k j = t k l ∧ t l k = t l i)

variable {n : ℕ} {t : ℕ → ℕ → ℕ}

/-- In contact: the two listed rays are orthogonal. -/
lemma Fam.orth {B : ℕ → Fin 3 → E} (h : Fam n B t) {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (h3 : t i j < 3) :
    ⟪B i (f3 (t i j)), B j (f3 (t j i))⟫_ℝ = 0 := by
  have h4 : t j i < 3 := by
    have := h.le j i hj hi hij.symm
    rcases Nat.lt_or_ge (t j i) 3 with h5 | h5
    · exact h5
    · have := h.mis j i hj hi hij.symm (by omega); omega
  exact (h.con i j hi hj hij _ _).2 ⟨((f3_eq h3 (f3 (t i j))).2 rfl).symm, ((f3_eq h4 (f3 (t j i))).2 rfl).symm⟩

/-- **A family gives a world.** -/
theorem world_of_real (hR : Real' n t) : ∃ G, World n G t := by
  classical
  obtain ⟨B, h⟩ := hR
  have hM : ∀ i, ∃ M : M3, Frame M ∧ (i < n → ∀ a, ∃ c : ℝ, c ≠ 0 ∧ ∀ k, M a k = c * B i a k) := by
    intro i
    by_cases hi : i < n
    · obtain ⟨M, h1, h2, -⟩ := frame_exists (h.base i hi) (Equiv.refl _) (fun _ => True) (fun _ _ _ _ => Or.inl trivial)
      exact ⟨M, h1, fun _ => h2⟩
    · exact ⟨1, ⟨by simp, by simp⟩, fun h => absurd h hi⟩
  choose M hF hrow using hM
  have hin : ∀ i j a b, i < n → j < n → ∃ c d : ℝ, c ≠ 0 ∧ d ≠ 0 ∧ (∀ k, M i a k = c * B i a k) ∧ (∀ k, M j b k = d * B j b k) ∧
      (M i * (M j)ᵀ) a b = c * d * ⟪B i a, B j b⟫_ℝ := by
    intro i j a b hi hj
    obtain ⟨c, hc, hck⟩ := hrow i hi a
    obtain ⟨d, hd, hdk⟩ := hrow j hj b
    refine ⟨c, d, hc, hd, hck, hdk, ?_⟩
    rw [mul_tr, inner_coord]; simp only [dt, hck, hdk]; ring
  have hperp : ∀ i j a b, i < n → j < n → ((M i * (M j)ᵀ) a b = 0 ↔ ⟪B i a, B j b⟫_ℝ = 0) := by
    intro i j a b hi hj
    obtain ⟨c, d, hc, hd, -, -, e⟩ := hin i j a b hi hj
    rw [e, mul_eq_zero]
    exact ⟨fun h => h.resolve_left (mul_ne_zero hc hd), Or.inr⟩
  refine ⟨gram M, ?_⟩
  constructor
  · exact gram_symm M
  · exact fun i a b _ ha hb => gram_one hF i a b ha hb
  · exact fun x y j _ _ _ => gram_par hF x y j
  · exact fun x y _ _ _ => gram_cof hF x y
  · intro i j a b hi hj hij ha hb
    rw [gram_ry M ha hb, hperp _ _ _ _ hi hj, h.con i j hi hj hij, (f3_eq ha _).2 rfl, (f3_eq hb _).2 rfl]
  · intro x y hx hy hxy
    have hx' : bs x < n := by rw [bs_eq]; omega
    have hy' : bs y < n := by rw [bs_eq]; omega
    unfold gram
    generalize f3 (st x) = a
    generalize f3 (st y) = b
    generalize bs x = i at *
    generalize bs y = j at *
    obtain ⟨c, d, hc, hd, hck, hdk, -⟩ := hin i j a b hx' hy'
    have u : ∀ i a, dt (M i a) (M i a) = 1 := fun i a => by rw [← mul_tr, (hF i).orth, Matrix.one_apply_eq]
    have hu := u i a
    have hv := u j b
    rw [mul_tr]
    by_contra hge
    rw [not_lt] at hge
    have hsq : 1 ≤ dt (M i a) (M j b) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (dt (M i a) (M j b))]
    set s := dt (M i a) (M j b) with hs
    simp only [dt] at hu hv hs
    -- the length of `u - s v`
    have h0 : (M i a 0 - s * M j b 0) ^ 2 + (M i a 1 - s * M j b 1) ^ 2 + (M i a 2 - s * M j b 2) ^ 2 = 1 - s ^ 2 := by
      linear_combination hu + s ^ 2 * hv + 2 * s * hs
    have e : ∀ k, M i a k = s * M j b k := by
      have h1 := sq_nonneg (M i a 0 - s * M j b 0)
      have h2 := sq_nonneg (M i a 1 - s * M j b 1)
      have h3 := sq_nonneg (M i a 2 - s * M j b 2)
      have z : ∀ r : ℝ, r ^ 2 ≤ 0 → r = 0 := fun r hr => pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm hr (sq_nonneg r))
      have a0 : M i a 0 = s * M j b 0 := sub_eq_zero.1 (z _ (by linarith))
      have a1 : M i a 1 = s * M j b 1 := sub_eq_zero.1 (z _ (by linarith))
      have a2 : M i a 2 = s * M j b 2 := sub_eq_zero.1 (z _ (by linarith))
      intro k
      fin_cases k
      · exact a0
      · exact a1
      · exact a2
    refine h.apart i j hx' hy' hxy a b ⟨s * d / c, ?_⟩
    ext k
    have h5 := e k
    rw [hck, hdk] at h5
    rw [PiLp.smul_apply, smul_eq_mul]
    field_simp
    linarith
  · intro i j k hi hj hk hij hik hjk h1 h2 h3
    rintro ⟨e1, e2⟩
    have a1 := h.orth hi hj hij h1
    have a2 := h.orth hi hk hik h2
    have a3 := h.orth hj hk hjk h3
    rw [← e1] at a2
    rw [← e2] at a3
    have e3 := no_two_repetitions (h.base i hi) (h.base j hj) (h.base k hk) (h.apart i k hi hk hik) (h.apart j k hj hk hjk) a1 a2 a3
    rw [← e3] at a3
    exact h.nomix i j k hi hj hk hij hik hjk _ _ _ ⟨a1, a2, a3⟩
  · intro i j k l hi hj hk hl hij hjk hkl hli hik hjl h1 h2 h3 h4
    rintro ⟨e1, e2, e3, e4⟩
    have a1 := h.orth hi hj hij h1
    have a2 := h.orth hj hk hjk h2
    have a3 := h.orth hk hl hkl h3
    have a4 := h.orth hl hi hli h4
    rw [← e2] at a2
    rw [← e3] at a3
    rw [← e1, ← e4] at a4
    exact no_square (h.base i hi) (h.base j hj) (h.base k hk) (h.base l hl) (h.apart i k hi hk hik) (h.apart j l hj hl hjl) a1 a2 a3 a4

/-! ### Another order of the bases and of the rays -/

/-- The slot `a` after the change of the rays by `π`; `3` stays. -/
def ps (π : Equiv.Perm (Fin 3)) (a : ℕ) : ℕ := if a < 3 then (π.symm (f3 a)).val else 3

/-- The table for the bases `σ 0, σ 1, …` with the rays of base `i` in the order `τ i`. -/
def rel (σ : ℕ → ℕ) (τ : ℕ → Equiv.Perm (Fin 3)) (t : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ := ps (τ i) (t (σ i) (σ j))

theorem Real'.rel (h : Real' n t) {m : ℕ} (σ : ℕ → ℕ) (τ : ℕ → Equiv.Perm (Fin 3)) (h1 : ∀ i, i < m → σ i < n)
    (h2 : ∀ i j, i < m → j < m → σ i = σ j → i = j) : Real' m (rel σ τ t) := by
  obtain ⟨B, h⟩ := h
  have ne : ∀ {i j}, i < m → j < m → i ≠ j → σ i ≠ σ j := fun hi hj hij e => hij (h2 _ _ hi hj e)
  have key : ∀ (π : Equiv.Perm (Fin 3)) (a : ℕ) (b : Fin 3), a ≤ 3 → (a = (π b).val ↔ ps π a = b.val) := by
    intro π a b ha
    unfold ps
    by_cases h3 : a < 3
    · rw [ite_eq_left h3, ← Fin.ext_iff, Equiv.symm_apply_eq, eq_comm, f3_eq h3, eq_comm]
    · rw [ite_eq_right h3]; have := (π b).isLt; have := b.isLt; omega
  refine ⟨fun i a => B (σ i) (τ i a), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hb := h.base _ (h1 i hi)
    exact ⟨fun a => hb.ne_zero _, fun a b hab => hb.orth _ _ fun e => hab ((τ i).injective e)⟩
  · exact fun i j hi hj hij a b => h.apart _ _ (h1 i hi) (h1 j hj) (ne hi hj hij) _ _
  · exact fun i j k hi hj hk hij hik hjk a b c =>
      h.nomix _ _ _ (h1 i hi) (h1 j hj) (h1 k hk) (ne hi hj hij) (ne hi hk hik) (ne hj hk hjk) _ _ _
  · intro i j hi hj hij a b
    rw [h.con _ _ (h1 i hi) (h1 j hj) (ne hi hj hij), key _ _ _ (h.le _ _ (h1 i hi) (h1 j hj) (ne hi hj hij)),
      key _ _ _ (h.le _ _ (h1 j hj) (h1 i hi) (ne hj hi hij.symm))]
    rfl
  · intro i j _ _ _
    show ps _ _ ≤ 3
    unfold ps; split
    · have := ((τ i).symm (f3 (t (σ i) (σ j)))).isLt; omega
    · exact le_rfl
  · intro i j hi hj hij e
    have h3 : ∀ π a, ps π a = 3 ↔ ¬a < 3 := by
      intro π a; unfold ps; split
      · rename_i h; have := (π.symm (f3 a)).isLt; simp only [h, not_true_eq_false, iff_false]; omega
      · rename_i h; simp [h]
    have e1 := (h3 _ _).1 e
    have := h.le _ _ (h1 i hi) (h1 j hj) (ne hi hj hij)
    have e2 := h.mis _ _ (h1 i hi) (h1 j hj) (ne hi hj hij) (by omega)
    exact (h3 _ _).2 (by omega)

/-! ### From bases to a table -/

open TwoMoreLines (DisjointBases)

/-- Every family of disjoint bases has a table, with `3` exactly for the pairs without contact. -/
theorem real_of_bases {k : ℕ} (e : Fin k → Fin 3 → E) (he : DisjointBases e) :
    ∃ t, Real' k t ∧ (∀ i j : Fin k, i ≠ j → (t i j = 3 ↔ ¬Contact e i j)) ∧
      ∀ i j : Fin k, i ≠ j → ∀ a b : Fin 3, ⟪e i a, e j b⟫_ℝ = 0 ↔ t i j = a.val ∧ t j i = b.val := by
  classical
  have hb : ∀ i, IsBase (e i) := fun i => ⟨he.ne_zero i, he.base i⟩
  have hap : ∀ i j, i ≠ j → Apart (e i) (e j) := by
    intro i j hij a b ⟨r, hr⟩
    exact he.disjoint j i hij.symm b a r hr
  have hs : ∀ i j : Fin k, ∃ s : ℕ, s ≤ 3 ∧ (s = 3 ↔ ¬Contact e i j) ∧ (∀ a : Fin 3, s = a.val → ∃ b, ⟪e i a, e j b⟫_ℝ = 0) := by
    intro i j
    by_cases h : Contact e i j
    · obtain ⟨a, b, h1⟩ := h
      refine ⟨a.val, by omega, ⟨fun h => by omega, fun h => absurd ⟨a, b, h1⟩ h⟩, fun a' ha => ?_⟩
      rw [← Fin.ext ha]; exact ⟨b, h1⟩
    · exact ⟨3, le_rfl, by simp [h], fun a ha => by omega⟩
  choose s hs1 hs2 hs3 using hs
  have csymm : ∀ i j, Contact e i j ↔ Contact e j i := fun i j =>
    ⟨fun ⟨a, b, h⟩ => ⟨b, a, sym0 h⟩, fun ⟨a, b, h⟩ => ⟨b, a, sym0 h⟩⟩
  have hcon : ∀ i j, i ≠ j → ∀ a b : Fin 3, ⟪e i a, e j b⟫_ℝ = 0 ↔ s i j = a.val ∧ s j i = b.val := by
    intro i j hij a b
    constructor
    · intro h
      have hc : Contact e i j := ⟨a, b, h⟩
      have l1 : s i j < 3 := by have := hs1 i j; have := mt (hs2 i j).1 (not_not.2 hc); omega
      have l2 : s j i < 3 := by have := hs1 j i; have := mt (hs2 j i).1 (not_not.2 ((csymm _ _).1 hc)); omega
      obtain ⟨b', h1⟩ := hs3 i j ⟨_, l1⟩ rfl
      obtain ⟨a', h2⟩ := hs3 j i ⟨_, l2⟩ rfl
      have h3 := contact_unique (hb i) (hb j) (hap i j hij) h h1
      have h4 := contact_unique (hb i) (hb j) (hap i j hij) h (sym0 h2)
      exact ⟨by rw [h3.1], by rw [h4.2]⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨b', h3⟩ := hs3 i j a h1
      obtain ⟨a', h4⟩ := hs3 j i b h2
      have h5 := contact_unique (hb i) (hb j) (hap i j hij) h3 (sym0 h4)
      rw [← h5.2]; exact h3
  let g : ℕ → Option (Fin k) := fun i => if h : i < k then some ⟨i, h⟩ else none
  let B : ℕ → Fin 3 → E := fun i => if h : i < k then e ⟨i, h⟩ else fun _ => 0
  let t : ℕ → ℕ → ℕ := fun i j => if h : i < k ∧ j < k then s ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  have hB : ∀ i (h : i < k), B i = e ⟨i, h⟩ := fun i h => by simp only [B, h, dite_true]
  have ht : ∀ i j (hi : i < k) (hj : j < k), t i j = s ⟨i, hi⟩ ⟨j, hj⟩ := fun i j hi hj => by simp only [t, hi, hj, and_self, dite_true]
  have ne : ∀ {i j : ℕ} (hi : i < k) (hj : j < k), i ≠ j → (⟨i, hi⟩ : Fin k) ≠ ⟨j, hj⟩ := fun _ _ h e => h (congrArg Fin.val e)
  refine ⟨t, ⟨B, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi; rw [hB i hi]; exact hb _
  · intro i j hi hj hij; rw [hB i hi, hB j hj]; exact hap _ _ (ne hi hj hij)
  · intro i j l hi hj hl hij hil hjl a b c
    rw [hB i hi, hB j hj, hB l hl]
    exact he.noTriangle _ _ _ (ne hi hj hij) (ne hi hl hil) (ne hj hl hjl) a b c
  · intro i j hi hj hij a b
    rw [hB i hi, hB j hj, ht i j hi hj, ht j i hj hi]; exact hcon _ _ (ne hi hj hij) a b
  · intro i j hi hj _; rw [ht i j hi hj]; exact hs1 _ _
  · intro i j hi hj _; rw [ht i j hi hj, ht j i hj hi, hs2, hs2, csymm]; exact id
  · intro i j _; rw [ht i j i.2 j.2]; exact hs2 _ _
  · intro i j hij a b; rw [ht i j i.2 j.2, ht j i j.2 i.2]; exact hcon i j hij a b

end AlmostAllContacts
