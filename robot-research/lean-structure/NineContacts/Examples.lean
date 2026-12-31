import NineContacts.Main

/-!
# 056bp30, section 4: 31 and 32 are attained

The 24 rays of pattern B of 056bp29 in the metric (2, 2, 1), and (0,1,-1), (1,-1,-2), (3,1,2), (1,3,-2).  Eight bases are those of the pattern.  `first`: the ninth base has the rays 24, 25, 26: `E = J = 31`.
`second`: the rays 25, 7, 27, where 7 = (1,0,1) is an old ray: `J = 32`.
-/

open scoped InnerProductSpace
open TriangleRules Finset SevenAndThree StrongLinks

namespace NineContacts.Examples

/-- The four further rays. -/
def more : Fin 4 → Fin 3 → ℤ := ![![0, 1, -1], ![1, -1, -2], ![3, 1, 2], ![1, 3, -2]]

/-- The coordinates of the 28 rays. -/
def co (n : Fin 28) : Fin 3 → ℤ := if h : n.val < 24 then coord 1 ⟨n.val, h⟩ else more ⟨n.val - 24, by omega⟩

def dt (p q : Fin 3 → ℤ) : ℤ := 2 * p 0 * q 0 + 2 * p 1 * q 1 + p 2 * q 2

noncomputable def vec (n : Fin 28) : E := !₂[√2 * co n 0, √2 * co n 1, (co n 2 : ℝ)]

theorem inner_vec (n k : Fin 28) : ⟪vec n, vec k⟫_ℝ = (dt (co n) (co k) : ℤ) := by
  have s : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [vec, PiLp.inner_apply, Fin.sum_univ_three, dt]
  simp
  linear_combination (co n 0 * co k 0 + co n 1 * co k 1 : ℝ) * s

theorem zero_iff (n k : Fin 28) : ⟪vec n, vec k⟫_ℝ = 0 ↔ dt (co n) (co k) = 0 := by rw [inner_vec]; exact Int.cast_eq_zero

theorem self_ne : ∀ n, dt (co n) (co n) ≠ 0 := by decide +kernel
theorem lines : ∀ n k, n ≠ k → dt (co n) (co k) * dt (co n) (co k) ≠ dt (co n) (co n) * dt (co k) (co k) := by decide +kernel

theorem rays : RealRays vec := by
  refine ⟨fun n z => self_ne n ((zero_iff n n).1 (by rw [z, inner_zero_left])), fun n k nk r e => lines n k nk ?_⟩
  have h1 := inner_vec n k; have h2 := inner_vec k k; have h0 := inner_vec n n
  rw [e, real_inner_smul_right, h0] at h1
  rw [e, real_inner_smul_left, real_inner_smul_right, h0] at h2
  have : ((dt (co n) (co k) * dt (co n) (co k) : ℤ) : ℝ) = ((dt (co n) (co n) * dt (co k) (co k) : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_mul, ← h1, ← h2]; ring
  exact_mod_cast this

/-- The nine bases, with the ninth base `f`. -/
def nine (f : Fin 3 → Fin 28) (i : Fin 9) (a : Fin 3) : Fin 28 := if i.val < 8 then ⟨3 * i.val + a.val, by omega⟩ else f a

def first : Fin 9 → Fin 3 → Fin 28 := nine ![24, 25, 26]
def second : Fin 9 → Fin 3 → Fin 28 := nine ![25, 7, 27]

theorem bases_of {e : Fin 9 → Fin 3 → Fin 28} (h1 : ∀ i a b, e i a = e i b → a = b) (h2 : ∀ i a b, a ≠ b → dt (co (e i a)) (co (e i b)) = 0) (h3 : ∀ i j, i ≠ j → ∃ a, ∀ b, e j b ≠ e i a) : Bases vec e :=
  ⟨rays, fun i a b h => h1 i a b h, fun i a b ab => (zero_iff _ _).2 (h2 i a b ab), fun i j h => by
    by_contra ij
    obtain ⟨a, ha⟩ := h3 i j ij
    have : e i a ∈ setOf e j := by rw [← h]; exact mem_setOf.2 ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := mem_setOf.1 this
    exact ha b hb⟩

theorem first_bases : Bases vec first := bases_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem second_bases : Bases vec second := bases_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **`E = 31` is attained.** -/
theorem first_contacts : 31 ≤ (contacts vec first).card := by
  classical
  have own : ∀ i j a b, first i a = first j b → i = j ∧ a = b := by decide +kernel
  have c : (univ.filter fun p : (Fin 9 × Fin 3) × (Fin 9 × Fin 3) => p.1.1 < p.2.1 ∧ dt (co (first p.1.1 p.1.2)) (co (first p.2.1 p.2.2)) = 0).card = 31 := by decide +kernel
  rw [← c]
  refine card_le_card_of_injOn (fun p => s(first p.1.1 p.1.2, first p.2.1 p.2.2)) (fun p hp => ?_) fun p hp q hq h => ?_
  · obtain ⟨-, lt, z⟩ := mem_filter.1 (mem_coe.1 hp)
    exact mem_coe.2 (witness_of lt.ne (fun ⟨a, b, k⟩ => lt.ne (own _ _ _ _ k).1) ((zero_iff _ _).2 z))
  · have l1 := (mem_filter.1 (mem_coe.1 hp)).2.1; have l2 := (mem_filter.1 (mem_coe.1 hq)).2.1
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a := own _ _ _ _ h1; have b := own _ _ _ _ h2
      exact Prod.ext (Prod.ext a.1 a.2) (Prod.ext b.1 b.2)
    · have a := (own _ _ _ _ h1).1; have b := (own _ _ _ _ h2).1
      rw [a, b] at l1; exact absurd l1 l2.not_gt

/-- **`J = 32` is attained.** -/
theorem second_touching : 32 ≤ (touching vec second).card := by
  classical
  have c : (univ.filter fun p : Fin 9 × Fin 9 => p.1 < p.2 ∧ (∀ a b, second p.1 a ≠ second p.2 b) ∧ ∃ a b, dt (co (second p.1 a)) (co (second p.2 b)) = 0).card = 32 := by decide +kernel
  rw [← c]
  refine card_le_card fun p hp => ?_
  obtain ⟨-, lt, d, a, b, z⟩ := mem_filter.1 hp
  exact mem_touching.2 ⟨lt, fun m => m.elim (fun ⟨a, b, q⟩ => d a b q) fun m => m a b ((zero_iff _ _).2 z)⟩

/-- **056bp30, section 4.** -/
theorem attained : Attained := ⟨⟨_, vec, first, first_bases, first_contacts⟩, _, vec, second, second_bases, second_touching⟩

/-- With the hypotheses, the two values are exact. -/
theorem exact_values (H1 : EighthFour) (H2 : EightSearch) (H3 : NoTriangle) (H4 : NoFour) : (contacts vec first).card = 31 ∧ (touching vec second).card = 32 :=
  ⟨le_antisymm (maxNine H1 H2 H3 H4 _ _ _ first_bases).1 first_contacts, le_antisymm (maxNine H1 H2 H3 H4 _ _ _ second_bases).2 second_touching⟩

/-- **"At most 25 in any eight" is needed in `AtThirtyOne`**: in the first example the ninth base has three missing pairs (the other eight have 26 contacts). -/
theorem three_missing : 3 ≤ missingAt vec first 8 := by
  classical
  have c : (univ.filter fun p : Fin 9 × Fin 9 => (p.1 < p.2 ∧ ∀ a b, dt (co (first p.1 a)) (co (first p.2 b)) ≠ 0) ∧ (p.1 = 8 ∨ p.2 = 8)).card = 3 := by decide +kernel
  rw [← c, missing_around, around_card]
  refine card_le_card fun p hp => ?_
  obtain ⟨-, ⟨lt, h⟩, o⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨mem_marks.2 ⟨lt, Or.inr fun a b z => h a b ((zero_iff _ _).1 z)⟩, o⟩

end NineContacts.Examples
