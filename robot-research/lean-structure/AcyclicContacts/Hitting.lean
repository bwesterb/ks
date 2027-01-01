import AcyclicContacts.Capacity

/-! # The bound (1) for a smallest hitting set (056bp46, section 1) -/

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies BalancedCuts

namespace AcyclicContacts

variable {V : Type} {x : V → E} {a b : V} {X Y F : Finset (Finset V)} {P Q : Finset V}

/-- Two nonempty classes of bases with marks `a ≠ b`: fewer witnesses than bases. -/
theorem across_classes (hx : IsRays x) (ab : a ≠ b) (hX : ∀ P ∈ X, IsBasis x P ∧ a ∈ P) (hY : ∀ Q ∈ Y, IsBasis x Q ∧ b ∈ Q) (nX : X.Nonempty) (nY : Y.Nonempty) : (across x X Y).card + 1 ≤ X.card + Y.card := by
  have r := Finset.card_pos.2 nX; have s := Finset.card_pos.2 nY
  by_cases o : Orth x a b
  · have : (across x X Y).card ≤ 1 := Finset.card_le_one.2 fun p hp q hq => by
      have k : ∀ p ∈ across x X Y, p = (a, b) := fun p hp => by
        obtain ⟨P, hP, Q, hQ, d, h1, h2, o'⟩ := mem_across.1 hp
        obtain ⟨e1, e2⟩ := one_contact hx (hX P hP).1 (hY Q hQ).1 d h1 h2 (hX P hP).2 (hY Q hQ).2 o' o
        exact Prod.ext e1 e2
      rw [k p hp, k q hq]
    omega
  · have h : TwoStars x a b X Y := ⟨hx, ab, o, hX, hY⟩
    have lA := Finset.card_filter_le X fun P => ∃ h ∈ P, Orth x h b
    have lB := Finset.card_filter_le Y fun P => ∃ h ∈ P, Orth x h a
    obtain ⟨e1, e2, -, c⟩ := capacities V x a b X Y h (X.card - (exceptional x b X).card) (Y.card - (exceptional x a Y).card) _ _ rfl rfl (Nat.sub_add_cancel lA) (Nat.sub_add_cancel lB)
    have lA : (exceptional x b X).card ≤ X.card := lA
    have lB : (exceptional x a Y).card ≤ Y.card := lB
    generalize (exceptional x b X).card = e at *; generalize (exceptional x a Y).card = e' at *
    unfold cap at c
    obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    all_goals obtain rfl | rfl : e' = 0 ∨ e' = 1 := by omega
    all_goals omega

theorem card_witnesses (hx : IsRays x) : (across x F F).card = 2 * (witnesses x F).card := by
  rw [Finset.card_eq_sum_card_image (fun e : V × V => s(e.1, e.2)), witnesses, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨⟨u, v⟩, h, rfl⟩ := Finset.mem_image.1 hw
  obtain ⟨P, hP, Q, hQ, d, h1, h2, o⟩ := mem_across.1 h
  have uv : u ≠ v := hx.ne_of_orth o
  rw [Finset.card_eq_two]
  refine ⟨(u, v), (v, u), fun e => uv (congrArg Prod.fst e), ?_⟩
  ext ⟨p, q⟩
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
  constructor
  · exact fun k => k.2
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨mem_across.2 ⟨Q, hQ, P, hP, d.symm, h2, h1, orth_symm o⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- **(1).** -/
theorem hitting_bound : HittingBound := by
  intro V x F C hx hF hC min
  by_cases em : F = ∅
  · have : C.card = 0 := Nat.le_zero.1 (min ∅ (by simp [Hits, em]))
    simp [this, em, witnesses, across]
  obtain ⟨P0, h0⟩ := Finset.nonempty_iff_ne_empty.2 em
  haveI : Nonempty V := ⟨(hC P0 h0).choose⟩
  choose! m m1 m2 using hC
  let cl : V → Finset (Finset V) := fun a => F.filter fun P => m P = a
  have ne : ∀ a ∈ C, (cl a).Nonempty := fun a ha => by
    by_contra k
    have k : ∀ P ∈ F, m P ≠ a := fun P hP e => k ⟨P, Finset.mem_filter.2 ⟨hP, e⟩⟩
    have := min (C.erase a) fun P hP => ⟨m P, Finset.mem_erase.2 ⟨k P hP, m1 P hP⟩, m2 P hP⟩
    rw [Finset.card_erase_of_mem ha] at this
    have := Finset.card_pos.2 ⟨a, ha⟩; omega
  have good : ∀ a, ∀ P ∈ cl a, IsBasis x P ∧ a ∈ P := fun a P hP => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hP; exact ⟨hF P h1, h2 ▸ m2 P h1⟩
  have T : ∑ a ∈ C, (cl a).card = F.card := (Finset.card_eq_sum_card_fiberwise fun P hP => m1 P hP).symm
  have sub : across x F F ⊆ C.biUnion fun a => (C.erase a).biUnion fun b => across x (cl a) (cl b) := fun e he => by
    obtain ⟨P, hP, Q, hQ, d, h1, h2, o⟩ := mem_across.1 he
    have n : m Q ≠ m P := fun k => Finset.disjoint_left.1 d (m2 P hP) (k ▸ m2 Q hQ)
    exact Finset.mem_biUnion.2 ⟨m P, m1 P hP, Finset.mem_biUnion.2 ⟨m Q, Finset.mem_erase.2 ⟨n, m1 Q hQ⟩, mem_across.2 ⟨P, Finset.mem_filter.2 ⟨hP, rfl⟩, Q, Finset.mem_filter.2 ⟨hQ, rfl⟩, d, h1, h2, o⟩⟩⟩
  have c0 : 0 < C.card := Finset.card_pos.2 ⟨_, m1 P0 h0⟩
  have one : ∀ a ∈ C, ∑ b ∈ C.erase a, ((across x (cl a) (cl b)).card + 1) + (cl a).card ≤ (C.card - 1) * (cl a).card + F.card := fun a ha => by
    have : ∑ b ∈ C.erase a, ((across x (cl a) (cl b)).card + 1) ≤ ∑ b ∈ C.erase a, ((cl a).card + (cl b).card) := Finset.sum_le_sum fun b hb => by
      obtain ⟨n, hb⟩ := Finset.mem_erase.1 hb
      exact across_classes hx n.symm (good a) (good b) (ne a ha) (ne b hb)
    rw [Finset.sum_add_distrib (g := fun b => (cl b).card), Finset.sum_const, Finset.card_erase_of_mem ha, smul_eq_mul] at this
    have e := Finset.sum_erase_add C (fun b => (cl b).card) ha
    rw [T] at e
    omega
  have all := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, T, Finset.sum_const, smul_eq_mul] at all
  have b1 : (across x F F).card ≤ ∑ a ∈ C, ∑ b ∈ C.erase a, (across x (cl a) (cl b)).card :=
    (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => Finset.card_biUnion_le))
  have b2 : ∑ a ∈ C, ∑ b ∈ C.erase a, ((across x (cl a) (cl b)).card + 1) = ∑ a ∈ C, ∑ b ∈ C.erase a, (across x (cl a) (cl b)).card + C.card * (C.card - 1) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl fun a ha => Finset.card_erase_of_mem ha, Finset.sum_const, smul_eq_mul]
  rw [b2] at all
  rw [card_witnesses hx] at b1
  have ch : C.card.choose 2 * 2 = C.card * (C.card - 1) := by rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
  obtain ⟨t, ht⟩ : ∃ t, C.card = t + 1 := ⟨C.card - 1, by omega⟩
  rw [ht] at all ch ⊢
  simp only [Nat.add_sub_cancel] at *
  nlinarith

end AcyclicContacts
