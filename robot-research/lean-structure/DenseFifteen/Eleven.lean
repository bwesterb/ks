import DenseFifteen.Edges
import DenseFifteen.Checks

/-!
# Eleven bases with 15 centres, and 12 and 13 bases

A base with two centres is removed; ten bases with 13 centres remain, the bases of 046d.  The removed base contains two of the four private rays
`a, b, c, d` at a right angle; this is only possible for `c, d` at the root of `u³ = u + 1`.  There all right angles among the 18 rays are those in the
eleven bases, so no twelfth base has two centres with them; this gives 16 for 12 bases.  With 13 bases one with at most two centres is removed.
-/

open scoped InnerProductSpace

namespace DenseFifteen

open Classical TriangleRules SinksCandidates
open NoFourfold (Shared through)
open FlatBudget (Flat numShared mem_through shared_iff)
open FourLoose (home Mates tenBases no_three tenBases_mates one_parameter Rays am ray_rv form ray rv V3 Par)
open SharedOnce (nb mem_nb)

/-! ### 1. The right angles among `a, b, c, d` -/

/-- **Only `c` and `d` can be at a right angle**, and only for `u³ = u + 1`. -/
theorem only_cd {u : ℝ} (h1 : 1 < u) (h2 : u ^ 2 < 1 + u) {i j : Fin 17} (hi : 13 ≤ i.1) (hj : 13 ≤ j.1) (ij : i ≠ j) (o : form u (ray u i) (ray u j) = 0) :
    u ^ 3 - u - 1 = 0 ∧ ((i = 15 ∧ j = 16) ∨ (i = 16 ∧ j = 15)) := by
  have V0 : 0 < 1 + u - u ^ 2 := by linarith
  have T0 : 0 < u ^ 2 - 1 := by nlinarith
  have w : 0 < u - 1 := by linarith
  have u0 : 0 < u := by linarith
  have ab : form u (ray u 13) (ray u 14) = (u ^ 2 - 1) + (1 + u - u ^ 2) * u := by simp only [form, ray]; simp
  have ac : form u (ray u 13) (ray u 15) = u ^ 4 * (u - 1) := by simp only [form, ray]; simp; ring
  have ad : form u (ray u 13) (ray u 16) = -((1 + u - u ^ 2) * (u - 1)) := by simp only [form, ray]; simp; ring
  have bc : form u (ray u 14) (ray u 15) = (1 + u - u ^ 2) * (u - 1) := by simp only [form, ray]; simp; ring
  have bd : form u (ray u 14) (ray u 16) = -((u - 1) * u ^ 2) := by simp only [form, ray]; simp; ring
  have cd : form u (ray u 15) (ray u 16) = (u ^ 2 - 1) * (u ^ 3 - u - 1) := by simp only [form, ray]; simp; ring
  have n1 : form u (ray u 13) (ray u 14) ≠ 0 := by rw [ab]; positivity
  have n2 : form u (ray u 13) (ray u 15) ≠ 0 := by rw [ac]; positivity
  have n3 : form u (ray u 13) (ray u 16) ≠ 0 := by rw [ad]; exact neg_ne_zero.2 (by positivity)
  have n4 : form u (ray u 14) (ray u 15) ≠ 0 := by rw [bc]; positivity
  have n5 : form u (ray u 14) (ray u 16) ≠ 0 := by rw [bd]; exact neg_ne_zero.2 (by positivity)
  have sy : ∀ i j, form u (ray u i) (ray u j) = form u (ray u j) (ray u i) := fun i j => by unfold form; ring
  have fin : form u (ray u 15) (ray u 16) = 0 → u ^ 3 - u - 1 = 0 := fun h => by
    rw [cd] at h; exact (mul_eq_zero.1 h).resolve_left T0.ne'
  have ci : i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  have cj : j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 := by omega
  rcases ci with rfl | rfl | rfl | rfl <;> rcases cj with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl ij
    | exact absurd o n1 | exact absurd o n2 | exact absurd o n3 | exact absurd o n4 | exact absurd o n5
    | exact absurd ((sy _ _).trans o) n1 | exact absurd ((sy _ _).trans o) n2 | exact absurd ((sy _ _).trans o) n3
    | exact absurd ((sy _ _).trans o) n4 | exact absurd ((sy _ _).trans o) n5
    | exact ⟨fin o, Or.inl ⟨rfl, rfl⟩⟩
    | exact ⟨fin ((sy _ _).trans o), Or.inr ⟨rfl, rfl⟩⟩

/-! ### 2. The right angles among the eighteen rays -/

lemma tog_ok : ((List.range 18).all fun i => (List.range 18).all fun j => Nat.beq i j || Nat.blt 2 (en dt0.P i j).natAbs ||
    elevens.any fun b => FourLoose.mem i [b.1, b.2.1, b.2.2] && FourLoose.mem j [b.1, b.2.1, b.2.2]) = true := by decide +kernel

/-- **A right angle among the eighteen rays is one in a base.** -/
theorem right {X : ℕ → E} {u : ℝ} {L : E ≃ₗ[ℝ] V3} (h : Act X u L) {i j : ℕ} (hi : i < 18) (hj : j < 18) (ij : i ≠ j) (o : ⟪X i, X j⟫_ℝ = 0) :
    ∃ b ∈ elevens, i ∈ [b.1, b.2.1, b.2.2] ∧ j ∈ [b.1, b.2.1, b.2.2] := by
  obtain ⟨nr, -, old⟩ := data ok0 h
  have k := List.all_eq_true.1 (List.all_eq_true.1 tog_ok i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  simp only [Bool.or_eq_true, Bool.and_eq_true, FourLoose.beqT, Nat.blt_eq, List.any_eq_true, FourLoose.mem_iff] at k
  rcases k with (k | k) | k
  · exact absurd k ij
  · exact absurd (((old i hi).orth (old j hj)).2 o) ((nr i (by omega) j (by omega)).ne k)
  · exact k

/-! ### 3. From the seventeen rays and one more to the setting -/

/-- **The setting** from eighteen different rays with the right angles of the eleven bases. -/
theorem act_of {z : Fin 18 → E} (z0 : ∀ i, z i ≠ 0) (zp : ∀ i j, i ≠ j → ∀ r : ℝ, z j ≠ r • z i) {u : ℝ} (h1 : 1 < u) (h2 : u ^ 2 < 1 + u) {L : E ≃ₗ[ℝ] V3}
    (hL : ∀ p q, ⟪p, q⟫_ℝ = form u (L p) (L q)) (par : ∀ i : Fin 17, Par (L (z i.castSucc)) (ray u i))
    (o : ∀ i j : Fin 17, Mates i j → ⟪z i.castSucc, z j.castSucc⟫_ℝ = 0) (cd : ⟪z 15, z 16⟫_ℝ = 0) (e15 : ⟪z 17, z 15⟫_ℝ = 0) (e16 : ⟪z 17, z 16⟫_ℝ = 0) :
    Act (fun i => z (Fin.ofNat 18 i)) u L := by
  have cs : ∀ i < 17, Fin.ofNat 18 i = (Fin.ofNat 17 i).castSucc := fun i hi => Fin.ext (by simp only [Fin.val_ofNat, Fin.val_castSucc]; omega)
  obtain ⟨c, c0, hc⟩ := par 15
  obtain ⟨d, d0, hd⟩ := par 16
  refine ⟨⟨fun i _ => z0 _, fun i hi j hj ij => zp _ _ fun e => ij ?_⟩, fun i hi j hb => ?_, h1, h2, hL, fun i hi => ?_, ?_, e15, e16, cd⟩
  · have := congrArg Fin.val e; simp only [Fin.val_ofNat] at this; omega
  · have hj : j < 17 := by
      by_contra c
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (am_lt i hi) (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))] at hb; simp at hb
    exact ⟨hj, by rw [cs i hi, cs j hj]; exact o _ _ (mates_am i hi j hj hb)⟩
  · have := par (Fin.ofNat 17 i)
    rw [ray_rv] at this
    rw [cs i hi]
    simpa [Nat.mod_eq_of_lt hi] using this
  · have k : form u (ray u 15) (ray u 16) = 0 := by
      have e := cd
      rw [hL, show (15 : Fin 18) = Fin.castSucc (15 : Fin 17) from rfl, show (16 : Fin 18) = Fin.castSucc (16 : Fin 17) from rfl] at e
      have hc' : L (z (Fin.castSucc (15 : Fin 17))) = c • ray u 15 := hc
      have hd' : L (z (Fin.castSucc (16 : Fin 17))) = d • ray u 16 := hd
      rw [hc', hd'] at e
      have : form u (c • ray u 15) (d • ray u 16) = c * d * form u (ray u 15) (ray u 16) := by
        simp only [form, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [this] at e
      exact (mul_eq_zero.1 e).resolve_left (mul_ne_zero c0 d0)
    exact (only_cd h1 h2 (by decide) (by decide) (by decide) k).1

variable {V : Type} [Fintype V] {x : V → E} {T S : Finset (Finset V)}

/-- **Eleven bases with 15 centres.** -/
theorem eleven_shape (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) (hS : S ⊆ T) (h : S.card = 11) (h15 : (inner T S).card = 15) :
    ∃ r : Fin 18 → V, Function.Injective r ∧ (∀ t, t ∈ S ↔ ∃ b ∈ elevenBases, triple r b = t) ∧ ∃ (u : ℝ) (L : E ≃ₗ[ℝ] V3), Act (fun i => x (r (Fin.ofNat 18 i))) u L := by
  obtain ⟨A, hA, a1, a2⟩ := step hx hT hF hS (k := 2) h (ten hx hT hF) (by omega)
  have q := erase_inner hx hT hF hS hA
  have a3 : (nb (GB V) S A).card = 2 := by omega
  have sub : S.erase A ⊆ T := (Finset.erase_subset A S).trans hS
  obtain ⟨B, Bi, BS, Ba⟩ := shape_ten hx hT hF sub (by rw [Finset.card_erase_of_mem hA, h]) (by omega)
  have BT : ∀ i, B i ∈ T := fun i => sub ((BS _).1 ⟨i, rfl⟩)
  have BA : ∀ i, B i ≠ A := fun i => (Finset.mem_erase.1 ((BS _).1 ⟨i, rfl⟩)).1
  obtain ⟨X, Xi, Xh, tr⟩ := active hT hF Bi BT Ba
  obtain ⟨u, h1, h2, L, hL, par⟩ := one_parameter (fun i => x (X i)) (fun _ => hx.ne_zero _) (fun i j ij => hx.not_parallel _ _ (Xi.ne ij)) fun b hb => by
    obtain ⟨k1, k2, k3⟩ := tenBases_mates b hb
    exact ⟨active_orth hT BT Xi Xh k1, active_orth hT BT Xi Xh k2, active_orth hT BT Xi Xh k3⟩
  have fo : ∀ i j : Fin 17, ⟪x (X i), x (X j)⟫_ℝ = 0 → form u (ray u i) (ray u j) = 0 := fun i j e => by
    obtain ⟨c, c0, hc⟩ := par i
    obtain ⟨d, d0, hd⟩ := par j
    rw [hL, hc, hd] at e
    have : form u (c • ray u i) (d • ray u j) = c * d * form u (ray u i) (ray u j) := by
      simp only [form, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [this] at e
    exact (mul_eq_zero.1 e).resolve_left (mul_ne_zero c0 d0)
  -- the active rays in `A` are private
  have out : ∀ k, X k ∈ A → 13 ≤ k.1 := fun k hk => by
    by_contra c
    exact no_three hF (BT _) (BT _) (hS hA) (Bi.ne (home_ne k (by omega))) (BA _) (BA _) (Xh k).1 (Xh k).2 hk
  have act : ∀ i, ∀ v ∈ B i, ∃ k, v = X k := fun i v hv => by
    rw [tr i] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have ortA : ∀ {v w}, v ∈ A → w ∈ A → v ≠ w → ⟪x v, x w⟫_ℝ = 0 := fun hv hw n => ((hT _ (hS hA)).isClique hv hw n).2
  have pair : ∀ k l, X k ∈ A → X l ∈ A → k ≠ l → u ^ 3 - u - 1 = 0 ∧ ((k = 15 ∧ l = 16) ∨ (k = 16 ∧ l = 15)) := fun k l hk hl kl =>
    only_cd h1 h2 (out k hk) (out l hl) kl (fo k l (ortA hk hl (Xi.ne kl)))
  have cdA : X 15 ∈ A ∧ X 16 ∈ A := by
    obtain ⟨C, D, CD, eq⟩ := Finset.card_eq_two.1 a3
    have mem : ∀ C ∈ nb (GB V) S A, ∃ k i, B i = C ∧ X k ∈ A ∧ X k ∈ C := fun C hC => by
      obtain ⟨c1, c2⟩ := mem_nb.1 hC
      obtain ⟨n, v, v1, v2⟩ := gb_adj.1 c2
      obtain ⟨i, rfl⟩ := (BS C).2 (Finset.mem_erase.2 ⟨n.symm, c1⟩)
      obtain ⟨k, rfl⟩ := act i v v2
      exact ⟨k, i, rfl, v1, v2⟩
    obtain ⟨k, i, rfl, k1, k2⟩ := mem C (by rw [eq]; simp)
    obtain ⟨l, j, rfl, l1, l2⟩ := mem D (by rw [eq]; simp)
    have kl : k ≠ l := by
      rintro rfl
      exact no_three hF (BT i) (BT j) (hS hA) CD (BA i) (BA j) k2 l2 k1
    rcases (pair k l k1 l1 kl).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨k1, l1⟩
    · exact ⟨l1, k1⟩
  obtain ⟨cA, dA⟩ := cdA
  have cdn : X 15 ≠ X 16 := Xi.ne (by decide)
  obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < ((A.erase (X 15)).erase (X 16)).card by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨cdn.symm, dA⟩), Finset.card_erase_of_mem cA, (hT _ (hS hA)).card_eq]; norm_num)
  simp only [Finset.mem_erase] at he
  obtain ⟨ed, ec, eA⟩ := he
  have eX : ∀ i, X i ≠ e := by
    rintro i rfl
    have i15 : i ≠ 15 := fun h => ec (by rw [h])
    rcases (pair i 15 eA cA i15).2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact i15 h
    · exact ed (by rw [h])
  have eqA : A = {X 15, X 16, e} := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by
      rw [(hT _ (hS hA)).card_eq, Finset.card_insert_of_notMem (by simp [cdn, ec.symm]), Finset.card_pair ed.symm] <;> norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  let r : Fin 18 → V := Fin.snoc (α := fun _ => V) X e
  have r1 : ∀ i : Fin 17, r i.castSucc = X i := fun i => Fin.snoc_castSucc (α := fun _ => V) _ _ _
  have r2 : r 17 = e := Fin.snoc_last (α := fun _ => V) _ _
  have r15 : r 15 = X 15 := r1 15
  have r16 : r 16 = X 16 := r1 16
  have ri : Function.Injective r := by
    intro i j
    refine Fin.lastCases (motive := fun i => r i = r j → i = j) ?_ (fun i => ?_) i <;> refine Fin.lastCases (motive := fun j => r _ = r j → _ = j) ?_ (fun j => ?_) j <;> intro h
    · rfl
    · rw [r1, show r (Fin.last 17) = e from r2] at h; exact absurd h.symm (eX j)
    · rw [r1, show r (Fin.last 17) = e from r2] at h; exact absurd h (eX i)
    · rw [r1, r1] at h; rw [Xi h]
  have tA : triple r (15, 16, 17) = A := by rw [eqA]; simp only [triple, r15, r16, r2]
  have tB : ∀ b' : Fin 17 × Fin 17 × Fin 17, triple r (b'.1.castSucc, b'.2.1.castSucc, b'.2.2.castSucc) = {X b'.1, X b'.2.1, X b'.2.2} := fun b' => by
    simp only [triple, r1]
  refine ⟨r, ri, fun t => ⟨fun ht => ?_, ?_⟩, u, L, act_of (z := fun i => x (r i)) (fun _ => hx.ne_zero _) (fun i j ij => hx.not_parallel _ _ (ri.ne ij)) h1 h2 hL
    (fun i => by simp only [r1]; exact par i) (fun i j m => by simp only [r1]; exact active_orth hT BT Xi Xh m) ?_ ?_ ?_⟩
  · by_cases tA' : t = A
    · exact ⟨_, by decide, tA.trans tA'.symm⟩
    · obtain ⟨i, rfl⟩ := (BS t).2 (Finset.mem_erase.2 ⟨tA', ht⟩)
      exact ⟨_, eleven_of_ten _ (tenBases_mem i), (tB _).trans (tr i).symm⟩
  · rintro ⟨b, hb, rfl⟩
    rcases eleven_cases b hb with rfl | ⟨b', hb', rfl⟩
    · rw [tA]; exact hA
    · obtain ⟨i, rfl⟩ := tenBases_get' b' hb'
      rw [tB, ← tr i]
      exact Finset.mem_of_mem_erase ((BS _).1 ⟨i, rfl⟩)
  · simp only [r15, r16]; exact ortA cA dA cdn
  · simp only [r15, r2]; exact ortA eA cA ec
  · simp only [r16, r2]; exact ortA eA dA ed

/-! ### 4. Twelve and thirteen bases -/

/-- The rays of the setting in a base of the eleven. -/
lemma tri_mem {r : Fin 18 → V} {b : Fin 18 × Fin 18 × Fin 18} {v : V} : v ∈ triple r b ↔ ∃ i, (i = b.1 ∨ i = b.2.1 ∨ i = b.2.2) ∧ v = r i := by
  simp only [triple, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h) <;> exact ⟨_, by tauto, h⟩
  · rintro ⟨i, rfl | rfl | rfl, h⟩ <;> tauto

/-- Right angles among the eighteen rays, with places in `Fin 18`. -/
lemma right_fin {z : Fin 18 → E} {u : ℝ} {L : E ≃ₗ[ℝ] V3} (h : Act (fun i => z (Fin.ofNat 18 i)) u L) {i j : Fin 18} (ij : i ≠ j) (o : ⟪z i, z j⟫_ℝ = 0) :
    Together i j := by
  have oi : ∀ i : Fin 18, Fin.ofNat 18 i.1 = i := fun i => Fin.ext (by simp only [Fin.val_ofNat]; omega)
  obtain ⟨b, hb, m1, m2⟩ := right h i.2 j.2 (fun e => ij (Fin.ext e)) (by rw [oi, oi]; exact o)
  rw [elevens_eq, List.mem_map] at hb
  obtain ⟨b, hb, rfl⟩ := hb
  simp only [List.mem_cons, List.not_mem_nil, or_false, ← Fin.ext_iff] at m1 m2
  exact ⟨ij, b, hb, m1, m2⟩

section
variable (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T)
include hx hT hF

/-- A base has at most one centre with eleven other bases that have 15 centres. -/
theorem one_more (hS : S ⊆ T) (h : S.card = 12) {A : Finset V} (hA : A ∈ S) (h15 : (inner T (S.erase A)).card = 15) : (nb (GB V) S A).card ≤ 1 := by
  have sub : S.erase A ⊆ T := (Finset.erase_subset A S).trans hS
  obtain ⟨r, ri, rS, u, L, ac⟩ := eleven_shape hx hT hF sub (by rw [Finset.card_erase_of_mem hA, h]) h15
  by_contra c
  obtain ⟨C, hC, D, hD, CD⟩ := Finset.one_lt_card.1 (not_le.1 c)
  have mem : ∀ C ∈ nb (GB V) S A, C ∈ S.erase A ∧ ∃ i, r i ∈ A ∧ r i ∈ C := fun C hC => by
    obtain ⟨c1, c2⟩ := mem_nb.1 hC
    obtain ⟨n, v, v1, v2⟩ := gb_adj.1 c2
    have cS := Finset.mem_erase.2 ⟨n.symm, c1⟩
    obtain ⟨b, -, rfl⟩ := (rS C).1 cS
    obtain ⟨i, -, rfl⟩ := tri_mem.1 v2
    exact ⟨cS, i, v1, v2⟩
  obtain ⟨c1, i, i1, i2⟩ := mem C hC
  obtain ⟨d1, j, j1, j2⟩ := mem D hD
  have ij : i ≠ j := by
    rintro rfl
    exact no_three hF (sub c1) (sub d1) (hS hA) CD (Finset.mem_erase.1 c1).1 (Finset.mem_erase.1 d1).1 i2 j2 i1
  obtain ⟨-, b, hb, b1, b2⟩ := right_fin (z := fun i => x (r i)) ac ij ((hT _ (hS hA)).isClique i1 j1 (ri.ne ij)).2
  have t1 : triple r b ∈ S.erase A := (rS _).2 ⟨b, hb, rfl⟩
  exact (Finset.mem_erase.1 t1).1 (OddCycles.share_two hx hT (sub t1) (hS hA) (ri.ne ij) (tri_mem.2 ⟨i, b1, rfl⟩) (tri_mem.2 ⟨j, b2, rfl⟩) i1 j1)

theorem twelve : ∀ S ⊆ T, S.card = 12 → (inner T S).card ≤ 16 := by
  intro S hS h
  by_contra c
  have go : ∀ A ∈ S, 2 ≤ (nb (GB V) S A).card ∧ (inner T (S.erase A)).card ≠ 15 := fun A hA => by
    have e := erase_inner hx hT hF hS hA
    have := eleven hx hT hF _ ((Finset.erase_subset A S).trans hS) (by rw [Finset.card_erase_of_mem hA, h])
    exact ⟨by omega, fun h' => by have := one_more hx hT hF hS h hA h'; omega⟩
  obtain ⟨A, hA⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  have d3 := deg_three hx hT hF hS hA
  have e := erase_inner hx hT hF hS hA
  have le := eleven hx hT hF _ ((Finset.erase_subset A S).trans hS) (by rw [Finset.card_erase_of_mem hA, h])
  obtain ⟨g1, g2⟩ := go A hA
  have : (inner T S).card = 17 := by omega
  obtain ⟨A', hA', a1⟩ := low hx hT hF hS (k := 2) (by omega)
  have e' := erase_inner hx hT hF hS hA'
  obtain ⟨g1, g2⟩ := go A' hA'
  omega

theorem thirteen (hS : S ⊆ T) (h : S.card = 13) : (inner T S).card ≤ 18 := by
  by_contra c
  rcases Nat.lt_or_ge (inner T S).card 20 with l | l
  · obtain ⟨A, _, a1, a2⟩ := step hx hT hF hS (k := 2) h (twelve hx hT hF) (by omega)
    omega
  · obtain ⟨A, hA⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
    have d3 := deg_three hx hT hF hS hA
    have e := erase_inner hx hT hF hS hA
    have := twelve hx hT hF _ ((Finset.erase_subset A S).trans hS) (by rw [Finset.card_erase_of_mem hA, h])
    omega

end

/-- **The table of section 1.** -/
theorem edge_table : EdgeTable := fun _ _ _ hx hT hF hS =>
  ⟨nine hx hT hF hS, ten hx hT hF _ hS, eleven hx hT hF _ hS, twelve hx hT hF _ hS, thirteen hx hT hF hS⟩

/-- **The table as least numbers of rays.** -/
theorem fewest_rays : FewestRays := by
  intro V _ x T hx hT hF
  obtain ⟨h9, h10, h11, h12, h13⟩ := edge_table x T T hx hT hF subset_rfl
  rw [inner_self] at h9 h10 h11 h12 h13
  obtain ⟨c, -⟩ := SinksCandidates.cover_count hT hF
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h9 h; omega
  · have := h10 h; omega
  · have := h11 h; omega
  · have := h12 h; omega
  · have := h13 h; omega

/-- **Equality on eleven bases.** -/
theorem equal_eleven : EqualEleven := by
  intro V _ x T hx hT hF h11 h15
  obtain ⟨r, ri, rS, u, L, ac⟩ := eleven_shape hx hT hF subset_rfl h11 (inner_self.trans h15)
  have oi : ∀ i : Fin 18, Fin.ofNat 18 i.1 = i := fun i => Fin.ext (by simp only [Fin.val_ofNat]; omega)
  refine ⟨r, ri, ?_, u, ac.h1, by linarith [ac.root], ⟨L, ac.form, fun i => ?_⟩, fun i j => ?_⟩
  · ext t; rw [rS, List.mem_toFinset, List.mem_map]
  · by_cases hi : i.1 < 17
    · have := ac.par i.1 hi
      rw [oi] at this
      rw [ray18, dif_pos hi, ray_rv]; exact this
    · obtain rfl : i = 17 := by omega
      have p15 := ac.par 15 (by norm_num)
      have p16 := ac.par 16 (by norm_num)
      have e15 := ac.e15; have e16 := ac.e16
      rw [ray18, dif_neg (by decide)]
      -- `e` and the common normal are at right angles to `c` and `d`
      let w : E := L.symm (FourLoose.nor u (ray u 15) (ray u 16))
      have Lw : L w = FourLoose.nor u (ray u 15) (ray u 16) := L.apply_symm_apply _
      obtain ⟨c, c0, hc⟩ := p15
      obtain ⟨d, d0, hd⟩ := p16
      have rv15 : rv u 15 = ray u 15 := (ray_rv u 15).symm
      have rv16 : rv u 16 = ray u 16 := (ray_rv u 16).symm
      rw [rv15] at hc; rw [rv16] at hd
      have sm : ∀ (s : ℝ) (p q : V3), form u p (s • q) = s * form u p q := fun s p q => by simp only [form, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have w15 : ⟪w, x (r (Fin.ofNat 18 15))⟫_ℝ = 0 := by rw [ac.form, Lw, hc, sm, (FourLoose.form_nor u _ _).1, mul_zero]
      have w16 : ⟪w, x (r (Fin.ofNat 18 16))⟫_ℝ = 0 := by rw [ac.form, Lw, hd, sm, (FourLoose.form_nor u _ _).2, mul_zero]
      have w0 : w ≠ 0 := fun h => by
        have h0 : FourLoose.nor u (ray u 15) (ray u 16) = 0 := by rw [← Lw, h, map_zero]
        have := congrArg (fun p : V3 => p.2.2) h0
        have u1 := ac.h1; have u2 := ac.h2; have u3 := ac.root
        simp only [FourLoose.nor, ray] at this
        simp at this
        rcases this with this | this
        · nlinarith
        · nlinarith
      obtain ⟨s, s0, hs⟩ := co_of (ac.rays18.ne 17 (by norm_num)) w0 (ac.rays18.ne 15 (by norm_num)) (ac.rays18.np 15 (by norm_num) 16 (by norm_num) (by norm_num))
        e15 e16 w15 w16
      refine ⟨s, s0, ?_⟩
      have : L (x (r 17)) = s • L w := by rw [← map_smul, ← hs]; rfl
      rw [this, Lw]; rfl
  · constructor
    · intro o
      refine right_fin (z := fun i => x (r i)) ac ?_ o
      rintro rfl
      exact hx.ne_zero _ (inner_self_eq_zero.1 o)
    · rintro ⟨ij, b, hb, b1, b2⟩
      have t1 := (rS _).2 ⟨b, hb, rfl⟩
      exact ((hT _ t1).isClique (tri_mem.2 ⟨i, b1, rfl⟩) (tri_mem.2 ⟨j, b2, rfl⟩) (ri.ne ij)).2

end DenseFifteen
