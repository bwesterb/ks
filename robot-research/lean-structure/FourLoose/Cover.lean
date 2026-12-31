import FourLoose.Rows0
import FourLoose.Rows1
import FourLoose.Family

/-!
# The covering test

`cover_test_of`: the hypothesis `CoverTest` holds, if all cases of part II (`AllCases`, `RootCases`) and all trees of part I (`AllTrees`) have passed their checks.
The files `CaseAll`, `CertAll` prove these three, `Final` puts all together.
-/

open scoped InnerProductSpace
open TriangleRules

set_option maxRecDepth 100000

namespace FourLoose

/-- Joined rays are in one of the ten bases. -/
lemma adj : ∀ i < 17, ∀ j < 17, Nat.testBit (am i) j = true → ∃ b ∈ tenBases, (i = b.1.1 ∧ j = b.2.1.1) ∨ (i = b.1.1 ∧ j = b.2.2.1) ∨ (i = b.2.1.1 ∧ j = b.2.2.1) ∨
      (j = b.1.1 ∧ i = b.2.1.1) ∨ (j = b.1.1 ∧ i = b.2.2.1) ∨ (j = b.2.1.1 ∧ i = b.2.2.1) := by
  have h : ((List.range 17).all fun i => (List.range 17).all fun j => !Nat.testBit (am i) j || tenBases.any fun b => (Nat.beq i b.1.1 && Nat.beq j b.2.1.1) ||
      (Nat.beq i b.1.1 && Nat.beq j b.2.2.1) || (Nat.beq i b.2.1.1 && Nat.beq j b.2.2.1) || (Nat.beq j b.1.1 && Nat.beq i b.2.1.1) ||
      (Nat.beq j b.1.1 && Nat.beq i b.2.2.1) || (Nat.beq j b.2.1.1 && Nat.beq i b.2.2.1)) = true := by decide +kernel
  intro i hi j hj t
  have k := List.all_eq_true.1 (List.all_eq_true.1 h i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  rw [t] at k
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beqT] at k
  obtain ⟨b, hb, k⟩ := k
  exact ⟨b, hb, by tauto⟩

open Classical

variable {X : ℕ → E} {y : Fin 4 → Fin 3 → E} {u : ℝ} {L : E ≃ₗ[ℝ] V3}

/-- The key of a case. -/
def C2.key (C : C2) : HD := .mk C.k C.a C.b C.c C.d C.D.A

/-- Each head has a case that passes the check, and the heads in its `ban` list have cases for the same root without such a list. -/
def AllCases : Prop := ∀ h ∈ heads, ∃ C : C2, c2B C false = true ∧ (∀ q ∈ C.ban, HD.mk q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 C.D.A ∈ heads ∧
  ∃ C' : C2, c2B C' false = true ∧ C'.ban = [] ∧ C'.key = .mk q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 C.D.A) ∧ C.key = h

/-- The two types at the root of `u³ - u - 1`, with the right angle of `c`, `d`. -/
def RootCases : Prop := ∀ q ∈ banP, ∃ C : C2, c2B C true = true ∧ C.ban = [] ∧ C.key = .mk q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 rootP

/-- The selections of the first half. -/
lemma sel0_ok : ∀ s ∈ sel0, (∀ i ∈ s, i < 17) ∧ (∀ b ∈ tens, b.1 ∈ s ∨ b.2.1 ∈ s ∨ b.2.2 ∈ s) ∧ ∀ i ∈ s, ∀ j ∈ s, i < j → Nat.testBit (am i) j = false := by
  decide +kernel

lemma sel1_ok : ∀ s ∈ sel1, (∀ i ∈ s, i < 17) ∧ (∀ b ∈ tens, b.1 ∈ s ∨ b.2.1 ∈ s ∨ b.2.2 ∈ s) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 < (ent datP.P i j).natAbs := by
  decide +kernel

lemma heads_lt : ∀ h ∈ heads, match h with | .mk _ a b c d _ => a < 17 ∧ b < 17 ∧ c < 17 ∧ d < 17 := by
  have : (heads.all fun h => match h with | .mk _ a b c d _ => Nat.blt a 17 && Nat.blt b 17 && Nat.blt c 17 && Nat.blt d 17) = true := by decide +kernel
  intro h hh
  have k := List.all_eq_true.1 this h hh
  obtain ⟨k', a, b, c, d, A⟩ := h
  simpa [and_assoc] using k

/-- The root of `u³ - u - 1`. -/
lemma near_root (h1 : 1 < u) (h2 : u ^ 2 < 1 + u) (hP : u ^ 3 - u - 1 = 0) : (rootP : ℝ) ≤ 2 ^ 120 * u ∧ 2 ^ 120 * u ≤ rootP + 1 := by
  have h3 : u < 16181 / 10000 := by nlinarith
  have c : (sgn C120 rootP C120 pP && sgn (rootP + 1) top120 C120 pP) = true := by decide +kernel
  rw [Bool.and_eq_true] at c
  have e : pev pP u = 0 := by simp only [pP, pev]; push_cast; linarith
  constructor <;> by_contra k <;> push Not at k
  · exact sgn_ev (by norm_num) c.1 (u := u) (by push_cast; linarith) (by push_cast; linarith) e
  · exact sgn_ev (by norm_num) c.2 (u := u) (by push_cast; linarith) (by push_cast; linarith) e

/-- **The case `u³ - u - 1 ≠ 0`.** -/
theorem cover_generic (all_cases : AllCases) (trees : AllTrees tt0 sel0.length) (h : Config X y u L) (hP : u ^ 3 - u - 1 ≠ 0) : Concl X y := by
  by_cases hit : ∃ a k a' b c d, Hit X y u a k a' b c d
  · -- first a head without `ban`, if there is one
    have use : ∀ a k a' b c d, Hit X y u a k a' b c d → ∃ C : C2, c2B C false = true ∧ (∀ q ∈ C.ban, HD.mk q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 C.D.A ∈ heads ∧
        ∃ C' : C2, c2B C' false = true ∧ C'.ban = [] ∧ C'.key = .mk q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 C.D.A) ∧
        C.k = k ∧ C.a = a' ∧ C.b = b ∧ C.c = c ∧ C.d = d ∧ (C.D.A : ℝ) ≤ 2 ^ 120 * u ∧ 2 ^ 120 * u ≤ C.D.A + 1 := by
      rintro a k a' b c d ⟨⟨A, hA, u1, u2⟩, -⟩
      obtain ⟨C, c1, c2, c3⟩ := all_cases _ hA
      simp only [C2.key, HD.mk.injEq] at c3
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := c3
      exact ⟨C, c1, c2, rfl, rfl, rfl, rfl, rfl, u1, u2⟩
    obtain ⟨a, k, a', b, c, d, ht⟩ := hit
    obtain ⟨C, ok, bn, rfl, rfl, rfl, rfl, rfl, u1, u2⟩ := use _ _ _ _ _ _ ht
    by_cases hb : ∃ q ∈ C.ban, ∃ m, Has X (y m) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    · obtain ⟨q, hq, m, has⟩ := hb
      obtain ⟨-, C', ok', nb, e⟩ := bn q hq
      simp only [C2.key, HD.mk.injEq] at e
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
      refine c2_sound ok' h (by rw [e6]; exact u1) (by rw [e6]; exact u2) (by simp) m (by rw [e1, e2, e3, e4, e5]; exact has) (by rw [nb]; simp) (by rw [nb]; simp)
    · push Not at hb
      exact c2_sound ok h u1 u2 (by simp) a ht.2 (fun q hq m _ => hb q hq m) fun q hq => heads_lt _ (bn q hq).1
  · push Not at hit
    refine partI h rows0_ok (fun i hi k _ b => (h.adj i hi k b).2) (fun a p q r pq pr qr i A B C hr => refG_sound h hP (hit a) p q r pq pr qr i A B C hr) (fun s hs => ?_) trees
    obtain ⟨e1, e2, e3⟩ := sel0_ok s hs
    refine ⟨e1, e2, fun i hi j hj ij => ?_⟩
    rcases lt_or_gt_of_ne ij with l | l
    · exact h.nonorth hP l (e1 j hj) (e3 i hi j hj l)
    · rw [real_inner_comm]; exact h.nonorth hP l (e1 i hi) (e3 j hj i hi l)

theorem datP_ok : (apB datP && decide (datP.A = rootP) && (List.range 17).all fun i => Nat.blt 2 (ent datP.P i i).natAbs) = true := by decide +kernel

/-- **The case `u³ - u - 1 = 0`.** -/
theorem cover_root (root_cases : RootCases) (trees : AllTrees tt1 sel1.length) (h : Config X y u L) (hP : u ^ 3 - u - 1 = 0) : Concl X y := by
  obtain ⟨u1, u2⟩ := near_root h.h1 h.h2 hP
  have cd : ⟪X 15, X 16⟫_ℝ = 0 := by
    obtain ⟨c, -, e⟩ := h.inner_gr (i := 15) (j := 16) (by norm_num) (by norm_num)
    have : gr u 15 16 = (u ^ 2 - 1) * (u ^ 3 - u - 1) := by simp only [gr, form, rv, rp, rayP, List.getD_cons_succ, List.getD_cons_zero, pev]; push_cast; ring
    rw [e, this, hP]; ring
  by_cases hq : ∃ q ∈ banP, ∃ m, Has X (y m) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  · obtain ⟨q, hq, m, has⟩ := hq
    obtain ⟨C, ok, nb, e⟩ := root_cases q hq
    simp only [C2.key, HD.mk.injEq] at e
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
    exact c2_sound ok h (by rw [e6]; exact u1) (by rw [e6]; exact u2) (fun _ => cd) m (by rw [e1, e2, e3, e4, e5]; exact has) (by rw [nb]; simp) (by rw [nb]; simp)
  · push Not at hq
    have dp := datP_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at dp
    obtain ⟨⟨ap, eA⟩, dg⟩ := dp
    have u2' : u ≤ 2 := by nlinarith [h.h1, h.h2]
    let Z : ℕ → E := fun i => L.symm (zz datP u i)
    have LZ : ∀ i, L (Z i) = zz datP u i := fun i => L.apply_symm_apply _
    have nr : ∀ i < 17, ∀ j < 17, Nr ⟪Z i, Z j⟫_ℝ (ent datP.P i j) := fun i hi j hj => by
      rw [h.form, LZ, LZ]; exact approx ap (by linarith [h.h1]) u2' (by rw [eA]; exact u1) (by rw [eA]; exact u2) i (by omega) j (by omega)
    have Z0 : ∀ i < 17, Z i ≠ 0 := fun i hi e => by
      have d := List.all_eq_true.1 dg i (List.mem_range.2 hi)
      exact (nr i hi i hi).ne (by simpa using d) (by rw [e, inner_zero_left])
    have old : ∀ i < 17, Co (Z i) (X i) := fun i hi => by
      obtain ⟨c, c0, hc⟩ := h.par i hi
      have e : L (Z i) = ((datP.n.getD i 0 : ℝ) / 2 ^ 20) • rv u i := by rw [LZ, zz]; simp only [hi, if_true]
      have n0 : (datP.n.getD i 0 : ℝ) / 2 ^ 20 ≠ 0 := fun h => Z0 i (by omega) (L.injective (by rw [e, h, zero_smul, map_zero]))
      exact ⟨_ * c⁻¹, mul_ne_zero n0 (inv_ne_zero c0), L.injective (by rw [e, map_smul, hc, smul_smul, inv_mul_cancel_right₀ c0])⟩
    refine partI h rows1_ok (fun i hi k hk b => ?_) (fun a p q r pq pr qr i A B C hr ci cA cB cC => ?_) (fun s hs => ?_) trees
    · simp only [sure, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, List.any_eq_true, List.mem_singleton, beqT] at b
      rcases b with ⟨-, b⟩ | ⟨e, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (h.adj i hi k b).2
      · exact cd
      · rw [real_inner_comm]; exact cd
    · have tr : ∀ {p : Fin 3} {i}, i < 17 ∧ con X (y a) p i → i < 17 ∧ con Z (y a) p i := fun h => ⟨h.1, ((old _ h.1).orth (Co.refl _)).2 h.2⟩
      rcases Bool.or_eq_true _ _ ▸ hr with hr | hr
      · exact refN_sound nr (h.off a).ne (h.off a).orth p q r pq pr qr i A B C hr (tr ci) (fun m hm => tr (cA m hm)) (fun m hm => tr (cB m hm)) (fun m hm => tr (cC m hm))
      · obtain ⟨b, hb, e⟩ := List.any_eq_true.1 hr
        have cA' : ∀ m ∈ i :: A, con X (y a) p m := fun m hm => by
          rcases List.mem_cons.1 hm with rfl | hm
          · exact ci.2
          · exact (cA m hm).2
        have cB' := fun m hm => (cB m hm).2
        have cC' := fun m hm => (cC m hm).2
        have go : ∀ {p q r : Fin 3} {A B D : List ℕ}, D3 p q r → (∀ a' ∈ A, con X (y a) p a') → (∀ a' ∈ B, con X (y a) q a') → (∀ a' ∈ D, con X (y a) r a') →
            has1 b A B D = true → False := by
          intro p q r A B D d hA hB hD e
          simp only [has1, Bool.and_eq_true, Bool.or_eq_true, mem_iff, beqT] at e
          refine hq b hb a ⟨p, q, r, d, hA _ e.1.1, hA _ e.1.2, ?_⟩
          rcases e.2 with e | e
          · exact Or.inl ⟨e.1.1, hB _ e.1.2, hB _ e.2⟩
          · exact Or.inr (Or.inl ⟨e.1.1, hB _ e.1.2, hD _ e.2⟩)
        simp only [hasB, Bool.or_eq_true] at e
        rcases e with ((((e | e) | e) | e) | e) | e
        · exact go ⟨pq, pr, qr⟩ cA' cB' cC' e
        · exact go ⟨pr, pq, qr.symm⟩ cA' cC' cB' e
        · exact go ⟨pq.symm, qr, pr⟩ cB' cA' cC' e
        · exact go ⟨qr, pq.symm, pr.symm⟩ cB' cC' cA' e
        · exact go ⟨pr.symm, qr.symm, pq⟩ cC' cA' cB' e
        · exact go ⟨qr.symm, pr.symm, pq.symm⟩ cC' cB' cA' e
    · obtain ⟨e1, e2, e3⟩ := sel1_ok s hs
      exact ⟨e1, e2, fun i hi j hj ij o => (nr i (e1 i hi) j (e1 j hj)).ne (e3 i hi j hj ij) (((old i (e1 i hi)).orth (old j (e1 j hj))).2 o)⟩

/-- **The covering test holds.** -/
theorem cover_test_of (all_cases : AllCases) (root_cases : RootCases) (trees₀ : AllTrees tt0 sel0.length) (trees₁ : AllTrees tt1 sel1.length) : CoverTest := by
  intro x y x0 y0 xp yp xyp ten yo
  obtain ⟨u, h1, h2, L, hL, par⟩ := one_parameter x x0 xp ten
  let X : ℕ → E := fun i => x ⟨i % 17, Nat.mod_lt _ (by norm_num)⟩
  have Xi : ∀ i : Fin 17, X i = x i := fun i => by simp only [X]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2)
  have ne : ∀ {i j}, i < 17 → j < 17 → i ≠ j → (⟨i % 17, Nat.mod_lt _ (by norm_num)⟩ : Fin 17) ≠ ⟨j % 17, Nat.mod_lt _ (by norm_num)⟩ := fun hi hj ij e => by
    have := Fin.mk.inj_iff.1 e; rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this; exact ij this
  have cfg : Config X y u L := by
    refine ⟨⟨fun i _ => x0 _, fun i hi j hj ij => xp _ _ (ne hi hj ij)⟩, fun a => ⟨y0 a, yo a, fun i _ j => xyp _ a j⟩, fun a b ab j k => yp a j b k (by simp [ab]), ?_, h1, h2, hL, ?_⟩
    · intro i hi j hb
      have lt : ∀ i < 17, am i < 2 ^ 17 := by decide +kernel
      have hj : j < 17 := by
        by_contra c
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt i hi) (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))] at hb; simp at hb
      refine ⟨hj, ?_⟩
      obtain ⟨b, hb', e⟩ := adj i hi j hj hb
      obtain ⟨o1, o2, o3⟩ := ten b hb'
      have sw : ∀ {v w : E}, ⟪v, w⟫_ℝ = 0 → ⟪w, v⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [Xi, Xi]
      exacts [o1, o2, o3, sw o1, sw o2, sw o3]
    · intro i hi
      have := par ⟨i, hi⟩
      rw [ray_rv] at this
      have e : X i = x ⟨i, hi⟩ := Xi ⟨i, hi⟩
      rw [e]; exact this
  have fin : Concl X y := by
    by_cases hP : u ^ 3 - u - 1 = 0
    · exact cover_root root_cases trees₁ cfg hP
    · exact cover_generic all_cases trees₀ cfg hP
  obtain ⟨s, c, e1, e2, e3, e4, e5⟩ := fin
  refine ⟨Finset.univ.filter fun i : Fin 17 => i.1 ∈ s, c, fun b hb => ?_, fun i hi j hj ij => ?_, fun i hi a => ?_, e5⟩
  · have t : ∀ b ∈ tenBases, (b.1.1, b.2.1.1, b.2.2.1) ∈ tens := by decide +kernel
    simpa using e2 _ (t b hb)
  · rw [← Xi, ← Xi]
    exact e3 i (Finset.mem_filter.1 hi).2 j (Finset.mem_filter.1 hj).2 fun h => ij (Fin.ext h)
  · rw [← Xi]; exact e4 i (Finset.mem_filter.1 hi).2 a

end FourLoose
