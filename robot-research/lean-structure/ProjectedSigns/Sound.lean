import ProjectedSigns.Checker
import ProjectedSigns.Perturb
import Mathlib.Data.ZMod.Basic

/-! Soundness of the checker. -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies

namespace ProjectedSigns

/-! ### Sums over the field with two elements -/

section Eval
variable {N : ℕ} {val : ℕ → ZMod 2}

/-- The value of a sum, given the values of its terms. -/
def ev (N : ℕ) (val : ℕ → ZMod 2) (m : ℕ) : ZMod 2 := ∑ k ∈ Finset.range N, if m.testBit k then val k else 0

theorem ev_xor (m m' : ℕ) : ev N val (m ^^^ m') = ev N val m + ev N val m' := by
  unfold ev
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.testBit_xor]
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  cases m.testBit k <;> cases m'.testBit k <;> simp [two]

theorem ev_zero : ev N val 0 = 0 := by simp [ev]

theorem ev_pow {k : ℕ} (hk : k < N) : ev N val (2 ^ k) = val k := by
  unfold ev
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; rw [Nat.testBit_two_pow_of_ne hb.symm]; rfl
  · intro h; exact absurd (Finset.mem_range.2 hk) h

theorem ev_reduce {F : List ℕ} (h : ∀ f ∈ F, ev N val f = 0) (m : ℕ) : ev N val (reduce F m) = ev N val m := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    have ih := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    show ev N val (if (reduce F m).testBit (Nat.log2 f) then reduce F m ^^^ f else reduce F m) = _
    split_ifs
    · rw [ev_xor, ih, h f List.mem_cons_self, add_zero]
    · exact ih

/-- The sign of a value: `1` for zero, `-1` for one. -/
def sg (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

theorem two_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

theorem sg_add : ∀ z w : ZMod 2, sg (z + w) = sg z * sg w := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  intro z w; rcases two_cases z with rfl | rfl <;> rcases two_cases w with rfl | rfl <;> simp [sg, h]

/-- `m` is the sign of `r`. -/
def Is (N : ℕ) (val : ℕ → ZMod 2) (m : ℕ) (r : ℝ) : Prop := 0 < sg (ev N val m) * r

theorem Is.xor {m m' : ℕ} {r r' : ℝ} (h : Is N val m r) (h' : Is N val m' r') : Is N val (m ^^^ m') (r * r') := by
  unfold Is at *; rw [ev_xor, sg_add]; have := mul_pos h h'; linarith

theorem Is.pos {m : ℕ} {r : ℝ} (h : Is N val m r) : ev N val m = 0 ↔ 0 < r := by
  unfold Is at h
  rcases two_cases (ev N val m) with e | e <;> rw [e] at h ⊢
  · simpa [sg] using h
  · have h' : r < 0 := by simpa [sg] using h
    exact ⟨fun q => absurd q (by decide), fun q => absurd (q.trans h') (lt_irrefl _)⟩

theorem Is.neg {m : ℕ} {r : ℝ} (h : Is N val m r) : ev N val m = 1 ↔ r < 0 := by
  have h1 := h.pos
  unfold Is at h
  rcases two_cases (ev N val m) with e | e <;> rw [e] at h h1 ⊢
  · have h' : 0 < r := by simpa [sg] using h
    exact ⟨fun q => absurd q (by decide), fun q => absurd (q.trans h') (lt_irrefl _)⟩
  · have h' : r < 0 := by simpa [sg] using h
    exact ⟨fun _ => h', fun _ => rfl⟩

theorem Is.congr {m : ℕ} {r r' : ℝ} (h : Is N val m r) (s : SameSign r r') : Is N val m r' := by
  unfold Is at *; unfold SameSign at s
  have : 0 < (sg (ev N val m) * r') * r ^ 2 := by
    have := mul_pos h s
    have e : (sg (ev N val m) * r') * r ^ 2 = sg (ev N val m) * r * (r * r') := by ring
    rwa [e]
  exact pos_of_mul_pos_left this (sq_nonneg r)

theorem Is.of_pos {r : ℝ} (h : 0 < r) : Is N val 0 r := by unfold Is; rw [ev_zero]; simpa [sg] using h

theorem Is.flip {m : ℕ} {r : ℝ} (one : ev N val 1 = 1) (h : Is N val m r) : Is N val (m ^^^ 1) (-r) := by
  unfold Is at *; rw [ev_xor, sg_add, one]
  have : sg (1 : ZMod 2) = -1 := by simp [sg]
  rw [this]; linarith

/-- Two sums for one sign. -/
theorem Is.eq {m m' : ℕ} {r r' : ℝ} (h : Is N val m r) (h' : Is N val m' r') (s : SameSign r r') : ev N val (m ^^^ m') = 0 :=
  (h.xor h').pos.2 s

end Eval

theorem SameSign.symm {r s : ℝ} (h : SameSign r s) : SameSign s r := by unfold SameSign at *; rwa [mul_comm]

/-! ### The model: true vectors and perturbed directions -/

variable {S : Slots} {p : E} {y : ℕ → E}

theorem mem2_iff {l : List (ℕ × ℕ)} {a b : ℕ} : mem2 l a b = true ↔ (a, b) ∈ l ∨ (b, a) ∈ l := by
  unfold mem2
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨q, r⟩, h, h'⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h'
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨_, h, by simp⟩
    · exact ⟨_, h, by simp⟩

/-- What the proof uses of `Realises`, with vectors for all numbers. -/
structure Model (S : Slots) (p : E) (y : ℕ → E) : Prop where
  height : ∀ a, 0 < ⟪p, y a⟫_ℝ
  edge : ∀ a b, S.edge a b = true → ⟪y a, y b⟫_ℝ = 0
  pairs : ∀ a b, mem2 S.pairs a b = true → IsPair p (y a) (y b)
  second : ∀ q ∈ S.pairs, IsPair p (y q.1) (y q.2)
  different : ∀ a b, mem2 S.different a b = true → Off (y a) (y b)
  sides : ∀ c ∈ S.sides, ∃ l ∈ c, OnSide p y l

theorem off_of_orth {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) (h : ⟪a, b⟫_ℝ = 0) : Off a b := by
  intro r e
  rw [e, real_inner_smul_right] at h
  have := (mul_eq_zero.1 h).resolve_right (inner_self_pos ha).ne'
  rw [this, zero_smul] at e; exact hb e

theorem Off.symm {a b : E} (ha : a ≠ 0) (h : Off a b) : Off b a := by
  intro r e
  have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at e; exact ha e
  exact h r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])

theorem Model.off (M : Model S p y) {a b : ℕ} (h : S.off a b = true) : Off (y a) (y b) := by
  unfold Slots.off at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact off_of_orth (ne_of_height (M.height a)) (ne_of_height (M.height b)) (M.edge a b h)
  · exact M.different a b h

theorem Realises.model (h : Realises S p y) (ok : S.ok = true) : Model S p (fun a => if a < S.n then y a else p) := by
  unfold Slots.ok at ok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨n0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩ := ok
  have hp : p ≠ 0 := pole_ne (h.height 0 n0)
  have e1 : ∀ {l : List (ℕ × ℕ)} {a b : ℕ}, (∀ q ∈ l, q.1 < S.n ∧ q.2 < S.n) → mem2 l a b = true → a < S.n ∧ b < S.n := by
    intro l a b H m
    rcases mem2_iff.1 m with m | m
    · exact H _ m
    · exact (H _ m).symm
  have pr : ∀ a b, mem2 S.pairs a b = true → IsPair p (if a < S.n then y a else p) (if b < S.n then y b else p) := by
    intro a b m
    have hab := e1 k2 m
    simp only [hab.1, hab.2, ite_true]
    rcases mem2_iff.1 m with m | m
    · exact h.pairs _ m
    · exact (h.pairs _ m).symm
  refine ⟨fun a => ?_, fun a b m => ?_, pr, fun q hq => pr _ _ (mem2_iff.2 (Or.inl hq)), fun a b m => ?_, fun c hc => ?_⟩
  · by_cases ha : a < S.n
    · simp only [ha, ite_true]; exact h.height a ha
    · simp only [ha, ite_false]; exact inner_self_pos hp
  · unfold Slots.edge at m
    simp only [Bool.or_eq_true, List.any_eq_true] at m
    rcases m with (m | m) | ⟨q, hq, m⟩
    · obtain ⟨ha, hb⟩ := e1 k3 m
      simp only [ha, hb, ite_true]
      rcases mem2_iff.1 m with m | m
      · exact h.contacts _ m
      · exact sym0 (h.contacts _ m)
    · exact (pr a b m).orth
    · obtain ⟨q1, q2, q3⟩ := k1 q hq
      obtain ⟨f1, f2, f3⟩ := h.full q hq
      have := mem2_iff.1 m
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
      rcases this with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp only [q1, q2, q3, ite_true] <;> first | assumption | (apply sym0; assumption)
  · obtain ⟨ha, hb⟩ := e1 k4 m
    simp only [ha, hb, ite_true]
    rcases mem2_iff.1 m with m | m
    · exact h.different _ m
    · exact Off.symm (ne_of_height (h.height b hb)) (h.different _ m)
  · obtain ⟨l, hl, o⟩ := h.sides c hc
    obtain ⟨l1, l2⟩ := k5 c hc l hl
    refine ⟨l, hl, ?_⟩
    unfold OnSide at o ⊢
    simp only [l1, l2, ite_true]; exact o

/-- `1` or `-1`. -/
def Slots.sgn (S : Slots) (a : ℕ) : ℝ := if S.neg a then -1 else 1

theorem Slots.sgn_sq (S : Slots) (a : ℕ) : S.sgn a = 1 ∨ S.sgn a = -1 := by unfold Slots.sgn; split_ifs <;> simp

theorem Model.rep (M : Model S p y) (a : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ z, br p (y a) z = r * (S.sgn a * br p (y (S.var a)) z) ∧
    pl p (y a) z = r * (S.sgn a * pl p (y (S.var a)) z) := by
  unfold Slots.sgn Slots.neg Slots.var
  cases h : S.pairs.find? (fun q => q.2 == a) with
  | none => exact ⟨1, one_pos, fun z => by simp⟩
  | some q =>
    have h1 := List.find?_some h
    have e : q.2 = a := by simpa using h1
    obtain ⟨r, r0, H⟩ := (M.second q (List.mem_of_find?_eq_some h)).opposite
    rw [e] at H
    refine ⟨r, r0, fun z => ?_⟩
    simp only [Option.isSome_some, ite_true]
    rw [(H z).1, (H z).2]; constructor <;> ring

/-- The formal signs: `D a b` for two slots with different direction variables. -/
structure Formal (S : Slots) (p : E) (y y' : ℕ → E) (N : ℕ) (val : ℕ → ZMod 2) : Prop where
  one : ev N val 1 = 1
  is : ∀ {a b m}, S.dm a b = some m → Is N val m (br p (y' a) (y' b))
  agree : ∀ {a b m}, S.dm a b = some m → br p (y a) (y b) ≠ 0 → SameSign (br p (y' a) (y' b)) (br p (y a) (y b))
  plane : ∀ {a b m}, S.dm a b = some m → pl p (y a) (y b) < 0 → pl p (y' a) (y' b) < 0

theorem dm_some {a b m : ℕ} (h : S.dm a b = some m) : S.var a < S.n ∧ S.var b < S.n ∧ S.var a ≠ S.var b := by
  unfold Slots.dm at h
  simp only at h
  by_cases h1 : S.var a < S.n ∧ S.var b < S.n
  · refine ⟨h1.1, h1.2, fun e => ?_⟩
    rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega)] at h
    exact absurd h (by simp)
  · rw [ite_eq_right h1] at h; exact absurd h (by simp)

theorem Model.formal (M : Model S p y) (ok : S.ok = true) : ∃ (y' : ℕ → E) (N : ℕ) (val : ℕ → ZMod 2), Formal S p y y' N val := by
  classical
  have n0 : 0 < S.n := by
    unfold Slots.ok at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok; exact ok.1.1.1.1.1
  have hp : p ≠ 0 := pole_ne (M.height 0)
  obtain ⟨u, -, u1, u2, u3⟩ := perturbation hp (fun i : Fin S.n => y i) one_pos
  let w : ℕ → E := fun i => if h : i < S.n then u ⟨i, h⟩ else 0
  have hw : ∀ i (h : i < S.n), w i = u ⟨i, h⟩ := fun i h => by simp only [w, h, dite_eq_left]
  let val : ℕ → ZMod 2 := fun k => if k = 0 then 1 else if 0 < br p (w (k / S.n)) (w (k % S.n)) then 0 else 1
  have N0 : 0 < S.n * S.n := by positivity
  have one : ev (S.n * S.n) val 1 = 1 := by have := ev_pow (N := S.n * S.n) (val := val) N0; simpa [val] using this
  have flip : ∀ (c : Prop) [Decidable c] {m r}, Is (S.n * S.n) val m r →
      Is (S.n * S.n) val (m ^^^ if c then 1 else 0) ((if c then -1 else 1) * r) := by
    intro c _ m r h
    split_ifs
    · have := h.flip one; rwa [neg_one_mul]
    · rwa [Nat.xor_zero, one_mul]
  have basic : ∀ i j, i < j → j < S.n → Is (S.n * S.n) val (2 ^ (i * S.n + j)) (br p (w i) (w j)) := by
    intro i j hij hj
    have hi := hij.trans hj
    have lt : i * S.n + j < S.n * S.n := by nlinarith
    have e0 : i * S.n + j ≠ 0 := by omega
    have e1 : (i * S.n + j) / S.n = i := by
      rw [mul_comm, Nat.mul_add_div n0, Nat.div_eq_of_lt hj, add_zero]
    have e2 : (i * S.n + j) % S.n = j := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    unfold Is
    rw [ev_pow lt]
    simp only [val, e0, ite_false, e1, e2]
    have ne : br p (w i) (w j) ≠ 0 := by
      rw [hw i hi, hw j hj]; exact u1 _ _ fun h => hij.ne (Fin.mk.inj_iff.1 h)
    split_ifs with c
    · simpa [sg] using c
    · have : br p (w i) (w j) < 0 := lt_of_le_of_ne (not_lt.1 c) ne
      simpa [sg] using this
  have bw : ∀ a b, br p (S.sgn a • w (S.var a)) (S.sgn b • w (S.var b)) = S.sgn a * S.sgn b * br p (w (S.var a)) (w (S.var b)) := by
    intro a b; rw [br_smul_left, br_smul_right]; ring
  have pw : ∀ a b, pl p (S.sgn a • w (S.var a)) (S.sgn b • w (S.var b)) = S.sgn a * S.sgn b * pl p (w (S.var a)) (w (S.var b)) := by
    intro a b; rw [pl_smul_left, pl_smul_right]; ring
  have rep : ∀ a b, ∃ r : ℝ, 0 < r ∧ br p (y a) (y b) = r * (S.sgn a * S.sgn b * br p (y (S.var a)) (y (S.var b))) ∧
      pl p (y a) (y b) = r * (S.sgn a * S.sgn b * pl p (y (S.var a)) (y (S.var b))) := by
    intro a b
    obtain ⟨r, r0, H⟩ := M.rep a
    obtain ⟨r', r0', H'⟩ := M.rep b
    refine ⟨r * r', mul_pos r0 r0', ?_, ?_⟩
    · rw [(H _).1, br_anti p (y b), (H' _).1, br_anti p (y (S.var a))]; ring
    · rw [(H _).2, pl_symm p (y b), (H' _).2, pl_symm p (y (S.var a))]; ring
  have sq : ∀ a b, (S.sgn a * S.sgn b) ^ 2 = 1 := by
    intro a b; rcases S.sgn_sq a with h | h <;> rcases S.sgn_sq b with h' | h' <;> rw [h, h'] <;> norm_num
  refine ⟨fun a => S.sgn a • w (S.var a), S.n * S.n, val, one, ?_, ?_, ?_⟩
  · intro a b m h
    obtain ⟨va, vb, -⟩ := dm_some h
    have es : S.sgn a * S.sgn b = if (xor (S.neg a) (S.neg b)) = true then -1 else 1 := by
      unfold Slots.sgn; cases S.neg a <;> cases S.neg b <;> simp
    show Is _ _ _ (br p (S.sgn a • w (S.var a)) (S.sgn b • w (S.var b)))
    rw [bw, es]
    unfold Slots.dm at h
    simp only [va, vb, and_self, ite_true] at h
    have key : ∀ c : Prop, [Decidable c] → ∀ m, (if S.var a < S.var b then some (2 ^ (S.var a * S.n + S.var b) ^^^ if c then 1 else 0)
        else if S.var b < S.var a then some ((2 ^ (S.var b * S.n + S.var a) ^^^ 1) ^^^ if c then 1 else 0) else none) = some m →
        Is (S.n * S.n) val m ((if c then -1 else 1) * br p (w (S.var a)) (w (S.var b))) := by
      intro c _ m h
      by_cases h1 : S.var a < S.var b
      · rw [ite_eq_left h1, Option.some.injEq] at h; subst h
        exact flip c (basic _ _ h1 vb)
      · by_cases h2 : S.var b < S.var a
        · rw [ite_eq_right h1, ite_eq_left h2, Option.some.injEq] at h; subst h
          have := flip c ((basic _ _ h2 va).flip one)
          rwa [← br_anti] at this
        · rw [ite_eq_right h1, ite_eq_right h2] at h; exact absurd h (by simp)
    exact key _ m h
  · intro a b m h ne
    obtain ⟨va, vb, -⟩ := dm_some h
    obtain ⟨r, r0, H, -⟩ := rep a b
    show SameSign (br p (S.sgn a • w (S.var a)) (S.sgn b • w (S.var b))) _
    have ne' : br p (y (S.var a)) (y (S.var b)) ≠ 0 := by intro e; rw [H, e] at ne; simp at ne
    have k := u2 ⟨S.var a, va⟩ ⟨S.var b, vb⟩ ne'
    rw [bw, H, hw _ va, hw _ vb]
    unfold SameSign at k ⊢
    have := mul_pos r0 k
    have s := sq a b
    calc (0 : ℝ) < _ := this
      _ = _ := by linear_combination (-(r * (br p (u ⟨S.var a, va⟩) (u ⟨S.var b, vb⟩) * br p (y (S.var a)) (y (S.var b))))) * s
  · intro a b m h lt
    obtain ⟨va, vb, -⟩ := dm_some h
    obtain ⟨r, r0, -, H⟩ := rep a b
    show pl p (S.sgn a • w (S.var a)) (S.sgn b • w (S.var b)) < 0
    have ne' : pl p (y (S.var a)) (y (S.var b)) ≠ 0 := by intro e; rw [H, e] at lt; simp at lt
    have k := u3 ⟨S.var a, va⟩ ⟨S.var b, vb⟩ ne'
    rw [pw, hw _ va, hw _ vb]
    unfold SameSign at k
    have := mul_pos r0 k
    have s := sq a b
    have h2 : 0 < (S.sgn a * S.sgn b * pl p (u ⟨S.var a, va⟩) (u ⟨S.var b, vb⟩)) * pl p (y a) (y b) := by
      rw [H]
      calc (0 : ℝ) < _ := this
        _ = _ := by linear_combination (-(r * (pl p (u ⟨S.var a, va⟩) (u ⟨S.var b, vb⟩) * pl p (y (S.var a)) (y (S.var b))))) * s
    exact neg_of_mul_pos_left h2 lt.le

/-! ### Every rule is sound -/

/-- What a state asserts. -/
structure Inv (S : Slots) (p : E) (y : ℕ → E) (N : ℕ) (val : ℕ → ZMod 2) (s : State) : Prop where
  zero : ∀ f ∈ s.zero, ev N val f = 0
  dots : ∀ q ∈ s.dots, Is N val q.2.2 ⟪y q.1, y q.2.1⟫_ℝ
  short : ∀ a ∈ s.short, Short p (y a)

def Good (S : Slots) (p : E) (y : ℕ → E) (N : ℕ) (val : ℕ → ZMod 2) : Out → Prop
  | .fail => True
  | .closed => False
  | .next s => Inv S p y N val s

section Rules
variable {y' : ℕ → E} {N : ℕ} {val : ℕ → ZMod 2} {s : State}

theorem Inv.known (I : Inv S p y N val s) {m : ℕ} (h : reduce s.zero m = 0) : ev N val m = 0 := by
  rw [← ev_reduce I.zero m, h, ev_zero]

theorem Inv.addZero (I : Inv S p y N val s) (one : ev N val 1 = 1) {m : ℕ} (h : ev N val m = 0) :
    Good S p y N val (addZero s m) := by
  have e := ev_reduce I.zero m
  unfold ProjectedSigns.addZero
  simp only
  split_ifs with h0 h1
  · exact I
  · show False
    rw [h1, one, h] at e; exact absurd e (by decide)
  · refine ⟨fun f hf => ?_, I.dots, I.short⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · rw [e, h]
    · exact I.zero f hf

theorem Inv.bind {o : Out} {f : State → Out} (h : Good S p y N val o) (H : ∀ s, Inv S p y N val s → Good S p y N val (f s)) :
    Good S p y N val (o.bind f) := by
  cases o with
  | fail => trivial
  | closed => exact h
  | next s => exact H s h

theorem Inv.dot (M : Model S p y) (I : Inv S p y N val s) {a b m : ℕ} (h : dot s a b = some m) : Is N val m ⟪y a, y b⟫_ℝ := by
  unfold ProjectedSigns.dot at h
  split_ifs at h with e
  · simp only [Option.some.injEq] at h; subst h; subst e
    exact Is.of_pos (inner_self_pos (ne_of_height (M.height a)))
  · split at h
    · rename_i q hq
      simp only [Option.some.injEq] at h; subst h
      have h1 := List.find?_some hq
      have h2 := I.dots q (List.mem_of_find?_eq_some hq)
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨h1, h3⟩ | ⟨h1, h3⟩
      · rwa [h1, h3] at h2
      · rw [h1, h3, real_inner_comm] at h2; exact h2
    · exact absurd h (by simp)

theorem Is.ne {m : ℕ} {r : ℝ} (h : Is N val m r) : r ≠ 0 := by rintro rfl; unfold Is at h; simp at h

theorem Inv.addDot (M : Model S p y) (I : Inv S p y N val s) (one : ev N val 1 = 1) {a b m : ℕ} (h : Is N val m ⟪y a, y b⟫_ℝ) :
    Good S p y N val (addDot S s a b m) := by
  unfold ProjectedSigns.addDot
  split_ifs with e
  · exact h.ne (M.edge a b e)
  · split
    · rename_i m' hm
      exact I.addZero one (h.eq (I.dot M hm) (mul_self_pos.2 h.ne))
    · refine ⟨I.zero, fun q hq => ?_, I.short⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact h
      · exact I.dots q hq

theorem Inv.zeroOr (M : Model S p y) (I : Inv S p y N val s) {a b g : ℕ} (h : zeroOr S s a b g = true) :
    ⟪y a, y b⟫_ℝ = 0 ∨ Is N val g ⟪y a, y b⟫_ℝ := by
  unfold ProjectedSigns.zeroOr at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (M.edge a b h)
  · split at h
    · rename_i m hm
      right
      have h1 := I.known (beq_iff_eq.1 h)
      have h2 := I.dot M hm
      rw [ev_xor] at h1
      have : ev N val m = ev N val g := by revert h1; generalize ev N val m = x; generalize ev N val g = z; revert x z; decide
      unfold Is at h2 ⊢; rwa [← this]
    · exact absurd h (by simp)

theorem nonpos (one : ev N val 1 = 1) {r : ℝ} (h : r = 0 ∨ Is N val 1 r) : r ≤ 0 := by
  rcases h with h | h
  · exact h.le
  · exact (h.neg.1 one).le

theorem nonpos_of {g : ℕ} (one : ev N val g = 1) {r : ℝ} (h : r = 0 ∨ Is N val g r) : r ≤ 0 := by
  rcases h with h | h
  · exact h.le
  · exact (h.neg.1 one).le

theorem Model.br_ne (M : Model S p y) {i a b : ℕ} (ia : S.edge i a = true) (ib : S.edge i b = true) (o : S.off a b = true) :
    br p (y a) (y b) ≠ 0 :=
  neighbours_ne (M.height i).ne' (ne_of_height (M.height a)) (M.off o) (M.edge i a ia) (M.edge i b ib)

theorem step_sound (M : Model S p y) (F : Formal S p y y' N val) (I : Inv S p y N val s) (r : Rule) :
    Good S p y N val (step S s r) := by
  have one := F.one
  cases r with
  | walk a i j b =>
    simp only [step]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨ai, ij⟩, jb⟩, aj⟩, bi⟩ := h
      split
      · rename_i m m' h1 h2
        have oai := M.edge _ _ ai
        have oij := M.edge _ _ ij
        have ojb := M.edge _ _ jb
        have n1 : br p (y a) (y j) ≠ 0 :=
          neighbours_ne (M.height i).ne' (ne_of_height (M.height a)) (M.off aj) (sym0 oai) oij
        have n2 : br p (y i) (y b) ≠ 0 := fun e =>
          neighbours_ne (M.height j).ne' (ne_of_height (M.height b)) (M.off bi) ojb (sym0 oij) (by rw [br_anti, e, neg_zero])
        have k1 := (F.is h1).congr (F.agree h1 n1)
        have k2 := (F.is h2).congr (F.agree h2 n2)
        refine I.addDot M one ((k1.xor k2).congr ?_)
        have w := walk_identity p oai oij ojb
        have hh := mul_pos (M.height i) (M.height j)
        unfold SameSign
        have : 0 < (br p (y a) (y j) * br p (y i) (y b)) ^ 2 := by have := mul_ne_zero n1 n2; positivity
        rw [w] at this ⊢
        have : 0 < (⟪y a, y b⟫_ℝ * (⟪p, y i⟫_ℝ * ⟪p, y j⟫_ℝ) * ⟪y a, y b⟫_ℝ) * (⟪p, y i⟫_ℝ * ⟪p, y j⟫_ℝ) := by nlinarith
        exact pos_of_mul_pos_left this hh.le
      · trivial
    · trivial
  | tri a b c =>
    simp only [step]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨ab, bc⟩, ca⟩ := h
      split
      · rename_i f g k h1 h2 h3
        have q1 := F.plane h1 (pl_neg (M.height a) (M.height b) (M.edge _ _ ab))
        have q2 := F.plane h2 (pl_neg (M.height b) (M.height c) (M.edge _ _ bc))
        have q3 := F.plane h3 (pl_neg (M.height c) (M.height a) (M.edge _ _ ca))
        obtain ⟨t1, t2⟩ := plane_triangle q1 q2 q3 (F.is h1).ne (F.is h2).ne (F.is h3).ne
        exact Inv.bind (I.addZero one ((F.is h1).eq (F.is h2) t1)) fun s' I' => I'.addZero one ((F.is h2).eq (F.is h3) t2)
      · trivial
    · trivial
  | opp i a b =>
    simp only [step]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨ia, ib⟩ := h
      split
      · rename_i f g k h1 h2 h3
        split_ifs with e
        · have e' := I.known e
          have q1 := F.plane h1 (pl_neg (M.height i) (M.height a) (M.edge _ _ ia))
          have q2 := F.plane h2 (pl_neg (M.height i) (M.height b) (M.edge _ _ ib))
          have o : OppSign (br p (y' i) (y' a)) (br p (y' i) (y' b)) := by
            refine ((F.is h1).xor (F.is h2)).neg.1 ?_
            rw [ev_xor, one] at e'
            generalize ev N val (f ^^^ g) = x at e'; revert x; decide
          exact I.addZero one ((F.is h3).eq (F.is h1) (plane_quarter q1 q2 o))
        · trivial
      · trivial
    · trivial
  | same i a b =>
    simp only [step]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨ia, ib⟩ := h
      split
      · rename_i f g h1 h2
        split_ifs with e
        · have o : 0 < br p (y' i) (y' a) * br p (y' i) (y' b) := ((F.is h1).xor (F.is h2)).pos.1 (I.known e)
          refine I.addDot M one (Is.of_pos (quarter_same (M.height i) (M.height a) (M.height b) (M.edge _ _ ia) (M.edge _ _ ib) ?_))
          by_contra c
          have c := not_le.1 c
          have n1 : br p (y i) (y a) ≠ 0 := fun e => by rw [e, zero_mul] at c; exact lt_irrefl _ c
          have n2 : br p (y i) (y b) ≠ 0 := fun e => by rw [e, mul_zero] at c; exact lt_irrefl _ c
          have k1 := F.agree h1 n1
          have k2 := F.agree h2 n2
          unfold SameSign at k1 k2
          have := mul_pos k1 k2
          have := mul_neg_of_pos_of_neg o c
          linarith
        · trivial
      · trivial
    · trivial
  | four a b c d =>
    simp only [step]
    split
    · rename_i ab cd ac bd ad bc h1 h2 h3 h4 h5 h6
      split_ifs with e
      · have k1 := (F.is h1).xor (F.is h2)
        have k2 := ((F.is h3).xor (F.is h4)).flip one
        have k3 := (F.is h5).xor (F.is h6)
        have s1 : SameSign _ _ := (k1.xor k2).pos.1 (I.known e)
        have o := plane_four p (y' a) (y' b) (y' c) (y' d) s1
        refine I.addZero one ?_
        rw [ev_xor, one, (k3.xor k1).neg.2 o]; decide
      · trivial
    · trivial
  | nbr i a b c z =>
    simp only [step]
    by_cases h : (S.edge i a && S.edge i b && S.edge i c && S.off a b && S.off b c && S.off c a) = true
    · rw [ite_eq_left h]
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨ia, ib⟩, ic⟩, oab⟩, obc⟩, oca⟩ := h
      have T := three_neighbours p (y z) (ne_of_height (M.height i)) (M.edge _ _ ia) (M.edge _ _ ib) (M.edge _ _ ic)
      have nab := M.br_ne ia ib oab
      have nbc := M.br_ne ib ic obc
      have nca := M.br_ne ic ia oca
      split
      · rename_i bc ca ab h1 h2 h3
        have k1 := (F.is h1).congr (F.agree h1 nbc)
        have k2 := (F.is h2).congr (F.agree h2 nca)
        have k3 := (F.is h3).congr (F.agree h3 nab)
        -- the last step: the third term is the opposite of a term with sign `m`
        have last : ∀ {m : ℕ} {x : ℝ}, Is N val m x → OppSign (br p (y a) (y b) * ⟪y c, y z⟫_ℝ) x →
            Is N val ((m ^^^ 1) ^^^ ab) ⟪y c, y z⟫_ℝ := by
          intro m x hm o
          refine ((hm.flip one).xor k3).congr ?_
          unfold OppSign at o; unfold SameSign; linarith
        by_cases az : S.edge a z = true
        · rw [ite_eq_left az]
          by_cases bz : S.edge b z = true
          · rw [ite_eq_left bz]
            split_ifs with cz
            · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 cz
              rw [M.edge _ _ az, M.edge _ _ bz, mul_zero, mul_zero, zero_add, zero_add] at T
              exact mul_ne_zero nab (I.dot M hm).ne T
            · trivial
          · rw [ite_eq_right bz]
            split
            · rename_i g hg
              have kg := k2.xor (I.dot M hg)
              rw [M.edge _ _ az, mul_zero, zero_add] at T
              refine I.addDot M one (last kg ?_)
              unfold OppSign
              have : br p (y a) (y b) * ⟪y c, y z⟫_ℝ = -(br p (y c) (y a) * ⟪y b, y z⟫_ℝ) := by linarith
              rw [this]; have := mul_self_pos.2 kg.ne; linarith
            · trivial
        · rw [ite_eq_right az]
          split
          · trivial
          · rename_i f hf
            have kf := k1.xor (I.dot M hf)
            by_cases bz : S.edge b z = true
            · rw [ite_eq_left bz]
              rw [M.edge _ _ bz, mul_zero, add_zero] at T
              refine I.addDot M one (last kf ?_)
              unfold OppSign
              have : br p (y a) (y b) * ⟪y c, y z⟫_ℝ = -(br p (y b) (y c) * ⟪y a, y z⟫_ℝ) := by linarith
              rw [this]; have := mul_self_pos.2 kf.ne; linarith
            · rw [ite_eq_right bz]
              split
              · trivial
              · rename_i g hg
                have kg := k2.xor (I.dot M hg)
                split_ifs with e
                · exact I.addDot M one (last kf (third_opposite T ((kf.xor kg).pos.1 (I.known e))))
                · trivial
      · trivial
    · rw [ite_eq_right h]; trivial
  | full a b c z =>
    simp only [step]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨ab, ac⟩, bc⟩, az⟩, bz⟩ := h
      exact I.addDot M one (Is.of_pos (full_positive (M.height a) (M.height b) (M.height c) (M.edge _ _ ab) (M.edge _ _ ac)
        (M.edge _ _ bc) (M.height z) (nonpos one (I.zeroOr M az)) (nonpos one (I.zeroOr M bz))))
    · trivial
  | fullEq a b c z g =>
    simp only [step]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨ab, ac⟩, bc⟩, az⟩, bz⟩, cz⟩ := h
      refine I.addZero one ((two_cases _).resolve_right fun e => ?_)
      have := full_positive (M.height a) (M.height b) (M.height c) (M.edge _ _ ab) (M.edge _ _ ac)
        (M.edge _ _ bc) (M.height z) (nonpos_of e (I.zeroOr M az)) (nonpos_of e (I.zeroOr M bz))
      exact absurd this (not_lt.2 (nonpos_of e (I.zeroOr M cz)))
    · trivial
  | pair t u z =>
    simp only [step]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      exact I.addDot M one (Is.of_pos ((M.pairs _ _ h.1).positive (M.height z) (nonpos one (I.zeroOr M h.2))))
    · trivial
  | pairEq t u z g =>
    simp only [step]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨tu, tz⟩, uz⟩ := h
      refine I.addZero one ((two_cases _).resolve_right fun e => ?_)
      exact absurd ((M.pairs _ _ tu).positive (M.height z) (nonpos_of e (I.zeroOr M tz))) (not_lt.2 (nonpos_of e (I.zeroOr M uz)))
    · trivial
  | cross a a' b b' =>
    simp only [step]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, ab⟩, o⟩ := h
      exact I.addDot M one (Is.of_pos (contact_opposite (M.pairs _ _ h1) (M.pairs _ _ h2) (M.edge _ _ ab) (M.off o)))
    · trivial
  | short t u v =>
    simp only [step]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, o⟩ := h
      exact I.addDot M one (Is.of_pos (short_positive (M.pairs _ _ h1) (M.height v) (I.short _ h2) (I.short _ h3) (M.off o)))
    · trivial
  | side k i =>
    have fails : ∀ l, OnSide p y l → sideFails S s l = true → False := by
      intro l o h1
      unfold sideFails at h1
      split at h1
      · rename_i m hm
        have h2 := I.known (beq_iff_eq.1 h1)
        unfold OnSide at o
        split_ifs at o h2 with e
        · have k := ((F.is hm).congr (F.agree hm o.ne')).pos.2 o
          rw [ev_xor, one, k] at h2; exact absurd h2 (by decide)
        · have k := ((F.is hm).congr (F.agree hm o.ne)).neg.2 o
          rw [Nat.xor_zero, k] at h2; exact absurd h2 (by decide)
      · exact absurd h1 (by simp)
    simp only [step]
    split
    · rename_i c hc
      by_cases h : (c.eraseIdx i).all (sideFails S s) = true
      · rw [ite_eq_left h]
        split
        · rename_i l hl
          split
          · rename_i m hm
            obtain ⟨l', hl', o⟩ := M.sides c (List.mem_of_getElem? hc)
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl'
            by_cases e : j = i
            · rw [e, hl, Option.some.injEq] at hj
              subst hj
              refine I.addZero one ?_
              unfold OnSide at o
              split_ifs at o ⊢ with e
              · have k := ((F.is hm).congr (F.agree hm o.ne')).pos.2 o
                rw [Nat.xor_zero, k]
              · have k := ((F.is hm).congr (F.agree hm o.ne)).neg.2 o
                rw [ev_xor, one, k]; decide
            · exact absurd (List.all_eq_true.1 h l' (List.mem_eraseIdx_iff_getElem?.2 ⟨j, e, hj⟩)) fun h1 => fails l' o h1
          · trivial
        · trivial
      · rw [ite_eq_right h]; trivial
    · trivial

theorem run_sound (M : Model S p y) (F : Formal S p y y' N val) (c : Cert) :
    ∀ s, Inv S p y N val s → run S c s = true → False := by
  induction c with
  | stop => intro s _ h; exact absurd h (by simp [run])
  | rule r c ih =>
    intro s I h
    have g := step_sound M F I r
    unfold run at h
    split at h
    · exact absurd h (by simp)
    · rename_i e; rw [e] at g; exact g
    · rename_i s' e; rw [e] at g; exact ih s' g h
  | split m c₀ c₁ ih₀ ih₁ =>
    intro s I h
    unfold run at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h0, h1⟩ := h
    rcases two_cases (ev N val m) with e | e
    · have g := I.addZero F.one e
      split at h0
      · exact absurd h0 (by simp)
      · rename_i e'; rw [e'] at g; exact g
      · rename_i s' e'; rw [e'] at g; exact ih₀ s' g h0
    · have g := I.addZero F.one (m := m ^^^ 1) (by rw [ev_xor, e, F.one]; decide)
      split at h1
      · exact absurd h1 (by simp)
      · rename_i e'; rw [e'] at g; exact g
      · rename_i s' e'; rw [e'] at g; exact ih₁ s' g h1
  | short t u c₀ c₁ ih₀ ih₁ =>
    intro s I h
    unfold run at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h, h0⟩, h1⟩ := h
    rcases (M.pairs _ _ h).short with k | k
    · refine ih₀ { s with short := t :: s.short } ⟨I.zero, I.dots, fun a ha => ?_⟩ h0
      rcases List.mem_cons.1 ha with rfl | ha
      · exact k
      · exact I.short a ha
    · refine ih₁ { s with short := u :: s.short } ⟨I.zero, I.dots, fun a ha => ?_⟩ h1
      rcases List.mem_cons.1 ha with rfl | ha
      · exact k
      · exact I.short a ha

end Rules

/-- **Soundness.**  If the checker accepts a certificate for `S`, no pole and no real vectors have the right angles and the blocker sides
of `S`. -/
theorem check_sound {S : Slots} {c : Cert} (h : check S c = true) (p : E) (y : ℕ → E) : ¬Realises S p y := by
  intro R
  unfold check at h
  rw [Bool.and_eq_true] at h
  have M := R.model h.1
  obtain ⟨y', N, val, F⟩ := M.formal h.1
  exact run_sound M F c _ ⟨by simp, by simp, by simp⟩ h.2

end ProjectedSigns
