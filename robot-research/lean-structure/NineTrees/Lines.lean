import NineTrees.Statement
import CaseTrees.Frame
import ThirtyContacts.Exact

/-! # The 27 rays with a table of common normals as a `CaseTrees.Frame`

`Listed`: what the kernel checks about a list `L` and the tables of the engine; `Listed.colourable`: with a list of accepted certificates, at most four further rays leave a colouring. -/

open scoped InnerProductSpace
open TriangleRules SevenAndThree ThirtyContacts CaseTrees

namespace NineTrees

/-- `f p k`, `f q (k + 1)`, … for the members `p`, `q`, … of a list. -/
def allP (f : ℕ × ℕ → ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | p :: l, k => f p k && fo (k +. 1) (allP f l)
theorem allP_good {f : ℕ × ℕ → ℕ → Bool} : ∀ {l : List (ℕ × ℕ)} {k : ℕ}, allP f l k = true → ∀ i < l.length, f (l.getD i (0, 0)) (k + i) = true
  | [], _, _, i, hi => by simp at hi
  | p :: l, k, h, i, hi => by
    simp only [allP, fo_eq, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      have := allP_good h.2 i (by simpa using hi)
      rw [add_eq, show k + 1 + i = k + (i + 1) by omega] at this; simpa using this

/-- Two old rays have a common old neighbour, or a line of the list is at right angles to both. -/
def coverOK (P : Pat) (nb len a b : ℕ) : Bool := a =. b || !(r32 nb a &. r32 nb b =. 0) || fo (P.ha a &. P.ha b) fun s => !(s =. 0) && fo (Nat.log2 s) fun k => Nat.ble 28 k && Nat.blt (k -. 28) len

/-- The checks for the graph `m`. -/
structure Listed (P : Pat) (nb eD : ℕ) (m : Fin 78) (L : List (ℕ × ℕ)) : Prop where
  cover : (allN 27 fun a => allN 27 fun b => coverOK P nb L.length a b) = true
  rows : allP (fun p k => (P.su k =. p.1) && (r256 eD k =. (p.2 *. Nat.pow 2 28)) && Nat.blt p.2 (Nat.pow 2 L.length)) L 28 = true
  one : (allN 27 fun a => P.su a =. Nat.pow 2 a) = true
  zero : P.su 27 = 0
  nbs : (allN 27 fun a => Nat.shiftRight (r32 nb a) 27 =. 0) = true
  old : (allN 27 fun a => allN 27 fun b => (Nat.testBit ((ExtremeEights.graphs.getD m []).getD a 0) b) == (r32 nb a) TB b) = true

section
variable {V : Type} {x : V → E} {q : Fin 27 → V} {m : Fin 78} {N : ℕ → E}

/-- The old ray number `i`. -/
def oldRay (q : Fin 27 → V) (i : ℕ) : V := if h : i < 27 then q ⟨i, h⟩ else q 0
theorem oldRay_fin (n : Fin 27) : oldRay q n = q n := dif_pos n.2

/-- `x v` is on the line of `N k`. -/
def On (x : V → E) (N : ℕ → E) (v : V) (k : ℕ) : Prop := ∃ r : ℝ, r ≠ 0 ∧ x v = r • N k

open Classical in
/-- The kind of a further ray. -/
noncomputable def kindOf (x : V → E) (q : Fin 27 → V) (N : ℕ → E) (len : ℕ) (v : V) : ℕ :=
  if h : ∃ k < len, On x N v k then 28 + h.choose else if h : ∃ a < 27, ⟪x v, x (oldRay q a)⟫_ℝ = 0 then h.choose else 27

variable {P : Pat} {nb eD nt : ℕ} {L : List (ℕ × ℕ)}

theorem Listed.frame (K : Listed P nb eD m L) (T : Tables P 27 nt nb eD) (hL : L.length + 28 = nt) (hx : RealRays x) (g : ExtremeEights.IsGraph x m q) (h : Normals x q L N) :
    Frame P 27 nt nb eD (fun v w => ⟪x v, x w⟫_ℝ = 0) (oldRay q) (kindOf x q N L.length) := by
  classical
  have fin : ∀ {i} (hi : i < 27), oldRay q i = q ⟨i, hi⟩ := fun hi => oldRay_fin ⟨_, hi⟩
  have sym : ∀ {u v : E}, ⟪u, v⟫_ℝ = 0 → ⟪v, u⟫_ℝ = 0 := fun k => by rw [real_inner_comm]; exact k
  have irr : ∀ {u}, ¬⟪x u, x u⟫_ℝ = 0 := fun {u} k => hx.1 u (inner_self_eq_zero.1 k)
  have sq : ∀ {u v p q}, u ≠ v → ⟪x u, x p⟫_ℝ = 0 → ⟪x v, x p⟫_ℝ = 0 → ⟪x u, x q⟫_ℝ = 0 → ⟪x v, x q⟫_ℝ = 0 → p = q := fun {u v p q} n k1 k2 k3 k4 => by
    by_contra ne
    obtain ⟨r, e⟩ := parallel (indep hx.1 hx.2 n) (hx.1 p) (sym k3) (sym k4) (sym k1) (sym k2)
    exact hx.2 p q ne r e
  have inj : ∀ {i j}, i < 27 → j < 27 → oldRay q i = oldRay q j → i = j := fun {i j} hi hj e => by
    rw [fin hi, fin hj] at e; exact congrArg Fin.val (g.inj e)
  have old : ∀ {i j}, i < 27 → j < 27 → (⟪x (oldRay q i), x (oldRay q j)⟫_ℝ = 0 ↔ (r32 nb i) TB j = true) := fun {i j} hi hj => by
    rw [fin hi, fin hj, g.angle, ← eq_of_beq (allN_good (allN_good K.old i hi) j hj)]; rfl
  have rows : ∀ {k}, k < L.length → P.su (28 + k) = (L.getD k (0, 0)).1 ∧ r256 eD (28 + k) = (L.getD k (0, 0)).2 * 2 ^ 28 ∧ (L.getD k (0, 0)).2 < 2 ^ L.length := fun {k} hk => by
    have := allP_good K.rows k hk
    simp only [Bool.and_eq_true, beq_iff, blt_iff] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have pt : ∀ {k}, k < L.length → ∀ a < 27, (⟪N k, x (oldRay q a)⟫_ℝ = 0 ↔ (P.su (28 + k)) TB a = true) := fun {k} hk a ha => by
    rw [fin ha, (h k hk).2.1, (rows hk).1, tb_eq]
  have shift : ∀ {k l}, k < L.length → ((r256 eD (28 + k)) TB (28 + l) = true ↔ (L.getD k (0, 0)).2.testBit l = true) := fun {k l} hk => by
    rw [(rows hk).2.1, tb_eq, Nat.testBit_mul_two_pow]; simp
  have only : ∀ {k j}, k < L.length → (r256 eD (28 + k)) TB j = true → ∃ l < L.length, j = 28 + l := fun {k j} hk hj => by
    rw [(rows hk).2.1, tb_eq, Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_iff] at hj
    refine ⟨j - 28, ?_, by omega⟩
    by_contra n
    rw [Nat.testBit_lt_two_pow ((rows hk).2.2.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 n)))] at hj
    exact absurd hj.2 (by decide)
  have dir : ∀ {v w : V} {k l}, On x N v k → On x N w l → (⟪x v, x w⟫_ℝ = 0 ↔ ⟪N k, N l⟫_ℝ = 0) := fun {v w k l} ⟨r, r0, hr⟩ ⟨s, s0, hs⟩ => by
    rw [hr, hs, real_inner_smul_left, real_inner_smul_right, mul_eq_zero, or_iff_right r0, mul_eq_zero, or_iff_right s0]
  have dirL : ∀ {v : V} {k} {u : E}, On x N v k → (⟪x v, u⟫_ℝ = 0 ↔ ⟪N k, u⟫_ℝ = 0) := fun {v k u} ⟨r, r0, hr⟩ => by rw [hr, real_inner_smul_left, mul_eq_zero, or_iff_right r0]
  have line : ∀ {v a : V} {b : E} {k}, LinearIndependent ℝ ![x a, b] → k < L.length → ⟪x v, x a⟫_ℝ = 0 → ⟪x v, b⟫_ℝ = 0 → ⟪N k, x a⟫_ℝ = 0 → ⟪N k, b⟫_ℝ = 0 → On x N v k := fun {v a b k} li hk h1 h2 h3 h4 => by
    obtain ⟨r, hr⟩ := parallel li (h k hk).1 h1 h2 h3 h4
    exact ⟨r, fun z => hx.1 v (by rw [hr, z, zero_smul]), hr⟩
  have two : ∀ {v a b}, New 27 (oldRay q) v → a < 27 → b < 27 → a ≠ b → ⟪x v, x (oldRay q a)⟫_ℝ = 0 → ⟪x v, x (oldRay q b)⟫_ℝ = 0 → ∃ k < L.length, On x N v k := fun {v a b} hv ha hb ab ka kb => by
    have ne : oldRay q a ≠ oldRay q b := fun e => ab (inj ha hb e)
    have t := allN_good (allN_good K.cover a ha) b hb
    simp only [coverOK, fo_eq] at t
    rw [beq_false.2 ab, Bool.false_or] at t
    cases z : (r32 nb a &. r32 nb b =. 0)
    · obtain ⟨c, hc⟩ := exists_tb z
      rw [tb_and, Bool.and_eq_true] at hc
      have lc : c < 27 := by
        by_contra n
        have y : (Nat.shiftRight (r32 nb a) 27) TB (c - 27) = true := by
          have := hc.1
          rw [tb_eq] at this ⊢; show Nat.testBit (_ >>> 27) _ = true
          rw [Nat.testBit_shiftRight, show 27 + (c - 27) = c by omega]; exact this
        rw [beq_iff.1 (allN_good K.nbs a ha), tb_zero] at y; cases y
      exact (hv c lc (sq ne ((old ha lc).2 hc.1) ((old hb lc).2 hc.2) (sym ka) (sym kb))).elim
    · rw [z, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, blt_iff] at t
      have s0 : (P.ha a &. P.ha b) ≠ 0 := beq_false.1 t.1
      have top : (P.ha a &. P.ha b) TB (Nat.log2 (P.ha a &. P.ha b)) = true := by rw [tb_eq]; exact Nat.testBit_log2 s0
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le t.2.1
      rw [hk, sub_eq, Nat.add_sub_cancel_left] at t
      rw [hk, tb_and, Bool.and_eq_true] at top
      have sup := allN_good T.sup (28 + k) (by have := t.2.2; omega)
      simp only [supOK, fo_eq, Bool.and_eq_true] at sup
      have s1 := eq_of_beq (allN_good sup.2 a ha); have s2 := eq_of_beq (allN_good sup.2 b hb)
      exact ⟨k, t.2.2, line (indep hx.1 hx.2 ne) t.2.2 ka kb ((pt t.2.2 a ha).2 (s1.trans top.1)) ((pt t.2.2 b hb).2 (s2.trans top.2))⟩
  have kd : ∀ {v}, New 27 (oldRay q) v → (∃ k < L.length, On x N v k ∧ kindOf x q N L.length v = 28 + k) ∨
      (¬∃ k < L.length, On x N v k) ∧ ((∃ a < 27, ⟪x v, x (oldRay q a)⟫_ℝ = 0 ∧ kindOf x q N L.length v = a) ∨ (¬∃ a < 27, ⟪x v, x (oldRay q a)⟫_ℝ = 0) ∧ kindOf x q N L.length v = 27) := fun {v} hv => by
    unfold kindOf
    split_ifs with h1 h2
    · exact Or.inl ⟨_, h1.choose_spec.1, h1.choose_spec.2, rfl⟩
    · exact Or.inr ⟨h1, Or.inl ⟨_, h2.choose_spec.1, h2.choose_spec.2, rfl⟩⟩
    · exact Or.inr ⟨h1, Or.inr ⟨h2, rfl⟩⟩
  have big : ∀ {v}, New 27 (oldRay q) v → 27 < kindOf x q N L.length v → ∃ k < L.length, On x N v k ∧ kindOf x q N L.length v = 28 + k := fun {v} hv l => by
    rcases kd hv with q | ⟨-, ⟨a, ha, -, q⟩ | ⟨-, q⟩⟩; exacts [q, by omega, by omega]
  refine ⟨sym, irr, sq, inj, old, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases kd hv with ⟨k, hk, -, e⟩ | ⟨-, ⟨a, ha, -, e⟩ | ⟨-, e⟩⟩ <;> omega
  · intro v a hv ha
    rcases kd hv with ⟨k, hk, on, e⟩ | ⟨no, ⟨b, hb, kb, e⟩ | ⟨none, e⟩⟩
    · rw [e, ← pt hk a ha]; exact dirL on
    · rw [e, beq_iff.1 (allN_good K.one b hb), tb_pow, decide_eq_true_iff]
      refine ⟨fun ka => ?_, fun e => e ▸ kb⟩
      by_contra ne; exact no (two hv hb ha ne kb ka)
    · rw [e, K.zero, tb_zero]; exact ⟨fun ka => (none ⟨a, ha, ka⟩).elim, fun e => by cases e⟩
  · intro v w hv hw l e
    obtain ⟨k, hk, ⟨r, r0, hr⟩, k'⟩ := big hv l
    obtain ⟨k2, hk2, ⟨s, s0, hs⟩, k2'⟩ := big hw (e ▸ l)
    have : k = k2 := by omega
    subst this
    by_contra ne
    exact hx.2 v w ne (s * r⁻¹) (by rw [hs, hr, smul_smul, inv_mul_cancel_right₀ r0])
  · intro v w hv hw l l'
    obtain ⟨k, hk, on, k'⟩ := big hv l
    obtain ⟨k2, hk2, on2, k2'⟩ := big hw l'
    rw [k', k2', shift hk, ← (h k hk).2.2 k2 hk2]; exact dir on on2
  · intro v w j hv hw l l' H k1 k2
    obtain ⟨k, hk, on, k'⟩ := big hv l
    rw [k'] at k1
    obtain ⟨i, hi, rfl⟩ := only hk k1
    rcases kd hw with ⟨j', -, -, e⟩ | ⟨no, ⟨a, ha, ka, qa⟩ | ⟨-, e⟩⟩
    · omega
    · rw [qa] at k2
      have su : (P.su (28 + i)) TB a = true := by
        have := allN_good T.sup (28 + i) (by omega)
        simp only [supOK, fo_eq, Bool.and_eq_true] at this
        exact (eq_of_beq (allN_good this.2 a ha)).trans k2
      have y1 : ⟪N i, x v⟫_ℝ = 0 := sym ((dirL on).2 (((h k hk).2.2 i hi).2 ((shift hk).1 k1)))
      exact no ⟨i, hi, line (indep hx.1 hx.2 fun e => hv a ha e.symm) hi (sym H) ka y1 ((pt hi a ha).2 su)⟩
    · omega

/-- **At most four further rays.** -/
theorem Listed.colourable (K : Listed P nb eD m (normals.getD m [])) (T : Tables P 27 nt nb eD) (hL : (normals.getD m []).length + 28 = nt) {s j : ℕ} {B : Bin} (h : Part P 4 B 0 s) (hj : j < s)
    (e : (decode P.w B j).o = [] ∧ (decode P.w B j).M = []) : Extends m := fun V _ x q N hx g n c => by
  obtain ⟨S, h1, h2⟩ := (K.frame T hL hx g n).colouring T h hj e.1 e.2 c
  exact ⟨{v | S v}, fun u hu v hv => h1 u v hu hv, h2⟩
end

end NineTrees
