import MarkovOrbit.System
import EqualProducts.Core
/-! The 24 signed permutations of the axes act on systems and on records. -/
open EqualProducts
namespace MarkovOrbit

/-- The number of the image of ray `n` under the signed permutation number `t`. -/
def mv (t n : Nat) : Nat := Nat.land (Nat.shiftRight mvT (Nat.add (Nat.mul 1064 t) (Nat.mul 8 n))) 255
def zsg (b : Bool) : ℤ := bif b then -1 else 1

theorem mv_table : ∀ t ∈ List.range 24, ∀ n ∈ List.range 133, mv t n < 133 ∧
    ((∀ i, tv (mv t n) i = zsg (ng (tf t) (tg t) i) * tv n (pm (tp t) i)) ∨
      ∀ i, tv (mv t n) i = -(zsg (ng (tf t) (tg t) i) * tv n (pm (tp t) i))) := by decide +kernel
theorem back_lo : ∀ p ∈ List.range 24, ∀ b ∈ List.range 61, back p b < 61 ∧ mv p (back p b) = b := by decide +kernel
theorem back_hi : ∀ p ∈ List.range 24, ∀ b ∈ List.range 85, 61 ≤ b → 61 ≤ back p b ∧ mv p (back p b - 24) = b - 24 := by
  decide +kernel
theorem mv_HW : ∀ t ∈ List.range 24, ∀ n ∈ List.range 133, (61 ≤ n → n < 85 → 61 ≤ mv t n ∧ mv t n < 85) ∧ (85 ≤ n → 85 ≤ mv t n) := by
  decide +kernel

theorem zsg_sgn (b : Bool) : ((zsg b : ℤ) : ℝ) = sgn b := by cases b <;> simp [zsg, sgn]

/-- The signed permutation number `t` on vectors. -/
theorem On.mv {v : R3} {n t : ℕ} (h : On v n) (ht : t < 24) : On (actT t v) (mv t n) := by
  obtain ⟨h1, h2⟩ := mv_table t (List.mem_range.2 ht) n (List.mem_range.2 h.1)
  obtain ⟨-, r, hr, e⟩ := h
  rcases h2 with h2 | h2
  · refine ⟨h1, r, hr, fun i => ?_⟩
    rw [h2]; push_cast; rw [zsg_sgn]
    show sgn _ * v _ = _
    rw [e]; ring
  · refine ⟨h1, -r, neg_ne_zero.2 hr, fun i => ?_⟩
    rw [h2]; push_cast; rw [zsg_sgn]
    show sgn _ * v _ = _
    rw [e]; ring

variable {σ : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℝ} (he : ∀ i, ε i = 1 ∨ ε i = -1)
include he

theorem Mk.act {v : R3} (h : Mk v) : Mk (act σ ε v) := by
  obtain ⟨m, t, hm, ht, e⟩ := h
  have hz : ∀ i, ∃ z : ℤ, (z = 1 ∨ z = -1) ∧ (z : ℝ) = ε i := by
    intro i; rcases he i with h | h <;> rw [h]
    exacts [⟨1, .inl rfl, by simp⟩, ⟨-1, .inr rfl, by simp⟩]
  choose z z1 z2 using hz
  have ab : ∀ i, |z i * m (σ i)| = |m (σ i)| := by
    intro i; rcases z1 i with h | h <;> rw [h] <;> simp
  have sq : ∀ i, (z i * m (σ i)) ^ 2 = m (σ i) ^ 2 := by
    intro i; rcases z1 i with h | h <;> rw [h] <;> ring
  refine ⟨fun i => z i * m (σ i), t, ⟨fun i => ?_, ?_, fun i j ij => ?_⟩, ht, fun i => ?_⟩
  · refine mul_ne_zero ?_ (hm.ne _)
    rcases z1 i with h | h <;> rw [h] <;> norm_num
  · simp only [ab, sq]
    have q := hm.eq
    have s1 := Equiv.sum_comp σ fun i => m i ^ 2
    have s2 := Equiv.prod_comp σ fun i => |m i|
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at s1
    rw [Fin.prod_univ_three, Fin.prod_univ_three] at s2
    rw [s1, s2]; exact q
  · have c := hm.cop (σ i) (σ j) fun h => ij (σ.injective h)
    have u : ∀ i, IsUnit (z i) := fun i => by rcases z1 i with h | h <;> rw [h] <;> decide
    exact (isCoprime_mul_unit_left_left (u i) _ _).2 ((isCoprime_mul_unit_left_right (u j) _ _).2 c)
  · show ε i * v (σ i) = _
    rw [e]; push_cast; rw [z2]; ring

theorem Sys.act {W : Type} {y : W → R3} (S : Sys y) : Sys fun w => act σ ε (y w) where
  ne := fun v h => S.ne v (by
    ext i; have := congrFun h (σ.symm i); unfold EqualProducts.act at this
    simpa [act_ne he] using this)
  npar := fun v w hvw r h => S.npar v w hvw r fun i => by
    have := h (σ.symm i); unfold EqualProducts.act at this
    rw [Equiv.apply_symm_apply] at this
    exact mul_left_cancel₀ (act_ne he (σ.symm i)) (by linarith)
  int := fun v h => (S.int v (act_in h)).act he
  uncol := fun s hs => by
    simp only [act_dot he] at hs ⊢; exact S.uncol s hs
  base := fun v => by simp only [act_dot he]; exact S.base v
  third := fun v a b => by simp only [act_dot he]; exact S.third v a b

omit he in
theorem signs (t : ℕ) (i : Fin 3) : sgn (ng (tf t) (tg t) i) = 1 ∨ sgn (ng (tf t) (tg t) i) = -1 := sgn_or _

omit he in
/-- The record of the image. -/
theorem rc_back {W : Type} {y : W → R3} {p b : ℕ} (hp : p < 24) (hb : b < 85) (h : Rc y (back p b)) :
    Rc (fun w => actT p (y w)) b := by
  have P := List.mem_range.2 hp
  have pres : ∀ {n}, Pres y n → Pres (fun w => actT p (y w)) (mv p n) := fun ⟨w, h⟩ => ⟨w, h.mv hp⟩
  by_cases q : b < 61
  · obtain ⟨h1, h2⟩ := back_lo p P b (List.mem_range.2 q)
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact .inl ⟨q, h2 ▸ pres h⟩
    · omega
  · obtain ⟨h1, h2⟩ := back_hi p P b (List.mem_range.2 hb) (by omega)
    rcases h with ⟨h, -⟩ | ⟨-, ⟨z1, z2, z3⟩, k, l, k1, l1, pk, pl, o1, o2, o3⟩
    · omega
    refine .inr ⟨by omega, ⟨by omega, by omega, h2 ▸ pres z3⟩, mv p k, mv p l, (mv_HW p P k (List.mem_range.2 pk.choose_spec.1)).1 k1.1 k1.2,
      (mv_HW p P l (List.mem_range.2 pl.choose_spec.1)).2 l1, pres pk, pres pl, ?_, ?_, ?_⟩
    all_goals
      obtain ⟨u, u'⟩ := z3; obtain ⟨v, v'⟩ := pk; obtain ⟨w, w'⟩ := pl
    · rw [← h2, (u'.mv hp).od (v'.mv hp)]; exact (act_dot (signs p) _ _).trans ((u'.od v').1 o1)
    · rw [← h2, (u'.mv hp).od (w'.mv hp)]; exact (act_dot (signs p) _ _).trans ((u'.od w').1 o2)
    · rw [(v'.mv hp).od (w'.mv hp)]; exact (act_dot (signs p) _ _).trans ((v'.od w').1 o3)

end MarkovOrbit
