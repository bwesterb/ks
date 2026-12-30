import EqualProducts.Meets
import EqualProducts.Statement
/-! The 24 signed permutations of the axes (up to sign), and the six copies of the system of Conway and Kochen. -/
namespace EqualProducts

/-- The permutations of the three axes. -/
def pm : Fin 6 → Equiv.Perm (Fin 3) := ![
  ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩, ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩,
  ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩, ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩,
  ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩]
/-- Coordinate `i` changes its sign. -/
def ng (f g : Bool) : Fin 3 → Bool := ![false, !f, !g]
noncomputable def sgn (b : Bool) : ℝ := bif b then -1 else 1
theorem sgn_or (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]
theorem sgn_xor (a b : Bool) : sgn (Bool.xor a b) = sgn a * sgn b := by cases a <;> cases b <;> simp [sgn]
theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- A signed permutation of the axes. -/
def act (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ) (v : R3) : R3 := fun i => ε i * v (σ i)

theorem dot_sum (v w : R3) : dot v w = ∑ i, v i * w i := by rw [Fin.sum_univ_three]; rfl
theorem eqProd_iff (v w : R3) : EqProd v w ↔ ∃ i j, i ≠ j ∧ |v i * w i| = |v j * w j| := by
  constructor
  · rintro (h | h | h)
    · exact ⟨0, 1, by decide, h⟩
    · exact ⟨0, 2, by decide, h⟩
    · exact ⟨1, 2, by decide, h⟩
  · rintro ⟨i, j, ne, h⟩
    unfold EqProd
    fin_cases i <;> fin_cases j <;> simp_all

section
variable {σ : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℝ} (he : ∀ i, ε i = 1 ∨ ε i = -1)
include he
theorem eps_sq (i : Fin 3) : ε i * ε i = 1 := by rcases he i with h | h <;> rw [h] <;> norm_num
theorem act_dot (v w : R3) : dot (act σ ε v) (act σ ε w) = dot v w := by
  rw [dot_sum, dot_sum, ← Equiv.sum_comp σ fun i => v i * w i]
  apply Finset.sum_congr rfl; intro i _
  unfold act; linear_combination v (σ i) * w (σ i) * eps_sq he i
theorem act_ne (i : Fin 3) : ε i ≠ 0 := by rcases he i with h | h <;> rw [h] <;> norm_num
omit he in
theorem act_in {v : R3} (h : In (act σ ε v)) : In v := by
  intro i; have := h (σ.symm i); unfold act at this
  simpa using right_ne_zero_of_mul this
theorem act_conf {W : Type} [Fintype W] {y : W → R3} (c : Conf y) : Conf fun w => act σ ε (y w) where
  ne := fun v h => c.ne v (by
    ext i; have := congrFun h (σ.symm i); unfold act at this
    simpa [act_ne he] using this)
  npar := fun v w hvw r h => c.npar v w hvw r fun i => by
    have := h (σ.symm i); unfold act at this
    rw [Equiv.apply_symm_apply] at this
    exact mul_left_cancel₀ (act_ne he (σ.symm i)) (by linarith)
  card := c.card
  eqp := fun v w hv hw h0 => by
    rw [act_dot he] at h0
    have := c.eqp v w (act_in hv) (act_in hw) h0
    rw [eqProd_iff] at this ⊢
    obtain ⟨i, j, ne, h⟩ := this
    have k : ∀ i, |act σ ε (y v) (σ.symm i) * act σ ε (y w) (σ.symm i)| = |y v i * y w i| := by
      intro i; unfold act; rw [Equiv.apply_symm_apply]
      congr 1; linear_combination y v i * y w i * eps_sq he (σ.symm i)
    exact ⟨σ.symm i, σ.symm j, fun h => ne (σ.symm.injective h), by rw [k, k, h]⟩
  uncol := fun s hs => by
    simp only [act_dot he] at hs ⊢; exact c.uncol s hs
  base := fun v => by simp only [act_dot he]; exact c.base v
  third := fun v a b => by simp only [act_dot he]; exact c.third v a b
end

/-! ### The action on the numbers of the 133 rays -/

def tm24 (t : Nat) : Nat := ent piT 1064 (Nat.sub (Nat.pow 2 1064) 1) t
/-- The number of the image of ray `n` under the signed permutation number `t`. -/
def mv (t n : Nat) : Nat := Nat.land (Nat.shiftRight (tm24 t) (Nat.mul 8 n)) 255

/-- Ray `m` has the coordinates `± (sign i) * (coordinate σ i of the ray with the numbers c, s)`. -/
def image (m : Nat) (c : Fin 3 → Nat) (s : Fin 3 → Bool) (p : Fin 6) (f g h : Bool) : Bool :=
  (List.finRange 3).all fun i => Nat.beq (cab m i) (c (pm p i)) && (Nat.beq (cab m i) 0 || (cng m i == Bool.xor (Bool.xor (s (pm p i)) (ng f g i)) h))

theorem image_val {m : Nat} {c : Fin 3 → Nat} {s : Fin 3 → Bool} {p : Fin 6} {f g h : Bool} (H : image m c s p f g h = true) (i : Fin 3) :
    gvec m i = sgn h * (sgn (ng f g i) * (if c (pm p i) = 0 then 0 else sgn (s (pm p i)) * (√2) ^ (c (pm p i) - 1))) := by
  unfold image at H
  have := List.all_eq_true.1 H i (List.mem_finRange i)
  rw [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, Nat.beq_eq, beq_iff_eq] at this
  obtain ⟨h1, h2⟩ := this
  unfold gvec
  rw [h1] at h2 ⊢
  by_cases z : c (pm p i) = 0
  · simp [z]
  · rw [ite_eq_right z, ite_eq_right z, h2.resolve_left z]
    show sgn _ * _ = _
    rw [sgn_xor, sgn_xor]; ring

/-- The permutation number and the signs of `t < 24`. -/
def tp (t : Nat) : Fin 6 := ⟨t / 4 % 6, Nat.mod_lt _ (by norm_num)⟩
def tf (t : Nat) : Bool := Nat.beq (t / 2 % 2) 1
def tg (t : Nat) : Bool := Nat.beq (t % 2) 1

theorem mv_ok : ∀ t, t < 24 → ∀ n, n < 133 → mv t n < 133 ∧
    (image (mv t n) (cab n) (cng n) (tp t) (tf t) (tg t) false || image (mv t n) (cab n) (cng n) (tp t) (tf t) (tg t) true) = true := by
  decide +kernel

/-- The signed permutation number `t`. -/
noncomputable def actT (t : Nat) (v : R3) : R3 := act (pm (tp t)) (fun i => sgn (ng (tf t) (tg t) i)) v

theorem G.mv {v : R3} {n t : ℕ} (g : G v n) (ht : t < 24) : G (actT t v) (mv t n) := by
  obtain ⟨h1, h2⟩ := mv_ok t ht n g.1
  obtain ⟨-, r, hr, e⟩ := g
  obtain ⟨h, H⟩ : ∃ h, image (EqualProducts.mv t n) (cab n) (cng n) (tp t) (tf t) (tg t) h = true := by
    rcases Bool.or_eq_true _ _ ▸ h2 with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  refine ⟨h1, r * sgn h, mul_ne_zero hr (by cases h <;> simp [sgn]), fun i => ?_⟩
  rw [image_val H i]
  have : gvec n (pm (tp t) i) = (if cab n (pm (tp t) i) = 0 then 0 else sgn (cng n (pm (tp t) i)) * (√2) ^ (cab n (pm (tp t) i) - 1)) := rfl
  rw [← this]
  show sgn _ * v _ = _
  rw [e]; linear_combination -(r * sgn (ng (tf t) (tg t) i) * gvec n (pm (tp t) i)) * sgn_sq h

/-- The image of a set of rays. -/
def img (t K : Nat) : Nat := Nat.rec 0 (fun x ih => cond (bit K x) (Nat.lor (Nat.shiftLeft 1 (mv t x)) ih) ih) 133
theorem img_sound {t K z : Nat} (h : bit (img t K) z = true) : ∃ x, bit K x = true ∧ mv t x = z := by
  unfold img at h
  generalize 133 = n at h
  induction n with
  | zero => exact absurd h not_bit_zero
  | succ n ih =>
    have h : bit (cond (bit K n) (Nat.lor (Nat.shiftLeft 1 (mv t n)) (Nat.rec 0 (fun x ih => cond (bit K x) (Nat.lor (Nat.shiftLeft 1 (mv t x)) ih) ih) n))
      (Nat.rec 0 (fun x ih => cond (bit K x) (Nat.lor (Nat.shiftLeft 1 (mv t x)) ih) ih) n)) z = true := h
    by_cases q : bit K n = true
    · rw [q, Bool.cond_true] at h
      rcases bit_lor.1 h with x | x
      · exact ⟨n, q, bit_one.1 x⟩
      · exact ih x
    · rw [show bit K n = false by simpa using q, Bool.cond_false] at h; exact ih h

/-- Every block in `X'` that is not in `X` goes to block `r` by one of the 24. -/
def orbitOK (X X' r : Nat) : Bool := all 440 fun b => cond (bit X' b) (cond (bit X b) true
  (Bool.not (all 24 fun t => Bool.not (sub (blk r) (img t (blk b)))))) true

theorem orbit_sound {X X' r : Nat} (h : orbitOK X X' r = true) {b : Nat} (hb : b < 440) (h' : bit X' b = true) (h0 : ¬bit X b = true) :
    ∃ t, t < 24 ∧ ∀ z, bit (blk r) z = true → ∃ x, bit (blk b) x = true ∧ mv t x = z := by
  have := all_iff h b hb
  simp only [h', show bit X b = false by simpa using h0, Bool.cond_true, Bool.cond_false] at this
  obtain ⟨t, ht, e⟩ := all_not this
  exact ⟨t, ht, fun z hz => img_sound (sub_iff.1 e z hz)⟩

/-! ### The six copies -/

/-- The numbers of the integers 0, ±1, ±2. -/
def zab (z : ℤ) : Nat := match z.natAbs with
  | 0 => 0
  | 1 => 1
  | _ => 3
def zng (z : ℤ) : Bool := decide (z < 0)

theorem z_val : ∀ c i, (if zab (ck31 c i) = 0 then 0 else sgn (zng (ck31 c i)) * (√2) ^ (zab (ck31 c i) - 1)) = (ck31 c i : ℝ) := by
  have key : ∀ c i, ck31 c i = 0 ∨ ck31 c i = 1 ∨ ck31 c i = -1 ∨ ck31 c i = 2 ∨ ck31 c i = -2 := by decide +kernel
  intro c i
  rcases key c i with h | h | h | h | h <;> rw [h] <;> simp [zab, zng, sgn]

theorem copies_ok : ∀ k, k < 6 → ∃ t, t < 24 ∧ ∀ c : Fin 31, ∃ n, n < 133 ∧ (bit (tgt k) n &&
    (image n (fun i => zab (ck31 c i)) (fun i => zng (ck31 c i)) (tp t) (tf t) (tg t) false ||
     image n (fun i => zab (ck31 c i)) (fun i => zng (ck31 c i)) (tp t) (tf t) (tg t) true)) = true := by
  decide +kernel

/-- `ContainsCK` for coordinates. -/
def Has {W : Type} (y : W → R3) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ k : Fin 31, ∃ v, ∃ r : ℝ, r ≠ 0 ∧ ∀ i, y v i = r * (ε i * ck31 k (σ i))

theorem has_of_copy {W : Type} {y : W → R3} {k : Nat} (hk : k ≤ 5) (h : ∀ i, bit (tgt k) i = true → i ∈ rays y) : Has y := by
  obtain ⟨t, -, H⟩ := copies_ok k (by omega)
  refine ⟨pm (tp t), fun i => sgn (ng (tf t) (tg t) i), fun i => sgn_or _, fun c => ?_⟩
  obtain ⟨n, -, h1⟩ := H c
  rw [Bool.and_eq_true] at h1
  obtain ⟨g, H⟩ : ∃ g, image n (fun i => zab (ck31 c i)) (fun i => zng (ck31 c i)) (tp t) (tf t) (tg t) g = true := by
    rcases Bool.or_eq_true _ _ ▸ h1.2 with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  obtain ⟨v, -, r, hr, e⟩ := mem_rays.1 (h n h1.1)
  refine ⟨v, r * sgn g, mul_ne_zero hr (by cases g <;> simp [sgn]), fun i => ?_⟩
  rw [e, image_val H i, z_val]; ring

theorem has_back {W : Type} {y : W → R3} {τ : Equiv.Perm (Fin 3)} {δ : Fin 3 → ℝ} (hd : ∀ i, δ i = 1 ∨ δ i = -1)
    (h : Has fun w => act τ δ (y w)) : Has y := by
  obtain ⟨σ, ε, he, H⟩ := h
  refine ⟨τ.symm.trans σ, fun i => δ (τ.symm i) * ε (τ.symm i), fun i => ?_, fun k => ?_⟩
  · rcases hd (τ.symm i) with h | h <;> rcases he (τ.symm i) with h' | h' <;> simp [h, h']
  · obtain ⟨v, r, hr, e⟩ := H k
    refine ⟨v, r, hr, fun i => ?_⟩
    have e1 := e (τ.symm i)
    have q : act τ δ (y v) (τ.symm i) = δ (τ.symm i) * y v i := by
      show δ _ * y v (τ (τ.symm i)) = _; rw [Equiv.apply_symm_apply]
    dsimp only at e1
    rw [q] at e1
    show _ = r * (δ (τ.symm i) * ε (τ.symm i) * ck31 k (σ (τ.symm i)))
    linear_combination δ (τ.symm i) * e1 - y v i * eps_sq hd (τ.symm i)

theorem act_act (σ τ : Equiv.Perm (Fin 3)) (ε δ : Fin 3 → ℝ) (v : R3) :
    act τ δ (act σ ε v) = act (τ.trans σ) (fun i => δ i * ε (τ i)) v := by
  ext i; show δ i * (ε (τ i) * v (σ (τ i))) = δ i * ε (τ i) * v (σ (τ i)); ring

end EqualProducts
