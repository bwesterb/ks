import MarkovOrbit.Main
import MarkovOrbit.Trees
import SingleOrbit.Examples
/-!
# Controls

* `met31`: the hypotheses hold for the 31 rays of Conway and Kochen: the bound 31 is attained.
* `met33`: they hold for the 33 rays of Conway and Kochen, which do not contain the 31: the second case of the classification occurs.
* `stops_at_33`: they hold for a Kochen-Specker system of 34 rays (047c) that contains neither: `33` cannot be replaced by `34`.
* `one_orbit_needed`: the 33 rays of Peres contain neither: the hypothesis on the orbit is needed in the classification.
-/
open scoped InnerProductSpace
open TriangleRules EqualProducts ExceptionalProducts SingleOrbit
namespace MarkovOrbit

/-! ### No colouring, by a decision tree -/

def adjm (u : Nat) : Nat := Nat.rec 0 (fun i ih => cond (od u i) (Nat.lor (pt i) ih) ih) 133
def isB (N u v w : Nat) : Bool := (bit N u && bit N v && bit N w) && (od u v && od u w && od v w)
/-- `N`: the rays; `Z`: rays with value 0. -/
def chkT (N : Nat) : Tr → Nat → Bool
  | .none, _ => false
  | .leaf u v w, Z => isB N u v w && (bit Z u && bit Z v && bit Z w)
  | .node u v w a b c, Z => isB N u v w && ((bit Z u || chkT N a (Nat.lor Z (adjm u))) && (bit Z v || chkT N b (Nat.lor Z (adjm v))) &&
      (bit Z w || chkT N c (Nat.lor Z (adjm w))))

theorem adjm_iff {u i : ℕ} (h : bit (adjm u) i = true) : od u i = true := by
  unfold adjm at h
  generalize 133 = n at h
  induction n with
  | zero => exact absurd h not_bit_zero
  | succ n ih =>
    have h : bit (cond (od u n) (Nat.lor (pt n) (Nat.rec 0 (fun i ih => cond (od u i) (Nat.lor (pt i) ih) ih) n))
      (Nat.rec 0 (fun i ih => cond (od u i) (Nat.lor (pt i) ih) ih) n)) i = true := h
    by_cases q : od u n = true
    · rw [q, Bool.cond_true] at h
      rcases bit_lor.1 h with k | k
      · rw [← bit_one.1 k]; exact q
      · exact ih k
    · rw [show od u n = false by simpa using q] at h; exact ih h

variable {W : Type} {y : W → R3}

theorem chkT_sound {N : ℕ} (hN : ∀ i, bit N i = true → Pres y i) {c : Set W} (h1 : ∀ v ∈ c, ∀ w ∈ c, dot (y v) (y w) ≠ 0)
    (h2 : ∀ u v w, dot (y u) (y v) = 0 → dot (y u) (y w) = 0 → dot (y v) (y w) = 0 → u ∈ c ∨ v ∈ c ∨ w ∈ c) :
    ∀ (t : Tr) (Z : ℕ), chkT N t Z = true → (∀ i w, bit Z i = true → On (y w) i → w ∉ c) → False := by
  have base : ∀ {u v w : ℕ}, isB N u v w = true → ∃ p q r, On (y p) u ∧ On (y q) v ∧ On (y r) w ∧ (p ∈ c ∨ q ∈ c ∨ r ∈ c) := by
    intro u v w h
    unfold isB at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨a, b⟩, d⟩, ⟨e, f⟩, g⟩ := h
    obtain ⟨p, hp⟩ := hN _ a; obtain ⟨q, hq⟩ := hN _ b; obtain ⟨r, hr⟩ := hN _ d
    exact ⟨p, q, r, hp, hq, hr, h2 p q r ((hp.od hq).1 e) ((hp.od hr).1 f) ((hq.od hr).1 g)⟩
  intro t
  induction t with
  | none => intro Z h _; cases h
  | leaf u v w =>
    intro Z h hZ
    unfold chkT at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨p, q, r, hp, hq, hr, k⟩ := base h.1
    rcases k with k | k | k
    exacts [hZ _ _ h.2.1.1 hp k, hZ _ _ h.2.1.2 hq k, hZ _ _ h.2.2 hr k]
  | node u v w a b d iha ihb ihd =>
    intro Z h hZ
    unfold chkT at h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨p, q, r, hp, hq, hr, k⟩ := base h.1
    have next : ∀ {p u}, On (y p) u → p ∈ c → ∀ i w, bit (Nat.lor Z (adjm u)) i = true → On (y w) i → w ∉ c := by
      intro p u hp pc i w hi hw wc
      rcases bit_lor.1 hi with k | k
      · exact hZ i w k hw wc
      · exact h1 p pc w wc ((hp.od hw).1 (adjm_iff k))
    rcases k with k | k | k
    · rcases h.2.1.1 with z | z
      exacts [hZ _ _ z hp k, iha _ z (next hp k)]
    · rcases h.2.1.2 with z | z
      exacts [hZ _ _ z hq k, ihb _ z (next hq k)]
    · rcases h.2.2 with z | z
      exacts [hZ _ _ z hr k, ihd _ z (next hr k)]

/-! ### Systems of rays of `V` -/

/-- The rays with the numbers `num`, in the frame `b`. -/
noncomputable def raysV (b : OrthonormalBasis (Fin 3) ℝ E) {n : ℕ} (num : Fin n → ℕ) (k : Fin n) : E := vec b fun i => tv (num k) i

variable (b : OrthonormalBasis (Fin 3) ℝ E) {n : ℕ} {num : Fin n → ℕ}

theorem on_raysV (h : ∀ k, num k < 37) (k : Fin n) : On (co b (raysV b num k)) (num k) :=
  ⟨by have := h k; omega, 1, one_ne_zero, fun i => by unfold raysV; rw [co_vec, one_mul]⟩

theorem ks_raysV (h : ∀ k, num k < 37) (inj : ∀ k l, num k = num l → k = l) {N : ℕ} (hN : ∀ i ∈ List.range 133, bit N i = true → ∃ k, num k = i)
    (hN' : N < 2 ^ 133) {t : Tr} (ht : chkT N t 0 = true) : IsKS (raysV b num) where
  ne_zero := fun v => ne_of_co b (on_raysV b h v).ne
  not_parallel := fun v w ne r e => by
    have o := on_raysV b h v; have o' := on_raysV b h w
    refine ne (inj v w ?_)
    obtain ⟨h1, s, hs, f⟩ := o
    have hr : r ≠ 0 := by rintro rfl; exact ne_of_co b o'.ne (by rw [e]; simp)
    refine On.uniq (v := co b (raysV b num w)) ⟨h1, r * s, mul_ne_zero hr hs, fun i => ?_⟩ o'
    have : co b (raysV b num w) i = r * co b (raysV b num v) i := by rw [e]; unfold co; rw [inner_smul_right]
    rw [this, f]; ring
  uncolourable := fun c hc => by
    by_contra no
    push Not at no
    refine chkT_sound (y := fun k => co b (raysV b num k)) (N := N) (c := c) ?_ ?_ ?_ t 0 ht fun i _ hi => absurd hi not_bit_zero
    · intro i hi
      have : i < 133 := by
        by_contra q
        rw [bit_iff, Nat.testBit_lt_two_pow (lt_of_lt_of_le hN' (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi; cases hi
      obtain ⟨k, rfl⟩ := hN i (List.mem_range.2 this) hi
      exact ⟨k, on_raysV b h k⟩
    · intro v hv w hw e
      rw [co_dot] at e
      refine hc v hv w hw (fun q => ?_) e
      subst q; exact ne_of_co b (on_raysV b h v).ne (inner_self_eq_zero.1 e)
    · intro u v w e1 e2 e3
      rw [co_dot] at e1 e2 e3
      have nz : ∀ {u v : Fin n}, ⟪raysV b num u, raysV b num v⟫_ℝ = 0 → u ≠ v := by
        rintro u v e rfl; exact ne_of_co b (on_raysV b h u).ne (inner_self_eq_zero.1 e)
      by_cases q1 : u ∈ c
      · exact .inl q1
      by_cases q2 : v ∈ c
      · exact .inr (.inl q2)
      · exact .inr (.inr (no u v w (nz e1) (nz e2) (nz e3) e1 e2 e3 q1 q2))

theorem shapeV : ∀ n ∈ List.range 37, (∀ i, tv n i ≠ 0) → (∀ i, |tv n i| = 1) ∨ ∃ i, |tv n i| = 2 ∧ ∀ j, j ≠ i → |tv n j| = 1 := by decide +kernel

/-- Interior rays of `V` lie in the orbit of `(1/3,1/3,1/3)`. -/
theorem orbit_raysV (h : ∀ k, num k < 37) (k : Fin n) (hi : Interior b (raysV b num k)) : Orbit third (sq b (raysV b num k)) := by
  have co' : ∀ i, co b (raysV b num k) i = tv (num k) i := fun i => by unfold raysV; rw [co_vec]
  have z : ∀ i, tv (num k) i ≠ 0 := fun i e => hi i (by
    have := co' i; rw [e] at this; exact this.trans (by simp))
  have sh := shapeV _ (List.mem_range.2 (h k)) z
  have N : ‖raysV b num k‖ ^ 2 = (tv (num k) 0 : ℝ) ^ 2 + tv (num k) 1 ^ 2 + tv (num k) 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← co_dot b]; unfold dot; rw [co', co', co']; ring
  have sqr : ∀ {a : ℤ} {n : ℤ}, |a| = n → (a : ℝ) ^ 2 = n ^ 2 := fun {a n} e => by
    have : a ^ 2 = n ^ 2 := by rw [← e, sq_abs]
    exact_mod_cast this
  rcases sh with s | ⟨i, s, s'⟩
  · have : sq b (raysV b num k) = third := by
      ext i; rw [sq_eq, co', N, sqr (s _), sqr (s _), sqr (s _), sqr (s _)]; unfold third; norm_num
    rw [this]; exact .refl
  · have : sq b (raysV b num k) = move i third := by
      obtain ⟨j, l, d⟩ := ex_D i
      have N' : ‖raysV b num k‖ ^ 2 = 6 := by
        rw [← real_inner_self_eq_norm_sq, ← co_dot b, d.dot, co', co', co']
        have a := sqr s; have a' := sqr (s' j d.1.symm); have a'' := sqr (s' l d.2.1.symm)
        push_cast at a a' a''; linarith
      ext m
      by_cases hm : m = i
      · rw [hm, move_same, sq_eq, co', N', sqr s]; unfold third; norm_num
      · rw [move_ne hm, sq_eq, co', N', sqr (s' m hm)]; unfold third; norm_num
    rw [this]; exact .move i .refl

theorem one_raysV (h : ∀ k, num k < 37) : OneOrbit b (raysV b num) := fun v w iv iw =>
  ((orbit_raysV b h v iv).symm third_triple).trans (orbit_raysV b h w iw)

/-- If no signed permutation of the rays `K` lies in the system, it does not contain `K`. -/
theorem not_has {ι : Type} {K : ι → Fin 3 → ℤ} (h : ∀ p q r : Fin 3, D p q r → ∀ s : Fin 3 → Bool, ∃ k, ∀ j : Fin n, ∃ i i' : Fin 3,
    tv (num j) i * (zsg (s i') * K k (![p, q, r] i')) ≠ tv (num j) i' * (zsg (s i) * K k (![p, q, r] i))) :
    ¬∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ k : ι, ∃ v, ∃ r : ℝ, r ≠ 0 ∧ ∀ i, ⟪b i, raysV b num v⟫_ℝ = r * (ε i * K k (σ i)) := by
  rintro ⟨σ, ε, he, H⟩
  have hs : ∀ i, ∃ s : Bool, (zsg s : ℝ) = ε i := by
    intro i; rcases he i with e | e <;> rw [e]
    exacts [⟨false, by simp [zsg]⟩, ⟨true, by simp [zsg]⟩]
  choose s hs using hs
  obtain ⟨k, hk⟩ := h (σ 0) (σ 1) (σ 2) ⟨fun e => by simpa using σ.injective e, fun e => by simpa using σ.injective e,
    fun e => by simpa using σ.injective e⟩ s
  have vs : ∀ i, (![σ 0, σ 1, σ 2] : Fin 3 → Fin 3) i = σ i := by intro i; fin_cases i <;> rfl
  obtain ⟨v, r, hr, e⟩ := H k
  obtain ⟨i, i', ne⟩ := hk v
  apply ne
  rw [vs, vs]
  have co' : ∀ i, (tv (num v) i : ℝ) = r * (ε i * K k (σ i)) := fun i => by
    rw [← e i]; exact (congrFun (co_vec b fun i => (tv (num v) i : ℝ)) i).symm
  have : (tv (num v) i : ℝ) * (zsg (s i') * K k (σ i')) = tv (num v) i' * (zsg (s i) * K k (σ i)) := by
    rw [co', co', hs, hs]; ring
  exact_mod_cast this

/-! ### The controls -/

/-- **The bound 31 is attained**, in every frame. -/
theorem met31 : (∀ v, ckRays b v ≠ 0) ∧ Uncolourable (ckRays b) ∧ OneOrbit b (ckRays b) ∧ Fintype.card (Fin 31) = 31 :=
  ⟨(ck_ks b).ne_zero, (met b).2.1, (met b).2.2, by simp⟩

theorem num33_eq : ∀ k i, tv (num33 k) i = ck33 k i := by decide +kernel
def set33 : Nat := (List.finRange 33).foldr (fun k s => Nat.lor (pt (num33 k)) s) 0
def set34 : Nat := (List.finRange 34).foldr (fun k s => Nat.lor (pt (num34 k)) s) 0

/-- **The second case of the classification occurs**: the 33 rays of Conway and Kochen are a Kochen-Specker system, satisfy the
hypothesis on the orbit, and do not contain the 31. -/
theorem met33 : IsKS (raysV b num33) ∧ OneOrbit b (raysV b num33) ∧ ContainsCK33 b (raysV b num33) ∧ ¬ContainsCK b (raysV b num33) := by
  have h : ∀ k, num33 k < 37 := by decide +kernel
  refine ⟨ks_raysV b h (by decide +kernel) (N := set33) (by decide +kernel) (by decide +kernel) (t := tree33) (by decide +kernel), one_raysV b h, ?_,
    not_has b (by decide +kernel)⟩
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => .inl rfl, fun k => ⟨k, 1, one_ne_zero, fun i => ?_⟩⟩
  rw [← num33_eq]; exact (congrFun (co_vec b _) i).trans (by simp)

/-- **The classification stops at 33**: the 34 rays of 047c are a Kochen-Specker system, satisfy the hypothesis on the orbit, and
contain neither the 31 nor the 33 rays of Conway and Kochen. -/
theorem stops_at_33 : IsKS (raysV b num34) ∧ OneOrbit b (raysV b num34) ∧ ¬ContainsCK b (raysV b num34) ∧ ¬ContainsCK33 b (raysV b num34) := by
  have h : ∀ k, num34 k < 37 := by decide +kernel
  exact ⟨ks_raysV b h (by decide +kernel) (N := set34) (by decide +kernel) (by decide +kernel) (t := tree34) (by decide +kernel), one_raysV b h,
    not_has b (by decide +kernel), not_has b (by decide +kernel)⟩

/-- **The orbit hypothesis is needed for the classification**: the 33 rays of Peres contain neither system. -/
theorem one_orbit_needed : IsKS peres ∧ Fintype.card (Fin 33) = 33 ∧ ¬ContainsCK std peres ∧ ¬ContainsCK33 std peres := by
  refine ⟨peres_isKS, by simp, bound_32_sharp.2.2.2, ?_⟩
  rintro ⟨σ, ε, he, H⟩
  obtain ⟨k, hk⟩ : ∃ k, ck33 k = fun _ => 1 := by
    have : ∃ k, ∀ i, ck33 k i = 1 := by decide +kernel
    obtain ⟨k, h⟩ := this; exact ⟨k, funext h⟩
  obtain ⟨v, r, hr, e⟩ := H k
  refine SingleOrbit.one_orbit_needed.2.2 v ((third_iff std (peres_isKS.ne_zero v)).2 ?_)
  have ab : ∀ i, |⟪std i, peres v⟫_ℝ| = |r| := by
    intro i; rw [e, hk]; rcases he i with h | h <;> rw [h] <;> simp
  exact ⟨by rw [ab, ab], by rw [ab, ab]⟩

end MarkovOrbit
