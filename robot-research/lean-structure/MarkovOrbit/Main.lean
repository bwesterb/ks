import MarkovOrbit.Bound
import MarkovOrbit.Last
import MarkovOrbit.Search33
/-!
# Main theorems (math-model 061b)

* `at_least_31` (in `Bound.lean`): at least 31 rays.
* `classification`: at most 33 rays: the system contains the 31 or the 33 rays of Conway and Kochen.
* `through_32`, `exactly_31`, `exactly_33`: consequences.

`b`: any orthonormal frame.  `x`: finitely many nonzero vectors without a colouring; repeated rays allowed.
-/
open scoped InnerProductSpace
open TriangleRules EqualProducts SingleOrbit
namespace MarkovOrbit

/-- The system `y` contains the rays `K` up to a signed permutation of the axes. -/
def HasT {ι : Type} (K : ι → Fin 3 → ℤ) {W : Type} (y : W → R3) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ k : ι, ∃ v, ∃ r : ℝ, r ≠ 0 ∧ ∀ i, y v i = r * (ε i * K k (σ i))

theorem HasT.back {ι : Type} {K : ι → Fin 3 → ℤ} {W : Type} {y : W → R3} {τ : Equiv.Perm (Fin 3)} {δ : Fin 3 → ℝ}
    (hd : ∀ i, δ i = 1 ∨ δ i = -1) (h : HasT K fun w => act τ δ (y w)) : HasT K y := by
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
    show _ = r * (δ (τ.symm i) * ε (τ.symm i) * K k (σ (τ.symm i)))
    linear_combination δ (τ.symm i) * e1 - y v i * eps_sq hd (τ.symm i)

/-- One of the two systems of Conway and Kochen is contained. -/
def Known {W : Type} (y : W → R3) : Prop := HasT ck31 y ∨ HasT ck33 y

theorem known_inv : Inv @Known := fun _ t _ h => h.imp (HasT.back (signs t)) (HasT.back (signs t))

/-- The rays with the numbers in `M` are present, and they are the rays `K`. -/
theorem has_of {n : ℕ} {K : Fin n → Fin 3 → ℤ} {M : ℕ} {W : Type} {y : W → R3} (S : Sys y)
    (hK : ∀ k, ∃ m ∈ List.range 61, bit (Nat.lor M 7) m = true ∧ ((∀ i, tv m i = K k i) ∨ ∀ i, tv m i = -K k i))
    (h : ∀ i, bit M i = true → Rc y i) : HasT K y := by
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => .inl rfl, fun k => ?_⟩
  obtain ⟨m, hm, hb, e⟩ := hK k
  have hm := List.mem_range.1 hm
  have r : Rc y m := by
    rcases bit_lor.1 hb with q | q
    · exact h m q
    · refine S.rc_axes ?_
      by_contra z
      rw [bit_iff, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at q
      cases q
  rcases r with ⟨-, w, -, r, hr, f⟩ | ⟨q, -⟩
  · rcases e with e | e
    · exact ⟨w, r, hr, fun i => by rw [f, e]; simp⟩
    · exact ⟨w, -r, neg_ne_zero.2 hr, fun i => by rw [f, e]; simp⟩
  · omega

theorem first31 : ∀ k, ∃ m ∈ List.range 61, bit (Nat.lor (ent db33 85 m85 0) 7) m = true ∧ ((∀ i, tv m i = ck31 k i) ∨ ∀ i, tv m i = -ck31 k i) := by
  decide +kernel
theorem first33 : ∀ k, ∃ m ∈ List.range 61, bit (Nat.lor (ent db33 85 m85 1) 7) m = true ∧ ((∀ i, tv m i = ck33 k i) ∨ ∀ i, tv m i = -ck33 k i) := by
  decide +kernel
theorem last15 : ∀ i ∈ List.range 17, 2 ≤ i → ent db33 85 m85 i ∈ FS := by decide +kernel

/-- **A minimal system in coordinates with at most 33 rays** contains one of the two. -/
theorem Sys.known {W : Type} [Fintype W] {y : W → R3} (S : Sys y) (h : Fintype.card W ≤ 33) : Known y := by
  have start : ∀ i < 17, Closed @Known db33 66 i := by
    intro i hi W _ y S hc hr
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | h2
    · exact .inl (has_of S first31 hr)
    · exact .inr (has_of S first33 hr)
    · exact (finX_sound (leafG xs) (fs_ok _ (last15 i (List.mem_range.2 hi) h2)) W y S hc hr).elim
  have c := all_closed (N := n33 + 1) known_inv start (fun i h1 h2 => acc33 i h1 h2) n33 (Nat.lt_succ_self _)
  refine c W y S (by omega) fun i hi => ?_
  rw [last33] at hi; exact absurd hi not_bit_zero

variable {V : Type} {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

/-- **The classification**, stated with the equation instead of the orbit. -/
theorem classification_markov [Fintype V] (h0 : ∀ v, x v ≠ 0) (hu : Uncolourable x) (hm : ∀ v, Interior b (x v) → Mk (co b (x v)))
    (h33 : Fintype.card V ≤ 33) : ContainsCK b x ∨ ContainsCK33 b x := by
  obtain ⟨W, _, f, hf, S⟩ := reduce b h0 hu hm
  have t : ∀ {ι : Type} {K : ι → Fin 3 → ℤ}, HasT K (fun w => co b (x (f w))) → ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ k : ι, ∃ v, ∃ r : ℝ, r ≠ 0 ∧ ∀ i, ⟪b i, x v⟫_ℝ = r * (ε i * K k (σ i)) := by
    rintro ι K ⟨σ, ε, he, H⟩
    exact ⟨σ, ε, he, fun k => by obtain ⟨w, h⟩ := H k; exact ⟨f w, h⟩⟩
  exact (S.known ((Fintype.card_le_of_injective f hf).trans h33)).imp t t

/-- **The classification through 33 rays** (math-model 061b).  `x`: at most 33 nonzero vectors without a colouring, `b`: any orthonormal
frame.  If all rays off the three coordinate planes of `b` belong to one orbit of the side moves, the system contains the 31 or the 33
rays of Conway and Kochen, up to a signed permutation of the axes `b`. -/
theorem classification [Fintype V] (h0 : ∀ v, x v ≠ 0) (hu : Uncolourable x) (h1 : OneOrbit b x) (h33 : Fintype.card V ≤ 33) :
    ContainsCK b x ∨ ContainsCK33 b x :=
  classification_markov b h0 hu (markov_of_orbit b h0 hu h1) h33

theorem ck33_different : ∀ k l : Fin 33, (∀ i j, ck33 k i * ck33 l j = ck33 k j * ck33 l i) → k = l := by decide +kernel

/-- The 33 rays found are different rays of the system. -/
theorem embedding33 (h : ContainsCK33 b x) : ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ) (f : Fin 33 → V), (∀ i, ε i = 1 ∨ ε i = -1) ∧
    Function.Injective f ∧ ∀ k, ∃ r : ℝ, r ≠ 0 ∧ ∀ i, ⟪b i, x (f k)⟫_ℝ = r * (ε i * ck33 k (σ i)) := by
  obtain ⟨σ, ε, he, H⟩ := h
  choose f r hr e using H
  refine ⟨σ, ε, f, he, fun k l hkl => ck33_different k l fun i j => ?_, fun k => ⟨r k, hr k, e k⟩⟩
  have q : ∀ i, r k * ck33 k i = r l * ck33 l i := by
    intro i
    have a := e k (σ.symm i); have b := e l (σ.symm i)
    rw [hkl] at a; rw [a, Equiv.apply_symm_apply] at b
    exact mul_left_cancel₀ (act_ne he (σ.symm i)) (by linarith)
  have : (ck33 k i : ℝ) * ck33 l j = ck33 k j * ck33 l i := by
    apply mul_left_cancel₀ (mul_ne_zero (hr k) (hr l))
    linear_combination r l * ck33 l j * q i - r l * ck33 l i * q j
  exact_mod_cast this

/-- **Through 32 rays the 31 are forced.** -/
theorem through_32 [Fintype V] (h0 : ∀ v, x v ≠ 0) (hu : Uncolourable x) (h1 : OneOrbit b x) (h32 : Fintype.card V ≤ 32) :
    ContainsCK b x := by
  refine (classification b h0 hu h1 (by omega)).resolve_right fun h => ?_
  obtain ⟨-, -, f, -, hf, -⟩ := embedding33 b h
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at this; omega

/-- **31 rays**: the system is the one of Conway and Kochen, up to a signed permutation of the axes and lengths. -/
theorem exactly_31 [Fintype V] (h0 : ∀ v, x v ≠ 0) (hu : Uncolourable x) (h1 : OneOrbit b x) (h31 : Fintype.card V = 31) :
    ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ) (f : Fin 31 ≃ V), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ k, ∃ r : ℝ, r ≠ 0 ∧ ∀ i, ⟪b i, x (f k)⟫_ℝ = r * (ε i * ck31 k (σ i)) := by
  obtain ⟨σ, ε, f, he, hf, H⟩ := embedding b (through_32 b h0 hu h1 (by omega))
  exact ⟨σ, ε, Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp [h31]⟩), he, H⟩

/-- **33 rays without the 31**: the system is the 33 rays of Conway and Kochen. -/
theorem exactly_33 [Fintype V] (h0 : ∀ v, x v ≠ 0) (hu : Uncolourable x) (h1 : OneOrbit b x) (h33 : Fintype.card V = 33)
    (no : ¬ContainsCK b x) : ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ) (f : Fin 33 ≃ V), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ k, ∃ r : ℝ, r ≠ 0 ∧ ∀ i, ⟪b i, x (f k)⟫_ℝ = r * (ε i * ck33 k (σ i)) := by
  obtain ⟨σ, ε, f, he, hf, H⟩ := embedding33 b ((classification b h0 hu h1 (by omega)).resolve_left no)
  exact ⟨σ, ε, Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp [h33]⟩), he, H⟩

end MarkovOrbit
