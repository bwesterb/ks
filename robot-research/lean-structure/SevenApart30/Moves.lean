import SevenApart30.Frame

/-!
# Renaming the axes, and the tables of words (math-model 056e section 6, 056f section 2)

`moved π q e`: the frame `e` with permuted and reflected axes; `act π q`: what it does to the kinds of the bases.
`table_six`, `table_seven`: the two tables of words are complete (finite checks by the kernel).
-/

open scoped InnerProductSpace
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual
open TwelveInterior hiding pos

namespace SevenApart30

abbrev Kind := Fin 4 ⊕ (Fin 3 × Bool)

/-- What a permutation of the axes does to the octants. -/
def octPerm (π : Equiv.Perm (Fin 3)) (q : Fin 4) : Fin 4 :=
  if h : q = 0 then 0 else (π.symm (q.pred h)).succ

/-- What `moved π r` does to the octants. -/
def octMove (π : Equiv.Perm (Fin 3)) (r q : Fin 4) : Fin 4 := xr r (octPerm π q)

/-- An octant with sign `b` for the label `i`. -/
def rep (i : Fin 3) (b : Bool) : Fin 4 := if b then 0 else if i = 0 then 2 else 1

/-- What `moved π r` does to the kinds. -/
def act (π : Equiv.Perm (Fin 3)) (r : Fin 4) : Kind → Kind
  | .inl m => .inl (octMove π r m)
  | .inr (i, b) => .inr (π.symm i, pos (octMove π r (rep i b)) (π.symm i))

lemma octMove_surj : ∀ (π : Equiv.Perm (Fin 3)) (r q : Fin 4), ∃ p, octMove π r p = q := by decide +kernel
lemma octMove_inj : ∀ (π : Equiv.Perm (Fin 3)) (r p q : Fin 4), octMove π r p = octMove π r q → p = q := by decide +kernel
lemma octPerm_sign : ∀ (π : Equiv.Perm (Fin 3)) (q : Fin 4) (i : Fin 3), octPerm π q = i.succ ↔ q = (π i).succ := by decide +kernel
lemma act_side : ∀ (π : Equiv.Perm (Fin 3)) (r : Fin 4) (i : Fin 3) (b : Bool) (q : Fin 4),
    pos (octMove π r q) (π.symm i) = pos (octMove π r (rep i b)) (π.symm i) → pos q i = b := by decide +kernel

/-- The frame with permuted and reflected axes. -/
noncomputable def moved (π : Equiv.Perm (Fin 3)) (r : Fin 4) (e : Fin 3 → E) (i : Fin 3) : E := sg r i • e (π i)

section
variable {V : Type} {x : V → E} {L : Finset (Finset V)} {e : Fin 3 → E} (π : Equiv.Perm (Fin 3)) (r : Fin 4)

lemma moved_orthonormal (he : Orthonormal ℝ e) : Orthonormal ℝ (moved π r e) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · unfold moved sg; rw [norm_smul, he.1]; split_ifs <;> simp
  · unfold moved; show ⟪sg r i • e (π i), sg r j • e (π j)⟫_ℝ = 0; rw [real_inner_smul_left, real_inner_smul_right, he.2 (π.injective.ne hij), mul_zero, mul_zero]

lemma moved_coords (v : E) (i : Fin 3) : coords (moved π r e) v i = sg r i * coords e v (π i) := by
  simp [coords, moved, real_inner_smul_left]

lemma moved_onLine {i : Fin 3} {v : V} : OnLine x (moved π r e i) v ↔ OnLine x (e (π i)) v := by
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s * sg r i, by rw [hs, moved, smul_smul]⟩
  · rintro ⟨s, hs⟩; exact ⟨s * sg r i, by rw [hs, moved, smul_smul, mul_assoc, sg_sq, mul_one]⟩

lemma moved_residual : residual x L (moved π r e) = residual x L e := by
  ext t
  rw [mem_residual, mem_residual]
  refine and_congr_right fun _ => ⟨fun h v hv i hi => h v hv (π.symm i) ((moved_onLine π r).2 (by simpa using hi)),
    fun h v hv i hi => h v hv _ ((moved_onLine π r).1 hi)⟩

lemma Listing.moved {κ : Type*} {b : κ → Fin 3 → V} (B : Listing x L e b) : Listing x L (moved π r e) b where
  inj := B.inj
  mem k := by rw [moved_residual]; exact B.mem k
  all t ht := B.all t (by rwa [moved_residual] at ht)
  one := B.one

lemma moved_oct {v : E} {q : Fin 4} (h : InOct q (coords e v)) : InOct (octMove π r q) (coords (moved π r e) v) := by
  have h1 : InOct (octPerm π q) fun i => coords e v (π i) := by
    obtain ⟨s, hs⟩ := h
    refine ⟨s, fun i => ?_⟩
    have := hs (π i)
    unfold sg at this ⊢
    simp only [octPerm_sign]; exact this
  have h2 := (move_flip r).oct _ _ h1
  have : coords (SevenApart30.moved π r e) v = fun i => sg r i * coords e v (π i) := by
    ext i; exact moved_coords π r v i
  rw [this]; exact h2

/-- **The kinds in the new frame.** -/
theorem moved_kind (he : Orthonormal ℝ e) {t : Fin 3 → E} {w : Kind} (h : HasKind (fun j => coords e (t j)) w) :
    HasKind (fun j => coords (moved π r e) (t j)) (act π r w) := by
  have orth : Orth (fun j => coords e (t j)) → Orth fun j => coords (moved π r e) (t j) := fun h i j hij => by
    rw [← inner_eq_dot (moved_orthonormal π r he), inner_eq_dot he]; exact h i j hij
  rcases w with m | ⟨i, b⟩
  · refine ⟨orth h.1, fun q hq => ?_⟩
    obtain ⟨p, rfl⟩ := octMove_surj π r q
    obtain ⟨j, hj⟩ := h.2 p fun e => hq (by rw [e])
    exact ⟨j, moved_oct π r hj⟩
  · obtain ⟨h1, ⟨j, h2, h3⟩, h4⟩ := h
    refine ⟨orth h1, ⟨j, ?_, fun l hl => ?_⟩, fun q hq => ?_⟩
    · show coords (moved π r e) (t j) (π.symm i) = 0
      have h2 : coords e (t j) i = 0 := h2
      rw [moved_coords, Equiv.apply_symm_apply, h2, mul_zero]
    · show coords (moved π r e) (t j) l ≠ 0
      rw [moved_coords]; exact mul_ne_zero (sg_ne _ _) (h3 _ fun e => hl (by rw [← e, Equiv.symm_apply_apply]))
    · obtain ⟨p, rfl⟩ := octMove_surj π r q
      obtain ⟨j, hj⟩ := h4 p (act_side π r i b p hq)
      exact ⟨j, moved_oct π r hj⟩

end

/-! ### Two lists with the same numbers of each kind -/

/-- Two families of the same length with equally many members of every kind differ by a permutation. -/
lemma exists_reorder {n : ℕ} {K : Type*} [DecidableEq K] (w t : Fin n → K)
    (h : ∀ k, (Finset.univ.filter fun a => w a = k).card = (Finset.univ.filter fun a => t a = k).card) :
    ∃ s : Fin n ≃ Fin n, ∀ a, w (s a) = t a := by
  classical
  have c : ∀ k, Nonempty ({a // t a = k} ≃ {a // w a = k}) := fun k => by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype, h]
  let f := fun k => Classical.choice (c k)
  refine ⟨(Equiv.sigmaFiberEquiv t).symm.trans ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv w)), fun a => ?_⟩
  exact (f (t a) ⟨a, rfl⟩).2

/-! ### Six bases -/

/-- **The rows with four or more triples of the table of 056e**: every pair of further kinds, after a renaming of the axes. -/
lemma table_six : ∀ A B : Kind, ∃ (π : Equiv.Perm (Fin 3)) (r : Fin 4) (n : Fin 7), ∀ k : Kind,
    (Finset.univ.filter fun a : Fin 6 => act π r ((![.inl 0, .inl 1, .inl 2, .inl 3, A, B] : Fin 6 → Kind) a) = k).card =
      (Finset.univ.filter fun a : Fin 6 => kind (sixWords n a) = k).card := by decide +kernel

/-- Six bases in which every octant is absent from some triple have one of the seven lists of words, after a renaming of the
axes and in a suitable order. -/
theorem words_six (w : Fin 6 → Kind) (h : ∀ m, ∃ k, w k = .inl m) :
    ∃ (π : Equiv.Perm (Fin 3)) (r : Fin 4) (n : Fin 7) (s : Fin 6 ≃ Fin 6), ∀ a, act π r (w (s a)) = kind (sixWords n a) := by
  choose k hk using h
  have ki : Function.Injective k := fun m m' e => Sum.inl_injective ((hk m).symm.trans (e ▸ hk m'))
  obtain ⟨y, z, hyz, hc⟩ : ∃ y z, y ≠ z ∧ (Finset.univ.image k)ᶜ = {y, z} := Finset.card_eq_two.1 (by
    rw [Finset.card_compl, Finset.card_image_of_injective _ ki]; rfl)
  have hy : ∀ m, k m ≠ y := fun m h => by
    have : y ∈ (Finset.univ.image k)ᶜ := by rw [hc]; simp
    exact Finset.mem_compl.1 this (Finset.mem_image.2 ⟨m, Finset.mem_univ _, h⟩)
  have hz : ∀ m, k m ≠ z := fun m h => by
    have : z ∈ (Finset.univ.image k)ᶜ := by rw [hc]; simp
    exact Finset.mem_compl.1 this (Finset.mem_image.2 ⟨m, Finset.mem_univ _, h⟩)
  let g : Fin 6 → Fin 6 := ![k 0, k 1, k 2, k 3, y, z]
  have gi : Function.Injective g := by
    have k01 := ki.ne (show (0 : Fin 4) ≠ 1 by decide); have k02 := ki.ne (show (0 : Fin 4) ≠ 2 by decide)
    have k03 := ki.ne (show (0 : Fin 4) ≠ 3 by decide); have k12 := ki.ne (show (1 : Fin 4) ≠ 2 by decide)
    have k13 := ki.ne (show (1 : Fin 4) ≠ 3 by decide); have k23 := ki.ne (show (2 : Fin 4) ≠ 3 by decide)
    have y0 := hy 0; have y1 := hy 1; have y2 := hy 2; have y3 := hy 3
    have z0 := hz 0; have z1 := hz 1; have z2 := hz 2; have z3 := hz 3
    intro a a' h
    fin_cases a <;> fin_cases a' <;> first
      | rfl
      | (exfalso; simp [g] at h; first | exact absurd h (by assumption) | exact absurd h.symm (by assumption))
  have gw : ∀ a, w (g a) = (![.inl 0, .inl 1, .inl 2, .inl 3, w y, w z] : Fin 6 → Kind) a := by
    intro a; fin_cases a <;> simp [g, hk]
  obtain ⟨π, r, n, H⟩ := table_six (w y) (w z)
  obtain ⟨s, hs⟩ := exists_reorder (fun a => act π r (w (g a))) (fun a => kind (sixWords n a)) fun k => by
    rw [← H k]; simp only [gw]
  exact ⟨π, r, n, s.trans (Equiv.ofBijective g (Finite.injective_iff_bijective.1 gi)), hs⟩

end SevenApart30
