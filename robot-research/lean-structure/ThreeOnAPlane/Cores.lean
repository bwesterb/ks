import ThreeOnAPlane.Rigid
import ThreeOnAPlane.Integer

/-! # The least sets that cannot be 0, in the three examples

For each example: a set of marked rays in the plane that cannot be 0 together, and for each marked ray a colouring in
which it is the only 1 *of the whole plane*.  The four marked rays also with one further ray of any direction. -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive

namespace ThreeOnAPlane

variable {Y : Type} {y : Y → E}

/-- "The second condition says exactly that every proper subset can be assigned all zeroes." -/
theorem irredundant_iff {S : Set Y} :
    Irredundant y S ↔ ¬CanBeZero y S ∧ ∀ T, T ⊂ S → CanBeZero y T := by
  constructor
  · intro h
    refine ⟨h.blocks, fun T hT => ?_⟩
    obtain ⟨x, hx, hxT⟩ := Set.exists_of_ssubset hT
    obtain ⟨c, hc, -, h0⟩ := h.single x hx
    exact ⟨c, hc, fun w hw => h0 w (hT.1 hw) fun e => hxT (e ▸ hw)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx => ?_⟩
    obtain ⟨c, hc, h0⟩ := h2 (S \ {x}) ⟨Set.diff_subset, fun h => (h hx).2 rfl⟩
    have h0 : ∀ w ∈ S, w ≠ x → w ∉ c := fun w hw hne => h0 w ⟨hw, hne⟩
    refine ⟨c, hc, ?_, h0⟩
    by_contra hxc
    exact h1 ⟨c, hc, fun w hw => by
      by_cases e : w = x
      · rw [e]; exact hxc
      · exact h0 w hw e⟩

/-- `S` is the least subset of the plane at a right angle to `n` that cannot be 0: `S` lies in the plane and cannot be 0
together, and each of its members can be the only ray of the whole plane that is 1. -/
structure Core (y : Y → E) (n : E) (S : Set Y) : Prop where
  sub : S ⊆ plane y n
  blocks : ¬CanBeZero y S
  single : ∀ x ∈ S, ∃ c, IsColouring y Set.univ c ∧ x ∈ c ∧ ∀ w ∈ plane y n, w ≠ x → w ∉ c

/-- **What a core gives**: a set in the plane can be 0 together unless it contains the core. -/
theorem Core.iff {n : E} {S : Set Y} (h : Core y n S) {T : Set Y} (hT : T ⊆ plane y n) :
    CanBeZero y T ↔ ¬S ⊆ T := by
  constructor
  · rintro ⟨c, hc, h0⟩ hST
    exact h.blocks ⟨c, hc, fun w hw => h0 w (hST hw)⟩
  · intro hn
    obtain ⟨x, hx, hxT⟩ := Set.not_subset.1 hn
    obtain ⟨c, hc, -, h0⟩ := h.single x hx
    exact ⟨c, hc, fun w hw => h0 w (hT hw) fun e => hxT (e ▸ hw)⟩

/-- A core is irredundant. -/
theorem Core.irredundant {n : E} {S : Set Y} (h : Core y n S) : Irredundant y S :=
  ⟨h.blocks, fun x hx => by
    obtain ⟨c, hc, h1, h2⟩ := h.single x hx
    exact ⟨c, hc, h1, fun w hw => h2 w (h.sub hw)⟩⟩

/-- **A core is the only irredundant set of its plane.** -/
theorem Core.unique {n : E} {S : Set Y} (h : Core y n S) {T : Set Y} (hT : T ⊆ plane y n) (hi : Irredundant y T) :
    T = S := by
  have hST : S ⊆ T := by
    by_contra hn; exact hi.blocks ((h.iff hT).2 hn)
  refine Set.Subset.antisymm (fun x hx => ?_) hST
  by_contra hxS
  obtain ⟨c, hc, -, h0⟩ := hi.single x hx
  exact h.blocks ⟨c, hc, fun w hw => h0 w (hST hw) fun e => hxS (e ▸ hw)⟩

/-- Right angles to a multiple. -/
theorem plane_dir {n m : E} (h : Dir n m) : plane y n = plane y m := by
  ext w; exact h.zero_iff (y w)

/-! ### From tables to cores -/

/-- The finite conditions for a core with labels: `M` the marked labels, `o` the label of the normal, `S h` the 1s of the
colouring for `h`. -/
structure CoreTable (rows : List ℕ) (full : Bool) (n N o : ℕ) (M : Finset ℕ) (S : ℕ → Finset ℕ) : Prop where
  bound : n ≤ N ∧ o < N ∧ ∀ h ∈ M, h < n
  flat : ∀ h ∈ M, bit rows o h = true
  none : ∀ O ∈ enum rows n, ∃ h ∈ M, O.testBit h = true
  covers : ∀ h ∈ M, Covers rows full n N (S h)
  only : ∀ h ∈ M, h ∈ S h ∧ ∀ i ∈ S h, bit rows o i = true → i = h

theorem core_of {rows : List ℕ} {full : Bool} {n N o : ℕ} {M : Finset ℕ} {S : ℕ → Finset ℕ} (t : CoreTable rows full n N o M S)
    {X : ℕ → E} {l : ℕ → Y} (hy : IsRays y) (hX : IsTable rows N X) (hne : ∀ i < N, X i ≠ 0)
    (hl : ∀ i < n, Dir (y (l i)) (X i)) (h1 : ∀ w w', (∀ i < n, l i ≠ w) → (∀ i < n, l i ≠ w') → w = w')
    (hf : full = true → ∀ w, ∃ i < n, l i = w) : Core y (X o) (l '' M) where
  sub := by
    rintro _ ⟨h, hh, rfl⟩
    exact ((Dir.refl _).inner (hl h (t.bound.2.2 h hh))).2
      ((hX o t.bound.2.1 h ((t.bound.2.2 h hh).trans_le t.bound.1)).2 (t.flat h hh))
  blocks := by
    rintro ⟨c, hc, h0⟩
    have g := good_of_colouring hy (n := n) (rows := rows)
      (fun i hi j hj => hX i (hi.trans_le t.bound.1) j (hj.trans_le t.bound.1)) hl hc
    obtain ⟨O, hO, -, hb⟩ := enum_complete n g
    obtain ⟨h, hh, e⟩ := t.none O hO
    exact h0 _ ⟨h, hh, rfl⟩ ((hb h (t.bound.2.2 h hh)).1 e)
  single := by
    rintro _ ⟨h, hh, rfl⟩
    refine ⟨_, colouring_of hy t.bound.1 hX hne hl h1 hf (t.covers h hh), ⟨h, (t.only h hh).1, hl h (t.bound.2.2 h hh)⟩,
      fun w hw hne' => ?_⟩
    rintro ⟨i, hi, hd⟩
    have hi' : bit rows o i = true := by
      rw [← hX o t.bound.2.1 i ((t.covers h hh).1 i hi), ← (Dir.refl _).inner hd]; exact hw
    have := (t.only h hh).2 i hi hi'
    subst this
    exact hne' (not_dir hy.not_parallel ((hl i (t.bound.2.2 i hh)).trans hd.symm))

/-! ### Case B: the three marked rays -/

/-- For each marked ray of B a colouring in which it is the only marked 1. -/
def onlyB : ℕ → Finset ℕ
  | 17 => {3, 5, 6, 7, 16, 17}
  | 18 => {1, 5, 6, 9, 14, 15, 18}
  | _ => {1, 2, 8, 11, 13, 16, 19}

theorem coreTableB : CoreTable rowsB true 20 21 20 {17, 18, 19} onlyB := by constructor <;> decide +kernel

theorem coreB {l : ℕ → Y} (hy : IsRays y) (hl : Set.BijOn l (Set.Iio 20) Set.univ) {L : E ≃ₗᵢ[ℝ] E}
    (hL : ∀ i < 20, Dir (y (l i)) (L (exB i))) : Core y (L (exB 20)) (l '' ({17, 18, 19} : Finset ℕ)) :=
  core_of (X := fun i => L (exB i)) coreTableB hy (isTableB.map L)
    (fun i hi => (map_ne_zero_iff L L.injective).2 (raysB21.ne_zero ⟨i, hi⟩)) hL (fun w w' h _ => by
      obtain ⟨i, hi, e⟩ := hl.surjOn (Set.mem_univ w); exact absurd e (h i hi)) fun _ w => hl.surjOn (Set.mem_univ w)

/-! ### Case A: the pair -/

/-- For 17 and 18 a colouring of the example of 051c in which it is the only 1 among 17, 18, 19. -/
def onlyA : ℕ → Finset ℕ
  | 17 => {3, 4, 7, 9, 10, 13, 17}
  | _ => {1, 4, 7, 9, 11, 12, 18}

theorem coreTableA : CoreTable TwoZeros.rows21 true 20 21 20 {17, 18} onlyA := by constructor <;> decide +kernel

theorem coreA {l : ℕ → Y} (hy : IsRays y) (hl : Set.BijOn l (Set.Iio 20) Set.univ) {L : E ≃ₗᵢ[ℝ] E}
    (hL : ∀ i < 20, Dir (y (l i)) (L (TwoZeros.vec20 i))) :
    Core y (L (TwoZeros.vec20 20)) (l '' ({17, 18} : Finset ℕ)) :=
  core_of (X := fun i => L (TwoZeros.vec20 i)) coreTableA hy (isTableA.map L)
    (fun i hi => (map_ne_zero_iff L L.injective).2 (TwoZeros.vec_rays.ne_zero ⟨i, hi⟩)) hL (fun w w' h _ => by
      obtain ⟨i, hi, e⟩ := hl.surjOn (Set.mem_univ w); exact absurd e (h i hi)) fun _ w => hl.surjOn (Set.mem_univ w)

/-! ### The four marked rays, with at most one further ray

The further ray may be the pole, another ray in the plane, or an active ray.  Only 3-17 can be completed by a new ray;
its third direction has the label 20 in the closure of the example. -/

/-- The colourings: 10, 15, 18 with the ray 3; 8 with the third direction 20 of 3 and 17, used if it is there. -/
def onlyF : ℕ → Finset ℕ
  | 8 => {0, 5, 8, 11, 13, 16, 20}
  | 10 => {1, 3, 10, 11, 13, 16}
  | 15 => {1, 3, 9, 12, 14, 15}
  | _ => {1, 3, 9, 12, 13, 18}

theorem coreTableF : CoreTable rowsC false 19 53 19 {8, 10, 15, 18} onlyF := by constructor <;> decide +kernel

theorem coreFour {l : ℕ → Y} (hy : IsRays y) {L : E ≃ₗᵢ[ℝ] E} (hL : ∀ i < 19, Dir (y (l i)) (L (ex i)))
    (h1 : ∀ w w', (∀ i < 19, l i ≠ w) → (∀ i < 19, l i ≠ w') → w = w') :
    Core y (L (ex 19)) (l '' ({8, 10, 15, 18} : Finset ℕ)) := by
  have := core_of (X := fun i => L (cl i)) coreTableF hy
    ((show IsTable rowsC 53 cl from fun i hi j hj => cl_zero hi hj).map L)
    (fun i hi => (map_ne_zero_iff L L.injective).2 (cl_ne hi)) (fun i hi => by rw [cl_ex (by omega)]; exact hL i hi) h1
    (fun h => absurd h (by decide))
  rwa [cl_ex (by norm_num)] at this

end ThreeOnAPlane
