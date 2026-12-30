import ThreeOnAPlane.Classify

/-! # Rays of one plane that cannot all be 0, on at most twenty rays: main theorems (math-model 053)

`classification` is in `Classify.lean`, the 21 whole-number rays (051e) are in `Integer.lean`.  `Searches` are the
three computer searches; statements without it have no hypothesis. -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive TwoZeros CosineField

namespace ThreeOnAPlane

variable {Y : Type} [Fintype Y] {y : Y → E} {n : E} {S T : Set Y}

/-! ### Copies -/

omit [Fintype Y] in
/-- A copy has the same field of squared cosines. -/
theorem cosField_copy {N : ℕ} {X : ℕ → E} {l : ℕ → Y} (h : IsCopy y N X l) :
    cosField y = Subfield.closure {r | ∃ i < N, ∃ j < N, r = cosSq (X i) (X j)} := by
  obtain ⟨hl, L, hL⟩ := h
  rw [cosField]
  congr 1
  ext r
  constructor
  · rintro ⟨v, w, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hl.surjOn (Set.mem_univ v)
    obtain ⟨j, hj, rfl⟩ := hl.surjOn (Set.mem_univ w)
    exact ⟨i, hi, j, hj, cosSq_copy L (hL i hi) (hL j hj)⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨l i, l j, (cosSq_copy L (hL i hi) (hL j hj)).symm⟩

/-- The vectors `X 0, ..., X (N-1)` are a copy of themselves. -/
theorem copy_self (N : ℕ) (hN : 0 < N) (X : ℕ → E) :
    IsCopy (fun i : Fin N => X i) N X (fun i => if h : i < N then ⟨i, h⟩ else ⟨0, hN⟩) := by
  refine ⟨⟨fun _ _ => trivial, ?_, ?_⟩, LinearIsometryEquiv.refl ℝ E, fun i hi => ⟨1, one_ne_zero, by simp [hi]⟩⟩
  · intro i hi j hj e
    have hi : i < N := hi
    have hj : j < N := hj
    simpa [hi, hj] using e
  · intro w _; exact ⟨w, w.2, by simp⟩

omit [Fintype Y] in
/-- **The field of the squared cosines of any copy of B is `ℚ(√5)`.** -/
theorem field_copyB {l : ℕ → Y} (h : IsCopy y 20 exB l) : cosField y = Subfield.closure {Real.sqrt 5} := by
  rw [cosField_copy h, ← fieldB, show raysB = fun i : Fin 20 => exB i from rfl,
    cosField_copy (copy_self 20 (by norm_num) exB)]

omit [Fintype Y] in
theorem ncard_marks {l : ℕ → Y} {N : ℕ} (hl : Set.InjOn l (Set.Iio N)) (M : Finset ℕ) (hM : ∀ i ∈ M, i < N) :
    (l '' (M : Set ℕ)).ncard = M.card := by
  rw [Set.InjOn.ncard_image (hl.mono fun i hi => hM i hi), Set.ncard_coe_finset]

/-! ### The theorem of the text -/

/-- An irredundant set in a plane is the core of the plane, and of one of the four kinds. -/
theorem irredundant_kind (h : Searches) (hy : IsRays y) (hc : Fintype.card Y ≤ 20) (hn : n ≠ 0) (hS : S ⊆ plane y n)
    (hi : Irredundant y S) : Core y n S ∧ Kind y n S := by
  obtain ⟨S', hC, hK⟩ := classification h hy hc hn fun ⟨c, hc, h0⟩ => hi.blocks ⟨c, hc, fun w hw => h0 w (hS hw)⟩
  rw [hC.unique hS hi]; exact ⟨hC, hK⟩

/-- **The only possible sizes are two, three and four.** -/
theorem sizes (h : Searches) (hy : IsRays y) (hc : Fintype.card Y ≤ 20) (hn : n ≠ 0) (hS : S ⊆ plane y n)
    (hi : Irredundant y S) : S.ncard = 2 ∨ S.ncard = 3 ∨ S.ncard = 4 := by
  rcases (irredundant_kind h hy hc hn hS hi).2 with ⟨-, h2, -⟩ | ⟨l, hl, rfl, -⟩ | ⟨l, hl, rfl, -⟩ | ⟨l, hl, rfl⟩
  · exact Or.inl h2
  · exact Or.inl (ncard_marks hl.1.injOn _ (by decide))
  · exact Or.inr (Or.inl (ncard_marks hl.1.injOn _ (by decide)))
  · exact Or.inr (Or.inr (ncard_marks hl.1 _ (by decide)))

/-- **In any one plane there is at most one irredundant set.** -/
theorem at_most_one (h : Searches) (hy : IsRays y) (hc : Fintype.card Y ≤ 20) (hn : n ≠ 0) (hS : S ⊆ plane y n)
    (hi : Irredundant y S) (hT : T ⊆ plane y n) (hi' : Irredundant y T) : S = T :=
  ((irredundant_kind h hy hc hn hS hi).1.unique hT hi').symm

/-- **It detects every set in the plane that cannot be 0**, by containment. -/
theorem detects (h : Searches) (hy : IsRays y) (hc : Fintype.card Y ≤ 20) (hn : n ≠ 0)
    (hz : ¬CanBeZero y (plane y n)) : ∃! S, S ⊆ plane y n ∧ Irredundant y S ∧
      ∀ T ⊆ plane y n, (CanBeZero y T ↔ ¬S ⊆ T) := by
  obtain ⟨S, hC, -⟩ := classification h hy hc hn hz
  exact ⟨S, ⟨hC.sub, hC.irredundant, fun T hT => hC.iff hT⟩, fun T hT => hC.unique hT.1 hT.2.1⟩

/-- **Two marked rays: twenty rays.** -/
theorem two_marked (h : Searches) (hy : IsRays y) (hc : Fintype.card Y ≤ 20) (hn : n ≠ 0) (hS : S ⊆ plane y n)
    (hi : Irredundant y S) (h2 : S.ncard = 2) : Fintype.card Y = 20 := by
  rcases (irredundant_kind h hy hc hn hS hi).2 with ⟨-, -, h20⟩ | ⟨l, hl, rfl, -⟩ | ⟨l, hl, rfl, -⟩ | ⟨l, hl, rfl⟩
  · exact h20
  · have := hl.1.ncard_eq; rw [Set.ncard_univ, Nat.card_eq_fintype_card] at this; rw [← this]; simp
  · rw [ncard_marks hl.1.injOn _ (by decide)] at h2; exact absurd h2 (by decide)
  · rw [ncard_marks hl.1 _ (by decide)] at h2; exact absurd h2 (by decide)

/-- **Three marked rays: the example B**, up to rotation and relabelling; twenty rays; the squared cosines generate
`ℚ(√5)`; the three rays are all rays of the plane. -/
theorem three_marked (h : Searches) (hy : IsRays y) (hc : Fintype.card Y ≤ 20) (hn : n ≠ 0) (hS : S ⊆ plane y n)
    (hi : Irredundant y S) (h3 : S.ncard = 3) : Fintype.card Y = 20 ∧ cosField y = Subfield.closure {Real.sqrt 5} ∧
      S = plane y n ∧ ∃ l : ℕ → Y, IsCopy y 20 exB l ∧ S = l '' ({17, 18, 19} : Finset ℕ) := by
  rcases (irredundant_kind h hy hc hn hS hi).2 with ⟨-, h2, -⟩ | ⟨l, hl, rfl, -⟩ | ⟨l, hl, rfl, hp⟩ | ⟨l, hl, rfl⟩
  · omega
  · rw [ncard_marks hl.1.injOn _ (by decide)] at h3; exact absurd h3 (by decide)
  · have := hl.1.ncard_eq
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at this
    exact ⟨by rw [← this]; simp, field_copyB hl, Set.eq_of_subset_of_ncard_le hS (by omega), l, hl, rfl⟩
  · rw [ncard_marks hl.1 _ (by decide)] at h3; exact absurd h3 (by decide)

/-- **Four marked rays: the pointed fifteen with its four normals**, nineteen rays, and at most one more. -/
theorem four_marked (h : Searches) (hy : IsRays y) (hc : Fintype.card Y ≤ 20) (hn : n ≠ 0) (hS : S ⊆ plane y n)
    (hi : Irredundant y S) (h4 : S.ncard = 4) : 19 ≤ Fintype.card Y ∧ Real.sqrt 2 ∈ cosField y ∧
      ∃ l : ℕ → Y, HasCopy y 19 ex l ∧ S = l '' ({8, 10, 15, 18} : Finset ℕ) := by
  classical
  rcases (irredundant_kind h hy hc hn hS hi).2 with ⟨-, h2, -⟩ | ⟨l, hl, rfl, -⟩ | ⟨l, hl, rfl, hp⟩ | ⟨l, hl, rfl⟩
  · omega
  · rw [ncard_marks hl.1.injOn _ (by decide)] at h4; exact absurd h4 (by decide)
  · rw [ncard_marks hl.1.injOn _ (by decide)] at h4; exact absurd h4 (by decide)
  · have := Finset.card_le_univ ((Finset.range 19).image l)
    rw [Finset.card_image_of_injOn (by simpa using hl.1), Finset.card_range] at this
    exact ⟨this, sqrt2_mem (by norm_num) hl, l, hl, rfl⟩

omit [Fintype Y] in
/-- A copy of nineteen rays inside nineteen rays is all of them. -/
theorem copy_of_card [Fintype Y] {N : ℕ} {X : ℕ → E} {l : ℕ → Y} (h : HasCopy y N X l) (hN : Fintype.card Y = N) :
    IsCopy y N X l := by
  classical
  refine ⟨⟨fun _ _ => trivial, h.1, fun w _ => ?_⟩, h.2⟩
  have hI : (Finset.range N).image l = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, Finset.card_image_of_injOn (by simpa using h.1), hN, Finset.card_range]
  obtain ⟨i, hi, e⟩ := Finset.mem_image.1 (hI ▸ Finset.mem_univ w)
  exact ⟨i, by simpa using hi, e⟩

/-! ### Consequences -/

/-- **At most eighteen rays: all rays of any one plane can be 0 together.** -/
theorem eighteen (h : Searches) (hy : IsRays y) (hc : Fintype.card Y ≤ 18) (hn : n ≠ 0) :
    CanBeZero y (plane y n) := by
  by_contra hz
  obtain ⟨S, hC, hK⟩ := classification h hy (by omega) hn hz
  have h19 : 19 ≤ Fintype.card Y := by
    rcases sizes h hy (by omega) hn hC.sub hC.irredundant with e | e | e
    · have := two_marked h hy (by omega) hn hC.sub hC.irredundant e; omega
    · have := (three_marked h hy (by omega) hn hC.sub hC.irredundant e).1; omega
    · exact (four_marked h hy (by omega) hn hC.sub hC.irredundant e).1
  omega

/-- **Nineteen rays: the only exception is the four-ray requirement** of the pointed fifteen without its pole. -/
theorem nineteen (h : Searches) (hy : IsRays y) (hc : Fintype.card Y = 19) (hn : n ≠ 0)
    (hz : ¬CanBeZero y (plane y n)) : ∃ l : ℕ → Y, IsCopy y 19 ex l ∧
      ∀ T ⊆ plane y n, (CanBeZero y T ↔ ¬l '' ({8, 10, 15, 18} : Finset ℕ) ⊆ T) := by
  obtain ⟨S, hC, hK⟩ := classification h hy (by omega) hn hz
  rcases sizes h hy (by omega) hn hC.sub hC.irredundant with e | e | e
  · have := two_marked h hy (by omega) hn hC.sub hC.irredundant e; omega
  · have := (three_marked h hy (by omega) hn hC.sub hC.irredundant e).1; omega
  · obtain ⟨-, -, l, hl, rfl⟩ := four_marked h hy (by omega) hn hC.sub hC.irredundant e
    exact ⟨l, copy_of_card hl hc, fun T hT => hC.iff hT⟩

/-- **If the field of the squared cosines contains neither √2 nor √5, pairs see everything**: a set of rays in a plane
that cannot be 0 contains two rays that cannot both be 0. -/
theorem pairs_see (h : Searches) (hy : IsRays y) (hc : Fintype.card Y ≤ 20) (hn : n ≠ 0)
    (h2 : Real.sqrt 2 ∉ cosField y) (h5 : Real.sqrt 5 ∉ cosField y) (hT : T ⊆ plane y n) (hz : ¬CanBeZero y T) :
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ OneCut.ForbidsZeroZero y a b := by
  obtain ⟨S, hC, hK⟩ := classification h hy hc hn fun ⟨c, hc, h0⟩ => hz ⟨c, hc, fun w hw => h0 w (hT hw)⟩
  have hST : S ⊆ T := by by_contra hno; exact hz ((hC.iff hT).2 hno)
  rcases sizes h hy hc hn hC.sub hC.irredundant with e | e | e
  · obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.1 e
    refine ⟨a, hST (by simp), b, hST (by simp), hab, fun c hc => ?_⟩
    by_contra hno
    push Not at hno
    refine hC.blocks ⟨c, hc, fun w hw => ?_⟩
    rcases hw with rfl | hw
    exacts [hno.1, by rw [Set.mem_singleton_iff.1 hw]; exact hno.2]
  · have hf := (three_marked h hy hc hn hC.sub hC.irredundant e).2.1
    exact absurd (hf ▸ Subfield.subset_closure rfl) h5
  · exact absurd (four_marked h hy hc hn hC.sub hC.irredundant e).2.1 h2

/-- **Rational systems**: with rational representatives in some orthonormal frame, pairs see everything. -/
theorem rational_pairs (h : Searches) (hy : IsRays y) (hc : Fintype.card Y ≤ 20) (hn : n ≠ 0)
    (hr : RationalUpToRotation y) (hT : T ⊆ plane y n) (hz : ¬CanBeZero y T) :
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ OneCut.ForbidsZeroZero y a b :=
  pairs_see h hy hc hn (fun e => sqrt2_not_rat (cosField_rational hr e)) (fun e => sqrt5_not_rat (cosField_rational hr e))
    hT hz

/-! ### The examples, no hypothesis -/

theorem isTableB20 : IsTable rowsB 20 exB := fun i hi j hj => isTableB i (by omega) j (by omega)

/-- **B**: the rays 17, 18, 19 lie in a plane, they are all rays of that plane, and "at least one of them is 1" is
irredundant. -/
theorem raysB_irredundant : plane raysB (exB 20) = {17, 18, 19} ∧ Irredundant raysB {17, 18, 19} ∧ exB 20 ≠ 0 := by
  have hI : (fun i => if h : i < 20 then ⟨i, h⟩ else ⟨0, by norm_num⟩ : ℕ → Fin 20) '' ({17, 18, 19} : Finset ℕ) =
      {17, 18, 19} := by
    ext w; simp
  have hC : Core raysB (exB 20) {17, 18, 19} := by
    rw [← hI]
    exact coreB (L := LinearIsometryEquiv.refl ℝ E) raysB_rays (copy_self 20 (by norm_num) exB).1
      fun i hi => ⟨1, one_ne_zero, by simp [raysB, hi]⟩
  refine ⟨?_, hC.irredundant, raysB21.ne_zero 20⟩
  ext w
  rw [show (w ∈ plane raysB (exB 20)) ↔ bit rowsB 20 w = true from isTableB 20 (by norm_num) w (by omega)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert w; decide +kernel

/-- How many colourings of B have the values `a`, `b`, `d` on 17, 18, 19: the last table of section 4. -/
def countsB : Bool → Bool → Bool → ℕ
  | false, false, false => 0
  | false, false, true => 3
  | false, true, false => 7
  | false, true, true => 2
  | true, false, false => 3
  | true, false, true => 2
  | true, true, false => 1
  | true, true, true => 2

/-- The same for case A. -/
def countsA : Bool → Bool → Bool → ℕ
  | false, true, false => 5
  | false, true, true => 3
  | true, false, false => 5
  | true, false, true => 3
  | true, true, false => 4
  | _, _, _ => 0

private theorem mem_mask {N : ℕ} {O : ℕ} {i : Fin N} {a : Bool} :
    (i ∈ ({i : Fin N | O.testBit i = true} : Set (Fin N)) ↔ a = true) ↔ (O.testBit i == a) = true := by
  rw [Set.mem_ofPred_eq]; cases O.testBit i <;> cases a <;> simp

/-- **The numbers of colourings of B by type**: the type is all seven nonzero patterns. -/
theorem raysB_counts (a b d : Bool) : {c | IsColouring raysB Set.univ c ∧ (17 ∈ c ↔ a = true) ∧ (18 ∈ c ↔ b = true) ∧
    (19 ∈ c ↔ d = true)}.ncard = countsB a b d := by
  have h := ncard_enum (X := exB) (rows := rowsB) (n := 20) raysB_rays isTableB20 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun c => (17 ∈ c ↔ a = true) ∧ (18 ∈ c ↔ b = true) ∧ (19 ∈ c ↔ d = true))
    (fun O => O.testBit 17 == a && (O.testBit 18 == b && O.testBit 19 == d)) (fun O => by
      rw [mem_mask, mem_mask, mem_mask, Bool.and_eq_true, Bool.and_eq_true]; rfl)
  refine h.trans ?_
  clear h
  revert a b d; decide +kernel

/-- **The numbers of colourings of the example of 051c by type**, for its three rays in the plane. -/
theorem raysA_counts (a b d : Bool) : {c | IsColouring twenty Set.univ c ∧ (17 ∈ c ↔ a = true) ∧ (18 ∈ c ↔ b = true) ∧
    (19 ∈ c ↔ d = true)}.ncard = countsA a b d := by
  have h := ncard_enum (X := vec20) (rows := rows21) (n := 20) twenty_rays
    (fun i hi j hj => isTableA i (by omega) j (by omega)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun c => (17 ∈ c ↔ a = true) ∧ (18 ∈ c ↔ b = true) ∧ (19 ∈ c ↔ d = true))
    (fun O => O.testBit 17 == a && (O.testBit 18 == b && O.testBit 19 == d)) (fun O => by
      rw [mem_mask, mem_mask, mem_mask, Bool.and_eq_true, Bool.and_eq_true]; rfl)
  refine h.trans ?_
  clear h
  revert a b d; decide +kernel

/-- **All three two-ray types of B are unrestricted**: any two of the marked rays take all four pairs of values. -/
theorem raysB_pairs_free {i j : Fin 20} (hi : i = 17 ∨ i = 18 ∨ i = 19) (hj : j = 17 ∨ j = 18 ∨ j = 19) (hij : i ≠ j)
    (a b : Bool) : ∃ c, IsColouring raysB Set.univ c ∧ (i ∈ c ↔ a = true) ∧ (j ∈ c ↔ b = true) := by
  have ex : ∀ a b d : Bool, (a || b || d) = true → ∃ c, IsColouring raysB Set.univ c ∧ (17 ∈ c ↔ a = true) ∧
      (18 ∈ c ↔ b = true) ∧ (19 ∈ c ↔ d = true) := fun a b d h => by
    have := raysB_counts a b d
    have h0 : countsB a b d ≠ 0 := by clear this; revert a b d; decide
    rw [← this] at h0
    obtain ⟨c, hc⟩ := Set.nonempty_of_ncard_ne_zero h0
    exact ⟨c, hc⟩
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> first
    | exact absurd rfl hij
    | (obtain ⟨c, h, h1, h2, h3⟩ := ex a b true (by simp); exact ⟨c, h, h1, h2⟩)
    | (obtain ⟨c, h, h1, h2, h3⟩ := ex b a true (by simp); exact ⟨c, h, h2, h1⟩)
    | (obtain ⟨c, h, h1, h2, h3⟩ := ex a true b (by simp); exact ⟨c, h, h1, h3⟩)
    | (obtain ⟨c, h, h1, h2, h3⟩ := ex b true a (by simp); exact ⟨c, h, h3, h1⟩)
    | (obtain ⟨c, h, h1, h2, h3⟩ := ex true a b (by simp); exact ⟨c, h, h2, h3⟩)
    | (obtain ⟨c, h, h1, h2, h3⟩ := ex true b a (by simp); exact ⟨c, h, h3, h2⟩)

/-! ### Four marked rays -/

theorem isTableF : IsTable rowsC 19 ex := fun i hi j hj => by
  rw [← cl_ex (by omega), ← cl_ex (by omega)]; exact cl_zero (by omega) (by omega)

theorem raysFour_rays : IsRays raysFour :=
  ⟨fun i => ex_ne_zero (by omega), fun i j hij r => ex_not_parallel (by omega) (by omega) (fun e => hij (Fin.ext e)) r⟩

/-- **The nineteen rays**: 8, 10, 15, 18 lie in a plane, are all its rays, and "at least one is 1" is irredundant. -/
theorem raysFour_irredundant : plane raysFour (ex 19) = {8, 10, 15, 18} ∧ Irredundant raysFour {8, 10, 15, 18} := by
  have hI : (fun i => if h : i < 19 then ⟨i, h⟩ else ⟨0, by norm_num⟩ : ℕ → Fin 19) '' ({8, 10, 15, 18} : Finset ℕ) =
      {8, 10, 15, 18} := by
    ext w; simp
  have hC : Core raysFour (ex 19) {8, 10, 15, 18} := by
    rw [← hI]
    exact four_of (L := LinearIsometryEquiv.refl ℝ E) raysFour_rays (by simp) (copy_self 19 (by norm_num) ex).1.injOn
      fun i hi => ⟨1, one_ne_zero, by simp [raysFour, hi]⟩
  refine ⟨?_, hC.irredundant⟩
  ext w
  have : (w ∈ plane raysFour (ex 19)) ↔ bit rowsC 19 w = true := by
    rw [← cl_zero (by norm_num) (by omega), cl_ex (by norm_num), cl_ex (by omega)]; rfl
  rw [this]
  clear this
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert w; decide +kernel

/-- **The type of the four marked rays has 13 strings**, not 14 as in the text: 0000, 0110 *and 1101* do not occur, in
the order 8, 10, 15, 18; all others do. -/
theorem raysFour_type (a b d e : Bool) : (∃ c, IsColouring raysFour Set.univ c ∧ (8 ∈ c ↔ a = true) ∧
      (10 ∈ c ↔ b = true) ∧ (15 ∈ c ↔ d = true) ∧ (18 ∈ c ↔ e = true)) ↔
    (a, b, d, e) ∉ [(false, false, false, false), (false, true, true, false), (true, true, false, true)] := by
  have hq : (∃ c, IsColouring raysFour Set.univ c ∧ (8 ∈ c ↔ a = true) ∧ (10 ∈ c ↔ b = true) ∧ (15 ∈ c ↔ d = true) ∧
      (18 ∈ c ↔ e = true)) ↔ ∃ O ∈ enum rowsC 19, (O.testBit 8 == a && (O.testBit 10 == b && (O.testBit 15 == d &&
        O.testBit 18 == e))) = true := by
    have h := colouring_enum (X := ex) (rows := rowsC) (n := 19) raysFour_rays isTableF (by decide +kernel)
    constructor
    · rintro ⟨c, hc, h1⟩
      obtain ⟨O, hO, rfl⟩ := (h c).1 hc
      rw [mem_mask, mem_mask, mem_mask, mem_mask] at h1
      exact ⟨O, hO, by rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]; exact h1⟩
    · rintro ⟨O, hO, h1⟩
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h1
      refine ⟨_, (h _).2 ⟨O, hO, rfl⟩, ?_⟩
      rw [mem_mask, mem_mask, mem_mask, mem_mask]; exact h1
  rw [hq]
  clear hq
  revert a b d e; decide +kernel

/-! ### The sharp numbers -/

/-- **Two marked rays: exactly twenty rays.** -/
theorem two_exactly (h : Searches) (N : ℕ) : MarkedNeeds 2 N ↔ N ≤ 20 := by
  constructor
  · intro hN
    have hC := coreA (L := LinearIsometryEquiv.refl ℝ E) twenty_rays (copy_self 20 (by norm_num) vec20).1
      fun i hi => ⟨1, one_ne_zero, by simp [twenty, hi]⟩
    have h2 := ncard_marks (copy_self 20 (by norm_num) vec20).1.injOn {17, 18} (by decide)
    simpa using hN (Fin 20) twenty _ _ twenty_rays (by simpa using vec_rays.ne_zero 20) hC.sub hC.irredundant h2
  · intro hN Y _ y n S hy hn hS hi h2
    by_contra hc
    have := two_marked h hy (by omega) hn hS hi h2
    omega

/-- **Three marked rays: exactly twenty rays.** -/
theorem three_exactly (h : Searches) (N : ℕ) : MarkedNeeds 3 N ↔ N ≤ 20 := by
  constructor
  · intro hN
    obtain ⟨h1, h2, h3⟩ := raysB_irredundant
    simpa using hN (Fin 20) raysB (exB 20) _ raysB_rays h3 h1.ge h2 (by
      rw [Set.ncard_eq_toFinset_card']; decide)
  · intro hN Y _ y n S hy hn hS hi h2
    by_contra hc
    have := (three_marked h hy (by omega) hn hS hi h2).1
    omega

/-- **Four marked rays: exactly nineteen rays.** -/
theorem four_exactly (h : Searches) (N : ℕ) : MarkedNeeds 4 N ↔ N ≤ 19 := by
  constructor
  · intro hN
    obtain ⟨h1, h2⟩ := raysFour_irredundant
    simpa using hN (Fin 19) raysFour (ex 19) _ raysFour_rays (ex_ne_zero (by norm_num)) h1.ge h2 (by
      rw [Set.ncard_eq_toFinset_card']; decide)
  · intro hN Y _ y n S hy hn hS hi h2
    by_contra hc
    have := (four_marked h hy (by omega) hn hS hi h2).1
    omega

/-! ### The whole-number rays and the example of 051c -/

/-- **The 21 whole-number rays are the example of 051c with its common perpendicular** (051e: "becomes integral under
the similarity"), up to an orthogonal map and lengths. -/
theorem raysZ_copy : ∃ l : ℕ → Fin 21, IsCopy raysZ 21 vec20 l ∧ l 20 = 20 := by
  have hF : Fits graphA 21 vecZ := ⟨fun i hi => raysZ_rays.ne_zero ⟨i, hi⟩, fun i hi j hj hij r =>
    raysZ_rays.not_parallel ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Fin.val e)) r, fun i hi j hj hb =>
    (isTableZ i hi j hj).2 ((by decide +kernel : ∀ i ∈ Finset.range 21, ∀ j ∈ Finset.range 21, bit graphA i j = true →
      bit rows21 i j = true) i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj) hb)⟩
  obtain ⟨L, hL⟩ := rigidA hF
  refine ⟨fun i => if h : i < 21 then ⟨i, h⟩ else ⟨0, by norm_num⟩, ⟨(copy_self 21 (by norm_num) vecZ).1, L,
    fun i hi => ?_⟩, by simp⟩
  have := hL i hi
  simpa [raysZ, hi, Dir] using this

end ThreeOnAPlane
