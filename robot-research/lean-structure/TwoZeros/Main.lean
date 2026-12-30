import TwoZeros.Lower
import TwoZeros.TwentyRays

/-! # Exactly twenty rays to forbid 00: main theorems (math-model 051c) -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive EighteenActive OneCut

namespace TwoZeros

/-! ### The example, no hypothesis -/

/-- The twenty colourings, as numbers: bit `i` is the value of the ray `i`. -/
def masks : List ℕ :=
  [400016, 403088, 460176, 428624, 140952, 198040, 727172, 730244, 755780, 209060, 237668, 155748, 268946, 297554,
    825857, 828929, 886017, 307745, 364833, 282913]

theorem masks_facts : (∀ O ∈ masks, okMask 20 O 99 (fun _ _ => false) = true) ∧ (∀ O ∈ enum 20, O ∈ masks) ∧
    masks.length = 20 ∧
    (∀ m ∈ Finset.range 20, ∀ n ∈ Finset.range 20, m ≠ n → ∃ i ∈ Finset.range 20,
      (masks.getD m 0).testBit i ≠ (masks.getD n 0).testBit i) ∧
    ∀ O ∈ masks, O.testBit 17 = true ∨ O.testBit 18 = true := by decide +kernel

/-- **The colourings of the twenty rays are the twenty of the list.** -/
theorem colouring_iff (c : Set (Fin 20)) : IsColouring twenty Set.univ c ↔ ∃ O ∈ masks, c = ofMask O := by
  constructor
  · intro hc
    obtain ⟨O, hO, e⟩ := mem_enum (n := 20) (by norm_num) hc
    exact ⟨O, masks_facts.2.1 O hO, e⟩
  · rintro ⟨O, hO, rfl⟩
    exact isColouring_of_ok (by norm_num) (masks_facts.1 O hO)

/-- **There are exactly twenty colourings.** -/
theorem colouring_count : {c | IsColouring twenty Set.univ c}.ncard = 20 := by
  let f : Fin 20 → Set (Fin 20) := fun m => ofMask (masks.getD m 0)
  have hf : Function.Injective f := by
    intro m n e
    by_contra hne
    obtain ⟨i, hi, h⟩ := masks_facts.2.2.2.1 m (by simp) n (by simp) (fun e => hne (Fin.ext e))
    have := Set.ext_iff.1 e ⟨i, Finset.mem_range.1 hi⟩
    exact h (Bool.eq_iff_iff.2 this)
  have hr : {c | IsColouring twenty Set.univ c} = Set.range f := by
    ext c
    rw [Set.mem_ofPred_eq, colouring_iff]
    constructor
    · rintro ⟨O, hO, rfl⟩
      obtain ⟨m, hm, e⟩ := List.getElem_of_mem hO
      refine ⟨⟨m, by rw [masks_facts.2.2.1] at hm; exact hm⟩, ?_⟩
      simp only [f]
      rw [List.getD_eq_getElem _ _ hm, e]
    · rintro ⟨m, rfl⟩
      have hm : (m : ℕ) < masks.length := by rw [masks_facts.2.2.1]; exact m.2
      exact ⟨_, by rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem hm, rfl⟩
  rw [hr, Set.ncard_eq_toFinset_card', Set.toFinset_range, Finset.card_image_of_injective _ hf, Finset.card_univ,
    Fintype.card_fin]

/-- **The twenty rays forbid 00 on the rays 17 and 18.** -/
theorem twenty_forbids : ForbidsZeroZero twenty 17 18 := by
  intro c hc
  obtain ⟨O, hO, rfl⟩ := (colouring_iff c).1 hc
  exact masks_facts.2.2.2.2 O hO

/-- **The type is {10, 01, 11}**: the three other patterns on 17, 18 occur. -/
theorem twenty_type : (∃ c, IsColouring twenty Set.univ c ∧ 17 ∈ c ∧ 18 ∉ c) ∧
    (∃ c, IsColouring twenty Set.univ c ∧ 17 ∉ c ∧ 18 ∈ c) ∧ ∃ c, IsColouring twenty Set.univ c ∧ 17 ∈ c ∧ 18 ∈ c := by
  have hm : ∀ {O : ℕ} {i : Fin 20}, i ∈ (ofMask O : Set (Fin 20)) ↔ O.testBit i = true := Iff.rfl
  refine ⟨⟨_, (colouring_iff _).2 ⟨140952, by decide, rfl⟩, ?_⟩, ⟨_, (colouring_iff _).2 ⟨268946, by decide, rfl⟩, ?_⟩,
    ⟨_, (colouring_iff _).2 ⟨400016, by decide, rfl⟩, ?_⟩⟩ <;> rw [hm, hm] <;> decide

/-- **The boundary rays are at no right angle**: their inner product is 2 and both have length `√11`, so the cosine of
their angle is 2/11. -/
theorem twenty_cos : ⟪twenty 17, twenty 18⟫_ℝ / (‖twenty 17‖ * ‖twenty 18‖) = 2 / 11 := by
  have v2 : ∀ i j : ℕ, ∀ a : ℤ, dotR (coords i) (coords j) = ⟨a, 0⟩ → ⟪vec20 i, vec20 j⟫_ℝ = a := fun i j a h => by
    rw [inner_vec20, h]; simp [Zr.val]
  have h1 := v2 17 18 2 (by decide)
  have h2 := v2 17 17 11 (by decide)
  have h3 := v2 18 18 11 (by decide)
  rw [real_inner_self_eq_norm_sq] at h2 h3
  have e : ‖vec20 17‖ = ‖vec20 18‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h2.trans h3.symm)
  change ⟪vec20 17, vec20 18⟫_ℝ / (‖vec20 17‖ * ‖vec20 18‖) = 2 / 11
  rw [h1, e, ← pow_two, h3]; norm_num

/-- The right angles of the example: those in the eleven bases of the text and its five further pairs, and no
others; 38 in all. -/
theorem twenty_pairs : (∀ i j : Fin 20, i < j → (Orth twenty i j ↔
      (∃ t ∈ bases20, (i : ℕ) ∈ [t.1, t.2.1, t.2.2] ∧ (j : ℕ) ∈ [t.1, t.2.1, t.2.2]) ∨ ((i : ℕ), (j : ℕ)) ∈ pairs20)) ∧
    (Finset.univ.filter fun q : Fin 20 × Fin 20 => q.1 < q.2 ∧ at21 q.1 q.2 = true).card = 38 := by
  constructor
  · intro i j hij
    rw [twenty_orth]
    revert i j; decide +kernel
  · decide +kernel

/-- The bases of the example are the eleven of the text, and every ray lies in one of them. -/
theorem twenty_bases : (∀ i j k : Fin 20, i < j → j < k → (Orth twenty i j ∧ Orth twenty i k ∧ Orth twenty j k ↔
      ((i : ℕ), (j : ℕ), (k : ℕ)) ∈ bases20)) ∧
    bases20.length = 11 ∧ ∀ i ∈ Finset.range 20, ∃ t ∈ bases20, i ∈ [t.1, t.2.1, t.2.2] := by
  refine ⟨?_, by decide, by decide⟩
  intro i j k
  simp only [twenty_orth]
  revert i j k; decide +kernel

/-- For each ray but 17 and 18: values of the other rays with 17 and 18 both 0. -/
def dropMask : List ℕ :=
  [534152, 9880, 531074, 6802, 16746, 16730, 17690, 17690, 1690, 1434, 2714, 1690, 2714, 1690, 1434, 2650, 1434, 0, 0,
    18502]

theorem dropMask_ok : ∀ s ∈ Finset.range 20, s ≠ 17 → s ≠ 18 →
    okMask 20 (dropMask.getD s 0) s (fun _ _ => false) = true ∧ (dropMask.getD s 0).testBit s = false ∧
      (dropMask.getD s 0).testBit 17 = false ∧ (dropMask.getD s 0).testBit 18 = false := by decide +kernel

/-- **Every other ray of the example is needed**: without the ray `s` there is a colouring of the rest with both 17
and 18 at 0. -/
theorem twenty_needed (s : Fin 20) (h17 : (17 : Fin 20) ≠ s) (h18 : (18 : Fin 20) ≠ s) :
    ¬ForbidsZeroZero (fun u : {u // u ≠ s} => twenty u) ⟨17, h17⟩ ⟨18, h18⟩ := by
  obtain ⟨h1, -, h3, h4⟩ := dropMask_ok s (by simp) (fun e => h17 (Fin.ext e.symm)) (fun e => h18 (Fin.ext e.symm))
  set O := dropMask.getD s 0 with hO
  intro hf
  have hr := isRays_ne twenty_rays s
  have oi : ∀ a b : {u // u ≠ s}, Orth (fun u : {u // u ≠ s} => twenty u) a b ↔ at21 a.1 b.1 = true :=
    fun a b => twenty_orth a.1 b.1
  have hc : IsColouring (fun u : {u // u ≠ s} => twenty u) Set.univ {u | O.testBit u.1 = true} := by
    refine ⟨fun _ _ => trivial, fun v hv w hw _ o => ?_, fun T hT _ => ?_⟩
    · have := of_decide_eq_true (Bool.and_eq_true_iff.1 h1).1 v.1 (by simp) w.1 (by simp) hv hw ((oi v w).1 o)
      exact Bool.false_ne_true this
    · have ne : ∀ i j, i ≠ j → ((T i).1 : ℕ) ≠ (T j).1 := fun i j hij e =>
        hr.ne_of_orth (hT i j hij) (Subtype.ext (Fin.ext e))
      have ns : ∀ i, ((T i).1 : ℕ) ≠ s := fun i e => (T i).2 (Fin.ext e)
      have := hits_of_ok h1 (T 0).1.2 (T 1).1.2 (T 2).1.2 (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide))
        ((oi _ _).1 (hT 0 1 (by decide))) ((oi _ _).1 (hT 0 2 (by decide))) ((oi _ _).1 (hT 1 2 (by decide)))
        at21_symm (ns 0) (ns 1) (ns 2)
      rcases this with h | h | h
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  rcases hf _ hc with h | h
  · exact Bool.false_ne_true (h3.symm.trans h)
  · exact Bool.false_ne_true (h4.symm.trans h)

/-- **Twenty rays can forbid 00**, so `ZeroZeroNeeds 21` is false. -/
theorem not_zeroZeroNeeds_21 : ¬ZeroZeroNeeds 21 := fun h => by
  have := h (Fin 20) twenty 17 18 twenty_rays (by decide) twenty_forbids
  simp at this

/-- **With the common perpendicular `(-√2, -√2, 3)`** (the label 20, at right angles to 17, 18 and 19 only) there are 21
rays; it is 0 in every colouring, and the patterns on 17 and 18 are again exactly 10, 01, 11. -/
theorem with_perpendicular : IsRays (upto 21) ∧ (∀ i : Fin 21, Orth (upto 21) 20 i ↔ i = 17 ∨ i = 18 ∨ i = 19) ∧
    Forced (upto 21) 20 ∧ ForbidsZeroZero (upto 21) 17 18 ∧
    (∃ c, IsColouring (upto 21) Set.univ c ∧ 17 ∈ c ∧ 18 ∉ c) ∧
    (∃ c, IsColouring (upto 21) Set.univ c ∧ 17 ∉ c ∧ 18 ∈ c) ∧
    ∃ c, IsColouring (upto 21) Set.univ c ∧ 17 ∈ c ∧ 18 ∈ c := by
  have hm : ∀ {O : ℕ} {i : Fin 21}, i ∈ (ofMask O : Set (Fin 21)) ↔ O.testBit i = true := Iff.rfl
  have f : ∀ O ∈ enum 21, O.testBit 20 = false ∧ (O.testBit 17 = true ∨ O.testBit 18 = true) := by decide +kernel
  have g : ∀ O ∈ ([140952, 268946, 400016] : List ℕ), okMask 21 O 99 (fun _ _ => false) = true := by decide +kernel
  refine ⟨vec_rays, fun i => ?_, fun c hc h => ?_, fun c hc => ?_, ⟨_, isColouring_of_ok le_rfl (g 140952 (by simp)), ?_⟩,
    ⟨_, isColouring_of_ok le_rfl (g 268946 (by simp)), ?_⟩, ⟨_, isColouring_of_ok le_rfl (g 400016 (by simp)), ?_⟩⟩
  · rw [show Orth (upto 21) 20 i ↔ at21 20 i = true from orth_iff (by norm_num) i.2]
    revert i; decide +kernel
  · obtain ⟨O, hO, rfl⟩ := mem_enum le_rfl hc
    exact Bool.false_ne_true ((f O hO).1.symm.trans h)
  · obtain ⟨O, hO, rfl⟩ := mem_enum le_rfl hc
    exact (f O hO).2
  all_goals rw [hm, hm]; decide

/-! ### The lower bound and the exact number -/

/-- **Forbidding 00 needs twenty rays**, given only what the three searches find: `Enumeration` at 15 active rays,
`OnlyOne16` at 16, and `Search17With graphs17` at 17 (the list of 57 graphs, with their pairs). -/
theorem zeroZeroNeeds_twenty (h : Enumeration) (h16 : OnlyOne16) (h17 : Search17With graphs17) : ZeroZeroNeeds 20 :=
  zeroZeroNeeds_of_check h h16 (noTwoThirds17_of h17)

/-- **Exactly twenty rays forbid 00** (math-model 051c). -/
theorem exactly_twenty (h : Enumeration) (h16 : OnlyOne16) (h17 : Search17With graphs17) (N : ℕ) :
    ZeroZeroNeeds N ↔ N ≤ 20 := by
  constructor
  · intro hN
    have := hN (Fin 20) twenty 17 18 twenty_rays (by decide) twenty_forbids
    simpa using this
  · intro hN Y _ y a b hy hab hf
    exact hN.trans (zeroZeroNeeds_twenty h h16 h17 Y y a b hy hab hf)

/-- **At most nineteen rays: both rays 0**, in the words of the text: for any two different rays there is a colouring
that gives 0 to both. -/
theorem both_zero (h : Enumeration) (h16 : OnlyOne16) (h17 : Search17With graphs17) {Y : Type} [Fintype Y] {y : Y → E}
    (hy : IsRays y) (hc : Fintype.card Y ≤ 19) {a b : Y} (hab : a ≠ b) :
    ∃ c, IsColouring y Set.univ c ∧ a ∉ c ∧ b ∉ c := by
  by_contra hn
  push Not at hn
  have := zeroZeroNeeds_twenty h h16 h17 Y y a b hy hab fun c hc => or_iff_not_imp_left.2 (hn c hc)
  omega

/-- **The same for any part of the constraints**: `R` are some of the right angles, `B` some of the bases; if every set
`c` without a pair of `R` that meets every base of `B` contains `a` or `b`, there are at least twenty rays. -/
theorem sublist (h : Enumeration) (h16 : OnlyOne16) (h17 : Search17With graphs17) {Y : Type} [Fintype Y] {y : Y → E}
    (hy : IsRays y) {a b : Y} (hab : a ≠ b) (R : Y → Y → Prop) (B : Set (Finset Y))
    (hR : ∀ v w, R v w → v ≠ w ∧ Orth y v w) (hB : B ⊆ bases y)
    (hf : ∀ c : Set Y, (∀ v ∈ c, ∀ w ∈ c, ¬R v w) → (∀ t ∈ B, ∃ v ∈ t, v ∈ c) → a ∈ c ∨ b ∈ c) :
    20 ≤ Fintype.card Y :=
  zeroZeroNeeds_twenty h h16 h17 Y y a b hy hab fun c hc =>
    hf c (fun v hv w hw r => hc.not_orth v hv w hw (hR v w r).1 (hR v w r).2) fun _ ht => FifteenActive.IsColouring.hits hc (hB ht)

/-- **A forced 0 on twenty rays is unique** (not in the text): twenty rays with a ray `v` that is 0 in every colouring
are, up to an orthogonal transformation and the lengths, the known twenty rays, with `v` the state. -/
theorem forced_twenty_unique (h : Enumeration) (h16 : OnlyOne16) (h17 : Search17With graphs17) {Y : Type} [Fintype Y]
    {y : Y → E} {v : Y} (hy : IsRays y) (hf : Forced y v) (hc : Fintype.card Y = 20) : IsTwenty y v :=
  isTwenty_of_forced h h16 (noTwoThirds17_of h17) hy hf hc

end TwoZeros
