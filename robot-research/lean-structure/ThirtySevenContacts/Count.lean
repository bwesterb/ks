import ThirtySevenContacts.Rows
import SharedPair.Main

/-! # Section 3: where multiplicity pays -/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThirtySevenContacts
open ThirtyFiveContacts hiding InBin
open TwoWinners (Winner Separate numContacts contacts)
open OneException (marked)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

lemma cMax_pos : (0:ℝ) < cMax := by unfold cMax; norm_num

/-- **Consequence 1**, for any constants with `3 c₂ + (N - 6) c < 1`. -/
lemma no_three {c c₂ : ℝ} {N : ℕ} (c0 : 0 ≤ c) (num : 3 * c₂ + c * (N - 6) < 1) (H1 : ClashBound c) (H : TwoBound c₂) [Finite V] (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
    (hG : GraphUncolourable (orthGraph x) T) (hN : numContacts x T ≤ N) (a b : Fin 3 → V) (A : Fin 3 → Finset V)
    (ℬ : Fin 3 → Finset (Finset V)) (R : ∀ i, IsRow x T (a i) (b i) (A i) (ℬ i)) (two : ∀ i, (ℬ i).card = 2) :
    ∃ i j, i ≠ j ∧ ¬Disjoint (row (A i) (ℬ i)) (row (A j) (ℬ j)) := by
  have hN : (numContacts x T : ℝ) ≤ N := by exact_mod_cast hN
  have con := row_contacts (V := V) x T hx hT
  by_contra! hc
  have B := budget H1 hx hT hG (fun i => row (A i) (ℬ i)) (fun i => (con _ _ _ _ (R i)).1) hc
  have k : ∀ i, ((row (A i) (ℬ i)).card : ℝ) = 2 := fun i => by rw [(con _ _ _ _ (R i)).2.1, two i]; norm_num
  simp only [k, Fin.sum_univ_three] at B
  have p := fun i => row_two H hx hT (R i) (two i)
  have := mul_le_mul_of_nonneg_left hN c0
  have q0 := p 0; have q1 := p 1; have q2 := p 2
  linarith

/-- **Consequence 2**, for any constants with `c₃ + c₂ + (N - 5) c < 1`. -/
lemma no_long {c c₂ c₃ : ℝ} {N : ℕ} (c0 : 0 ≤ c) (num : c₃ + c₂ + c * (N - 5) < 1) (H1 : ClashBound c) (H : TwoBound c₂)
    (H3 : HeightBound 3 c₃) [Finite V] (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
    (hG : GraphUncolourable (orthGraph x) T) (hN : numContacts x T ≤ N) {a b a' b' : V} {A A' : Finset V} {ℬ ℬ' : Finset (Finset V)}
    (R : IsRow x T a b A ℬ) (R' : IsRow x T a' b' A' ℬ') (three : ℬ.card = 3) (two : ℬ'.card = 2) : ¬Disjoint (row A ℬ) (row A' ℬ') := fun d => by
  have hN : (numContacts x T : ℝ) ≤ N := by exact_mod_cast hN
  have con := row_contacts (V := V) x T hx hT
  have B := budget H1 hx hT hG ![row A ℬ, row A' ℬ'] (by
    intro i; fin_cases i
    · exact (con _ _ _ _ R).1
    · exact (con _ _ _ _ R').1) (by
    intro i j n; fin_cases i <;> fin_cases j <;> first | exact absurd rfl n | exact d | exact d.symm)
  have k1 : ((row A ℬ).card : ℝ) = 3 := by rw [(con _ _ _ _ R).2.1, three]; norm_num
  have k2 : ((row A' ℬ').card : ℝ) = 2 := by rw [(con _ _ _ _ R').2.1, two]; norm_num
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, k1, k2] at B
  have p := row_many (by norm_num) H3 hx hT R three
  have p' := row_two H hx hT R' two
  have := mul_le_mul_of_nonneg_left hN c0
  linarith

/-- **Consequence 3**: `32 c + cₐ < 1`. -/
lemma no_four (H1 : ClashBound cMax) (H : AnyBound cAny) [Finite V] (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
    (hG : GraphUncolourable (orthGraph x) T) (hN : numContacts x T ≤ 36) {a b : V} {A : Finset V} {ℬ : Finset (Finset V)}
    (R : IsRow x T a b A ℬ) : ℬ.card ≤ 3 := by
  have hN : (numContacts x T : ℝ) ≤ 36 := by exact_mod_cast hN
  have con := row_contacts (V := V) x T hx hT
  by_contra hc
  obtain ⟨ℬ', hs, h4⟩ := Finset.exists_subset_card_eq (show 4 ≤ ℬ.card by omega)
  have R' : IsRow x T a b A ℬ' := ⟨R.adj, R.hA, R.ha, R.hb, hs.trans R.sub, fun B hB => R.mem B (hs hB), fun B hB => R.nmem B (hs hB)⟩
  have B := budget H1 hx hT hG (fun _ : Fin 1 => row A ℬ') (fun i => (con _ _ _ _ R').1) (fun i j n => absurd (Subsingleton.elim i j) n)
  have k1 : ((row A ℬ').card : ℝ) = 4 := by rw [(con _ _ _ _ R').2.1, h4]; norm_num
  simp only [Fin.sum_univ_one, k1] at B
  have p := row_any H hx hT R'
  have := mul_le_mul_of_nonneg_left hN cMax_pos.le
  unfold cMax at *; unfold cAny at *; linarith

lemma num_three : 3 * cTwo + cMax * (((36 : ℕ) : ℝ) - 6) < 1 := by unfold cTwo cMax; norm_num
lemma num_long : cThree + cTwo + cMax * (((36 : ℕ) : ℝ) - 5) < 1 := by unfold cThree cTwo cMax; norm_num

theorem any_order (H1 : ClashBound cMax) (H : RectBounds cTwo cThree cAny) : AnyOrder := fun _ _ hx hT hG hN =>
  ⟨no_three cMax_pos.le num_three H1 H.1 hx hT hG hN,
    fun _ _ _ _ _ _ _ _ R R' => no_long cMax_pos.le num_long H1 H.1 H.2.1 hx hT hG hN R R', fun _ _ _ _ R => no_four H1 H.2.2 hx hT hG hN R⟩

/-! ### Minimal lists -/

theorem mates_in_two : MatesInTwo := by
  intro V G T hT hG hmin v ⟨A₁, h1⟩ hall
  rw [OneException.mem_marked] at h1
  by_contra! hc
  -- the base that is left out
  obtain ⟨A, hA, vA, only⟩ : ∃ A ∈ T, v ∈ A ∧ ∀ B ∈ T, v ∈ B → ∀ y ∈ B, SharedMate T v y → B = A := by
    by_cases q : ∃ A ∈ T, v ∈ A ∧ ∃ y ∈ A, SharedMate T v y
    · obtain ⟨A, hA, vA, y, hy, sy⟩ := q
      refine ⟨A, hA, vA, fun B hB vB y' hy' sy' => ?_⟩
      by_contra n
      exact hc A hA B hB (Ne.symm n) vA vB ⟨y, hy, sy⟩ y' hy' sy'
    · push Not at q
      exact ⟨A₁, h1.1, h1.2, fun B hB vB y hy sy => absurd sy (q B hB vB y hy)⟩
  have c := hmin (T.erase A) (Finset.erase_ssubset hA)
  unfold GraphUncolourable at c
  push Not at c
  obtain ⟨c, ind, hit⟩ := c
  -- `A` is not met by `c`
  have nA : ∀ u ∈ A, u ∉ c := by
    obtain ⟨t, ht, k⟩ := hG c ind
    by_cases e : t = A
    · exact e ▸ k
    · obtain ⟨u, hu, uc⟩ := hit t (Finset.mem_erase.2 ⟨e, ht⟩)
      exact absurd uc (k u hu)
  obtain ⟨t, ht, k⟩ := hG ({v} ∪ {u | u ∈ c ∧ u ∈ Partial.raysOf T ∧ ¬G.Adj v u}) (by
    rintro a (rfl | ha) b (rfl | hb)
    · exact G.loopless.irrefl _
    · exact hb.2.2
    · exact fun q => ha.2.2 q.symm
    · exact ind a ha.1 b hb.1)
  by_cases vt : v ∈ t
  · exact k v vt (.inl rfl)
  · have e : t ≠ A := fun e => vt (e ▸ vA)
    obtain ⟨u, hu, uc⟩ := hit t (Finset.mem_erase.2 ⟨e, ht⟩)
    have ur : u ∈ Partial.raysOf T := OneException.mem_rays.2 ⟨t, ht, hu⟩
    by_cases adj : G.Adj v u
    · obtain ⟨B, hB, vB, uB⟩ := hall u adj ur
      have sm : SharedMate T v u := ⟨adj.ne', ⟨B, hB, vB, uB⟩, by
        have : ({t, B} : Finset (Finset V)) ⊆ marked T u := by
          intro C hC
          rcases Finset.mem_insert.1 hC with rfl | hC
          · exact OneException.mem_marked.2 ⟨ht, hu⟩
          · rw [Finset.mem_singleton.1 hC]; exact OneException.mem_marked.2 ⟨hB, uB⟩
        have := Finset.card_le_card this
        rwa [Finset.card_pair (fun e : t = B => vt (e ▸ vB))] at this⟩
      exact nA u (only B hB vB u uB sm ▸ uB) uc
    · exact k u hu (.inr ⟨uc, ur, adj⟩)

lemma exists_least {G : SimpleGraph V} (hG : GraphUncolourable G T) : ∃ T₀ ⊆ T, GraphUncolourable G T₀ ∧ ∀ T₁ ⊂ T₀, ¬GraphUncolourable G T₁ := by
  obtain ⟨T₀, h1, h2⟩ := (T.powerset.filter fun F => GraphUncolourable G F).exists_min_image Finset.card ⟨T, by simp [hG]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at h1 h2
  refine ⟨T₀, h1.1, h1.2, fun T₁ h hb => ?_⟩
  have := h2 _ ⟨h.1.trans h1.1, hb⟩
  have := Finset.card_lt_card h
  omega

lemma contacts_mono {T₀ : Finset (Finset V)} (h : T₀ ⊆ T) : numContacts x T₀ ≤ numContacts x T :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.powersetCard_mono h))

/-- Two bases with two common rays are the same. -/
lemma base_eq (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) {v w : V} (n : v ≠ w)
    (vA : v ∈ A) (wA : w ∈ A) (vB : v ∈ B) (wB : w ∈ B) : A = B := by
  refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by rw [(hT A hA).card_eq, (hT B hB).card_eq])
  by_contra hc
  exact n (TwoWinners.separate_of_rays hx hT B hB u hc v vB w wB ((hT A hA).isClique hu vA fun e => hc (e ▸ vB))
    ((hT A hA).isClique hu wA fun e => hc (e ▸ wB)))

/-! ### Edges that supply at least two contacts -/

/-- The edge `e` has a row of `k`. -/
def HasRow (x : V → E) (T : Finset (Finset V)) (k : ℕ) (e : Sym2 V) : Prop :=
  ∃ a b A ℬ, IsRow x T a b A ℬ ∧ ℬ.card = k ∧ s(a, b) = e

/-- The three consequences for edges. -/
structure Poor (x : V → E) (T : Finset (Finset V)) : Prop where
  rays : BowTies.IsRays x
  bases : Turns.Bases x T
  three : ∀ e₁ e₂ e₃, HasRow x T 2 e₁ → HasRow x T 2 e₂ → HasRow x T 2 e₃ → e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃
  long : ∀ e e', HasRow x T 3 e → HasRow x T 2 e' → e' = e
  square : ∀ a b, (orthGraph x).Adj a b → ∀ A ∈ T, ∀ A' ∈ T, ∀ B ∈ T, ∀ B' ∈ T, A ≠ A' → B ≠ B' → a ∈ A → a ∈ A' → b ∈ B → b ∈ B' →
    b ∉ A → b ∉ A' → a ∉ B → a ∉ B' → (∀ e, HasRow x T 2 e → e = s(a, b)) ∧ ∀ C ∈ T, a ∈ C → b ∉ C → C = A ∨ C = A'

lemma pair_row {a b : V} (h : (orthGraph x).Adj a b) {A B B' : Finset V} (hA : A ∈ T) (hB : B ∈ T) (hB' : B' ∈ T) (aA : a ∈ A) (bA : b ∉ A)
    (bB : b ∈ B) (bB' : b ∈ B') (aB : a ∉ B) (aB' : a ∉ B') : IsRow x T a b A {B, B'} := by
  refine ⟨h, hA, aA, bA, ?_, ?_, ?_⟩ <;> intro C hC <;> rcases Finset.mem_insert.1 hC with rfl | hC <;>
    first | assumption | rwa [Finset.mem_singleton.1 hC]

lemma poor_of (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
    (h1 : ∀ (a b : Fin 3 → V) (A : Fin 3 → Finset V) (ℬ : Fin 3 → Finset (Finset V)), (∀ i, IsRow x T (a i) (b i) (A i) (ℬ i)) →
      (∀ i, (ℬ i).card = 2) → ∃ i j, i ≠ j ∧ ¬Disjoint (row (A i) (ℬ i)) (row (A j) (ℬ j)))
    (h2 : ∀ a b A ℬ a' b' A' ℬ', IsRow x T a b A ℬ → IsRow x T a' b' A' ℬ' → ℬ.card = 3 → ℬ'.card = 2 →
      ¬Disjoint (row A ℬ) (row A' ℬ')) : Poor x T := by
  -- three rows, given one by one
  have tri : ∀ {a₁ b₁ A₁ ℬ₁ a₂ b₂ A₂ ℬ₂ a₃ b₃ A₃ ℬ₃}, IsRow x T a₁ b₁ A₁ ℬ₁ → IsRow x T a₂ b₂ A₂ ℬ₂ → IsRow x T a₃ b₃ A₃ ℬ₃ →
      ℬ₁.card = 2 → ℬ₂.card = 2 → ℬ₃.card = 2 → Disjoint (row A₁ ℬ₁) (row A₂ ℬ₂) → Disjoint (row A₁ ℬ₁) (row A₃ ℬ₃) →
      Disjoint (row A₂ ℬ₂) (row A₃ ℬ₃) → False := by
    intro a₁ b₁ A₁ ℬ₁ a₂ b₂ A₂ ℬ₂ a₃ b₃ A₃ ℬ₃ r1 r2 r3 c1 c2 c3 d12 d13 d23
    obtain ⟨i, j, n, k⟩ := h1 ![a₁, a₂, a₃] ![b₁, b₂, b₃] ![A₁, A₂, A₃] ![ℬ₁, ℬ₂, ℬ₃] (by intro i; fin_cases i; exacts [r1, r2, r3])
      (by intro i; fin_cases i; exacts [c1, c2, c3])
    fin_cases i <;> fin_cases j
    exacts [n rfl, k d12, k d13, k d12.symm, n rfl, k d23, k d13.symm, k d23.symm, n rfl]
  refine ⟨hx, hT, ?_, ?_, ?_⟩
  · rintro e₁ e₂ e₃ ⟨a₁, b₁, A₁, ℬ₁, r1, c1, rfl⟩ ⟨a₂, b₂, A₂, ℬ₂, r2, c2, rfl⟩ ⟨a₃, b₃, A₃, ℬ₃, r3, c3, rfl⟩
    by_contra! hc
    exact tri r1 r2 r3 c1 c2 c3 (row_disj hx hT r1 r2 hc.1) (row_disj hx hT r1 r3 hc.2.1) (row_disj hx hT r2 r3 hc.2.2)
  · rintro e e' ⟨a, b, A, ℬ, r, c, rfl⟩ ⟨a', b', A', ℬ', r', c', rfl⟩
    by_contra n
    exact h2 _ _ _ _ _ _ _ _ r r' c c' (row_disj hx hT r r' (Ne.symm n))
  · intro a b ab A hA A' hA' B hB B' hB' nA nB aA aA' bB bB' bA bA' aB aB'
    have r := pair_row ab hA hB hB' aA bA bB bB' aB aB'
    have r' := pair_row ab hA' hB hB' aA' bA' bB bB' aB aB'
    have c := Finset.card_pair nB
    have d : Disjoint (row A {B, B'}) (row A' {B, B'}) := by
      rw [Finset.disjoint_left]
      intro P hP hP'
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨C', hC', e⟩ := Finset.mem_image.1 hP'
      rcases pair_cases e with ⟨q, -⟩ | ⟨q, -⟩
      · exact nA q.symm
      · exact r.nmem C hC (q ▸ aA')
    refine ⟨?_, ?_⟩
    · rintro e ⟨a₃, b₃, A₃, ℬ₃, r3, c3, rfl⟩
      by_contra n
      exact tri r r' r3 c c c3 d (row_disj hx hT r r3 (Ne.symm n)) (row_disj hx hT r' r3 (Ne.symm n))
    · intro C hC aC bC
      by_contra! hc
      -- a rectangle of three by two: three rows from the side of `b`
      have q1 := pair_row ab.symm hB hA hA' bB aB aA aA' bA bA'
      have q3 := pair_row ab hC hB hB' aC bC bB bB' aB aB'
      have dis : ∀ {D}, (D = A ∨ D = A') → Disjoint (row D {B, B'}) (row C {B, B'}) := by
        intro D hD
        rw [Finset.disjoint_left]
        intro P hP hP'
        obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hP
        obtain ⟨F', hF', e⟩ := Finset.mem_image.1 hP'
        rcases pair_cases e with ⟨q, -⟩ | ⟨q, -⟩
        · rcases hD with rfl | rfl
          · exact hc.1 q
          · exact hc.2 q
        · exact r.nmem F hF (q ▸ aC)
      exact tri r r' q3 c c c d (dis (.inl rfl)) (dis (.inr rfl))

variable (P : Poor x T)

include P in
/-- An extra neighbour of a ray in `k` bases: a row of `k`. -/
lemma extra_row {v w : V} (h : ExtraN x T v w) {k : ℕ} (hk : k ≤ (marked T v).card) : HasRow x T k s(v, w) := by
  obtain ⟨ℬ, hs, hc⟩ := Finset.exists_subset_card_eq hk
  obtain ⟨B, hB, wB⟩ := OneException.mem_rays.1 h.2.1
  exact ⟨w, v, B, ℬ, ⟨h.1.symm, hB, wB, fun e => h.2.2 B hB e wB, fun C hC => (OneException.mem_marked.1 (hs hC)).1,
    fun C hC => (OneException.mem_marked.1 (hs hC)).2, fun C hC => h.2.2 C (OneException.mem_marked.1 (hs hC)).1
      (OneException.mem_marked.1 (hs hC)).2⟩, hc, Sym2.eq_swap⟩

include P in
/-- A shared mate of a ray in at least three bases: a row of two. -/
lemma mate_row {v w : V} (h : SharedMate T v w) (hv : 3 ≤ (marked T v).card) : HasRow x T 2 s(v, w) := by
  obtain ⟨n, ⟨A, hA, vA, wA⟩, h2⟩ := h
  obtain ⟨B, hB, nB⟩ := Finset.exists_mem_ne (by omega : 1 < (marked T w).card) A
  rw [OneException.mem_marked] at hB
  have mA : A ∈ marked T v := OneException.mem_marked.2 ⟨hA, vA⟩
  obtain ⟨ℬ, hs, hc⟩ := Finset.exists_subset_card_eq (show 2 ≤ ((marked T v).erase A).card by rw [Finset.card_erase_of_mem mA]; omega)
  have k : ∀ C ∈ ℬ, C ≠ A ∧ C ∈ T ∧ v ∈ C := fun C hC => by
    have := Finset.mem_erase.1 (hs hC); exact ⟨this.1, OneException.mem_marked.1 this.2⟩
  exact ⟨w, v, B, ℬ, ⟨(P.bases A hA).isClique wA vA n, hB.1, hB.2, fun e => nB (base_eq P.rays P.bases hB.1 hA n hB.2 e wA vA),
    fun C hC => (k C hC).2.1, fun C hC => (k C hC).2.2, fun C hC e => (k C hC).1 (base_eq P.rays P.bases (k C hC).2.1 hA n e (k C hC).2.2 wA vA)⟩,
    hc, Sym2.eq_swap⟩

include P in
lemma two_mates (hG : GraphUncolourable (orthGraph x) T) (hmin : ∀ T₀ ⊂ T, ¬GraphUncolourable (orthGraph x) T₀) {v : V}
    (hv : 3 ≤ (marked T v).card) (no : ∀ w, ¬ExtraN x T v w) : ∃ y y', y ≠ y' ∧ HasRow x T 2 s(v, y) ∧ HasRow x T 2 s(v, y') := by
  obtain ⟨A, hA, A', hA', n, vA, vA', ⟨y, hy, sy⟩, y', hy', sy'⟩ := mates_in_two (orthGraph x) T (fun t ht => (P.bases t ht).isClique) hG hmin v
    (Finset.card_pos.1 (by omega)) fun w hw wr => by
      by_contra! hc
      exact no w ⟨hw, wr, hc⟩
  exact ⟨y, y', fun e => n (base_eq P.rays P.bases hA hA' sy.1 hy vA (e ▸ hy') vA'), mate_row P sy hv, mate_row P sy' hv⟩

lemma edge_of {v w a b : V} (h : s(v, w) = s(a, b)) (n : v ≠ a) : v = b ∧ w = a := by
  rcases Sym2.eq_iff.1 h with ⟨q, -⟩ | q
  · exact absurd q n
  · exact q

include P in
/-- **A ray in three or more bases**: the hypotheses of 041i hold, at any number of rays. -/
theorem high_case (hG : GraphUncolourable (orthGraph x) T)
    (hmin : ∀ T₀ ⊂ T, ¬GraphUncolourable (orthGraph x) T₀) {v : V} (hv : 3 ≤ (marked T v).card) :
    (∀ w, w ≠ v → 2 ≤ (marked T w).card → (marked T w).card = 2 ∧ ∀ u, ¬ExtraN x T w u) ∧ {u | ExtraN x T v u ∨ SharedMate T v u}.ncard ≤ 2 := by
  by_cases q : ∃ y, ExtraN x T v y
  · obtain ⟨y, hy⟩ := q
    have only : ∀ e, HasRow x T 2 e → e = s(v, y) := fun e he => P.long _ _ (extra_row P hy hv) he
    -- `y` lies in one base only
    have y1 : ¬2 ≤ (marked T y).card := fun h2 => by
      obtain ⟨ℬ, hs, hc⟩ := Finset.exists_subset_card_eq h2
      obtain ⟨B, B', nB, rfl⟩ := Finset.card_eq_two.1 hc
      obtain ⟨A, A', A'', n1, n2, n3, h3⟩ := Finset.two_lt_card.1 (by omega : 2 < (marked T v).card) |> fun ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩ =>
        (⟨a, b, c, h1, h2, h3, ha, hb, hc⟩ : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ marked T v ∧ b ∈ marked T v ∧ c ∈ marked T v)
      simp only [OneException.mem_marked] at h3
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := h3
      have m1 := OneException.mem_marked.1 (hs (Finset.mem_insert_self _ _))
      have m2 := OneException.mem_marked.1 (hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rcases (P.square v y hy.1 A a1 A' b1 B m1.1 B' m2.1 n1 nB a2 b2 m1.2 m2.2 (hy.2.2 A a1 a2) (hy.2.2 A' b1 b2)
        (fun e => hy.2.2 B m1.1 e m1.2) (fun e => hy.2.2 B' m2.1 e m2.2)).2 A'' c1 c2 (hy.2.2 A'' c1 c2) with e | e
      · exact n2 e.symm
      · exact n3 e.symm
    have noex : ∀ w, w ≠ v → 2 ≤ (marked T w).card → ∀ u, ¬ExtraN x T w u := fun w hw h2 u hu => by
      have := edge_of (only _ (extra_row P hu h2)) hw
      exact y1 (this.1 ▸ h2)
    refine ⟨fun w hw h2 => ⟨?_, noex w hw h2⟩, ?_⟩
    · by_contra h3
      obtain ⟨m, m', n, r, r'⟩ := two_mates P hG hmin (v := w) (by omega) (noex w hw h2)
      exact n ((edge_of (only _ r) hw).2.trans (edge_of (only _ r') hw).2.symm)
    · refine (Set.ncard_le_ncard (t := {y}) (fun u hu => ?_)).trans (by simp)
      have : HasRow x T 2 s(v, u) := by
        rcases hu with hu | hu
        · exact extra_row P hu (by omega)
        · exact mate_row P hu hv
      exact Sym2.congr_right.1 (only _ this)
  · push Not at q
    obtain ⟨y, y', n, r, r'⟩ := two_mates P hG hmin hv q
    have ne : s(v, y) ≠ s(v, y') := fun e => n (Sym2.congr_right.1 e)
    have only : ∀ e, HasRow x T 2 e → e = s(v, y) ∨ e = s(v, y') := fun e he => by
      rcases P.three _ _ _ he r r' with h | h | h
      · exact .inl h
      · exact .inr h
      · exact absurd h ne
    have noex : ∀ w, w ≠ v → 2 ≤ (marked T w).card → ∀ u, ¬ExtraN x T w u := fun w hw h2 u hu => by
      have uv : u = v := by
        rcases only _ (extra_row P hu h2) with e | e
        · exact (edge_of e hw).2
        · exact (edge_of e hw).2
      subst uv
      have wr : w ∈ Partial.raysOf T := by
        obtain ⟨A, hA⟩ := Finset.card_pos.1 (by omega : 0 < (marked T w).card)
        have := OneException.mem_marked.1 hA
        exact OneException.mem_rays.2 ⟨A, this⟩
      exact q w ⟨hu.1.symm, wr, fun A hA a b => hu.2.2 A hA b a⟩
    refine ⟨fun w hw h2 => ⟨?_, noex w hw h2⟩, ?_⟩
    · by_contra h3
      obtain ⟨m, m', n', q1, q2⟩ := two_mates P hG hmin (v := w) (by omega) (noex w hw h2)
      have mv : ∀ {m}, HasRow x T 2 s(w, m) → m = v := fun h => by
        rcases only _ h with e | e
        · exact (edge_of e hw).2
        · exact (edge_of e hw).2
      exact n' ((mv q1).trans (mv q2).symm)
    · refine (Set.ncard_le_ncard (t := {y, y'}) (fun u hu => ?_)).trans (Set.ncard_insert_le _ _ |>.trans (by simp))
      rcases hu with hu | hu
      · exact absurd hu (q u)
      · rcases only _ (mate_row P hu hv) with e | e
        · exact .inl (Sym2.congr_right.1 e)
        · exact .inr (Sym2.congr_right.1 e)

include P in
/-- **Every ray in at most two bases**: no three ends of extra pairs, at any number of rays. -/
theorem flat_case (hf : ∀ v, (marked T v).card ≤ 2) (p₁ p₂ p₃ : V × V) (n12 : p₁ ≠ p₂) (n13 : p₁ ≠ p₃) (n23 : p₂ ≠ p₃)
    (i1 : TwoExtraEnds.IsEnd x T p₁.1 p₁.2) (i2 : TwoExtraEnds.IsEnd x T p₂.1 p₂.2) (i3 : TwoExtraEnds.IsEnd x T p₃.1 p₃.2) : False := by
  -- an end is an extra neighbour of a ray in two bases
  have ex : ∀ {p : V × V}, TwoExtraEnds.IsEnd x T p.1 p.2 → ExtraN x T p.1 p.2 ∧ 2 ≤ (marked T p.1).card := by
    rintro ⟨v, w⟩ ⟨A, hA, B, hB, n, vA, vB, ⟨C, hC, wC⟩, o, wA, wB⟩
    have sub : ({A, B} : Finset (Finset V)) ⊆ marked T v := by
      intro D hD
      rcases Finset.mem_insert.1 hD with rfl | hD
      · exact OneException.mem_marked.2 ⟨hA, vA⟩
      · rw [Finset.mem_singleton.1 hD]; exact OneException.mem_marked.2 ⟨hB, vB⟩
    have c := Finset.card_pair n
    have e := Finset.eq_of_subset_of_card_le sub (by rw [c]; exact hf v)
    refine ⟨⟨⟨fun e => wA (e ▸ vA), o⟩, OneException.mem_rays.2 ⟨C, hC, wC⟩, fun D hD vD wD => ?_⟩, by rw [← e, c]⟩
    have : D ∈ ({A, B} : Finset (Finset V)) := e ▸ OneException.mem_marked.2 ⟨hD, vD⟩
    rcases Finset.mem_insert.1 this with rfl | this
    · exact wA wD
    · rw [Finset.mem_singleton.1 this] at wD; exact wB wD
  -- two ends of the same edge: a square of contacts, and the third end is too much
  have sq : ∀ {p q r : V × V}, p ≠ q → p ≠ r → q ≠ r → TwoExtraEnds.IsEnd x T p.1 p.2 → TwoExtraEnds.IsEnd x T q.1 q.2 →
      TwoExtraEnds.IsEnd x T r.1 r.2 → s(p.1, p.2) ≠ s(q.1, q.2) := by
    rintro ⟨v, w⟩ ⟨v', w'⟩ ⟨a, b⟩ n1 n2 n3 e1 e2 e3 h
    have h1 := ex e1; have h2 := ex e2; have h3 := ex e3
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact n1 rfl
    · dsimp only at *
      obtain ⟨A, hA, A', hA', nA⟩ := Finset.one_lt_card.1 h1.2
      obtain ⟨B, hB, B', hB', nB⟩ := Finset.one_lt_card.1 h2.2
      rw [OneException.mem_marked] at hA hA' hB hB'
      have := (P.square v w h1.1.1 A hA.1 A' hA'.1 B hB.1 B' hB'.1 nA nB hA.2 hA'.2 hB.2 hB'.2 (h1.1.2.2 A hA.1 hA.2) (h1.1.2.2 A' hA'.1 hA'.2)
        (h2.1.2.2 B hB.1 hB.2) (h2.1.2.2 B' hB'.1 hB'.2)).1 _ (extra_row P h3.1 h3.2)
      rcases Sym2.eq_iff.1 this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact n2 rfl
      · exact n3 rfl
  have r := fun {p : V × V} (h : TwoExtraEnds.IsEnd x T p.1 p.2) => extra_row P (ex h).1 (ex h).2
  rcases P.three _ _ _ (r i1) (r i2) (r i3) with h | h | h
  · exact sq n12 n13 n23 i1 i2 i3 h
  · exact sq n13 n12 n23.symm i1 i3 i2 h
  · exact sq n23 n12.symm n13.symm i2 i3 i1 h

/-- **The shape of a list with few contacts**, from any constants that are small enough. -/
theorem shape_of {c c₂ c₃ : ℝ} {N : ℕ} (c0 : 0 ≤ c) (n1 : 3 * c₂ + c * (N - 6) < 1) (n2 : c₃ + c₂ + c * (N - 5) < 1) (H1 : ClashBound c)
    (H2 : TwoBound c₂) (H3 : HeightBound 3 c₃) : Shape N := by
  intro V _ x T hx hT hG hN
  obtain ⟨T₀, hs, hG₀, hmin⟩ := exists_least hG
  have hT₀ : Turns.Bases x T₀ := fun t ht => hT t (hs ht)
  have hN₀ : numContacts x T₀ ≤ N := (contacts_mono hs).trans hN
  have P := poor_of hx hT₀ (no_three c0 n1 H1 H2 hx hT₀ hG₀ hN₀) fun _ _ _ _ _ _ _ _ R R' => no_long c0 n2 H1 H2 H3 hx hT₀ hG₀ hN₀ R R'
  refine ⟨T₀, hs, hG₀, ?_⟩
  by_cases q : ∃ v, 3 ≤ (marked T₀ v).card
  · obtain ⟨v, hv⟩ := q
    exact .inr ⟨v, hv, high_case P hG₀ hmin hv⟩
  · push Not at q
    have hf : ∀ v, (marked T₀ v).card ≤ 2 := fun v => by have := q v; omega
    exact .inl ⟨hf, fun e₁ e₂ e₃ a b c i1 i2 i3 => flat_case P hf e₁ e₂ e₃ a b c i1 i2 i3⟩

end ThirtySevenContacts
