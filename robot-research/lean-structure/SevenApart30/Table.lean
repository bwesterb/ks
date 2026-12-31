import SevenApart30.SevenMain

/-!
# The complete table of seven forms (math-model 056f, section 2)

`table_seven`: checked by the kernel for all lists of numbers of the ten kinds.  `words_seven`: seven bases whose kinds satisfy
the blocking condition of 056 and have one or two sides of every label are one of the seven forms.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual
open TwelveInterior hiding pos

namespace SevenApart30

/-! ### The rays of a side base -/

/-- Every ray of a side base is its plane ray or an interior ray in an octant with the sign of the base. -/
lemma rays_of_side {t : Fin 3 → Vec} {i : Fin 3} {b : Bool} (h : HasKind t (.inr (i, b))) (j : Fin 3) :
    Pl i (t j) ∨ ∃ q, pos q i = b ∧ InOct q (t j) := by
  obtain ⟨-, ⟨j₀, h1⟩, h2⟩ := h
  obtain ⟨q, q', hqq, hq, hq'⟩ : ∃ q q', q ≠ q' ∧ pos q i = b ∧ pos q' i = b := by clear h2 h1; revert i b; decide
  obtain ⟨j₁, h3⟩ := h2 q hq
  obtain ⟨j₂, h4⟩ := h2 q' hq'
  have oct_ne : ∀ {q u}, InOct q u → u i ≠ 0 := fun h h0 => by
    obtain ⟨s, hs⟩ := h; have := hs i; rw [h0] at this; simp at this
  have a : j₀ ≠ j₁ := by rintro rfl; exact oct_ne h3 h1.1
  have b' : j₀ ≠ j₂ := by rintro rfl; exact oct_ne h4 h1.1
  have c : j₁ ≠ j₂ := by rintro rfl; exact hqq (h3.unique h4)
  have : j = j₀ ∨ j = j₁ ∨ j = j₂ := by clear * - a b' c; revert j j₀ j₁ j₂; decide
  rcases this with rfl | rfl | rfl
  exacts [Or.inl h1, Or.inr ⟨q, hq, h3⟩, Or.inr ⟨q', hq', h4⟩]

lemma interior_of_oct {q : Fin 4} {u : Vec} (h : InOct q u) : Interior u := fun i h0 => by
  obtain ⟨s, hs⟩ := h; have := hs i; rw [h0] at this; simp at this

/-- A base with a ray in the plane `i`, none on an axis, is a side base with label `i`. -/
lemma kind_of_plane {t : Fin 3 → Vec} {w : Kind} (h : HasKind t w) {i j : Fin 3} (hj : Pl i (t j)) : ∃ b, w = .inr (i, b) := by
  rcases w with m | ⟨i', b⟩
  · exact absurd hj.1 (interior_of_kind h j i)
  · rcases rays_of_side h j with h1 | ⟨q, -, h1⟩
    · exact ⟨b, by rw [Pl.unique hj h1]⟩
    · exact absurd hj.1 (interior_of_oct h1 i)

/-! ### The finite check -/

/-- Numbers of the ten kinds: `a` for the triples; `b i` codes the numbers of sides of label `i` with sign `true` and `false`:
`(1, 0), (0, 1), (2, 0), (1, 1), (0, 2)`. -/
def cnt (a₀ a₁ a₂ a₃ b₀ b₁ b₂ : Fin 5) : Kind → ℕ
  | .inl m => match m with | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃
  | .inr (i, s) =>
    let b := match i with | 0 => b₀ | 1 => b₁ | 2 => b₂
    match b with
    | 0 => if s then 1 else 0
    | 1 => if s then 0 else 1
    | 2 => if s then 2 else 0
    | 3 => 1
    | 4 => if s then 0 else 2

/-- The numbers of the kinds in the form `n`. -/
def formCount (n : Fin 7) (k : Kind) : ℕ := (List.ofFn fun a => kind (forms n a)).count k

def total (C : Kind → ℕ) : ℕ := C (.inl 0) + C (.inl 1) + C (.inl 2) + C (.inl 3) + C (.inr (0, true)) + C (.inr (0, false)) +
  C (.inr (1, true)) + C (.inr (1, false)) + C (.inr (2, true)) + C (.inr (2, false))

/-- The blocking condition of 056 (`SixResidual.blockers`) for the numbers. -/
def Blocking (C : Kind → ℕ) : Prop := ∀ (m : Fin 4) (i : Fin 3), 0 < C (.inl m) ∨ 0 < C (.inr (i, !pos m i))

instance (C : Kind → ℕ) : Decidable (Blocking C) := by unfold Blocking; infer_instance

/-- The numbers of the kinds in the seven forms, in the code of `cnt`. -/
def formCode : Fin 7 → Kind → ℕ :=
  ![cnt 0 0 0 1 3 3 3, cnt 0 0 1 1 1 3 3, cnt 0 1 1 1 4 1 1, cnt 0 1 1 1 3 1 1, cnt 0 1 1 2 1 1 1, cnt 1 1 1 1 1 1 1, cnt 1 1 1 1 0 0 0]

lemma formCode_eq : ∀ (n : Fin 7) (k : Kind), formCount n k = formCode n k := by decide +kernel

/-- The check for given numbers of sides. -/
def Row (b₀ b₁ b₂ : Fin 5) : Prop := ∀ a₀ a₁ a₂ a₃ : Fin 5, (a₀ : ℕ) + a₁ + a₂ + a₃ + (total (cnt 0 0 0 0 b₀ b₁ b₂)) = 7 →
    Blocking (cnt a₀ a₁ a₂ a₃ b₀ b₁ b₂) →
    ∃ (n : Fin 7) (π : Equiv.Perm (Fin 3)) (r : Fin 4), ∀ k, cnt a₀ a₁ a₂ a₃ b₀ b₁ b₂ k = formCode n (act π r k)

instance (b₀ b₁ b₂ : Fin 5) : Decidable (Row b₀ b₁ b₂) := by unfold Row; infer_instance

lemma row0 : ∀ b₁ b₂, Row 0 b₁ b₂ := by decide +kernel
lemma row1 : ∀ b₁ b₂, Row 1 b₁ b₂ := by decide +kernel
lemma row2 : ∀ b₁ b₂, Row 2 b₁ b₂ := by decide +kernel
lemma row3 : ∀ b₁ b₂, Row 3 b₁ b₂ := by decide +kernel
lemma row4 : ∀ b₁ b₂, Row 4 b₁ b₂ := by decide +kernel

/-- **The table is complete.** -/
theorem table_seven (a₀ a₁ a₂ a₃ b₀ b₁ b₂ : Fin 5) (h : total (cnt a₀ a₁ a₂ a₃ b₀ b₁ b₂) = 7)
    (hb : Blocking (cnt a₀ a₁ a₂ a₃ b₀ b₁ b₂)) :
    ∃ (n : Fin 7) (π : Equiv.Perm (Fin 3)) (r : Fin 4), ∀ k, cnt a₀ a₁ a₂ a₃ b₀ b₁ b₂ k = formCount n (act π r k) := by
  have key : Row b₀ b₁ b₂ := by
    fin_cases b₀
    exacts [row0 _ _, row1 _ _, row2 _ _, row3 _ _, row4 _ _]
  obtain ⟨n, π, r, H⟩ := key a₀ a₁ a₂ a₃ (by unfold total at h ⊢; simp only [cnt] at h ⊢; simp only [Fin.val_zero]; omega) hb
  exact ⟨n, π, r, fun k => by rw [formCode_eq]; exact H k⟩

lemma act_injective : ∀ (π : Equiv.Perm (Fin 3)) (r : Fin 4) (k l : Kind), act π r k = act π r l → k = l := by decide +kernel
lemma act_surjective : ∀ (π : Equiv.Perm (Fin 3)) (r : Fin 4) (k : Kind), ∃ l, act π r l = k := by decide +kernel

lemma formCount_eq : ∀ (n : Fin 7) (k : Kind), (Finset.univ.filter fun a => kind (forms n a) = k).card = formCount n k := by
  have : ∀ (n : Fin 7) (k : Kind), (@Finset.filter _ (fun a => kind (forms n a) = k) (fun a => inferInstanceAs (Decidable (_ = _))) Finset.univ).card = formCount n k := by
    decide +kernel
  intro n k; rw [← this]

/-- **Seven bases with one or two sides of every label are one of the seven forms**, after a renaming of the axes. -/
theorem words_seven (w : Fin 7 → Kind) (hb : ∀ (m : Fin 4) (i : Fin 3), (∃ k, w k = .inl m) ∨ ∃ k, w k = .inr (i, !pos m i))
    (h1 : ∀ i, ∃ k b, w k = .inr (i, b)) (h2 : ∀ i, (Finset.univ.filter fun k => ∃ b, w k = .inr (i, b)).card ≤ 2) :
    ∃ (π : Equiv.Perm (Fin 3)) (r : Fin 4) (n : Fin 7) (s : Fin 7 ≃ Fin 7), ∀ a, act π r (w (s a)) = kind (forms n a) := by
  let C : Kind → ℕ := fun k => (Finset.univ.filter fun a => w a = k).card
  have pos_iff : ∀ k, 0 < C k ↔ ∃ a, w a = k := fun k => by simp [C, Finset.card_pos, Finset.filter_nonempty_iff]
  have tot : total C = 7 := by
    have : ∑ k, C k = 7 := by
      have := Finset.card_eq_sum_card_fiberwise (f := w) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      rw [Finset.card_univ, Fintype.card_fin] at this; exact this.symm
    rw [Fintype.sum_sum_type, Fin.sum_univ_four, Fintype.sum_prod_type, Fin.sum_univ_three] at this
    simp only [Fintype.sum_bool] at this
    unfold total; omega
  have side : ∀ i, (Finset.univ.filter fun k => ∃ b, w k = .inr (i, b)).card = C (.inr (i, true)) + C (.inr (i, false)) := fun i => by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Bool.exists_bool]; exact or_comm
    · rw [Finset.disjoint_left]; intro k a b
      have a := (Finset.mem_filter.1 a).2; have b := (Finset.mem_filter.1 b).2
      rw [a] at b; simp at b
  have code : ∀ i, ∃ b : Fin 5, C (.inr (i, true)) = (![1, 0, 2, 1, 0] : Fin 5 → ℕ) b ∧ C (.inr (i, false)) = (![0, 1, 0, 1, 2] : Fin 5 → ℕ) b := by
    intro i
    have a := h2 i; rw [side] at a
    have b : 0 < C (.inr (i, true)) + C (.inr (i, false)) := by
      obtain ⟨k, b, hk⟩ := h1 i
      have := (pos_iff _).2 ⟨k, hk⟩
      cases b <;> omega
    generalize C (.inr (i, true)) = u at *
    generalize C (.inr (i, false)) = v at *
    have : u ≤ 2 := by omega
    have : v ≤ 2 := by omega
    interval_cases u <;> interval_cases v <;> first
      | omega
      | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩ | exact ⟨2, rfl, rfl⟩ | exact ⟨3, rfl, rfl⟩ | exact ⟨4, rfl, rfl⟩
  have small : ∀ m, C (.inl m) < 5 := fun m => by
    have s : ∀ i, 0 < C (.inr (i, true)) + C (.inr (i, false)) := fun i => by
      obtain ⟨k, b, hk⟩ := h1 i
      have := (pos_iff _).2 ⟨k, hk⟩
      cases b <;> omega
    have := s 0; have := s 1; have := s 2
    unfold total at tot
    fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  choose b hbt hbf using code
  have hC : C = cnt ⟨_, small 0⟩ ⟨_, small 1⟩ ⟨_, small 2⟩ ⟨_, small 3⟩ (b 0) (b 1) (b 2) := by
    funext k
    rcases k with m | ⟨i, s⟩
    · fin_cases m <;> rfl
    · have a := hbt i; have c := hbf i
      fin_cases i <;> cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cnt] at a c ⊢ <;>
        first
        | (rw [a]; generalize b _ = z; fin_cases z <;> rfl)
        | (rw [c]; generalize b _ = z; fin_cases z <;> rfl)
  obtain ⟨n, π, r, h⟩ := table_seven _ _ _ _ _ _ _ (hC ▸ tot) (hC ▸ fun m i => by rw [pos_iff, pos_iff]; exact hb m i)
  rw [← hC] at h
  obtain ⟨s, hs⟩ := exists_reorder (fun a => act π r (w a)) (fun a => kind (forms n a)) fun k => by
    obtain ⟨l, rfl⟩ := act_surjective π r k
    have e : ∀ a, act π r (w a) = act π r l ↔ w a = l := fun a => ⟨act_injective π r _ _, fun h => by rw [h]⟩
    have h := h l
    rw [← formCount_eq] at h
    simp only [e]
    convert h using 2
  exact ⟨π, r, n, s, hs⟩

end SevenApart30
