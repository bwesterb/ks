import TwelveEquality.Conditional

/-!
# The two systems have no colouring; critical systems (math-model 047b, "the only ray-critical possibilities")

A tree of cases for each system, checked by the kernel: in every base one of the three rays has the value 1.
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior

namespace TwelveEquality

/-- `nd a b c t₁ t₂ t₃`: the base `a, b, c`; `tᵢ`: the case that its ray number `i` is 1.  `no`: this ray is at a
right angle to a ray that is already 1. -/
inductive Tr
  | no
  | nd (a b c : ℕ) (t₁ t₂ t₃ : Tr)

def ckTree : Tr :=
  (.nd 2 4 15 (.nd 9 16 23 .no (.nd 0 3 15 (.nd 4 19 28 .no .no (.nd 3 13 30 .no .no (.nd 10 18 21 .no .no .no))) .no
    .no) (.nd 5 6 15 .no (.nd 0 3 15 (.nd 3 14 16 .no (.nd 8 11 20 .no .no .no) .no) (.nd 0 24 27 .no (.nd 4 19 28
    .no (.nd 0 10 20 .no .no (.nd 10 18 21 .no (.nd 1 7 15 (.nd 11 14 25 .no .no .no) .no .no) .no)) .no) .no) .no)
    .no)) (.nd 2 21 26 .no (.nd 10 19 22 .no .no (.nd 5 6 15 (.nd 11 14 25 .no .no (.nd 1 7 15 .no (.nd 0 3 15 (.nd 3
    14 16 .no .no (.nd 9 12 20 .no .no .no)) (.nd 0 10 20 .no .no (.nd 9 16 23 .no .no .no)) .no) .no)) .no .no))
    (.nd 0 3 15 (.nd 3 17 29 .no .no (.nd 10 19 22 .no .no .no)) (.nd 0 24 27 .no .no (.nd 11 14 25 .no .no .no))
    .no)) (.nd 0 10 20 .no (.nd 2 21 26 .no .no (.nd 0 24 27 .no .no (.nd 3 17 29 .no .no (.nd 4 19 28 .no .no (.nd 3
    13 30 .no .no (.nd 8 11 20 .no (.nd 3 14 16 .no .no (.nd 9 12 20 .no .no .no)) .no)))))) (.nd 0 24 27 .no (.nd 2
    21 26 .no (.nd 3 14 16 .no .no (.nd 4 19 28 .no .no .no)) .no) (.nd 9 16 23 .no (.nd 11 14 25 .no .no .no)
    .no))))

def peresTree : Tr :=
  (.nd 0 9 28 (.nd 1 6 24 (.nd 16 18 31 .no (.nd 2 4 24 .no (.nd 5 11 25 .no .no (.nd 17 30 32 .no (.nd 5 12 23 .no
    .no (.nd 3 8 15 (.nd 7 10 13 .no .no .no) .no .no)) .no)) .no) .no) (.nd 2 4 24 (.nd 16 18 31 (.nd 5 12 23 .no
    .no (.nd 17 30 32 .no .no (.nd 5 11 25 .no .no (.nd 3 8 15 (.nd 7 10 13 .no .no .no) .no .no)))) .no .no) (.nd 19
    26 27 .no (.nd 21 22 29 .no .no .no) .no) .no) .no) (.nd 0 14 20 .no (.nd 19 26 27 .no (.nd 21 22 29 .no .no .no)
    .no) (.nd 0 5 24 .no (.nd 19 26 27 (.nd 2 4 24 (.nd 21 22 29 (.nd 1 6 24 (.nd 16 18 31 .no .no (.nd 17 30 32 .no
    .no .no)) .no .no) .no .no) .no .no) .no .no) (.nd 3 8 15 .no (.nd 5 11 25 .no (.nd 7 10 13 .no (.nd 5 12 23 .no
    (.nd 16 18 31 .no .no (.nd 17 30 32 .no .no .no)) .no) .no) .no) .no))) (.nd 0 14 20 .no (.nd 0 5 24 .no (.nd 19
    26 27 .no .no (.nd 1 6 24 (.nd 21 22 29 .no .no (.nd 2 4 24 (.nd 16 18 31 .no .no (.nd 17 30 32 .no .no .no)) .no
    .no)) .no .no)) (.nd 3 8 15 .no .no (.nd 5 12 23 .no (.nd 7 10 13 .no .no (.nd 5 11 25 .no (.nd 16 18 31 .no .no
    (.nd 17 30 32 .no .no .no)) .no)) .no))) (.nd 3 8 15 (.nd 7 10 13 .no .no .no) .no .no)))


/-- The right angles of the list. -/
def orth (L : List Ray) (a b : ℕ) : Bool :=
  match L[a]?, L[b]? with
  | some z, some w => isZ (dotN z w)
  | _, _ => false

/-- The test of a tree; `S`: the rays that are 1. -/
def Tr.ok (L : List Ray) : Tr → List ℕ → Bool
  | .no, _ => false
  | .nd a b c t₁ t₂ t₃, S => orth L a b && orth L a c && orth L b c &&
      (S.any (orth L a) || t₁.ok L (a :: S)) && (S.any (orth L b) || t₂.ok L (b :: S)) &&
      (S.any (orth L c) || t₃.ok L (c :: S))

/-- **No colouring** of the list: `H a` says that the ray number `a` has the value 1. -/
theorem no_colouring {L : List Ray} {H : ℕ → Prop} (h1 : ∀ a b, orth L a b = true → H a → ¬H b)
    (h2 : ∀ a b c, orth L a b = true → orth L a c = true → orth L b c = true → H a ∨ H b ∨ H c) (t : Tr) :
    ∀ S : List ℕ, (∀ a ∈ S, H a) → t.ok L S = false := by
  induction t with
  | no => intro S _; rfl
  | nd a b c t₁ t₂ t₃ i₁ i₂ i₃ =>
    intro S hS
    by_contra h
    rw [Bool.not_eq_false] at h
    simp only [Tr.ok, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h
    obtain ⟨⟨⟨⟨⟨ab, ac⟩, bc⟩, ha⟩, hb⟩, hc⟩ := h
    have key : ∀ (x : ℕ) (t : Tr), (∀ S : List ℕ, (∀ a ∈ S, H a) → t.ok L S = false) → H x →
        ((∃ y ∈ S, orth L x y = true) ∨ t.ok L (x :: S) = true) → False := by
      rintro x t i hx (⟨y, hy, h⟩ | h)
      · exact h1 x y h hx (hS y hy)
      · rw [i (x :: S) (by intro a ha; rcases List.mem_cons.1 ha with rfl | ha; exacts [hx, hS a ha])] at h
        simp at h
    rcases h2 a b c ab ac bc with h | h | h
    exacts [key a t₁ i₁ h ha, key b t₂ i₂ h hb, key c t₃ i₃ h hc]

theorem ck_ok : ckTree.ok ck31 [] = true := by decide +kernel
theorem peres_ok : peresTree.ok peres33 [] = true := by decide +kernel

/-- Neither list has a colouring. -/
theorem uncol {L : List Ray} (hL : L = ck31 ∨ L = peres33) {H : ℕ → Prop}
    (h1 : ∀ a b, orth L a b = true → H a → ¬H b)
    (h2 : ∀ a b c, orth L a b = true → orth L a c = true → orth L b c = true → H a ∨ H b ∨ H c) : False := by
  rcases hL with rfl | rfl
  · have := no_colouring h1 h2 ckTree [] (by simp); rw [ck_ok] at this; simp at this
  · have := no_colouring h1 h2 peresTree [] (by simp); rw [peres_ok] at this; simp at this

lemma orth_iff {L : List Ray} {a b : ℕ} (h : orth L a b = true) :
    ∃ (ha : a < L.length) (hb : b < L.length), dot (ray L[a]) (ray L[b]) = 0 := by
  unfold orth at h
  by_cases ha : a < L.length
  · by_cases hb : b < L.length
    · rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at h
      exact ⟨ha, hb, (dot_ray _ _).2 h⟩
    · rw [List.getElem?_eq_none (not_lt.1 hb)] at h; cases L[a]? <;> simp at h
  · rw [List.getElem?_eq_none (not_lt.1 ha)] at h; simp at h

/-- Every ray of the two lists is nonzero. -/
lemma ray_ne_zero {L : List Ray} (hL : L = ck31 ∨ L = peres33) : ∀ z ∈ L, ray z ≠ 0 := by
  have h : (L.all fun z => !isZ z.1 || !isZ z.2.1 || !isZ z.2.2) = true := by
    rcases hL with rfl | rfl <;> decide +kernel
  intro z hz h0
  have := List.all_eq_true.1 h z hz
  have e : ∀ i, isZ (z.at i) = true := fun i => by rw [← num_zero, ← ray_at, h0]; rfl
  have e0 : isZ z.1 = true := e 0
  have e1 : isZ z.2.1 = true := e 1
  have e2 : isZ z.2.2 = true := e 2
  simp [e0, e1, e2] at this

lemma inner_place {e : Fin 3 → E} (he : Orthonormal ℝ e) (a b : ℝ) (z w : Ray) :
    ⟪a • place e z, b • place e w⟫_ℝ = a * b * dot (ray z) (ray w) := by
  rw [real_inner_smul_left, real_inner_smul_right, inner_eq_dot he, coords_place he, coords_place he]; ring

variable {V : Type} [Fintype V] {x : V → E}

open Classical in
/-- **The ray-critical systems with twelve interior rays**: no ray can be left out.  Then the system is
the one of Conway and Kochen or the one of Peres, no more and no less. -/
theorem critical_system (hS : Search) (hK : IsKS x) (hN : ∀ v, Needed (orthGraph x) v) {e : Fin 3 → E}
    (he : Orthonormal ℝ e) (h12 : ({v | ∀ i, ⟪e i, x v⟫_ℝ ≠ 0} : Finset V).card ≤ 12) :
    ∃ e', SignedPerm e e' ∧ ∃ L, (L = ck31 ∨ L = peres33) ∧ ∃ f : V ≃ Fin L.length,
      ∀ v, ∃ c : ℝ, c ≠ 0 ∧ x v = c • place e' L[f v] := by
  obtain ⟨e', h1, L, hL, h2, -⟩ := copy_system hS hK he h12
  have he' := h1.orthonormal he
  have copy : ∀ i : Fin L.length, ∃ v, ∃ c : ℝ, c ≠ 0 ∧ x v = c • place e' L[i] := fun i => by
    obtain ⟨_, _, v, _, h⟩ := h2 L[i] (List.getElem_mem _); exact ⟨v, h⟩
  choose g c hc hg using copy
  have adj : ∀ i j : Fin L.length, dot (ray L[i]) (ray L[j]) = 0 → (orthGraph x).Adj (g i) (g j) := by
    intro i j h
    have h3 : ⟪x (g i), x (g j)⟫_ℝ = 0 := by rw [hg, hg, inner_place he', h, mul_zero]
    refine ⟨fun e => ?_, h3⟩
    rw [← e] at h3; exact hK.ne_zero _ (inner_self_eq_zero.1 h3)
  have all : ∀ v, ∃ i : Fin L.length, ∃ c : ℝ, c ≠ 0 ∧ x v = c • place e' L[i] := by
    intro v
    by_contra hn
    push Not at hn
    obtain ⟨S, -, h3, h4⟩ := hN v
    have gv : ∀ i, v ≠ g i := fun i h => hn i (c i) (hc i) (by rw [h]; exact hg i)
    refine uncol hL (H := fun a => ∃ h : a < L.length, g ⟨a, h⟩ ∈ S) ?_ ?_
    · rintro a b hab ⟨ha, h5⟩ ⟨hb, h6⟩
      obtain ⟨_, _, h⟩ := orth_iff hab
      exact h3 _ h5 _ h6 (adj ⟨a, ha⟩ ⟨b, hb⟩ h)
    · intro a b d ab ad bd
      obtain ⟨ha, hb, h5⟩ := orth_iff ab
      obtain ⟨_, hd, h6⟩ := orth_iff ad
      obtain ⟨_, _, h7⟩ := orth_iff bd
      obtain ⟨w, hw, hwS⟩ := h4 {g ⟨a, ha⟩, g ⟨b, hb⟩, g ⟨d, hd⟩} (SimpleGraph.mem_cliqueFinset_iff.2
        (SimpleGraph.is3Clique_triple_iff.2 ⟨adj ⟨a, ha⟩ ⟨b, hb⟩ h5, adj ⟨a, ha⟩ ⟨d, hd⟩ h6, adj ⟨b, hb⟩ ⟨d, hd⟩ h7⟩))
        (by simp [gv])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [Or.inl ⟨ha, hwS⟩, Or.inr (Or.inl ⟨hb, hwS⟩), Or.inr (Or.inr ⟨hd, hwS⟩)]
  choose f d hd hf using all
  have inj : Function.Injective f := by
    intro v w h
    by_contra hvw
    refine hK.not_parallel v w hvw (d w / d v) ?_
    rw [hf v, hf w, h, smul_smul, div_mul_cancel₀ _ (hd v)]
  have card : L.length ≤ Fintype.card V := by
    rcases hL with rfl | rfl
    exacts [card_of_copy he' ck_distinct h2, card_of_copy he' peres_distinct h2]
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨inj, le_antisymm (by simpa using Fintype.card_le_of_injective f inj) (by simpa using card)⟩
  exact ⟨e', h1, L, hL, Equiv.ofBijective f bij, fun v => ⟨d v, hd v, hf v⟩⟩

end TwelveEquality
