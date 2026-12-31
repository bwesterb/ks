import Dodecahedral.Statement

/-!
# The colourings (057zzal, section 5)

READ THIS.  `counts`: 36 zero-one colourings, 60 proper three-colourings with named colours, 30 of the 36 are a colour class.  `choices` goes through the 20 bases and selects one ray in each; the list is
complete by `choices_all`.  The text counts by the lengths of cycles in the dual; here the list is computed by the kernel.
-/

open Finset
open EvenBases.Dodecahedron

namespace Dodecahedral

/-- Select one ray in each base of the list; `sel`: selected, `rej`: rejected so far. -/
def choices : List (Fin 20) → List (Fin 30) → List (Fin 30) → List (List (Fin 30))
  | [], sel, _ => [sel]
  | k :: ks, sel, rej => (List.finRange 3).flatMap fun a =>
      if rej.all (fun v => v != face k a) && sel.all (fun v => v != face k (a + 1) && v != face k (a + 2)) then choices ks (face k a :: sel) (face k (a + 1) :: face k (a + 2) :: rej) else []

theorem mem_zero {V : Type} [Fintype V] [DecidableEq V] {T : Finset (Finset V)} {S : Finset V} : S ∈ zeroOne T ↔ ∀ t ∈ T, (S ∩ t).card = 1 := by simp [zeroOne]
theorem mem_three {V : Type} [Fintype V] [DecidableEq V] {T : Finset (Finset V)} {c : V → Fin 3} : c ∈ threeColours T ↔ ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → c v ≠ c w := by simp [threeColours]
theorem mem_twenty {t : Finset (Fin 30)} : t ∈ twenty ↔ ∃ k, t = univ.image (face k) := by
  simp only [twenty, mem_image, mem_univ, true_and]; exact ⟨fun ⟨i, e⟩ => ⟨i, e.symm⟩, fun ⟨i, e⟩ => ⟨i, e.symm⟩⟩
theorem face_inj (k : Fin 20) (a b : Fin 3) (h : face k a = face k b) : a = b := by_contra fun q => (faces k a b q).1 h
theorem onto : ∀ v, ∃ k a, face k a = v := by decide +kernel

-- no evaluation of the lists of all sets and all functions
attribute [local irreducible] twenty zeroOne threeColours

theorem mem_zeroOne (S : Finset (Fin 30)) : S ∈ zeroOne twenty ↔ ∀ k, ∃ a, ∀ b, face k b ∈ S ↔ b = a := by
  have one : ∀ k, (S ∩ univ.image (face k)).card = 1 ↔ ∃ a, ∀ b, face k b ∈ S ↔ b = a := fun k => by
    have e : S ∩ univ.image (face k) = (univ.filter fun b => face k b ∈ S).image (face k) := by
      ext v; simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨h1, b, hb⟩ => ⟨b, hb ▸ h1, hb⟩, fun ⟨b, h1, hb⟩ => ⟨hb ▸ h1, b, hb⟩⟩
    rw [e, card_image_of_injective _ (face_inj k), card_eq_one]
    refine exists_congr fun a => ?_
    rw [Finset.ext_iff]; simp
  rw [mem_zero]
  constructor
  · intro g k; exact (one k).1 (g _ (mem_twenty.2 ⟨k, rfl⟩))
  · intro g t ht; obtain ⟨k, rfl⟩ := mem_twenty.1 ht; exact (one k).2 (g k)

theorem shifts : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
theorem shifts_ne : ∀ a : Fin 3, a + 1 ≠ a ∧ a + 2 ≠ a := by decide

/-- The list is complete. -/
theorem choices_all {S : Finset (Fin 30)} (hS : ∀ k, ∃ a, ∀ b, face k b ∈ S ↔ b = a) : ∀ (ks : List (Fin 20)) (sel rej : List (Fin 30)), (∀ v ∈ sel, v ∈ S) → (∀ v ∈ rej, v ∉ S) →
    ∃ l ∈ choices ks sel rej, ∀ v, v ∈ l ↔ v ∈ sel ∨ v ∈ S ∧ ∃ k ∈ ks, ∃ a, face k a = v
  | [], sel, rej, _, _ => ⟨sel, by simp [choices], fun v => by simp⟩
  | k :: ks, sel, rej, h1, h2 => by
    obtain ⟨a, g⟩ := hS k
    have aS := (g a).2 rfl
    have n1 : face k (a + 1) ∉ S := fun q => (shifts_ne a).1 ((g _).1 q)
    have n2 : face k (a + 2) ∉ S := fun q => (shifts_ne a).2 ((g _).1 q)
    obtain ⟨l, hl, e⟩ := choices_all hS ks (face k a :: sel) (face k (a + 1) :: face k (a + 2) :: rej) (fun v hv => by
      rcases List.mem_cons.1 hv with rfl | hv
      · exact aS
      · exact h1 v hv) (fun v hv => by
      rcases List.mem_cons.1 hv with rfl | hv
      · exact n1
      rcases List.mem_cons.1 hv with rfl | hv
      · exact n2
      · exact h2 v hv)
    refine ⟨l, ?_, fun v => ?_⟩
    · rw [choices, List.mem_flatMap]
      refine ⟨a, List.mem_finRange a, ?_⟩
      rw [ite_eq_left]
      · exact hl
      · rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
        refine ⟨fun v hv => bne_iff_ne.2 fun q => h2 v hv (q ▸ aS), fun v hv => ?_⟩
        rw [Bool.and_eq_true]
        exact ⟨bne_iff_ne.2 fun q => n1 (q ▸ h1 v hv), bne_iff_ne.2 fun q => n2 (q ▸ h1 v hv)⟩
    · rw [e, List.mem_cons]
      constructor
      · rintro ((rfl | q) | ⟨q, j, hj, b, r⟩)
        · exact Or.inr ⟨aS, k, List.mem_cons_self, a, rfl⟩
        · exact Or.inl q
        · exact Or.inr ⟨q, j, List.mem_cons_of_mem _ hj, b, r⟩
      · rintro (q | ⟨q, j, hj, b, r⟩)
        · exact Or.inl (Or.inr q)
        · rcases List.mem_cons.1 hj with rfl | hj
          · left; left; rw [← r, (g b).1 (r ▸ q)]
          · exact Or.inr ⟨q, j, hj, b, r⟩

/-- All choices, written out. -/
def sols : List (List (Fin 30)) :=
  [[23, 22, 25, 24, 17, 17, 25, 12, 23, 12, 9, 9, 24, 5, 5, 3, 22, 3, 0, 0],
   [27, 22, 20, 24, 16, 27, 16, 13, 13, 20, 9, 9, 24, 5, 5, 3, 22, 3, 0, 0],
   [23, 22, 18, 18, 16, 15, 16, 12, 23, 12, 9, 9, 6, 15, 6, 3, 22, 3, 0, 0],
   [23, 22, 18, 18, 17, 17, 14, 12, 23, 12, 8, 7, 8, 7, 14, 3, 22, 3, 0, 0],
   [23, 22, 20, 24, 29, 15, 14, 29, 23, 20, 9, 9, 24, 15, 14, 3, 22, 3, 0, 0],
   [23, 26, 25, 19, 17, 17, 25, 12, 23, 12, 8, 26, 8, 5, 5, 4, 4, 19, 0, 0],
   [27, 26, 20, 19, 16, 27, 16, 13, 13, 20, 8, 26, 8, 5, 5, 4, 4, 19, 0, 0],
   [21, 21, 20, 19, 16, 15, 16, 13, 13, 20, 9, 9, 6, 15, 6, 4, 4, 19, 0, 0],
   [21, 21, 20, 19, 17, 17, 14, 13, 13, 20, 8, 7, 8, 7, 14, 4, 4, 19, 0, 0],
   [23, 26, 20, 19, 29, 15, 14, 29, 23, 20, 8, 26, 8, 15, 14, 4, 4, 19, 0, 0],
   [23, 22, 25, 19, 17, 17, 25, 12, 23, 12, 28, 7, 6, 7, 6, 28, 22, 19, 0, 0],
   [27, 22, 20, 19, 16, 27, 16, 13, 13, 20, 28, 7, 6, 7, 6, 28, 22, 19, 0, 0],
   [23, 26, 25, 24, 17, 17, 25, 12, 23, 12, 28, 26, 24, 5, 5, 28, 2, 1, 2, 1],
   [27, 26, 20, 24, 16, 27, 16, 13, 13, 20, 28, 26, 24, 5, 5, 28, 2, 1, 2, 1],
   [23, 26, 18, 18, 16, 15, 16, 12, 23, 12, 28, 26, 6, 15, 6, 28, 2, 1, 2, 1],
   [21, 21, 20, 24, 17, 17, 14, 13, 13, 20, 28, 7, 24, 7, 14, 28, 2, 1, 2, 1],
   [23, 26, 20, 24, 29, 15, 14, 29, 23, 20, 28, 26, 24, 15, 14, 28, 2, 1, 2, 1],
   [27, 26, 18, 18, 16, 27, 16, 12, 11, 12, 8, 26, 8, 5, 5, 4, 4, 1, 11, 1],
   [21, 21, 25, 24, 17, 17, 25, 12, 11, 12, 9, 9, 24, 5, 5, 4, 4, 1, 11, 1],
   [21, 21, 18, 18, 16, 15, 16, 12, 11, 12, 9, 9, 6, 15, 6, 4, 4, 1, 11, 1],
   [21, 21, 18, 18, 17, 17, 14, 12, 11, 12, 8, 7, 8, 7, 14, 4, 4, 1, 11, 1],
   [21, 21, 20, 24, 29, 15, 14, 29, 11, 20, 9, 9, 24, 15, 14, 4, 4, 1, 11, 1],
   [27, 22, 18, 18, 16, 27, 16, 12, 11, 12, 28, 7, 6, 7, 6, 28, 22, 1, 11, 1],
   [27, 22, 20, 24, 29, 27, 14, 29, 11, 20, 28, 7, 24, 7, 14, 28, 22, 1, 11, 1],
   [27, 26, 18, 18, 16, 27, 16, 13, 13, 10, 8, 26, 8, 5, 5, 3, 2, 3, 2, 10],
   [21, 21, 25, 24, 17, 17, 25, 13, 13, 10, 9, 9, 24, 5, 5, 3, 2, 3, 2, 10],
   [21, 21, 18, 18, 16, 15, 16, 13, 13, 10, 9, 9, 6, 15, 6, 3, 2, 3, 2, 10],
   [21, 21, 18, 18, 17, 17, 14, 13, 13, 10, 8, 7, 8, 7, 14, 3, 2, 3, 2, 10],
   [23, 26, 18, 18, 29, 15, 14, 29, 23, 10, 8, 26, 8, 15, 14, 3, 2, 3, 2, 10],
   [21, 21, 25, 19, 17, 17, 25, 13, 13, 10, 28, 7, 6, 7, 6, 28, 2, 19, 2, 10],
   [23, 26, 25, 19, 29, 15, 25, 29, 23, 10, 28, 26, 6, 15, 6, 28, 2, 19, 2, 10],
   [27, 22, 25, 24, 29, 27, 25, 29, 11, 10, 9, 9, 24, 5, 5, 3, 22, 3, 11, 10],
   [27, 22, 18, 18, 29, 27, 14, 29, 11, 10, 8, 7, 8, 7, 14, 3, 22, 3, 11, 10],
   [27, 26, 25, 19, 29, 27, 25, 29, 11, 10, 8, 26, 8, 5, 5, 4, 4, 19, 11, 10],
   [21, 21, 25, 19, 29, 15, 25, 29, 11, 10, 9, 9, 6, 15, 6, 4, 4, 19, 11, 10],
   [27, 22, 25, 19, 29, 27, 25, 29, 11, 10, 28, 7, 6, 7, 6, 28, 22, 19, 11, 10]]

set_option maxRecDepth 100000
theorem sols_eq : choices (List.finRange 20) [] [] = sols := by decide +kernel
theorem sols_ok : ∀ l ∈ sols, ∀ k, ∃ a, ∀ b, face k b ∈ l ↔ b = a := by decide +kernel
theorem sols_ne : sols.Pairwise fun l l' => ∃ v ∈ l, v ∉ l' := by decide +kernel

def full : List (Finset (Fin 30)) := sols.map List.toFinset

theorem full_nodup : full.Nodup := by
  rw [full, List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact sols_ne.imp fun {l l'} ⟨v, h1, h2⟩ q => h2 (List.mem_toFinset.1 (q ▸ List.mem_toFinset.2 h1))

theorem zeroOne_eq : zeroOne twenty = full.toFinset := by
  ext S; rw [mem_zeroOne, List.mem_toFinset, full, List.mem_map]
  constructor
  · intro g
    obtain ⟨l, hl, e⟩ := choices_all g (List.finRange 20) [] [] (by simp) (by simp)
    refine ⟨l, sols_eq ▸ hl, ?_⟩
    ext v; rw [List.mem_toFinset, e]
    obtain ⟨k, a, r⟩ := onto v
    exact ⟨fun q => (q.resolve_left (by simp)).1, fun q => Or.inr ⟨q, k, List.mem_finRange k, a, r⟩⟩
  · rintro ⟨l, hl, rfl⟩ k
    obtain ⟨a, ha⟩ := sols_ok l hl k; exact ⟨a, fun b => List.mem_toFinset.trans (ha b)⟩

/-! ### Three colours -/

theorem mem_colours (c : Fin 30 → Fin 3) : c ∈ threeColours twenty ↔ ∀ k, Function.Injective fun a => c (face k a) := by
  rw [mem_three]
  constructor
  · intro g k a b q; by_contra ab
    exact g _ (mem_twenty.2 ⟨k, rfl⟩) _ (mem_image_of_mem _ (mem_univ a)) _ (mem_image_of_mem _ (mem_univ b)) (fun r => ab (face_inj k a b r)) q
  · intro g t ht v hv w hw vw q
    obtain ⟨k, rfl⟩ := mem_twenty.1 ht
    obtain ⟨a, -, rfl⟩ := mem_image.1 hv; obtain ⟨b, -, rfl⟩ := mem_image.1 hw
    exact vw (by rw [g k q])

theorem class_mem {c : Fin 30 → Fin 3} (hc : c ∈ threeColours twenty) (j : Fin 3) : (univ.filter fun v => c v = j) ∈ zeroOne twenty := by
  rw [mem_zeroOne]; intro k
  have inj := (mem_colours c).1 hc k
  obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.1 inj) j
  exact ⟨a, fun b => by rw [mem_filter]; exact ⟨fun q => inj (q.2.trans ha.symm), fun q => ⟨mem_univ _, q ▸ ha⟩⟩⟩

theorem inj3 : ∀ a b u v : Fin 3, a ≠ b → ((if u = a then (0 : Fin 3) else if u = b then 1 else 2) = if v = a then 0 else if v = b then 1 else 2) → u = v := by decide

/-- The colouring with the first two classes `S` and `T`. -/
def colour (S T : Finset (Fin 30)) (v : Fin 30) : Fin 3 := if v ∈ S then 0 else if v ∈ T then 1 else 2

theorem colour_mem {S T : Finset (Fin 30)} (h1 : S ∈ zeroOne twenty) (h2 : T ∈ zeroOne twenty) (d : Disjoint S T) : colour S T ∈ threeColours twenty := by
  rw [mem_zeroOne] at h1 h2
  refine (mem_colours _).2 fun k => ?_
  obtain ⟨a, ha⟩ := h1 k; obtain ⟨b, hb⟩ := h2 k
  have ab : a ≠ b := fun q => disjoint_left.1 d ((ha a).2 rfl) ((hb a).2 q)
  intro u v q
  simp only [colour, ha, hb] at q
  exact inj3 a b u v ab q

theorem disjoint_classes (c : Fin 30 → Fin 3) : Disjoint (univ.filter fun v => c v = 0) (univ.filter fun v => c v = 1) := disjoint_left.2 fun v a b => by
  have a' := (mem_filter.1 a).2; rw [(mem_filter.1 b).2] at a'; exact absurd a' (by decide)

/-- **A three-colouring is an ordered pair of disjoint zero-one colourings.** -/
theorem colours_card : (threeColours twenty).card = ((zeroOne twenty ×ˢ zeroOne twenty).filter fun p => Disjoint p.1 p.2).card := by
  refine card_bij' (fun c _ => (univ.filter fun v => c v = 0, univ.filter fun v => c v = 1)) (fun p _ => colour p.1 p.2) ?_ ?_ ?_ ?_
  · intro c hc
    exact mem_filter.2 ⟨mem_product.2 ⟨class_mem hc 0, class_mem hc 1⟩, disjoint_classes c⟩
  · rintro ⟨S, T⟩ hp
    obtain ⟨hp, d⟩ := mem_filter.1 hp; obtain ⟨h1, h2⟩ := mem_product.1 hp
    exact colour_mem h1 h2 d
  · intro c hc; funext v
    simp only [colour, mem_filter, mem_univ, true_and]
    generalize c v = z; revert z; decide
  · rintro ⟨S, T⟩ hp
    obtain ⟨-, d⟩ := mem_filter.1 hp
    refine Prod.ext ?_ ?_ <;> ext v <;> simp only [colour, mem_filter, mem_univ, true_and]
    · by_cases a : v ∈ S <;> by_cases b : v ∈ T <;> simp [a, b]
    · by_cases a : v ∈ S
      · have b : v ∉ T := disjoint_left.1 d a
        simp [a, b]
      · by_cases b : v ∈ T <;> simp [a, b]

theorem extends_iff {S : Finset (Fin 30)} (hS : S ∈ zeroOne twenty) : (∃ c ∈ threeColours twenty, ∀ v, v ∈ S ↔ c v = 0) ↔ ∃ T ∈ zeroOne twenty, Disjoint S T := by
  constructor
  · rintro ⟨c, hc, e⟩
    refine ⟨_, class_mem hc 1, ?_⟩
    have := disjoint_classes c
    rwa [show (univ.filter fun v => c v = 0) = S by ext v; simp [e]] at this
  · rintro ⟨T, hT, d⟩
    refine ⟨_, colour_mem hS hT d, fun v => ?_⟩
    rw [colour]; by_cases a : v ∈ S <;> by_cases b : v ∈ T <;> simp [a, b]

theorem card_pairs {M : List (Finset (Fin 30))} (nd : M.Nodup) : ((M.toFinset ×ˢ M.toFinset).filter fun p => Disjoint p.1 p.2).card = (M.map fun S => (M.filter fun T => Disjoint S T).length).sum := by
  rw [card_filter, sum_product, List.sum_toFinset _ nd]
  congr 1; refine List.map_congr_left fun S _ => ?_
  have e : M.toFinset.filter (fun T => Disjoint S T) = (M.filter fun T => Disjoint S T).toFinset := by ext T; simp
  rw [← card_filter]
  exact (congrArg card e).trans (List.toFinset_card_of_nodup (nd.filter _))

/-- No common ray, as a computation. -/
def apart (l l' : List (Fin 30)) : Bool := l.all fun v => l'.all fun w => v != w
theorem apart_iff (l l' : List (Fin 30)) : apart l l' = true ↔ Disjoint l.toFinset l'.toFinset := by
  simp only [apart, List.all_eq_true, bne_iff_ne, disjoint_left, List.mem_toFinset]
  exact ⟨fun h v hv hw => h v hv v hw rfl, fun h v hv w hw e => h hv (e ▸ hw)⟩

theorem n36 : sols.length = 36 := by decide +kernel
theorem n60 : (sols.map fun l => sols.countP fun l' => apart l l').sum = 60 := by decide +kernel
theorem n30 : sols.countP (fun l => sols.any fun l' => apart l l') = 30 := by decide +kernel

/-- **Section 5.** -/
theorem counts : Counts := by
  refine ⟨by rw [zeroOne_eq, List.toFinset_card_of_nodup full_nodup, full, List.length_map]; exact n36, ?_, ?_⟩
  · rw [colours_card, zeroOne_eq, card_pairs full_nodup, full, List.map_map, ← n60]
    refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
    simp only [Function.comp]
    rw [← List.countP_eq_length_filter, List.countP_map]
    refine List.countP_congr fun l' _ => ?_
    simp only [Function.comp, decide_eq_true_eq]; exact (apart_iff l l').symm
  · rw [filter_congr fun S hS => extends_iff hS, zeroOne_eq]
    classical
    have e : full.toFinset.filter (fun S => ∃ T ∈ full.toFinset, Disjoint S T) = (full.filter fun S => ∃ T ∈ full.toFinset, Disjoint S T).toFinset := by ext T; simp
    refine (congrArg card e).trans ((List.toFinset_card_of_nodup (full_nodup.filter _)).trans ?_)
    rw [← List.countP_eq_length_filter]
    refine Eq.trans ?_ n30
    rw [full, List.countP_map]
    refine List.countP_congr fun l _ => ?_
    simp only [Function.comp, decide_eq_true_eq, List.any_eq_true, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨l', h1, rfl⟩, h2⟩; exact ⟨l', h1, (apart_iff l l').2 h2⟩
    · rintro ⟨l', h1, h2⟩; exact ⟨_, ⟨l', h1, rfl⟩, (apart_iff l l').1 h2⟩

end Dodecahedral
