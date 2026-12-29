import Cutting.Main
import Exchange.Examples
import BowTies.System36

/-!
# Controls

* `ck` = the 31 rays of Conway and Kochen (`Exchange.Examples.ck_isKS`), `x36` = the 36 rays with two
  loose bases (`BowTies.Examples.isKS36`): the hypotheses of the main theorems can be met.
* `colourable`: a ray of a set with a colouring need not be 0.
* `border`: "at 45 degrees or more" in `covers_cap` cannot be replaced by "more than 45 degrees", not
  even at `v` itself.
* `closed24`: a closed family of two bases, which moreover share a ray.
* `shared_ray`: the second part of the lemma on a needed base is false for a base with a shared ray.
* `loose36`: a loose base whose right angles are all needed.
* `spare_not_together`: spare bases that cannot be dropped together.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Exchange.Examples

namespace Cutting.Examples

/-! ### One base -/

/-- The three axes. -/
noncomputable def axes (i : Fin 3) : E := vec (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] i)

/-- The axes have a colouring, and the first axis is not always 0 in its set `raysOff`. -/
theorem colourable : IsBase axes {0, 1, 2} ∧ ¬AlwaysZero axes (raysOff axes 0) 0 := by
  have o : ∀ i j : Fin 3, i ≠ j → ⟪axes i, axes j⟫_ℝ = 0 := by
    intro i j hij
    unfold axes
    rw [inner_vec]
    exact_mod_cast (by decide : ∀ i j : Fin 3, i ≠ j →
      dot (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] i) (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] j) = 0) i j hij
  refine ⟨SimpleGraph.is3Clique_iff.2 ⟨0, 1, 2, ⟨by decide, o _ _ (by decide)⟩,
    ⟨by decide, o _ _ (by decide)⟩, ⟨by decide, o _ _ (by decide)⟩, rfl⟩, fun h => ?_⟩
  obtain ⟨t, ht, hm⟩ := alwaysZero_off_iff.1 h {0} (by
    rintro a rfl b rfl hne; exact absurd rfl hne) rfl
  have : t = Finset.univ := Finset.eq_univ_of_card t (by rw [ht.1.card_eq]; rfl)
  exact ht.2 (this ▸ Finset.mem_univ _)

/-! ### Conway and Kochen -/

/-- The rays with numbers `a`, `b`, `d` form a base. -/
theorem ck_base {a b d : Fin 31} (h : good (a, b, d) = true) : IsBase ck {a, b, d} := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := h
  exact SimpleGraph.is3Clique_iff.2 ⟨a, b, d, ⟨k1, ck_orth.2 k4⟩, ⟨k2, ck_orth.2 k5⟩,
    ⟨k3, ck_orth.2 k6⟩, rfl⟩

/-- To check a property of all bases, check it for all triples of numbers. -/
theorem ck_all {P : Finset (Fin 31) → Prop} (h : ∀ a b : Fin 31, a ≠ b → dot (z a) (z b) = 0 →
    ∀ d, a ≠ d → b ≠ d → dot (z a) (z d) = 0 → dot (z b) (z d) = 0 → P {a, b, d}) :
    ∀ t, IsBase ck t → P t := by
  intro t ht
  obtain ⟨a, b, d, rfl, h1, h2, h3, h4, h5, h6⟩ := base_iff ht
  exact h a b h1 h4 d h2 h3 h5 h6

/-- Every ray of the system is forced to 0 by the bases that miss it. -/
theorem ck_always_zero (v : Fin 31) : AlwaysZero ck (raysOff ck v) v := always_zero ck_isKS v

/-- **The border.**  Take `p = (0,0,1)`, which is the ray 0 itself.  No base that misses it has all its
rays at more than 45 degrees from `p`. -/
theorem border : (∀ i, i ∈ raysOff ck 0 → ck i ≠ 0) ∧
    ¬∃ t, IsBase ck t ∧ 0 ∉ t ∧ ∀ a ∈ t, Far (ck 0) (ck a) := by
  refine ⟨fun i _ => ck_isKS.ne_zero i, ?_⟩
  have far : ∀ i, Far (ck 0) (ck i) ↔ 2 * dot (z 0) (z i) ^ 2 < dot (z 0) (z 0) * dot (z i) (z i) := by
    intro i; unfold Far ck; rw [norm_vec, norm_vec, inner_vec]; exact_mod_cast Iff.rfl
  rintro ⟨t, ht, h0, h⟩
  simp only [far] at h
  exact ck_all (P := fun t => 0 ∉ t →
      ¬∀ a ∈ t, 2 * dot (z 0) (z a) ^ 2 < dot (z 0) (z 0) * dot (z a) (z a))
    (by decide +kernel) t ht h0 h

/-- The selected rays: 17 = (1,0,2) in the base with 29, and 13 = (1,0,-2) in the base with 30. -/
def sel (B : Finset (Fin 31)) : Fin 31 := if 29 ∈ B then 17 else 13

/-- The family of two bases with the common ray 3 = (0,1,0). -/
def two24 : Finset (Finset (Fin 31)) := {{3, 17, 29}, {3, 13, 30}}

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Theorem E can be applied**: a closed family at 24 = (1,2,0).  The two bases share a ray. -/
theorem closed24 : IsClosedFamily ck 24 (two24 : Set (Finset (Fin 31))) sel := by
  have hB : ∀ B ∈ (two24 : Set (Finset (Fin 31))), B = {3, 17, 29} ∨ B = {3, 13, 30} := by
    intro B hB; simpa [two24] using hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B h
    rcases hB B h with rfl | rfl
    · exact ⟨ck_base (by decide +kernel), by decide⟩
    · exact ⟨ck_base (by decide +kernel), by decide⟩
  · intro B h; rcases hB B h with rfl | rfl <;> decide
  · intro B h t ht hs
    have : t = B := by
      rcases hB B h with rfl | rfl
      · exact ck_all (P := fun t => (17 : Fin 31) ∈ t → t = {3, 17, 29}) (by decide +kernel) t ht hs
      · exact ck_all (P := fun t => (13 : Fin 31) ∈ t → t = {3, 13, 30}) (by decide +kernel) t ht hs
    exact this ▸ h
  · intro B h e
    rcases hB B h with rfl | rfl <;> exact absurd (ck_orth.1 e) (by decide +kernel)
  · intro B h B' h' hne e
    rcases hB B h with rfl | rfl <;> rcases hB B' h' with rfl | rfl <;>
      first | exact absurd rfl hne | exact absurd (ck_orth.1 e) (by decide +kernel)
  · intro B h u hu e
    have h1 := ck_orth.1 e
    refine Or.inl (ck_orth.2 ?_)
    rcases hB B h with rfl | rfl
    · exact (by decide +kernel : ∀ u : Fin 31, u ∉ ({3, 17, 29} : Finset (Fin 31)) →
        dot (z 17) (z u) = 0 → dot (z 24) (z u) = 0) u hu h1
    · exact (by decide +kernel : ∀ u : Fin 31, u ∉ ({3, 13, 30} : Finset (Fin 31)) →
        dot (z 13) (z u) = 0 → dot (z 24) (z u) = 0) u hu h1

/-- So 24 is forced to 0 without these two bases. -/
theorem forced24 : Forces ck (basesOff ck 24 \ (two24 : Set (Finset (Fin 31)))) 24 :=
  closed_family ck_isKS closed24

/-- An assignment that is wrong only at the right angle of 9 = (1,-1,-1) and 2 = (0,1,-1). -/
def ones92 : Finset (Fin 31) := {0, 1, 2, 5, 8, 9, 13, 14, 17, 18, 19}

theorem ck_wrong92 : WrongOnlyAt ck (ones92 : Set (Fin 31)) 9 2 := by
  refine ⟨by decide, ck_orth.2 (by decide +kernel), by decide, by decide, ?_, ?_⟩
  · intro a ha b hb hab ho
    exact (by decide +kernel : ∀ a : Fin 31, a ∈ ones92 → ∀ b, b ∈ ones92 → a ≠ b →
      dot (z a) (z b) = 0 → (a = 9 ∧ b = 2) ∨ (a = 2 ∧ b = 9)) a (by simpa using ha) b
      (by simpa using hb) hab (ck_orth.1 ho)
  · exact ck_all (P := fun t => ∃ a ∈ t, a ∈ (ones92 : Set (Fin 31)))
      (by simp only [Finset.mem_coe]; decide +kernel)

/-- An assignment that is right everywhere except at the base 9, 12, 20. -/
def onesB : Finset (Fin 31) := {0, 4, 5, 7, 8, 13, 16, 17, 21, 22, 25}

/-- The other 16 bases. -/
def trisB : List (Fin 31 × Fin 31 × Fin 31) := tris.filter fun t => decide (t ≠ (9, 12, 20))

theorem trisB_ok : trisB.all (fun t => good t &&
    (decide (t.1 ≠ 9 ∧ t.1 ≠ 12 ∧ t.1 ≠ 20) || decide (t.2.1 ≠ 9 ∧ t.2.1 ≠ 12 ∧ t.2.1 ≠ 20) ||
      decide (t.2.2 ≠ 9 ∧ t.2.2 ≠ 12 ∧ t.2.2 ≠ 20))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The second part of the lemma is false for a base with a shared ray.**  In the system of Conway and
Kochen the base `{9, 12, 20}` is needed; 9 lies in it and in one more base; 2 is a neighbour of 9
outside the base; the right angle of 9 and 2 is needed.  But the other bases force 2 to 0. -/
theorem shared_ray : IsKS ck ∧ IsBase ck {9, 12, 20} ∧ IsBase ck {9, 16, 23} ∧
    (∃ c, ColoursBut ck {9, 12, 20} c) ∧ (2 : Fin 31) ∉ ({9, 12, 20} : Finset (Fin 31)) ∧
    ⟪ck 9, ck 2⟫_ℝ = 0 ∧ (∃ c, WrongOnlyAt ck c 9 2) ∧
    Forces ck {t | IsBase ck t ∧ t ≠ {9, 12, 20}} 2 := by
  refine ⟨ck_isKS, ck_base (by decide +kernel), ck_base (by decide +kernel), ⟨(onesB : Set _), ?_, ?_⟩,
    by decide, ck_orth.2 (by decide +kernel), ⟨_, ck_wrong92⟩, ?_⟩
  · intro a ha b hb hab ho
    exact (by decide +kernel : ∀ a : Fin 31, a ∈ onesB → ∀ b, b ∈ onesB → a ≠ b →
      dot (z a) (z b) ≠ 0) a (by simpa using ha) b (by simpa using hb) hab (ck_orth.1 ho)
  · exact ck_all (P := fun t => t ≠ {9, 12, 20} → ∃ a ∈ t, a ∈ (onesB : Set (Fin 31)))
      (by simp only [Finset.mem_coe]; decide +kernel)
  · intro c hc h2
    obtain ⟨⟨a, b, d⟩, ht, h1, h2, h3⟩ := fails_sound (c := c)
      (fun v hv w hw hne h => hc v hv w hw hne (ck_orth.2 h)) trisB [2] (by decide +kernel)
      (by intro i hi; rw [List.mem_singleton.1 hi]; exact h2)
    have hg := List.all_eq_true.1 trisB_ok _ ht
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
    have out : ∀ u ∈ ({a, b, d} : Finset (Fin 31)), u ≠ 9 ∧ u ≠ 12 ∧ u ≠ 20 →
        ({a, b, d} : Finset (Fin 31)) ≠ {9, 12, 20} := by
      rintro u hu ⟨h1, h2, h3⟩ e
      rw [e] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      tauto
    refine ⟨{a, b, d}, ⟨ck_base hg.1, ?_⟩, ?_⟩
    · rcases hg.2 with (h | h) | h
      · exact out a (by simp) h
      · exact out b (by simp) h
      · exact out d (by simp) h
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption

/-! ### A loose base with needed right angles: the system on 36 rays -/

open BowTies.Examples in
theorem o36 {i j : Fin 36} : ⟪x36 i, x36 j⟫_ℝ = 0 ↔ orthB i j = true := orth36

open BowTies.Examples in
theorem all36 {P : Finset (Fin 36) → Prop} (h : ∀ a b : Fin 36, orthB a b = true →
    ∀ d, orthB a d = true → orthB b d = true → P {a, b, d}) : ∀ t, IsBase x36 t → P t := by
  intro t ht
  obtain ⟨a, b, d, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  exact h a b (o36.1 h1.2) d (o36.1 h2.2) (o36.1 h3.2)

/-- Assignments that are wrong only at the right angles 27-26, 31-32 and 34-29. -/
def wrong36 (a : Fin 36) : Finset (Fin 36) :=
  if a = 27 then {3, 4, 5, 10, 17, 22, 23, 26, 27, 29, 32}
  else if a = 31 then {3, 4, 5, 10, 17, 22, 23, 26, 29, 31, 32}
  else {3, 4, 5, 10, 17, 22, 23, 26, 29, 32, 34}

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
open BowTies.Examples in
/-- The hypotheses of `needed_loose_base` can be met. -/
theorem loose36 : IsKS x36 ∧ IsLooseBase x36 {27, 31, 34} ∧
    ∀ a ∈ ({27, 31, 34} : Finset (Fin 36)), ∀ v, v ∉ ({27, 31, 34} : Finset (Fin 36)) →
      ⟪x36 a, x36 v⟫_ℝ = 0 → ∃ c, WrongOnlyAt x36 c a v := by
  refine ⟨isKS36, ⟨SimpleGraph.is3Clique_iff.2 ⟨27, 31, 34, ⟨by decide, o36.2 (by decide +kernel)⟩,
    ⟨by decide, o36.2 (by decide +kernel)⟩, ⟨by decide, o36.2 (by decide +kernel)⟩, rfl⟩, ?_⟩, ?_⟩
  · exact all36 (P := fun t => ∀ a ∈ t, a ∈ ({27, 31, 34} : Finset (Fin 36)) → t = {27, 31, 34})
      (by decide +kernel)
  · intro a ha v hv ho
    have ho' := o36.1 ho
    have key : ∀ a ∈ ({27, 31, 34} : Finset (Fin 36)), ∀ v, v ∉ ({27, 31, 34} : Finset (Fin 36)) →
        orthB a v = true → a ≠ v ∧ a ∈ wrong36 a ∧ v ∈ wrong36 a ∧
        (∀ p ∈ wrong36 a, ∀ q ∈ wrong36 a, orthB p q = true → (p = a ∧ q = v) ∨ (p = v ∧ q = a)) ∧
        ∀ p q, orthB p q = true → ∀ r, orthB p r = true → orthB q r = true →
          ∃ u ∈ ({p, q, r} : Finset (Fin 36)), u ∈ wrong36 a := by decide +kernel
    obtain ⟨k1, k2, k3, k4, k5⟩ := key a ha v hv ho'
    exact ⟨(wrong36 a : Set (Fin 36)), k1, ho, by simpa using k2, by simpa using k3,
      fun p hp q hq _ e => k4 p (by simpa using hp) q (by simpa using hq) (o36.1 e),
      all36 (P := fun t => ∃ u ∈ t, u ∈ (wrong36 a : Set (Fin 36))) (by simpa using k5)⟩

/-! ### Spare bases -/

/-- The point 0 joined to all others; the triples 123 and 456. -/
def star7 : SimpleGraph (Fin 7) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i.1 ≤ 3 ↔ j.1 ≤ 3))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- In a graph: each of two triples can be dropped, not both.  So "at most `T - k(v) - k` bases can be
dropped **together**" says nothing about the number of bases that can be dropped one at a time.  (Real
systems with this property: `EVERY/PROOF.md`, (0.4), by computer.) -/
theorem spare_not_together :
    let A : Finset (Fin 7) := {1, 2, 3}
    let B : Finset (Fin 7) := {4, 5, 6}
    ForcesG (Free star7) ({A, B} \ {A}) 0 ∧ ForcesG (Free star7) ({A, B} \ {B}) 0 ∧
      ¬ForcesG (Free star7) ({A, B} \ {A, B}) 0 := by
  intro A B
  have key : ∀ t ∈ ({A, B} : Set (Finset (Fin 7))), ∀ c, Free star7 c → 0 ∈ c → ∀ a ∈ t, a ∉ c := by
    rintro t ht c hc h0 a ha hac
    refine hc 0 h0 a hac ⟨?_, Or.inl rfl⟩
    rintro rfl
    rcases ht with rfl | rfl <;> exact absurd ha (by decide)
  have hAB : A ≠ B := by decide
  refine ⟨fun c hc h0 => ⟨B, ⟨by simp, by simpa using hAB.symm⟩, key B (by simp) c hc h0⟩,
    fun c hc h0 => ⟨A, ⟨by simp, by simpa using hAB⟩, key A (by simp) c hc h0⟩, fun h => ?_⟩
  obtain ⟨t, ht, -⟩ := h {0} (by rintro a rfl b rfl h; exact h.1 rfl) rfl
  exact ht.2 ht.1

end Cutting.Examples
