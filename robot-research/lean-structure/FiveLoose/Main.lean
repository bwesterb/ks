import FiveLoose.Build
import FiveLoose.Refute
import FiveLoose.Cond

/-!
# The theorems

`noTight`: with at most one exceptional shared ray and both exposed sets independent there are at least 31 rays (041c and 041d).
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree OneException FiveLoose.Search
open scoped InnerProductSpace

namespace FiveLoose
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {h : V}

theorem Pick.mono {k k' : ℕ} {τ τ' : ℝ} (hk : k' ≤ k) (hτ : τ ≤ τ') (H : Pick k τ) : Pick k' τ' :=
  fun x L p q hx hL hd hc n hc' => H x L p q hx hL hd (hc.trans hk) n (hτ.trans hc')

/-- The selections of `par4` do not exist. -/
theorem sel4 {g : ℕ → V} (Λ : Lbl T h 4 18 bases4 g) (S : Indep x T h) (hn : (Partial.raysOf T).card ≤ 30) (a : ℕ) :
    ∀ p ∈ (par4 a).prs, ¬Ext x {g p.1, g p.2} (loose T h) := fun p hp => by
  simp only [par4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Λ.no_sel S hn (e₁ := (0, 1, 13)) (e₂ := (0, 2, 14)) (l := [((2, 7, 8), (5, 7, 9)), ((1, 5, 6), (6, 11, 17)), ((3, 9, 10), (0, 3, 15)), ((4, 11, 12), (0, 4, 16))]) (by decide)
  · exact Λ.no_sel S hn (e₁ := (0, 1, 13)) (e₂ := (0, 3, 15)) (l := [((3, 9, 10), (5, 7, 9)), ((1, 5, 6), (6, 11, 17)), ((2, 7, 8), (0, 2, 14)), ((4, 11, 12), (0, 4, 16))]) (by decide)
  · exact Λ.no_sel S hn (e₁ := (0, 1, 13)) (e₂ := (0, 4, 16)) (l := [((4, 11, 12), (6, 11, 17)), ((1, 5, 6), (5, 7, 9)), ((2, 7, 8), (0, 2, 14)), ((3, 9, 10), (0, 3, 15))]) (by decide)
  · exact Λ.no_sel S hn (e₁ := (0, 1, 13)) (e₂ := (6, 11, 17)) (l := [((4, 11, 12), (0, 4, 16)), ((1, 5, 6), (5, 7, 9)), ((2, 7, 8), (0, 2, 14)), ((3, 9, 10), (0, 3, 15))]) (by decide)
  · exact Λ.no_sel S hn (e₁ := (0, 2, 14)) (e₂ := (0, 4, 16)) (l := [((4, 11, 12), (6, 11, 17)), ((1, 5, 6), (0, 1, 13)), ((2, 7, 8), (5, 7, 9)), ((3, 9, 10), (0, 3, 15))]) (by decide)
  · exact Λ.no_sel S hn (e₁ := (0, 2, 14)) (e₂ := (6, 11, 17)) (l := [((4, 11, 12), (0, 4, 16)), ((1, 5, 6), (0, 1, 13)), ((2, 7, 8), (5, 7, 9)), ((3, 9, 10), (0, 3, 15))]) (by decide)
  · exact Λ.no_sel S hn (e₁ := (0, 3, 15)) (e₂ := (0, 4, 16)) (l := [((4, 11, 12), (6, 11, 17)), ((1, 5, 6), (0, 1, 13)), ((3, 9, 10), (5, 7, 9)), ((2, 7, 8), (0, 2, 14))]) (by decide)
  · exact Λ.no_sel S hn (e₁ := (0, 3, 15)) (e₂ := (6, 11, 17)) (l := [((4, 11, 12), (0, 4, 16)), ((1, 5, 6), (0, 1, 13)), ((3, 9, 10), (5, 7, 9)), ((2, 7, 8), (0, 2, 14))]) (by decide)

/-- The selections of `par3` do not exist. -/
theorem sel3 {g : ℕ → V} (Λ : Lbl T h 3 15 bases3 g) (S : Indep x T h) (hn : (Partial.raysOf T).card ≤ 30) (h9 : g 9 ∈ sideQ T h)
    (h7 : ∀ q ∈ sideQ T h, q ≠ g 9 → q = g 7) : ∀ p ∈ par3.prs, ¬Ext x {g p.1, g p.2} (loose T h) := fun p hp => by
  simp only [par3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Λ.no_sel S hn (e₁ := (0, 1, 10)) (e₂ := (0, 2, 11)) (l := [((2, 6, 7), (4, 6, 13)), ((1, 4, 5), (5, 8, 14)), ((3, 8, 9), (0, 3, 12))]) (by decide)
  · exact Λ.no_sel S hn (e₁ := (0, 1, 10)) (e₂ := (4, 6, 13)) (l := [((2, 6, 7), (0, 2, 11)), ((1, 4, 5), (5, 8, 14)), ((3, 8, 9), (0, 3, 12))]) (by decide)
  · exact Λ.no_sel S hn (e₁ := (0, 1, 10)) (e₂ := (0, 3, 12)) (l := [((2, 6, 7), (0, 2, 11)), ((1, 4, 5), (4, 6, 13)), ((3, 8, 9), (5, 8, 14))]) (by decide)
  · exact Λ.no_sel S hn (e₁ := (0, 1, 10)) (e₂ := (5, 8, 14)) (l := [((2, 6, 7), (0, 2, 11)), ((1, 4, 5), (4, 6, 13)), ((3, 8, 9), (0, 3, 12))]) (by decide)
  · exact Λ.no_sel S hn (e₁ := (0, 2, 11)) (e₂ := (0, 3, 12)) (l := [((2, 6, 7), (4, 6, 13)), ((1, 4, 5), (0, 1, 10)), ((3, 8, 9), (5, 8, 14))]) (by decide)
  · exact Λ.no_sel S hn (e₁ := (0, 2, 11)) (e₂ := (5, 8, 14)) (l := [((2, 6, 7), (4, 6, 13)), ((1, 4, 5), (0, 1, 10)), ((3, 8, 9), (0, 3, 12))]) (by decide)
  · exact Λ.no_sel S hn (e₁ := (4, 6, 13)) (e₂ := (0, 3, 12)) (l := [((2, 6, 7), (0, 2, 11)), ((1, 4, 5), (0, 1, 10)), ((3, 8, 9), (5, 8, 14))]) (by decide)
  · exact Λ.no_sel S hn (e₁ := (4, 6, 13)) (e₂ := (5, 8, 14)) (l := [((2, 6, 7), (0, 2, 11)), ((1, 4, 5), (0, 1, 10)), ((3, 8, 9), (0, 3, 12))]) (by decide)
  · rintro ⟨c, c1, c2, c3⟩
    obtain ⟨A, hA, h1⟩ := S.omission_colour hn h9 c1 (by rw [← Λ.zero]; exact c2 _ (by simp)) fun q hq n => by rw [h7 q hq n]; exact c2 _ (by simp)
    obtain ⟨v, hv, hvc⟩ := c3 A hA
    exact h1 v hv hvc

theorem all4 : ∀ a < 18, ∃ t ∈ bases4, inT a t := by decide
theorem all3 : ∀ a < 15, ∃ t ∈ bases3, inT a t := by decide

/-- **Four and four.** -/
theorem no44 (S : Indep x T h) (hn : (Partial.raysOf T).card ≤ 30) (h0 : (alone T h).card = 0) (ht : (marked T h).card = 4) (hl : (loose T h).card = 4) : False := by
  obtain ⟨g, Λ⟩ := names4 S hn h0 ht hl
  have h1 := Λ.partners S hn (a := 14) (b₁ := (0, 2, 14)) (s := [(2, 7, 8), (3, 9, 10)]) (N := [(5, 7, 9), (0, 3, 15)]) (R := [13, 16, 17]) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
  have key : ∀ a, (a = 13 ∨ a = 16 ∨ a = 17) → 1 / 3 ≤ cosSq x (g 14) (g a) → False := fun a ha h2 => by
    have a18 : a < 18 := by omega
    refine refute4 ha (Λ.cfg S hn (P := par4 a) hl.symm rfl all4 (by decide) (sel4 Λ S hn a) fun A hA => ?_)
    simp only [par4, List.mem_singleton] at hA
    subst hA
    refine ⟨_, List.mem_singleton.2 rfl, fun L' hL hc => Lbl.ext_of S (pick_three.mono le_rfl (by norm_num : (1 / 4 : ℝ) ≤ 1 / 3)) (Λ.out S (all4 14 (by norm_num)))
      (Λ.out S (all4 a a18)) (fun e => ?_) h2 hL hc⟩
    have := Λ.inj S hn 14 (by norm_num) a a18 e
    omega
  by_cases h2 : 1 / 3 ≤ cosSq x (g 14) (g 13)
  · exact key 13 (Or.inl rfl) h2
  by_cases h3 : 1 / 3 ≤ cosSq x (g 14) (g 16)
  · exact key 16 (Or.inr (Or.inl rfl)) h3
  by_cases h4 : 1 / 3 ≤ cosSq x (g 14) (g 17)
  · exact key 17 (Or.inr (Or.inr rfl)) h4
  push Not at h2 h3 h4
  linarith

/-- **Three and five.** -/
theorem no35 (S : Indep x T h) (hn : (Partial.raysOf T).card ≤ 30) (h0 : (alone T h).card = 0) (ht : (marked T h).card = 3) (hl : (loose T h).card = 5) : False := by
  obtain ⟨g, Λ, hc7, h9, h7⟩ := names3 S hn h0 ht hl
  have o : ∀ a < 15, ∀ A ∈ loose T h, g a ∉ A := fun a ha => Λ.out S (all3 a ha)
  have i := Λ.inj S hn
  have half : ∀ a < 15, ∀ b < 15, a ≠ b → 1 / 2 ≤ cosSq x (g a) (g b) → ∀ L' ⊆ loose T h, L'.card ≤ 4 → Ext x {g a, g b} L' := fun a ha b hb n h2 L' hL hc =>
    Lbl.ext_of S pick_four (o a ha) (o b hb) (fun e => n (i a ha b hb e)) h2 hL hc
  have quart : ∀ a < 15, ∀ b < 15, a ≠ b → 1 / 4 ≤ cosSq x (g a) (g b) → ∀ L' ⊆ loose T h, L'.card ≤ 3 → Ext x {g a, g b} L' := fun a ha b hb n h2 L' hL hc =>
    Lbl.ext_of S pick_three (o a ha) (o b hb) (fun e => n (i a ha b hb e)) h2 hL hc
  have single : ∀ a < 15, ∀ L' ⊆ loose T h, L'.card ≤ 5 → Ext x {g a, g a} L' := fun a ha L' hL hc => Lbl.ext_one S (o a ha) hL (by omega)
  -- one of three partners is close
  have tri3 : ∀ a < 15, ∀ b < 15, ∀ c < 15, ∀ d < 15, a ≠ b → a ≠ c → a ≠ d → 1 ≤ cosSq x (g a) (g b) + (cosSq x (g a) (g c) + cosSq x (g a) (g d)) →
      ∃ e ∈ [(a, b, 4), (a, c, 3), (a, d, 3)], ∀ L' ⊆ loose T h, L'.card ≤ e.2.2 → Ext x {g e.1, g e.2.1} L' := fun a ha b hb c hc d hd n1 n2 n3 h1 => by
    by_cases h2 : 1 / 2 ≤ cosSq x (g a) (g b)
    · exact ⟨(a, b, 4), by simp, half a ha b hb n1 h2⟩
    by_cases h3 : 1 / 4 ≤ cosSq x (g a) (g c)
    · exact ⟨(a, c, 3), by simp, quart a ha c hc n2 h3⟩
    by_cases h4 : 1 / 4 ≤ cosSq x (g a) (g d)
    · exact ⟨(a, d, 3), by simp, quart a ha d hd n3 h4⟩
    push Not at h2 h3 h4
    linarith
  have r1 := Λ.partners S hn (a := 11) (b₁ := (0, 2, 11)) (s := [(2, 6, 7)]) (N := [(4, 6, 13)]) (R := [10, 12, 14]) (by decide)
  have r2 := Λ.partners S hn (a := 12) (b₁ := (0, 3, 12)) (s := [(3, 8, 9)]) (N := [(5, 8, 14)]) (R := [10, 11, 13]) (by decide)
  have r0 := Λ.partners S hn (a := 10) (b₁ := (0, 1, 10)) (s := []) (N := []) (R := [11, 13, 12, 14]) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at r1 r2 r0
  refine refute3 (Λ.cfg S hn (P := par3) hl.symm rfl all3 (by decide) (sel3 Λ S hn h9 h7) fun A hA => ?_)
  simp only [par3, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, List.mem_singleton.2 rfl, half 0 (by norm_num) 7 (by norm_num) (by norm_num) (by rw [Λ.zero]; exact hc7)⟩
  · exact ⟨_, List.mem_singleton.2 rfl, single 0 (by norm_num)⟩
  · exact ⟨_, List.mem_singleton.2 rfl, single 7 (by norm_num)⟩
  · exact ⟨_, List.mem_singleton.2 rfl, single 10 (by norm_num)⟩
  · exact ⟨_, List.mem_singleton.2 rfl, single 11 (by norm_num)⟩
  · exact ⟨_, List.mem_singleton.2 rfl, single 13 (by norm_num)⟩
  · exact ⟨_, List.mem_singleton.2 rfl, single 12 (by norm_num)⟩
  · exact ⟨_, List.mem_singleton.2 rfl, single 14 (by norm_num)⟩
  · exact tri3 11 (by norm_num) 10 (by norm_num) 12 (by norm_num) 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) r1
  · obtain ⟨e, he, H⟩ := tri3 11 (by norm_num) 12 (by norm_num) 10 (by norm_num) 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
    exact ⟨e, by simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢; exact or_left_comm.1 he, H⟩
  · obtain ⟨e, he, H⟩ := tri3 11 (by norm_num) 14 (by norm_num) 10 (by norm_num) 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
    exact ⟨e, by simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢; exact or_assoc.1 he.symm, H⟩
  · exact tri3 12 (by norm_num) 10 (by norm_num) 11 (by norm_num) 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2
  · obtain ⟨e, he, H⟩ := tri3 12 (by norm_num) 11 (by norm_num) 10 (by norm_num) 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
    exact ⟨e, by simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢; exact or_left_comm.1 he, H⟩
  · obtain ⟨e, he, H⟩ := tri3 12 (by norm_num) 13 (by norm_num) 10 (by norm_num) 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
    exact ⟨e, by simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢; exact or_assoc.1 he.symm, H⟩
  · by_cases h1 : 1 / 4 ≤ cosSq x (g 10) (g 11)
    · exact ⟨(10, 11, 3), by simp, quart 10 (by norm_num) 11 (by norm_num) (by norm_num) h1⟩
    by_cases h2 : 1 / 4 ≤ cosSq x (g 10) (g 13)
    · exact ⟨(10, 13, 3), by simp, quart 10 (by norm_num) 13 (by norm_num) (by norm_num) h2⟩
    by_cases h3 : 1 / 4 ≤ cosSq x (g 10) (g 12)
    · exact ⟨(10, 12, 3), by simp, quart 10 (by norm_num) 12 (by norm_num) (by norm_num) h3⟩
    by_cases h4 : 1 / 4 ≤ cosSq x (g 10) (g 14)
    · exact ⟨(10, 14, 3), by simp, quart 10 (by norm_num) 14 (by norm_num) (by norm_num) h4⟩
    push Not at h1 h2 h3 h4
    linarith

/-- **No remaining case** (041c and 041d), without hypotheses. -/
theorem noTight : NoTight := fun x T h S i i' => by
  by_contra hlt
  have hn : (Partial.raysOf T).card ≤ 30 := by omega
  have I : Indep x T h := ⟨S, i, i'⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := equalitySizes x T h ⟨S, i, i', hn⟩
  by_cases hl4 : (marked T h).card = 3 ∧ (loose T h).card ≤ 4
  · exact I.no_two hn pick_four hl4.2 hl4.1
  have h0 : (alone T h).card = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 a4 with e | e
    exacts [e, absurd ⟨(a6 e).2, (a6 e).1⟩ hl4]
  have h8 := a5 h0
  by_cases ht : (marked T h).card = 3
  · exact no35 I hn h0 ht (by omega)
  by_cases hl : (loose T h).card = 3
  · exact I.no_three hn pick_three h0 (by omega) hl
  · exact no44 I hn h0 (by omega) (by omega)

theorem oddCycle30 : OddCycle30 := oddCycle_of noTight
theorem twoExtraOrCycle30 : TwoExtraOrCycle30 := twoExtraOrCycle_of noTight
/-- **Two shared rays of degree at least five** in every uncolourable list on at most 30 rays with a bipartite graph of bases. -/
theorem twoExtra30 : TwoExtra30 := twoExtra_of noTight

end FiveLoose
