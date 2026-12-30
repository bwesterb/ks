import TurnsHarmonic.Small
import TurnsHarmonic.RunC1
import TurnsHarmonic.RunC2
import TurnsHarmonic.RunC3
import TurnsHarmonic.RunC4

/-!
# The two tables of section 4
-/

namespace TurnsHarmonic

open WeightedWinners Real
open TriangleRules (E)
open Finset hiding fold

/-! ### Two classes -/

/-- A sorted sequence of zeros and ones is known from the number of zeros. -/
theorem patt {m q : ℕ} {cs : List ℕ} (hdec : ∀ b : Fin m → Bool, (∀ i j, i ≤ j → b j = true → b i = true) →
      (univ.filter fun i => b i = true).card = q → List.ofFn (fun i => if b i then 0 else 1) = cs)
    {s : Fin m → Bool} (hq : cnt s = q) (σ : Equiv.Perm (Fin m))
    (hσ : Monotone ((fun i => if s i then 0 else 1 : Fin m → ℕ) ∘ σ)) : List.ofFn ((fun i => if s i then 0 else 1 : Fin m → ℕ) ∘ σ) = cs := by
  refine hdec (fun i => s (σ i)) (fun i j hij hj => ?_) ?_
  · have := hσ hij
    simp only [Function.comp, hj, ite_true] at this
    by_contra hn
    simp [hn] at this
  · rw [← hq, cnt]
    exact Finset.card_bij (fun i _ => σ i) (fun i hi => by simpa using hi) (fun i _ j _ h => σ.injective h)
      fun i hi => ⟨σ.symm i, by simpa using hi, by simp⟩

theorem sum_if {m : ℕ} (s : Fin m → Bool) (x y : ℝ) : ∑ i, (if s i then x else y) = cnt s * x + (m - cnt s) * y := by
  have : ∀ i, (if s i then x else y) = y + (if s i then x - y else 0) := fun i => by split_ifs <;> ring
  simp only [this]
  rw [sum_add_distrib, ← Finset.sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul, cnt]; ring

/-! ### Private rays -/

theorem cntP_some {m : ℕ} (k : Fin m → Option (Fin 3)) : cntP k = cnt fun i => (k i).isSome := by
  unfold cntP cnt; congr 1; ext i; simp [Option.isSome_iff_ne_none]

/-- All kinds are private, or `q` are centres with the factor `f`. -/
theorem private_mixed {m : ℕ} [NeZero m] {t : Task} {k : Fin m → Option (Fin 3)} {f : Fin 3} {q : ℕ} (hq : cntP k = q)
    (hk : ∀ i, k i = none ∨ k i = some f) (hcen : t.cen = false) (hz : t.z = false)
    (h0 : Up (fun x => 10 ^ 7 * |wave (ratio f) (x * hh 384)|) (t.sem.T 0)) (m0 : t.sem.mu 0 = 2)
    (h1 : Up (fun x => 10 ^ 7 * |wave 1 (x * hh 384)|) (t.sem.T 1)) (m1 : t.sem.mu 1 = 1)
    (hdec : ∀ b : Fin m → Bool, (∀ i j, i ≤ j → b j = true → b i = true) →
      (univ.filter fun i => b i = true).card = q → List.ofFn (fun i => if b i then 0 else 1) = t.cs)
    (hopt : ∀ o ∈ t.opts, okO m o = true) (hok : t.OK 0 0) (hcap : (t.cap : ℝ) = 384 * (capP m + q * sur f))
    (hl : t.lim = 384) (he : t.ex = 9) : PrivateBound k (capP m + ∑ i, bSur (k i)) := by
  have hs : ∑ i, bSur (k i) = q * sur f := by
    have : ∀ i, bSur (k i) = if (k i).isSome then sur f else 0 := fun i => by
      rcases hk i with h | h <;> rw [h] <;> simp [bSur]
    simp only [this]
    rw [sum_if (fun i => (k i).isSome), ← cntP_some, hq]; ring
  rw [hs]
  refine private_of_task hcen hz (c := fun i => if (k i).isSome then 0 else 1) (fun i => ?_) (fun i => ?_)
    (patt hdec (by rw [← cntP_some, hq])) hopt hok hcap hl he
  · rcases hk i with h | h <;> rw [h]
    exacts [h1, h0]
  · rcases hk i with h | h <;> rw [h]
    · show ((t.sem.mu 1 : ℕ) : ℝ) = 1; rw [m1]; norm_num
    · show ((t.sem.mu 0 : ℕ) : ℝ) = 2; rw [m0]; norm_num

/-- All private. -/
theorem private_plain {m : ℕ} [NeZero m] {t : Task} {k : Fin m → Option (Fin 3)} (hk : ∀ i, k i = none) (hcen : t.cen = false)
    (hz : t.z = false) (h1 : Up (fun x => 10 ^ 7 * |wave 1 (x * hh 384)|) (t.sem.T 0)) (m1 : t.sem.mu 0 = 1)
    (hcs : List.ofFn (fun _ : Fin m => 0) = t.cs)
    (hopt : ∀ o ∈ t.opts, okO m o = true) (hok : t.OK 0 0) (hcap : (t.cap : ℝ) = 384 * capP m)
    (hl : t.lim = 384) (he : t.ex = 9) : PrivateBound k (capP m + ∑ i, bSur (k i)) := by
  have hs : ∑ i, bSur (k i) = 0 := sum_eq_zero fun i _ => by rw [hk]; rfl
  rw [hs, add_zero]
  refine private_of_task hcen hz (c := fun _ => 0) (fun i => ?_) (fun i => ?_) (fun σ _ => hcs) hopt hok hcap hl he
  · rw [hk]; exact h1
  · rw [hk, m1]; norm_num [bMult]

theorem uB : Up (fun x => 10 ^ 7 * |wave (ratio 1) (x * hh 384)|) (tab 384 tB) := u_B
theorem uC : Up (fun x => 10 ^ 7 * |wave (ratio 2) (x * hh 384)|) (tab 384 tC) := u_C

theorem none_of_zero {m : ℕ} {k : Fin m → Option (Fin 3)} (h : cntP k = 0) (i : Fin m) : k i = none := by
  by_contra hn
  have := Finset.card_eq_zero.1 h
  exact (Finset.notMem_empty i) (this ▸ Finset.mem_filter.2 ⟨mem_univ i, hn⟩)

theorem one_kind {m : ℕ} {k : Fin m → Option (Fin 3)} (h : cntP k = 1) : ∃ f, (∃ i, k i = some f) ∧ ∀ i, k i = none ∨ k i = some f := by
  obtain ⟨i0, hi⟩ := Finset.card_eq_one.1 h
  have hmem : ∀ i, k i ≠ none ↔ i = i0 := fun i => by
    have := Finset.ext_iff.1 hi i
    simpa using this
  have h0 : k i0 ≠ none := (hmem i0).2 rfl
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 h0
  refine ⟨f, ⟨i0, hf⟩, fun i => ?_⟩
  by_cases hn : k i = none
  · exact Or.inl hn
  · rw [(hmem i).1 hn]; exact Or.inr hf

theorem privateTable : PrivateTable := by
  intro m k hK
  obtain ⟨h5, h3, k3, k4, k5⟩ := hK
  interval_cases m
  · exact private_zero k
  · exact private_one k
  · exact private_two k
  · have n0 := h3 le_rfl
    obtain ⟨a1, a2⟩ := k3 rfl
    have : cntP k = 0 ∨ cntP k = 1 ∨ cntP k = 2 := by omega
    rcases this with h | h | h
    · exact private_plain (t := p30) (none_of_zero h) rfl rfl u_A rfl rfl (by decide +kernel) p30_ok
        (by show ((384 * 348588 : ℕ) : ℝ) = 384 * 348588; norm_num) rfl rfl
    · obtain ⟨f, ⟨i, hi⟩, hf⟩ := one_kind h
      fin_cases f
      · exact absurd hi (n0 i)
      · exact private_mixed (t := p31b) h hf rfl rfl uB rfl u_A rfl (by decide +kernel) (by decide +kernel) p31b_ok
          (by show ((384 * 382688 : ℕ) : ℝ) = 384 * (348588 + (1 : ℕ) * 34100); norm_num) rfl rfl
      · exact private_mixed (t := p31c) h hf rfl rfl uC rfl u_A rfl (by decide +kernel) (by decide +kernel) p31c_ok
          (by show ((384 * 399988 : ℕ) : ℝ) = 384 * (348588 + (1 : ℕ) * 51400); norm_num) rfl rfl
    · have hf : ∀ i, k i = none ∨ k i = some 1 := fun i => by
        have b0 := n0 i
        have b2 := a2 h i
        generalize k i = o at *
        match o with
        | none => exact Or.inl rfl
        | some 0 => exact absurd rfl b0
        | some 1 => exact Or.inr rfl
        | some 2 => exact absurd rfl b2
      exact private_mixed (t := p32b) h hf rfl rfl uB rfl u_A rfl (by decide +kernel) (by decide +kernel) p32b_ok
        (by show ((384 * 416788 : ℕ) : ℝ) = 384 * (348588 + (2 : ℕ) * 34100); norm_num) rfl rfl
  · have n0 := h3 (by norm_num)
    obtain ⟨a1, a2⟩ := k4 rfl
    have : cntP k = 0 ∨ cntP k = 1 := by omega
    rcases this with h | h
    · exact private_plain (t := p40) (none_of_zero h) rfl rfl u_A rfl rfl (by decide +kernel) p40_ok
        (by show ((384 * 396128 : ℕ) : ℝ) = 384 * 396128; norm_num) rfl rfl
    · obtain ⟨f, ⟨i, hi⟩, hf⟩ := one_kind h
      fin_cases f
      · exact absurd hi (n0 i)
      · exact private_mixed (t := p41b) h hf rfl rfl uB rfl u_A rfl (by decide +kernel) (by decide +kernel) p41b_ok
          (by show ((384 * 430228 : ℕ) : ℝ) = 384 * (396128 + (1 : ℕ) * 34100); norm_num) rfl rfl
      · exact absurd hi (a2 i)
  · exact private_plain (t := p50) (k5 rfl) rfl rfl u_A rfl rfl (by decide +kernel) p50_ok
      (by show ((384 * 443668 : ℕ) : ℝ) = 384 * 443668; norm_num) rfl rfl

/-! ### Centres -/

theorem inv1 : 1 / ratio 0 = 1 := by norm_num [ratio]
theorem uD : Up (fun x => 10 ^ 7 * |wave (1 / ratio 1) (x * hh 384)|) (tab 384 tD) := by
  have : 1 / ratio 1 = 1000 / 1037 := by norm_num [ratio]
  rw [this]; exact u_D
theorem uE : Up (fun x => 10 ^ 7 * |wave (1 / ratio 2) (x * hh 384)|) (tab 384 tE) := by
  have : 1 / ratio 2 = 1000 / 1055 := by norm_num [ratio]
  rw [this]; exact u_E
theorem uA' : Up (fun x => 10 ^ 7 * |wave (1 / ratio 0) (x * hh 384)|) (tab 384 tA) := by rw [inv1]; exact u_A

theorem all_of {m : ℕ} {s : Fin m → Bool} (h : cnt s = m) (i : Fin m) : s i = true := by
  have : (univ.filter fun i => s i = true) = univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact h)
  have h2 := Finset.mem_univ i
  rw [← this] at h2; exact (Finset.mem_filter.1 h2).2

theorem none_of {m : ℕ} {s : Fin m → Bool} (h : cnt s = 0) (i : Fin m) : s i = false := by
  by_contra hn
  exact (Finset.notMem_empty i) (Finset.card_eq_zero.1 h ▸ Finset.mem_filter.2 ⟨mem_univ i, by simpa using hn⟩)

section
variable {z m : ℕ} {t : Task} {s : Fin m → Bool} {f : Fin 3} {cap : ℝ}

/-- Private rays and centres. -/
theorem centre_mixed {q : ℕ} (hz1 : z ≤ 1) [NeZero m] (hq : cnt s = q) (hcen : t.cen = true) (hz : t.z = decide (z = 1))
    (h0 : Up (fun x => 10 ^ 7 * |wave 1 (x * hh 384)|) (t.sem.T 0)) (m0 : t.sem.mu 0 = 2)
    (h1 : Up (fun x => 10 ^ 7 * |wave (1 / ratio f) (x * hh 384)|) (t.sem.T 1)) (m1 : t.sem.mu 1 = 1)
    (hdec : ∀ b : Fin m → Bool, (∀ i j, i ≤ j → b j = true → b i = true) →
      (univ.filter fun i => b i = true).card = q → List.ofFn (fun i => if b i then 0 else 1) = t.cs)
    (hopt : ∀ o ∈ t.opts, okO (z + m) o = true) (hok : ∀ a, 0 ≤ a → a < 96 → t.OK a (a + 1))
    (hcap : (t.cap : ℝ) = 384 * cap + 554400 * (z + 2 * (m + q))) (hl : t.lim = 384) (he : t.ex = 9) :
    CentreBound z s (ratio f) cap := by
  have : Nonempty (Fin z ⊕ Fin m) := ⟨Sum.inr 0⟩
  refine centre_of_task hz1 hcen hz (c := fun i => if s i then 0 else 1) (fun i => ?_) (fun i => ?_) (patt hdec hq) hopt hok hl he ?_
  · cases s i
    exacts [h1, h0]
  · cases s i
    · show ((t.sem.mu 1 : ℕ) : ℝ) = _; rw [m1]; simp
    · show ((t.sem.mu 0 : ℕ) : ℝ) = _; rw [m0]; simp
  · rw [hcap, sum_if, hq]; ring

/-- One class; `w`: is it the centres? -/
theorem centre_plain' (hz1 : z ≤ 1) [Nonempty (Fin z ⊕ Fin m)] {w : Bool} (hs : ∀ i, s i = w) (hcen : t.cen = true) (hz : t.z = decide (z = 1))
    (h0 : m ≠ 0 → Up (fun x => 10 ^ 7 * |wave (if w then 1 else 1 / ratio f) (x * hh 384)|) (t.sem.T 0))
    (m0 : m ≠ 0 → t.sem.mu 0 = if w then 2 else 1) (hcs : List.ofFn (fun _ : Fin m => 0) = t.cs)
    (hopt : ∀ o ∈ t.opts, okO (z + m) o = true) (hok : ∀ a, 0 ≤ a → a < 96 → t.OK a (a + 1))
    (hcap : (t.cap : ℝ) = 384 * cap + 554400 * (z + 2 * (m * if w then 2 else 1))) (hl : t.lim = 384) (he : t.ex = 9) :
    CentreBound z s (ratio f) cap := by
  have ne : Fin m → m ≠ 0 := fun i h => by subst h; exact i.elim0
  refine centre_of_task hz1 hcen hz (c := fun _ => 0) (fun i => ?_) (fun i => ?_) (fun σ _ => hcs) hopt hok hl he ?_
  · rw [hs]; exact h0 (ne i)
  · rw [hs, m0 (ne i)]; cases w <;> simp
  · rw [hcap]; simp only [hs]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
end

theorem centre_empty (s : Fin 0 → Bool) (r : ℝ) : CentreBound 0 s r 6300 := by
  intro a b c _ α θ
  refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
  have : WLoss a b c ![0, α] (azi 0 θ) (rat 0 s r) = ∅ := by
    ext p; simp only [WLoss, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, i, -⟩; rcases i with i | i <;> exact i.elim0
  rw [this]
  have h := F2_le α
  simp [js]; linarith

theorem centreTable : CentreTable := by
  intro z m s hz h
  have hc : cnt s ≤ m := by
    unfold cnt; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  generalize hq : cnt s = q at *
  have hm : m ≤ 4 := by omega
  interval_cases z <;> interval_cases m
  -- no centre mate
  · obtain rfl : q = 0 := by omega
    exact centre_empty s _
  · have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl
    · exact centre_plain' (t := c010b) (f := 1) (w := false) hz (none_of hq) rfl rfl (fun _ => uD) (fun _ => rfl) rfl (by decide +kernel)
        c010b_ok (by show ((384 * 267500 + 554400 * 2 : ℕ) : ℝ) = 384 * 267500 + _; norm_num) rfl rfl
    · exact centre_plain' (t := c011) (f := 0) (w := true) hz (all_of hq) rfl rfl (fun _ => u_A) (fun _ => rfl) rfl (by decide +kernel)
        c011_ok (by show ((384 * 267500 + 554400 * 4 : ℕ) : ℝ) = 384 * 267500 + _; norm_num) rfl rfl
  · have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact centre_plain' (t := c020b) (f := 1) (w := false) hz (none_of hq) rfl rfl (fun _ => uD) (fun _ => rfl) rfl (by decide +kernel)
        c020b_ok (by show ((384 * 389000 + 554400 * 4 : ℕ) : ℝ) = 384 * 389000 + _; norm_num) rfl rfl
    · exact centre_mixed (t := c021c) (f := 2) hz hq rfl rfl u_A rfl uE rfl (by decide +kernel) (by decide +kernel)
        c021c_ok (by show ((384 * 410000 + 554400 * 6 : ℕ) : ℝ) = 384 * 410000 + _; norm_num) rfl rfl
    · exact centre_plain' (t := c022) (f := 0) (w := true) hz (all_of hq) rfl rfl (fun _ => u_A) (fun _ => rfl) rfl (by decide +kernel)
        c022_ok (by show ((384 * 528525 + 554400 * 8 : ℕ) : ℝ) = 384 * 528525 + _; norm_num) rfl rfl
  · have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl
    · exact centre_plain' (t := c030b) (f := 1) (w := false) hz (none_of hq) rfl rfl (fun _ => uD) (fun _ => rfl) rfl (by decide +kernel)
        c030b_ok (by show ((384 * 452500 + 554400 * 6 : ℕ) : ℝ) = 384 * 452500 + _; norm_num) rfl rfl
    · exact centre_mixed (t := c031) (f := 0) hz hq rfl rfl u_A rfl uA' rfl (by decide +kernel) (by decide +kernel)
        c031_ok (by show ((384 * 578000 + 554400 * 8 : ℕ) : ℝ) = 384 * 578000 + _; norm_num) rfl rfl
  · obtain rfl : q = 0 := by omega
    exact centre_plain' (t := c040) (f := 0) (w := false) hz (none_of hq) rfl rfl (fun _ => uA') (fun _ => rfl) rfl (by decide +kernel)
      c040_ok (by show ((384 * 648000 + 554400 * 8 : ℕ) : ℝ) = 384 * 648000 + _; norm_num) rfl rfl
  -- a centre mate
  · obtain rfl : q = 0 := by omega
    exact centre_plain' (t := c100) (f := 0) (w := false) hz (none_of hq) rfl rfl (fun h => absurd rfl h) (fun h => absurd rfl h) rfl (by decide +kernel)
      c100_ok (by show ((384 * 180124 + 554400 * 1 : ℕ) : ℝ) = 384 * 180124 + _; norm_num) rfl rfl
  · have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl
    · exact centre_plain' (t := c110b) (f := 1) (w := false) hz (none_of hq) rfl rfl (fun _ => uD) (fun _ => rfl) rfl (by decide +kernel)
        c110b_ok (by show ((384 * 371000 + 554400 * 3 : ℕ) : ℝ) = 384 * 371000 + _; norm_num) rfl rfl
    · exact centre_plain' (t := c111) (f := 0) (w := true) hz (all_of hq) rfl rfl (fun _ => u_A) (fun _ => rfl) rfl (by decide +kernel)
        c111_ok (by show ((384 * 396000 + 554400 * 5 : ℕ) : ℝ) = 384 * 396000 + _; norm_num) rfl rfl
  · have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl
    · exact centre_plain' (t := c120b) (f := 1) (w := false) hz (none_of hq) rfl rfl (fun _ => uD) (fun _ => rfl) rfl (by decide +kernel)
        c120b_ok (by show ((384 * 473000 + 554400 * 5 : ℕ) : ℝ) = 384 * 473000 + _; norm_num) rfl rfl
    · exact centre_mixed (t := c121) (f := 0) hz hq rfl rfl u_A rfl uA' rfl (by decide +kernel) (by decide +kernel)
        c121_ok (by show ((384 * 562500 + 554400 * 7 : ℕ) : ℝ) = 384 * 562500 + _; norm_num) rfl rfl
  · obtain rfl : q = 0 := by omega
    exact centre_plain' (t := c130) (f := 0) (w := false) hz (none_of hq) rfl rfl (fun _ => uA') (fun _ => rfl) rfl (by decide +kernel)
      c130_ok (by show ((384 * 618000 + 554400 * 7 : ℕ) : ℝ) = 384 * 618000 + _; norm_num) rfl rfl
  · omega

/-- **Section 4.** -/
theorem localEstimates : LocalEstimates := ⟨centreTable, privateTable⟩

end TurnsHarmonic
