import SphericalMixtures.Nine
import SphericalMixtures.Table
import SphericalMixtures.Sharp

/-! # Main theorems of 084 and 084b

`ListComplete` (an enumeration of graphs) and `ThreeColours16` (the search of 073) are the only hypotheses; `coupling`, `nineCrossings`, `defectZero` use neither. -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares Finset
open SevenAndThree (RealRays NoSquare)

namespace SphericalMixtures

theorem largest_seven (lc : ListComplete) : Largest 7 1 := ⟨guaranteed_seven lc, fun _ h =>
  (h (Fin 0) (fun i => i.elim0) ⟨fun i => i.elim0, fun i => i.elim0⟩ (fun i => i.elim0) (by simp)).2.1⟩

theorem largest_nine (lc : ListComplete) (n : ℕ) (hn : n = 8 ∨ n = 9) : Largest n (1 / (3 * √5 - 5)) :=
  ⟨(guaranteed_nine lc).mono (by omega), fun _ h => eight_sharp (h _ _ eight_rays eight_covered (by rw [Fintype.card_fin]; omega))⟩

theorem largest_ten (lc : ListComplete) : Largest 10 (1 / 2) := ⟨guaranteed_ten lc, fun _ h => ten_sharp (h _ _ ten_rays ten_covered (by rw [Fintype.card_fin]))⟩

theorem largest_sixteen (tc : ThreeColours16) (n : ℕ) (h1 : 11 ≤ n) (h2 : n ≤ 16) : Largest n 0 :=
  ⟨(guaranteed_sixteen tc).mono h2, fun _ h => eleven_sharp (h _ _ eleven_rays eleven_covered (by rw [Fintype.card_fin]; exact h1))⟩

/-- **The table of 084.** -/
theorem table (lc : ListComplete) (tc : ThreeColours16) : Table := ⟨largest_seven lc, largest_nine lc, largest_ten lc, largest_sixteen tc⟩

section
variable {V ι : Type} [Fintype V] {x : V → E} {piece : V → ι}

omit [Fintype V] in
theorem part_rays (hx : RealRays x) (i : ι) : RealRays (part x piece i) := ⟨fun _ => hx.1 _, fun _ _ h => hx.2 _ _ fun e => h (Subtype.ext e)⟩

omit [Fintype V] in
/-- If the family is covered and all bases are inside pieces, each piece is covered. -/
theorem part_covered (cov : Covered (orthGraph x)) (hb : BasesInside x piece) (i : ι) : Covered (orthGraph (part x piece i)) := by
  classical
  rintro ⟨v, rfl⟩
  obtain ⟨t, ht, hv⟩ := cov v
  obtain ⟨i, hi⟩ := hb t ht
  obtain rfl := hi v hv
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  refine ⟨{⟨a, hi a (by simp)⟩, ⟨b, hi b (by simp)⟩, ⟨c, hi c (by simp)⟩}, SimpleGraph.is3Clique_iff.2 ⟨_, _, _, (part_adj _ _).2 h1, (part_adj _ _).2 h2, (part_adj _ _).2 h3, rfl⟩, ?_⟩
  simpa [Subtype.ext_iff] using hv

open Classical in
/-- A guaranteed constant works on the pieces. -/
theorem piece_works {n : ℕ} {r : ℝ} (g : Guaranteed n r) (hx : RealRays x) (cov : Covered (orthGraph x)) (hb : BasesInside x piece) {i : ι} (h : size piece i ≤ n) :
    PieceWorks x piece i r := g _ _ (part_rays hx i) (part_covered cov hb i) h

/-- If some constant works, the uniform point is attainable. -/
theorem uniform_of_works (hx : RealRays x) {s : ℝ} (w : Works x s) : Mixture (orthGraph x) fun _ => 1 / 3 := by
  obtain ⟨u, hu⟩ : ∃ u : E, ‖u‖ = 1 := exists_norm_eq E zero_le_one
  obtain ⟨B, -⟩ := exists_axes hu
  choose μ hμ using fun j : Fin 3 => w.2.2 (B j) (B.orthonormal.ne_zero j)
  have key := Mix.average (w := fun _ : Fin 3 => (1 / 3 : ℝ)) (fun _ => by norm_num) (by simp) hμ
  have e : (fun v => ∑ a : Fin 3, 1 / 3 * noisy x s (B a) v) = fun _ => 1 / 3 := by ext v; exact average_axes B (hx.1 v) _
  rw [e] at key; exact ⟨_, key⟩

open Classical in
theorem piece_zero (hx : RealRays x) {i : ι} {s : ℝ} (hs : 0 < s) (w : PieceWorks x piece i s) : PieceUniform x piece i ∧ pieceDefect x piece i = 0 := by
  have u := uniform_of_works (part_rays hx i) w
  exact ⟨u, (defectZero _ _ (part_rays hx i) u).2 ⟨s, hs, w⟩⟩

end

/-- One constant for all pieces. -/
theorem crossings_bound {n : ℕ} {r : ℝ} (g : Guaranteed n r) {V ι : Type} [Fintype V] [Fintype ι] {x : V → E} {piece : V → ι} (hx : RealRays x) (cov : Covered (orthGraph x))
    (hb : BasesInside x piece) (hu : Uncolourable x) (hn : ∀ i, size piece i ≤ n) :
    45 ≤ ((crossings x piece).card : ℝ) * (5 - 2 * r ^ 2) ∧ (0 < r → 45 < ((crossings x piece).card : ℝ) * (5 - 2 * r ^ 2)) := by
  have c := coupling V ι x piece (fun _ => r) hx hb hu fun i => piece_works g hx cov hb (hn i)
  have e : ∀ e : Sym2 V, pairProduct piece (fun _ => r) e = r ^ 2 := fun e => by induction e with | _ v w => exact (sq r).symm
  simp only [e, sum_const, nsmul_eq_mul] at c
  refine ⟨c.1, fun h => c.2 ?_⟩
  obtain ⟨k, hk⟩ : (crossings x piece).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h0
    have := c.1; rw [h0] at this; norm_num at this
  exact ⟨k, hk, by positivity⟩

theorem needs_seven (g : Guaranteed 7 1) : Needs 7 16 := fun V ι _ _ x piece hx cov hb hu hn => by
  have := (crossings_bound g hx cov hb hu hn).2 one_pos
  by_contra hq
  have h : ((crossings x piece).card : ℝ) ≤ 15 := by exact_mod_cast Nat.lt_succ_iff.1 (not_le.1 hq)
  linarith

/-- With a constant of at least 1/2, ten crossings are not enough; at exactly 1/2 this is the strict case. -/
theorem needs_eleven {n : ℕ} {r : ℝ} (hr : 1 / 2 ≤ r) (g : Guaranteed n r) : Needs n 11 := fun V ι _ _ x piece hx cov hb hu hn => by
  have := (crossings_bound g hx cov hb hu hn).2 (by linarith)
  by_contra hq
  have h : ((crossings x piece).card : ℝ) ≤ 10 := by exact_mod_cast Nat.lt_succ_iff.1 (not_le.1 hq)
  have h0 : (0 : ℝ) ≤ ((crossings x piece).card : ℝ) := Nat.cast_nonneg _
  have h2 : 5 - 2 * r ^ 2 ≤ 9 / 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left h2 h0
  linarith

theorem needs_nine (g : Guaranteed 16 0) : Needs 16 9 := fun V ι _ _ x piece hx cov hb hu hn => by
  have := (crossings_bound g hx cov hb hu hn).1
  by_contra hq
  have h : ((crossings x piece).card : ℝ) ≤ 8 := by exact_mod_cast Nat.lt_succ_iff.1 (not_le.1 hq)
  linarith

/-- **The table of 084b.** -/
theorem pieceTable (lc : ListComplete) (tc : ThreeColours16) : PieceTable :=
  ⟨needs_seven (guaranteed_seven lc), needs_eleven half_lt.le (guaranteed_nine lc), needs_eleven le_rfl (guaranteed_ten lc), needs_nine (guaranteed_sixteen tc)⟩

theorem oppositeTen (lc : ListComplete) : OppositeTen := by
  intro V _ x side hx cov hb hu h1 h10 hq
  obtain ⟨u0, d0⟩ := piece_zero hx (by norm_num) (piece_works (guaranteed_ten lc) hx cov hb h10)
  have := nineCrossings V x side hx hb hu (fun i => by fin_cases i; exacts [u0, h1]) hq
  rwa [d0, zero_add] at this

end SphericalMixtures
