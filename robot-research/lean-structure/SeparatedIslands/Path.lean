import SeparatedIslands.Distance
import SixPaths.Main

/-! # 038d, section 2: the directed path between two missed bases, and its turns -/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake TouchingIslands
open FrameRings (lineAngle SameLine IsAxes)
open Real (arccos arcsin sin cos tan arctan pi)

namespace SeparatedIslands
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {S S' : Set V} {F F' : Finset V}

section Graph
variable (h : Sys G T) (hS : SingleFailure G T S F) (hS' : SingleFailure G T S' F')
include h hS hS'

/-- Every alternating path of the library `SixPaths` for `A = S`, `B = S' \ S` goes from `F'` to `F` and is a `FailurePath`. -/
theorem failurePath_of {k : ℕ} {a b : ℕ → V} {B : ℕ → Finset V} (p : SixPaths.IsPath G (T : Set (Finset V)) S (S' \ S) k a b B) :
    FailurePath G T S S' F F' k a b B := by
  have hT : SixPaths.Cliques G (T : Set (Finset V)) := fun t ht => (h.tri t ht).isClique
  have hA : SixPaths.Independent G S := hS.one.indep
  have hB : SixPaths.Independent G (S' \ S) := fun u hu w hw => hS'.one.indep u hu.1 w hw.1
  have h3 : ∀ t ∈ (T : Set (Finset V)), 3 ≤ t.card := fun t ht => (h.tri t ht).card_eq.ge
  have an : ∀ i < k, a i ∉ S' := fun i hi m => hS'.one.indep _ m _ (p.inB i hi).1.1 (p.contact i hi)
  have pos := p.pos
  refine ⟨p.pos, ?_, ?_, p.base, fun i hi => ⟨(p.inA i hi).1, an i hi, (p.inA i hi).2⟩, fun i hi => ⟨(p.inB i hi).1.1, (p.inB i hi).1.2, (p.inB i hi).2⟩,
    p.contact, p.a_inj, p.b_inj, p.bases_ne hT hA, fun i hi => SixPaths.next_disjoint h.noRing hT h3 hA hB p hi⟩
  · by_contra hne
    obtain ⟨v, hv, hv'⟩ := hS'.met (p.base 0 (by omega)) hne
    have vS : v ∈ S := by by_contra n; exact p.first v hv ⟨hv', n⟩
    have : v ≠ a 0 := by rintro rfl; exact an 0 pos hv'
    exact hS.one.indep v vS _ (p.inA 0 pos).1 (h.adj (p.base 0 (by omega)) hv (p.inA 0 pos).2 this)
  · by_contra hne
    obtain ⟨v, hv, hv'⟩ := hS.met (p.base k le_rfl) hne
    exact p.last v hv hv'

/-- **The path exists**, for any two single failures with different missed bases. -/
theorem exists_failurePath (hne : F ≠ F') : ∃ k a b B, FailurePath G T S S' F F' k a b B := by
  have hA : SixPaths.Independent G S := hS.one.indep
  have hB : SixPaths.Independent G (S' \ S) := fun u hu w hw => hS'.one.indep u hu.1 w hw.1
  obtain ⟨k, a, b, B, p⟩ := SixPaths.exists_path (T := (T : Set (Finset V))) hA hB (fun t ht => by
    by_cases e : t = F
    · subst e
      obtain ⟨v, hv, hv'⟩ := hS'.met ht hne
      exact ⟨v, hv, .inr ⟨hv', hS.miss.2 v hv⟩⟩
    · obtain ⟨v, hv, hv'⟩ := hS.met ht e
      exact ⟨v, hv, .inl hv'⟩) (fun c _ ic => h.uncol c ic)
  exact ⟨k, a, b, B, failurePath_of h hS hS' p⟩

omit h hS hS' in
/-- With the same missed base there is no such path. -/
theorem no_path_same {k : ℕ} {a b : ℕ → V} {B : ℕ → Finset V} (p : FailurePath G T S S' F F' k a b B) : F ≠ F' := by
  intro e
  have := p.base_inj 0 (by omega) k le_rfl (by rw [p.first, p.last, e])
  have := p.pos
  omega

end Graph

namespace FailurePath
variable {k : ℕ} {a b : ℕ → V} {B : ℕ → Finset V} (p : FailurePath G T S S' F F' k a b B)
include p

/-- The two internal turns at the step `i`: `a i`, `a (i+1)` block `b i`, and `b i`, `b (i+1)` block `a (i+1)`. -/
lemma blocks (h : Sys G T) {i : ℕ} (hi : i + 1 < k) :
    (Blocks G S (b i) (a i) ∧ Blocks G S (b i) (a (i + 1))) ∧ Blocks G S' (a (i + 1)) (b i) ∧ Blocks G S' (a (i + 1)) (b (i + 1)) := by
  have a1 := p.a_mem (i + 1) hi
  have b1 := p.b_mem i (by omega)
  have ad : G.Adj (b i) (a (i + 1)) := h.adj (p.base (i + 1) hi.le) b1.2.2 a1.2.2 (fun e => b1.2.1 (e ▸ a1.1))
  exact ⟨⟨⟨(p.a_mem i (by omega)).1, (p.contact i (by omega)).symm⟩, a1.1, ad⟩, ⟨b1.1, ad.symm⟩, (p.b_mem (i + 1) hi).1, p.contact (i + 1) hi⟩

end FailurePath

section Space
variable {x : V → E} {k : ℕ} {a b : ℕ → V} {B : ℕ → Finset V}
variable (hU : RaySystem x T) (p : FailurePath (orthGraph x) T S S' F F' k a b B)
include hU p

/-- **All internal turns are small.** -/
theorem turns_le {δ : ℝ} (hf : Forced x S S' δ) (hd : δ ≤ pi / 4) {i : ℕ} (hi : i + 1 < k) :
    lineAngle (x (a i)) (x (a (i + 1))) ≤ maxTurn δ ∧ lineAngle (x (b i)) (x (b (i + 1))) ≤ maxTurn δ := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := p.blocks hU.sys hi
  exact ⟨le_maxTurn (FrameRings.lineAngle_nonneg _ _) (FrameRings.lineAngle_le _ _) hd (hf.1 _ (p.b_mem i (by omega)).1 _ _ h1 h2),
    le_maxTurn (FrameRings.lineAngle_nonneg _ _) (FrameRings.lineAngle_le _ _) hd (hf.2 _ (p.a_mem (i + 1) hi).1 _ _ h3 h4)⟩

/-- **Below d(45°) all internal turns are below 45 degrees.** -/
theorem turns_lt {δ : ℝ} (hf : Forced x S S' δ) (hd : δ < apart (pi / 4)) {i : ℕ} (hi : i + 1 < k) :
    lineAngle (x (a i)) (x (a (i + 1))) < pi / 4 ∧ lineAngle (x (b i)) (x (b (i + 1))) < pi / 4 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := p.blocks hU.sys hi
  have key : ∀ θ : ℝ, θ ≤ pi / 2 → apart θ < apart (pi / 4) → θ < pi / 4 := fun θ h1 h => by
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with e | l
    · rw [← e] at h; exact lt_irrefl _ h
    · exact lt_asymm h (apart_strict (by positivity) l h1)
  exact ⟨key _ (FrameRings.lineAngle_le _ _) ((hf.1 _ (p.b_mem i (by omega)).1 _ _ h1 h2).trans_lt hd),
    key _ (FrameRings.lineAngle_le _ _) ((hf.2 _ (p.a_mem (i + 1) hi).1 _ _ h3 h4).trans_lt hd)⟩

/-- **The number of steps**: the ends `a 0` and `b (k - 1)` at an angle `γ` satisfy `π/2 - γ ≤ (k - 1) α(δ)`. -/
theorem ends_le {δ : ℝ} (hf : Forced x S S' δ) (hd : δ ≤ pi / 4) :
    pi / 2 - lineAngle (x (a 0)) (x (b (k - 1))) ≤ (k - 1 : ℕ) * maxTurn δ := by
  have pos := p.pos
  have key : ∀ i < k, lineAngle (x (a 0)) (x (a i)) ≤ (i : ℕ) * maxTurn δ := by
    intro i
    induction i with
    | zero => intro _; rw [(SameLine.lineAngle (FrameRings.SameLine.refl _) (hU.rays.ne_zero _))]; simp
    | succ i ih =>
      intro hi
      have := FrameRings.lineAngle_triangle (x (a 0)) (x (a i)) (x (a (i + 1)))
      have := ih (by omega)
      have := (turns_le hU p hf hd hi).1
      push_cast; linarith
  have h1 := key (k - 1) (by omega)
  have h2 := FrameRings.lineAngle_orth (p.contact (k - 1) (by omega)).2
  have h3 := FrameRings.lineAngle_triangle (x (a (k - 1))) (x (a 0)) (x (b (k - 1)))
  rw [FrameRings.lineAngle_comm (x (a (k - 1))) (x (a 0)), h2] at h3
  linarith

/-- **At distance 0 the path is direct.** -/
theorem direct (hf : Forced x S S' 0) : k = 1 := by
  by_contra hn
  have pos := p.pos
  have h := (turns_le hU p hf (by positivity) (show 0 + 1 < k by omega)).1
  have m : maxTurn 0 = 0 := by rw [maxTurn]; simp
  rw [m] at h
  have c := cos_lineAngle hU (a 0) (a (0 + 1))
  rw [le_antisymm h (FrameRings.lineAngle_nonneg _ _), Real.cos_zero] at c
  have := p.a_inj 0 pos (0 + 1) (by omega) (hU.eq_of (v := a 0) (w := a (0 + 1)) (by rw [← sq_abs, ← c]; norm_num))
  omega

end Space
end SeparatedIslands
