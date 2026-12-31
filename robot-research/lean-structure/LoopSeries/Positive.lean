import LoopSeries.Exact

/-!
# When the partition function is positive, and when it is zero
-/

open Finset

namespace LoopSeries

variable {V ι : Type} [Fintype V] [Fintype ι]

section laws

variable {M : Family V ι} {p : V → ℝ}

omit [Fintype V] [Fintype ι] in
theorem law_none_nonneg (h : M.Admissible p) (F : ι) : 0 ≤ law M p F none := by
  by_cases hF : M.basis F
  · simp [law, h.sum_basis F hF]
  · have := h.sum_other F hF; simp only [law]; linarith

omit [Fintype V] [Fintype ι] in
theorem law_none_ne_zero (h : M.Admissible p) (F : ι) : law M p F none ≠ 0 ↔ ¬M.basis F := by
  constructor
  · intro h0 hF; exact h0 (by simp [law, h.sum_basis F hF])
  · intro hF; have := h.sum_other F hF; simp only [law]; linarith

omit [Fintype V] [Fintype ι] in
theorem law_nonneg (h : M.Admissible p) (F : ι) (o : Option V) : 0 ≤ law M p F o := by
  cases o with
  | none => exact law_none_nonneg h F
  | some v => simp only [law]; split_ifs; exacts [h.nonneg v, le_rfl]

omit [Fintype ι] in
theorem law_sum (M : Family V ι) (p : V → ℝ) (F : ι) : ∑ o, law M p F o = 1 := by
  classical
  rw [Fintype.sum_option]
  simp only [law]
  rw [sum_ite_mem, univ_inter]; ring

omit [Fintype V] [Fintype ι] in
theorem glue_nonneg (h : M.Admissible p) (S : Finset ι) (x : V) (ω : ι → Option V) : 0 ≤ glue M p S x ω := by
  have := h.nonneg x
  have := sub_pos.2 (h.lt_one x)
  unfold glue; split_ifs <;> positivity

theorem mean_nonneg (h : M.Admissible p) {f : (ι → Option V) → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ mean M p f :=
  sum_nonneg fun ω _ => mul_nonneg (prod_nonneg fun F _ => law_nonneg h F _) (hf ω)

theorem Z_nonneg (h : M.Admissible p) (S : Finset ι) (U : Finset V) : 0 ≤ Z M p S U :=
  mean_nonneg h fun ω => prod_nonneg fun x _ => glue_nonneg h S x ω

omit [Fintype V] [Fintype ι] in
/-- If the factor of `x` is not zero, the bits of `x` agree. -/
theorem agree_of_glue {S : Finset ι} {x : V} {ω : ι → Option V} (h : glue M p S x ω ≠ 0) {F G : ι} (hF : F ∈ sitesAt M S x)
    (hG : G ∈ sitesAt M S x) (e : ω F = some x) : ω G = some x := by
  unfold glue at h
  split_ifs at h with h1 h2
  · exact h1 G hG
  · exact absurd e (h2 F hF)
  · exact absurd rfl h

/-- An outcome of positive probability in which the rays of `U` are glued, and all other rays except `a` have probability zero.  Then the
selected rays other than `a` are selected at each of their sites. -/
structure Good (M : Family V ι) (p : V → ℝ) (A : Set V) (ω : ι → Option V) : Prop where
  mem : ∀ F v, ω F = some v → v ∈ M.rays F
  none : ∀ F, ω F = none → ¬M.basis F
  pos : ∀ F v, ω F = some v → p v ≠ 0
  same : ∀ v, v ∉ A → ∀ F G, ω F = some v → v ∈ M.rays G → ω G = some v

theorem good_of_ne_zero (h : M.Admissible p) {A : Set V} {U : Finset V} (hU : ∀ v, v ∉ U → v ∈ A ∨ p v = 0) {ω : ι → Option V}
    (h1 : (∏ F, law M p F (ω F)) ≠ 0) (h2 : (∏ x ∈ U, glue M p univ x ω) ≠ 0) : Good M p A ω := by
  have hl : ∀ F, law M p F (ω F) ≠ 0 := fun F => prod_ne_zero_iff.1 h1 F (mem_univ F)
  have hm : ∀ F v, ω F = some v → v ∈ M.rays F ∧ p v ≠ 0 := by
    intro F v e
    have := hl F
    rw [e] at this
    simp only [law] at this
    split_ifs at this with hv
    · exact ⟨hv, this⟩
    · exact absurd rfl this
  refine ⟨fun F v e => (hm F v e).1, fun F e => ?_, fun F v e => (hm F v e).2, fun v hv F G e hG => ?_⟩
  · have := hl F; rw [e] at this; exact (law_none_ne_zero h F).1 this
  · by_cases hvU : v ∈ U
    · exact agree_of_glue (prod_ne_zero_iff.1 h2 v hvU) (mem_sitesAt.2 ⟨mem_univ F, (hm F v e).1⟩) (mem_sitesAt.2 ⟨mem_univ G, hG⟩) e
    · rcases hU v hvU with h' | h'
      · exact absurd h' hv
      · exact absurd h' (hm F v e).2

/-- The rays outside `A` selected somewhere. -/
def chosen (A : Set V) (ω : ι → Option V) : Set V := {v | v ∉ A ∧ ∃ F, ω F = some v}

omit [Fintype V] [Fintype ι] in
theorem Good.one {A : Set V} {ω : ι → Option V} (g : Good M p A ω) :
    ∀ F, ∀ v ∈ M.rays F, ∀ w ∈ M.rays F, v ∈ chosen A ω → w ∈ chosen A ω → v = w := by
  rintro F v hv w hw ⟨ha, G, hG⟩ ⟨hb, H, hH⟩
  have h1 := g.same v ha G F hG hv
  have h2 := g.same w hb H F hH hw
  rw [h1] at h2
  exact Option.some.inj h2

omit [Fintype V] [Fintype ι] in
theorem Good.hit {A : Set V} {ω : ι → Option V} (g : Good M p A ω) {F : ι} (hF : M.basis F) (hA : ∀ a ∈ A, ω F ≠ some a) :
    ∃ v ∈ M.rays F, v ∈ chosen A ω := by
  cases e : ω F with
  | none => exact absurd hF (g.none F e)
  | some v => exact ⟨v, g.mem F v e, fun hv => hA v hv e, F, e⟩

/-- **A selection gives a positive partition function**: `c` has at most one ray at each site, and every basis has a ray of `c` or a ray of
`A`; the rays of `A` are not glued. -/
theorem Z_pos (h : M.Admissible p) {A c : Set V} {U : Finset V} (S : Finset ι)
    (one : ∀ F, ∀ v ∈ M.rays F, ∀ w ∈ M.rays F, v ∈ c → w ∈ c → v = w)
    (hit : ∀ F, M.basis F → (∃ v ∈ M.rays F, v ∈ c) ∨ ∃ a ∈ M.rays F, a ∈ A)
    (pc : ∀ v ∈ c, 0 < p v) (pA : ∀ v ∈ A, 0 < p v) (hU : ∀ x ∈ U, 0 < p x ∧ x ∉ A) : 0 < Z M p S U := by
  classical
  let ω : ι → Option V := fun F =>
    if hc : ∃ v ∈ M.rays F, v ∈ c then some hc.choose
    else if ha : M.basis F ∧ ∃ a ∈ M.rays F, a ∈ A then some ha.2.choose else none
  have key : ∀ F x, x ∈ M.rays F → x ∉ A → (ω F = some x ↔ x ∈ c) := by
    intro F x hx hA
    simp only [ω]
    split_ifs with hc ha
    · constructor
      · intro e; rw [← Option.some.inj e]; exact hc.choose_spec.2
      · intro hxc; exact congrArg some (one F _ hc.choose_spec.1 x hx hc.choose_spec.2 hxc)
    · constructor
      · intro e; exact absurd (Option.some.inj e ▸ ha.2.choose_spec.2) hA
      · intro hxc; exact absurd ⟨x, hx, hxc⟩ hc
    · exact ⟨fun e => by simp at e, fun hxc => absurd ⟨x, hx, hxc⟩ hc⟩
  have hl : ∀ F, 0 < law M p F (ω F) := by
    intro F
    simp only [ω]
    split_ifs with hc ha
    · simp only [law, if_pos hc.choose_spec.1]; exact pc _ hc.choose_spec.2
    · simp only [law, if_pos ha.2.choose_spec.1]; exact pA _ ha.2.choose_spec.2
    · refine lt_of_le_of_ne (law_none_nonneg h F) (Ne.symm ((law_none_ne_zero h F).2 fun hF => ?_))
      rcases hit F hF with h1 | h1
      · exact hc h1
      · exact ha ⟨hF, h1⟩
  have hg : ∀ x ∈ U, 0 < glue M p S x ω := by
    intro x hx
    obtain ⟨hp, hA⟩ := hU x hx
    have := sub_pos.2 (h.lt_one x)
    unfold glue
    by_cases hxc : x ∈ c
    · rw [if_pos fun F hF => (key F x (mem_sitesAt.1 hF).2 hA).2 hxc]; positivity
    · by_cases he : ∀ F ∈ sitesAt M S x, ω F = some x
      · rw [if_pos he]; positivity
      · rw [if_neg he, if_pos fun F hF e => hxc ((key F x (mem_sitesAt.1 hF).2 hA).1 e)]; positivity
  unfold Z mean
  refine sum_pos' (fun ω' _ => mul_nonneg (prod_nonneg fun F _ => law_nonneg h F _) (prod_nonneg fun x _ => glue_nonneg h S x ω')) ⟨ω, mem_univ _, ?_⟩
  exact mul_pos (prod_pos fun F _ => hl F) (prod_pos hg)

/-- **083, section 1**: `Z(X) = 0` exactly when there is no colouring. -/
theorem Z_eq_zero_iff (h : M.Admissible p) (h0 : ∀ v, 0 < p v) : Z M p univ univ = 0 ↔ ¬∃ c, M.IsColouring c := by
  constructor
  · rintro hz ⟨c, one, hit⟩
    refine absurd hz (ne_of_gt (Z_pos (A := ∅) h univ one (fun F hF => Or.inl (hit F hF)) (fun v _ => h0 v) (by simp) fun x _ => ⟨h0 x, by simp⟩))
  · intro hc
    unfold Z mean
    refine sum_eq_zero fun ω _ => ?_
    by_contra hne
    have g : Good M p ∅ ω := good_of_ne_zero h (U := univ) (by simp) (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)
    exact hc ⟨chosen ∅ ω, g.one, fun F hF => g.hit hF (by simp)⟩

/-- **083, section 3**: if the family without the ray `a` has a colouring, then `Z(U) > 0` for every `U` without `a`. -/
theorem Z_pos_of_without (h : M.Admissible p) (h0 : ∀ v, 0 < p v) {a : V} {c : Set V} (hc : M.IsColouringWithout a c) (S : Finset ι)
    {U : Finset V} (hU : a ∉ U) : 0 < Z M p S U := by
  refine Z_pos (A := {a}) (c := c) h S hc.2.1 (fun F hF => ?_) (fun v _ => h0 v) (fun v _ => h0 v) fun x hx => ⟨h0 x, fun e => hU (e ▸ hx)⟩
  by_cases ha : a ∈ M.rays F
  · exact Or.inr ⟨a, ha, rfl⟩
  · exact Or.inl (hc.2.2 F hF ha)

end laws

end LoopSeries
