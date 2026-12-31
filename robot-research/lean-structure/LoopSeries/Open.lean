import LoopSeries.Loops

/-!
# Opening one ray: the local identity of 083b
-/

open Finset

namespace LoopSeries

variable {V ι : Type} [Fintype V] [Fintype ι] {M : Family V ι} {p : V → ℝ}

open Classical in
/-- Choosing the outcome of one site again does not change a mean. -/
theorem mean_resample (M : Family V ι) (p : V → ℝ) (G : ι) (f : (ι → Option V) → ℝ) :
    mean M p f = mean M p fun ω => ∑ o, law M p G o * f (Function.update ω G o) := by
  have key : ∀ (ω : ι → Option V) (o : Option V), (∏ F, law M p F (ω F)) * law M p G o
      = (∏ F, law M p F (Function.update ω G o F)) * law M p G (ω G) := by
    intro ω o
    rw [← mul_prod_erase univ _ (mem_univ G), ← mul_prod_erase univ (fun F => law M p F (Function.update ω G o F)) (mem_univ G)]
    have e : ∏ F ∈ univ.erase G, law M p F (Function.update ω G o F) = ∏ F ∈ univ.erase G, law M p F (ω F) :=
      prod_congr rfl fun F hF => by rw [Function.update_of_ne (ne_of_mem_erase hF)]
    rw [e]
    simp only [Function.update_self]; ring
  unfold mean
  simp_rw [mul_sum]
  rw [← sum_product']
  have h1 : ∑ ω, (∏ F, law M p F (ω F)) * f ω
      = ∑ z ∈ (univ : Finset (ι → Option V)) ×ˢ (univ : Finset (Option V)), (∏ F, law M p F (z.1 F)) * f z.1 * law M p G z.2 := by
    rw [sum_product]
    refine sum_congr rfl fun ω _ => ?_
    simp only
    rw [← mul_sum, law_sum, mul_one]
  rw [h1]
  refine sum_nbij' (fun z => (Function.update z.1 G z.2, z.1 G)) (fun z => (Function.update z.1 G z.2, z.1 G)) (by simp) (by simp)
    (by simp) (by simp) ?_
  rintro ⟨ω, o⟩ _
  simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
  linear_combination f ω * key ω o

theorem mean_congr {f g : (ι → Option V) → ℝ} (h : ∀ ω, (∏ F, law M p F (ω F)) ≠ 0 → f ω = g ω) : mean M p f = mean M p g := by
  classical
  unfold mean
  refine sum_congr rfl fun ω _ => ?_
  by_cases h0 : (∏ F, law M p F (ω F)) = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [h ω h0]

theorem mean_mul (c : ℝ) (f : (ι → Option V) → ℝ) : mean M p (fun ω => c * f ω) = c * mean M p f := by
  classical
  unfold mean; rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring

theorem mean_sub (f g : (ι → Option V) → ℝ) : mean M p (fun ω => f ω - g ω) = mean M p f - mean M p g := by
  classical
  unfold mean; rw [← sum_sub_distrib]; exact sum_congr rfl fun ω _ => by ring

theorem mean_sum {α : Type} (s : Finset α) (f : α → (ι → Option V) → ℝ) : mean M p (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, mean M p (f i) := by
  classical
  unfold mean; simp_rw [mul_sum]; exact sum_comm

open Classical in
/-- **083b (2)**: the coefficient at an open ray, divided by `Z(U - a)`, is the mean of the product of the centred bits of `a`. -/
theorem coefficient_ratio (U : Finset V) (h0 : ∀ x ∈ U, p x ≠ 0) (h1 : ∀ x ∈ U, p x ≠ 1) {a : V} (ha : a ∈ U) (J : Finset ι)
    (hJ : ∀ F ∈ J, a ∈ M.rays F) :
    coefficient M p U a J / Z M p univ (U.erase a) = openMean M p U a fun ω => ∏ F ∈ J, (bit ω a F - p a) / p a := by
  rw [coefficient_eq M p U h0 h1 ha J hJ]; rfl

omit [Fintype V] [Fintype ι] in
open Classical in
theorem glue_update {S : Finset ι} {x : V} (ω : ι → Option V) (G : ι) {o o' : Option V} (h : o = some x ↔ o' = some x) :
    glue M p S x (Function.update ω G o) = glue M p S x (Function.update ω G o') := by
  have : ∀ F, Function.update ω G o F = some x ↔ Function.update ω G o' F = some x := by
    intro F
    by_cases hF : F = G
    · subst hF; simpa using h
    · rw [Function.update_of_ne hF, Function.update_of_ne hF]
  unfold glue
  simp only [this, ne_eq]

open Classical in
/-- **083b (3)**: the coefficient of a single extra pair `{a, y}` at `a`, before normalisation. -/
theorem pair_mean (h : M.Admissible p) {U : Finset V} (hU : ∀ v, v ∈ U ↔ 0 < p v) {a y : V} (ha : a ∈ U) {G : ι}
    (hG : M.ExtraPair a y G) :
    mean M p (fun ω => (∏ x ∈ U.erase a, glue M p univ x ω) * cbit p ω a G)
      = (p y * Z M p univ (U.erase a)
          - mean M p fun ω => (∏ x ∈ U.erase a, glue M p univ x ω) * if ∃ F, ω F = some y then 1 else 0) / (1 - p y) := by
  obtain ⟨hay, -, hr⟩ := hG
  have pa : p a ≠ 0 := ((hU a).1 ha).ne'
  have py : 1 - p y ≠ 0 := (sub_pos.2 (h.lt_one y)).ne'
  set H : (ι → Option V) → ℝ := fun ω => ∏ x ∈ U.erase a, glue M p univ x ω
  -- `y` selected somewhere = selected at `G`
  have e1 : mean M p (fun ω => H ω * if ∃ F, ω F = some y then 1 else 0) = mean M p fun ω => H ω * bit ω y G := by
    refine mean_congr fun ω hω => ?_
    by_cases hH : H ω = 0
    · rw [hH, zero_mul, zero_mul]
    have g : Good M p {a} ω := good_of_ne_zero h (U := U.erase a) (fun v hv => ?_) hω hH
    · congr 1
      unfold bit
      refine if_congr ⟨?_, fun e => ⟨G, e⟩⟩ rfl rfl
      rintro ⟨F, hF⟩
      exact g.same y (fun e => hay e.symm) F G hF ((hr y).2 (Or.inr rfl))
    · by_cases hva : v = a
      · exact Or.inl hva
      · exact Or.inr (le_antisymm (not_lt.1 fun hp => hv (mem_erase.2 ⟨hva, (hU v).2 hp⟩)) (h.nonneg v))
  have e2 : (p y * Z M p univ (U.erase a) - mean M p fun ω => H ω * bit ω y G) / (1 - p y)
      = mean M p fun ω => (1 - p y)⁻¹ * (p y * H ω - H ω * bit ω y G) := by
    rw [mean_mul, mean_sub, mean_mul, div_eq_inv_mul]; rfl
  rw [e1, e2, mean_resample M p G, mean_resample M p G (fun ω => (1 - p y)⁻¹ * (p y * H ω - H ω * bit ω y G))]
  congr 1
  funext ω
  have rG : M.rays G = {a, y} := by ext v; rw [hr]; simp
  have red : ∀ f : Option V → ℝ, ∑ o, law M p G o * f o = (1 - (p a + p y)) * f none + (p a * f (some a) + p y * f (some y)) := by
    intro f
    rw [Fintype.sum_option, ← sum_subset (subset_univ {a, y}), sum_pair hay]
    · simp only [law, rG, sum_pair hay]; simp
    · intro v _ hv; simp only [law, rG, if_neg hv, zero_mul]
  rw [red, red]
  have Hn : H (Function.update ω G none) = H (Function.update ω G (some a)) := by
    refine prod_congr rfl fun x hx => glue_update ω G ⟨fun e => by simp at e, fun e => ?_⟩
    exact absurd (Option.some.inj e).symm (ne_of_mem_erase hx)
  have b1 : bit (Function.update ω G none) a G = 0 := by simp [bit]
  have b2 : bit (Function.update ω G (some a)) a G = 1 := by simp [bit]
  have b3 : bit (Function.update ω G (some y)) a G = 0 := by simp [bit, hay.symm]
  have b4 : bit (Function.update ω G none) y G = 0 := by simp [bit]
  have b5 : bit (Function.update ω G (some a)) y G = 0 := by simp [bit, hay]
  have b6 : bit (Function.update ω G (some y)) y G = 1 := by simp [bit]
  simp only [cbit, b1, b2, b3, b4, b5, b6]
  simp only [H] at Hn ⊢
  rw [Hn]
  field_simp; ring

open Classical in
/-- **083b (3)**, normalised. -/
theorem pair_coefficient (h : M.Admissible p) {U : Finset V} (hU : ∀ v, v ∈ U ↔ 0 < p v) {a y : V} (ha : a ∈ U) {G : ι}
    (hG : M.ExtraPair a y G) (hZ : Z M p univ (U.erase a) ≠ 0) :
    coefficient M p U a {G} / Z M p univ (U.erase a) = (p y - openProb M p U a y) / (1 - p y) := by
  have py : 1 - p y ≠ 0 := (sub_pos.2 (h.lt_one y)).ne'
  rw [coefficient_eq M p U (fun x hx => ((hU x).1 hx).ne') (fun x _ => (h.lt_one x).ne) ha _
    (fun F hF => by rw [mem_singleton.1 hF]; exact (hG.2.2 a).2 (Or.inl rfl))]
  simp only [prod_singleton]
  rw [pair_mean h hU ha hG]
  unfold openProb openMean
  field_simp

/-- After the deletion of a private ray `a` of an uncolourable family, its basis is missed: the open copy of `a` is selected there. -/
theorem private_missed (hM : ¬∃ c, M.IsColouring c) {a : V} {F : ι} (hF : M.Private a F) {ω : ι → Option V} (g : Good M p {a} ω) :
    ω F = some a := by
  by_contra hne
  refine hM ⟨chosen {a} ω, g.one, fun G hG => g.hit hG fun b hb e => ?_⟩
  rw [Set.mem_singleton_iff.1 hb] at e
  rw [hF.2.2 G hG (g.mem G a e)] at e
  exact hne e

omit [Fintype ι] in
theorem erase_support (h : M.Admissible p) {U : Finset V} (hU : ∀ v, v ∈ U ↔ 0 < p v) (a : V) [DecidableEq V] :
    ∀ v, v ∉ U.erase a → v ∈ ({a} : Set V) ∨ p v = 0 := by
  intro v hv
  by_cases hva : v = a
  · exact Or.inl hva
  · exact Or.inr (le_antisymm (not_lt.1 fun hp => hv (mem_erase.2 ⟨hva, (hU v).2 hp⟩)) (h.nonneg v))

open Classical in
/-- **083b (1), the local identity**, for a private ray `a` with basis `F` and an extra pair `{a, y}`.  `U` is the set of rays with positive
probability; in the text that is every ray. -/
theorem local_identity (h : M.Admissible p) {U : Finset V} (hU : ∀ v, v ∈ U ↔ 0 < p v) (hM : ¬∃ c, M.IsColouring c) {a y : V}
    (ha : a ∈ U) {F G : ι} (hF : M.Private a F) (hG : M.ExtraPair a y G) (hZ : Z M p univ (U.erase a) ≠ 0) :
    sumAt M p U a {F, G} / Z M p univ (U.erase a) = (p y - openProb M p U a y) / (1 - p y) := by
  have hFG : F ≠ G := fun e => hG.2.1 (e ▸ hF.2.1)
  have aG : a ∈ M.rays G := (hG.2.2 a).2 (Or.inl rfl)
  have pa : p a ≠ 0 := ((hU a).1 ha).ne'
  have pa' : 1 - p a ≠ 0 := (sub_pos.2 (h.lt_one a)).ne'
  rw [← pair_coefficient h hU ha hG hZ, sumAt_eq, card_pair hFG, (rayFactor_values (h.lt_one a).ne).2.2.1]
  congr 1
  have h0 : ∀ x ∈ U, p x ≠ 0 := fun x hx => ((hU x).1 hx).ne'
  have h1 : ∀ x ∈ U, p x ≠ 1 := fun x _ => (h.lt_one x).ne
  rw [coefficient_eq M p U h0 h1 ha _ (by simp [hF.1, aG]), coefficient_eq M p U h0 h1 ha _ (by simp [aG]), ← mean_mul]
  refine mean_congr fun ω hω => ?_
  by_cases hH : (∏ x ∈ U.erase a, glue M p univ x ω) = 0
  · rw [hH]; ring
  have := private_missed hM hF (good_of_ne_zero h (erase_support h hU a) hω hH)
  rw [prod_pair hFG, prod_singleton]
  have hc : cbit p ω a F = (1 - p a) / p a := by simp [cbit, bit, this]
  rw [hc]; field_simp

end LoopSeries
