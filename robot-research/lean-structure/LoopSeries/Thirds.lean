import LoopSeries.Open

/-!
# Uniform thirds, and reading the probability of any ray (083 (2); 083b, end of section 1)
-/

open Finset

namespace LoopSeries

variable {V ι : Type} [Fintype V] [Fintype ι] {M : Family V ι}

open Classical in
/-- The outcome that belongs to a set `c` of rays. -/
noncomputable def outcome (M : Family V ι) (c : Finset V) (F : ι) : Option V := if h : ∃ v ∈ M.rays F, v ∈ c then some h.choose else none

omit [Fintype V] [Fintype ι] in
theorem outcome_iff {c : Finset V} (hc : M.IsColouring (c : Set V)) {F : ι} {v : V} : outcome M c F = some v ↔ v ∈ M.rays F ∧ v ∈ c := by
  unfold outcome
  split_ifs with h
  · constructor
    · intro e; rw [← Option.some.inj e]; exact h.choose_spec
    · rintro ⟨h1, h2⟩; exact congrArg some (hc.1 F _ h.choose_spec.1 v h1 h.choose_spec.2 h2)
  · exact ⟨fun e => by simp at e, fun h' => absurd ⟨v, h'⟩ h⟩

open Classical in
/-- **083 (2)**: bases of three rays, the other sites pairs, every ray in a site, `p = 1/3`.  With `R = ∑ (k(x) - 1)` and `m` sites,
`Z(X) = 3^R / 3^m / 2^R` times the sum of `2^(∑_{x ∈ c} (k(x) - 1))` over all colourings `c`. -/
theorem Z_thirds (h3 : ∀ F, M.basis F → (M.rays F).card = 3) (h2 : ∀ F, ¬M.basis F → (M.rays F).card = 2) (cov : ∀ x, ∃ F, x ∈ M.rays F) :
    Z M (fun _ => 1 / 3) univ univ = 3 ^ (∑ x, ((sitesAt M univ x).card - 1)) / 3 ^ Fintype.card ι / 2 ^ (∑ x, ((sitesAt M univ x).card - 1))
      * ∑ c ∈ ({c | M.IsColouring (c : Set V)} : Finset (Finset V)), (2 : ℝ) ^ (∑ x ∈ c, ((sitesAt M univ x).card - 1)) := by
  set p : V → ℝ := fun _ => 1 / 3 with hp
  set k : V → ℕ := fun x => (sitesAt M univ x).card - 1
  have adm : M.Admissible p := by
    refine ⟨fun _ => by norm_num [hp], fun _ => by norm_num [hp], fun F hF => ?_, fun F hF => ?_⟩
    · simp only [hp, sum_const, h3 F hF]; norm_num
    · simp only [hp, sum_const, h2 F hF]; norm_num
  let Ω : Finset (ι → Option V) := {ω | Good M p ∅ ω}
  have e1 : Z M p univ univ = ∑ ω ∈ Ω, (∏ F, law M p F (ω F)) * ∏ x, glue M p univ x ω := by
    unfold Z mean
    refine (sum_subset (subset_univ _) fun ω _ hω => ?_).symm
    by_contra hne
    exact hω (mem_filter.2 ⟨mem_univ _, good_of_ne_zero adm (U := univ) (by simp) (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)⟩)
  rw [e1, mul_sum]
  symm
  refine sum_nbij' (fun c => outcome M c) (fun ω => ({v | ∃ F, ω F = some v} : Finset V)) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    have hc := (mem_filter.1 hc).2
    refine mem_filter.2 ⟨mem_univ _, fun F v e => ((outcome_iff hc).1 e).1, fun F e hF => ?_, fun _ _ _ => by norm_num [hp],
      fun v _ F G e hG => (outcome_iff hc).2 ⟨hG, ((outcome_iff hc).1 e).2⟩⟩
    obtain ⟨v, hv, hvc⟩ := hc.2 F hF
    rw [(outcome_iff hc).2 ⟨hv, hvc⟩] at e; simp at e
  · intro ω hω
    have g : Good M p ∅ ω := (mem_filter.1 hω).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have : ((({v | ∃ F, ω F = some v} : Finset V)) : Set V) = chosen ∅ ω := by ext v; simp [chosen]
    rw [this]
    exact ⟨g.one, fun F hF => g.hit hF (by simp)⟩
  · intro c hc
    have hc := (mem_filter.1 hc).2
    ext v
    simp only [mem_filter, mem_univ, true_and, outcome_iff hc]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => (cov v).imp fun F hF => ⟨hF, h⟩⟩
  · intro ω hω
    have g : Good M p ∅ ω := (mem_filter.1 hω).2
    have hc : M.IsColouring ((({v | ∃ F, ω F = some v} : Finset V)) : Set V) := by
      have : ((({v | ∃ F, ω F = some v} : Finset V)) : Set V) = chosen ∅ ω := by ext v; simp [chosen]
      rw [this]
      exact ⟨g.one, fun F hF => g.hit hF (by simp)⟩
    funext F
    refine Option.ext fun v => ?_
    rw [outcome_iff hc]
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨h1, G, h⟩ => g.same v (by simp) G F h h1, fun h => ⟨g.mem F v h, F, h⟩⟩
  · intro c hc
    have hc := (mem_filter.1 hc).2
    have a1 : ∀ F, law M p F (outcome M c F) = 1 / 3 := by
      intro F
      cases e : outcome M c F with
      | some v => simp only [law, if_pos ((outcome_iff hc).1 e).1, hp]
      | none =>
        have hF : ¬M.basis F := fun hF => by
          obtain ⟨v, hv, hvc⟩ := hc.2 F hF
          rw [(outcome_iff hc).2 ⟨hv, hvc⟩] at e; simp at e
        simp only [law, hp, sum_const, h2 F hF]; norm_num
    have a2 : ∀ x, glue M p univ x (outcome M c) = 3 ^ k x / 2 ^ k x * if x ∈ c then 2 ^ k x else 1 := by
      intro x
      obtain ⟨F, hF⟩ := cov x
      unfold glue
      by_cases hx : x ∈ c
      · rw [if_pos fun G hG => (outcome_iff hc).2 ⟨(mem_sitesAt.1 hG).2, hx⟩, if_pos hx]
        simp only [hp, one_div, inv_inv]; field_simp; rfl
      · rw [if_neg fun h => hx ((outcome_iff hc).1 (h F (mem_sitesAt.2 ⟨mem_univ _, hF⟩))).2, if_pos fun G _ e => hx ((outcome_iff hc).1 e).2,
          if_neg hx, mul_one, ← div_pow]
        simp only [hp]; congr 1; norm_num
    simp_rw [a1, a2]
    rw [prod_const, prod_mul_distrib, prod_div_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, prod_ite_mem, univ_inter, prod_pow_eq_pow_sum,
      card_univ, div_pow, one_pow]
    ring

open Classical in
/-- **083b, end of section 1: reading any other ray `y`.**  In the sum over the subgraphs that do not use `a`, replace the factor of `y` by
`p y` for every degree; the sum is `π_a(y) · Z(U - a)`.  Vertices of degree one at `y` are allowed. -/
theorem read_any {p : V → ℝ} (h : M.Admissible p) {U : Finset V} (hU : ∀ v, v ∈ U ↔ 0 < p v) {a y : V} (hay : y ≠ a) (hy : y ∈ U)
    (cov : ∃ F, y ∈ M.rays F) (hZ : Z M p univ (U.erase a) ≠ 0) :
    ∑ L ∈ subgraphs M univ (U.erase a), (∏ F, siteFactor (siteDegree L F)) * (p y * ∏ x ∈ univ.erase y, rayFactor (p x) (L x).card)
      = openProb M p U a y * Z M p univ (U.erase a) := by
  have h0 : ∀ x ∈ U, p x ≠ 0 := fun x hx => ((hU x).1 hx).ne'
  have h1 : ∀ x ∈ U, p x ≠ 1 := fun x _ => (h.lt_one x).ne
  have yU : y ∈ U.erase a := mem_erase.2 ⟨hay, hy⟩
  let t : V → Finset ι → ℝ := fun x K => if x = y then p y else rayFactor (p x) K.card
  let R : V → Finset (Finset ι) := fun x => if x ∈ U.erase a then (sitesAt M univ x).powerset else {∅}
  have e := expand M p R t (fun x J hJ F hF => by
    simp only [R] at hJ
    split_ifs at hJ with hx
    · exact ⟨(mem_sitesAt.1 (mem_powerset.1 hJ hF)).2, h0 x (mem_of_mem_erase hx)⟩
    · rw [mem_singleton.1 hJ] at hF; simp at hF)
  have lhs : ∑ L ∈ subgraphs M univ (U.erase a), (∏ F, siteFactor (siteDegree L F)) * (p y * ∏ x ∈ univ.erase y, rayFactor (p x) (L x).card)
      = ∑ L ∈ Fintype.piFinset R, (∏ F, siteFactor (siteDegree L F)) * ∏ x, t x (L x) := by
    refine sum_congr (by unfold subgraphs; rfl) fun L _ => ?_
    rw [← mul_prod_erase univ (fun x => t x (L x)) (mem_univ y)]
    congr 2
    · simp [t]
    · exact prod_congr rfl fun x hx => by simp only [t, if_neg (ne_of_mem_erase hx)]
  rw [lhs, ← e]
  unfold openProb openMean
  rw [div_mul_cancel₀ _ hZ]
  refine mean_congr fun ω hω => ?_
  rw [← mul_prod_erase univ _ (mem_univ y), ← mul_prod_erase (U.erase a) _ yU]
  have rest : ∏ x ∈ univ.erase y, ∑ J ∈ R x, t x J * ∏ F ∈ J, cbit p ω x F = ∏ x ∈ (U.erase a).erase y, glue M p univ x ω := by
    symm
    refine prod_subset_one_on_sdiff (erase_subset_erase _ (subset_univ _)) (fun x hx => ?_) fun x hx => ?_
    · have hxy := ne_of_mem_erase (mem_sdiff.1 hx).1
      have hxU : x ∉ U.erase a := fun h' => (mem_sdiff.1 hx).2 (mem_erase.2 ⟨hxy, h'⟩)
      simp only [R, t, if_neg hxU, if_neg hxy, sum_singleton, card_empty, rayFactor_zero, prod_empty, mul_one]
    · obtain ⟨hxy, hxU⟩ := mem_erase.1 hx
      simp only [R, t, if_neg hxy, if_pos hxU]
      exact glue_eq M p univ x ω (h0 x (mem_of_mem_erase hxU)) (h1 x (mem_of_mem_erase hxU))
  rw [rest, mul_right_comm]
  congr 1
  -- the factor of `y`
  have fy : ∑ J ∈ R y, t y J * ∏ F ∈ J, cbit p ω y F = p y * ∏ F ∈ sitesAt M univ y, (1 + cbit p ω y F) := by
    simp only [R, t, if_true, if_pos yU]
    rw [prod_one_add, mul_sum]
  rw [fy]
  obtain ⟨G, hG⟩ := cov
  have hGs : G ∈ sitesAt M univ y := mem_sitesAt.2 ⟨mem_univ _, hG⟩
  have py := h0 y hy
  beta_reduce
  unfold glue
  by_cases s1 : ∀ F ∈ sitesAt M univ y, ω F = some y
  · rw [if_pos s1, if_pos ⟨G, s1 G hGs⟩,
      prod_congr rfl fun F hF => show 1 + cbit p ω y F = (p y)⁻¹ by simp only [cbit, bit, if_pos (s1 F hF)]; field_simp; ring, prod_const]
    obtain ⟨n, hn⟩ : ∃ n, (sitesAt M univ y).card = n + 1 := ⟨(sitesAt M univ y).card - 1, by have := card_pos.2 ⟨G, hGs⟩; omega⟩
    rw [hn, pow_succ, Nat.add_sub_cancel]; field_simp
  · rw [if_neg s1]
    push Not at s1
    obtain ⟨F, hF, hf⟩ := s1
    rw [prod_eq_zero hF (show 1 + cbit p ω y F = 0 by simp only [cbit, bit, if_neg hf]; field_simp; ring), mul_zero]
    by_cases s2 : ∀ F ∈ sitesAt M univ y, ω F ≠ some y
    · rw [if_neg (c := ∃ F, ω F = some y), mul_zero]
      -- selected at a site that does not contain `y`: impossible
      rintro ⟨K, hK⟩
      have hl := prod_ne_zero_iff.1 hω K (mem_univ K)
      rw [hK] at hl
      simp only [law] at hl
      split_ifs at hl with hm
      · exact s2 K (mem_sitesAt.2 ⟨mem_univ _, hm⟩) hK
      · exact hl rfl
    · rw [if_neg s2, zero_mul]

end LoopSeries
