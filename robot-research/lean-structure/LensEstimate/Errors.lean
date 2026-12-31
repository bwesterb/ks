import LensEstimate.Numbers
import ExceptionalTurn.Main

/-!
# Section 2: charging a correlated pair of errors

`charge`: for any list of bases in which no choice of representatives avoids the contacts, any radius, and `M, λ ≥ 0` with `λ |T| ≤ 2 M`:
`M ≤ M ∑ Pr(W_v) + λ ∑_A u_A ∑_{v ∈ A} Pr(E_v) - λ ∑_missing Pr(K(A) ∩ K(B))`, `u_A` the number of missing pairs at `A`.
-/

open MeasureTheory
open scoped InnerProductSpace
open TriangleRules Classical

namespace LensEstimate

open Turns hiding mates
open PatternRule (dir)
open TwoAverages (partners marks numContacts NoChoice Con)
open ExceptionalTurn (Wb)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The ordered missing pairs. -/
noncomputable def MM (x : V → E) (T : Finset (Finset V)) : Finset (Finset V × Finset V) :=
  T.offDiag.filter fun q => Disjoint q.1 q.2 ∧ ∀ b ∈ q.1, ∀ c ∈ q.2, ⟪x b, x c⟫_ℝ ≠ 0

lemma mem_MM {q : Finset V × Finset V} : q ∈ MM x T ↔ (q.1 ∈ T ∧ q.2 ∈ T ∧ q.1 ≠ q.2) ∧ Disjoint q.1 q.2 ∧
    ∀ b ∈ q.1, ∀ c ∈ q.2, ⟪x b, x c⟫_ℝ ≠ 0 := by unfold MM; rw [Finset.mem_filter, Finset.mem_offDiag]

lemma MM_swap {q : Finset V × Finset V} (h : q ∈ MM x T) : q.swap ∈ MM x T := by
  rw [mem_MM] at h ⊢
  exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩, h.2.1.symm, fun b hb c hc => by rw [real_inner_comm]; exact h.2.2 c hc b hb⟩

lemma sum_MM_swap (f : Finset V × Finset V → ℝ) : ∑ q ∈ MM x T, f q.swap = ∑ q ∈ MM x T, f q :=
  Finset.sum_bij' (fun q _ => q.swap) (fun q _ => q.swap) (fun _ h => MM_swap h) (fun _ h => MM_swap h) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl

/-- `u_A`: the number of missing pairs at `A`. -/
noncomputable def missAt (x : V → E) (T : Finset (Finset V)) (A : Finset V) : ℕ := (T.filter fun B => (A, B) ∈ MM x T).card

lemma sum_MM_fst (f : Finset V → ℝ) : ∑ q ∈ MM x T, f q.1 = ∑ A ∈ T, missAt x T A * f A := by
  have sub : MM x T ⊆ T ×ˢ T := fun q h => by
    have := (mem_MM.1 h).1; exact Finset.mem_product.2 ⟨this.1, this.2.1⟩
  have : MM x T = (T ×ˢ T).filter fun q => q ∈ MM x T := by rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 sub]
  rw [this, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_filter]
  show ∑ _B ∈ T with (A, _B) ∈ MM x T, f A = _
  rw [Finset.sum_const, nsmul_eq_mul]; rfl

/-! ### Measurability -/

lemma measurable_WinA (A : Finset V) (v : V) : MeasurableSet (WinA x A v) := by
  have : WinA x A v = ⋂ w ∈ A, ⋂ _ : w ≠ v, {p | ⟪p, nx x w⟫_ℝ ^ 2 < ⟪p, nx x v⟫_ℝ ^ 2} := by ext p; simp [WinA]
  rw [this]
  exact Finset.measurableSet_biInter _ fun w _ => MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) (by fun_prop)

lemma measurable_Wb (A : Finset V) (v : V) : MeasurableSet (Wb x T A v) := by
  have : Wb x T A v = WinA x A v ∩ ⋃ B ∈ partners x T A v, ⋃ y ∈ B, ⋃ _ : (orthGraph x).Adj v y,
      ({p | ⟪p, nx x v⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2} ∩ WinA x B y) := by
    ext p
    simp only [Wb, WinA, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
  rw [this]
  exact (measurable_WinA A v).inter (Finset.measurableSet_biUnion _ fun B _ => Finset.measurableSet_biUnion _ fun y _ =>
    MeasurableSet.iUnion fun _ => (measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurable_WinA B y))

/-- `W(A)`. -/
def WA (x : V → E) (T : Finset (Finset V)) (A : Finset V) : Set E := ⋃ v ∈ A, Wb x T A v

lemma measurable_WA (A : Finset V) : MeasurableSet (WA x T A) := Finset.measurableSet_biUnion _ fun v _ => measurable_Wb A v

/-! ### The average over the directions -/

/-- "If `k` of the `W(A)` hold …": pointwise. -/
lemma pointwise {M l : ℝ} (hl : 0 ≤ l) (hM : l * T.card ≤ 2 * M) {p : E} (hp : ∃ A ∈ T, p ∈ WA x T A) :
    M ≤ ∑ A ∈ T, M * (WA x T A).indicator 1 p - ∑ q ∈ MM x T, l / 2 * (WA x T q.1 ∩ WA x T q.2).indicator 1 p := by
  let S := T.filter fun A => p ∈ WA x T A
  have e1 : ∑ A ∈ T, M * (WA x T A).indicator 1 p = M * S.card := by
    rw [← Finset.mul_sum]; congr 1
    simp only [S, Finset.card_filter, Set.indicator_apply]; push_cast; rfl
  have e2 : ∑ q ∈ MM x T, l / 2 * (WA x T q.1 ∩ WA x T q.2).indicator (1 : E → ℝ) p ≤ l / 2 * (S.card * S.card - S.card) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have : ∑ q ∈ MM x T, (WA x T q.1 ∩ WA x T q.2).indicator (1 : E → ℝ) p = ((MM x T).filter fun q => p ∈ WA x T q.1 ∩ WA x T q.2).card := by
      simp only [Finset.card_filter, Set.indicator_apply]; push_cast; rfl
    rw [this]
    have h : ((MM x T).filter fun q => p ∈ WA x T q.1 ∩ WA x T q.2).card ≤ S.offDiag.card := by
      refine Finset.card_le_card fun q hq => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      obtain ⟨⟨a, b, c⟩, -⟩ := mem_MM.1 h1
      exact Finset.mem_offDiag.2 ⟨Finset.mem_filter.2 ⟨a, h2.1⟩, Finset.mem_filter.2 ⟨b, h2.2⟩, c⟩
    have h2 : (S.offDiag.card : ℝ) = S.card * S.card - S.card := by
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
    rw [← h2]; exact_mod_cast h
  have k1 : (1:ℝ) ≤ S.card := by
    obtain ⟨A, hA, h⟩ := hp
    exact_mod_cast Finset.card_pos.2 ⟨A, Finset.mem_filter.2 ⟨hA, h⟩⟩
  have k2 : (S.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_filter_le _ _
  rw [e1]
  have : 0 ≤ (S.card - 1) * (2 * M - l * S.card) := mul_nonneg (by linarith) (by nlinarith)
  nlinarith

lemma int_ind {S : Set E} (h : MeasurableSet S) : Integrable (S.indicator (1 : E → ℝ)) dir := (integrable_const (1:ℝ)).indicator h

lemma val_ind {S : Set E} (h : MeasurableSet S) : ∫ p, S.indicator (1 : E → ℝ) p ∂dir = dir.real S := integral_indicator_one h

/-- The first inequality of section 2. -/
theorem first_average (hx : BowTies.IsRays x) (hT : Bases x T) (hN : NoChoice (orthGraph x) T) {M l : ℝ} (hl : 0 ≤ l)
    (hM : l * T.card ≤ 2 * M) : M ≤ M * ∑ A ∈ T, dir.real (WA x T A) - l / 2 * ∑ q ∈ MM x T, dir.real (WA x T q.1 ∩ WA x T q.2) := by
  have ae : ∀ᵐ p ∂dir, M ≤ ∑ A ∈ T, M * (WA x T A).indicator 1 p - ∑ q ∈ MM x T, l / 2 * (WA x T q.1 ∩ WA x T q.2).indicator 1 p := by
    filter_upwards [TwoAverages.no_ties hx] with p hp
    obtain ⟨A, hA, v, hv, h⟩ := ExceptionalTurn.some_win hT hN hp
    exact pointwise hl hM ⟨A, hA, Set.mem_iUnion₂.2 ⟨v, hv, h⟩⟩
  have i1 : Integrable (fun p => ∑ A ∈ T, M * (WA x T A).indicator (1 : E → ℝ) p) dir :=
    integrable_finsetSum _ fun A _ => (int_ind (measurable_WA A)).const_mul M
  have i2 : Integrable (fun p => ∑ q ∈ MM x T, l / 2 * (WA x T q.1 ∩ WA x T q.2).indicator (1 : E → ℝ) p) dir :=
    integrable_finsetSum _ fun q _ => (int_ind ((measurable_WA q.1).inter (measurable_WA q.2))).const_mul _
  have h := integral_mono_ae (integrable_const M) (i1.sub i2) ae
  simp only [integral_const, probReal_univ, one_smul, Pi.sub_apply] at h
  rw [integral_sub i1 i2, integral_finsetSum _ fun A _ => (int_ind (measurable_WA A)).const_mul M,
    integral_finsetSum _ fun q _ => (int_ind ((measurable_WA q.1).inter (measurable_WA q.2))).const_mul _] at h
  simp only [integral_const_mul] at h
  simp only [val_ind (measurable_WA _), val_ind ((measurable_WA _).inter (measurable_WA _))] at h
  rwa [← Finset.mul_sum, ← Finset.mul_sum] at h

/-- The sum of the `Pr(E_v)` of a base. -/
noncomputable def eA (r : ℝ) (x : V → E) (T : Finset (Finset V)) (A : Finset V) : ℝ := ∑ v ∈ A, dir.real (Ev r x T A v)

/-- "Replace `W` by `K` at cost at most the sum of the six probabilities." -/
theorem replace (hx : BowTies.IsRays x) (hT : Bases x T) (r : ℝ) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) :
    dir.real (KA r x A ∩ KA r x B) ≤ dir.real (WA x T A ∩ WA x T B) + eA r x T A + eA r x T B := by
  have mem : ∀ {A v}, A ∈ T → v ∈ A → v ∈ T.biUnion id := fun hA hv => Finset.mem_biUnion.2 ⟨_, hA, hv⟩
  have sub : (KA r x A ∩ KA r x B : Set E) ≤ᵐ[dir] (WA x T A ∩ WA x T B ∪ ⋃ v ∈ A, Ev r x T A v) ∪ ⋃ v ∈ B, Ev r x T B v := by
    filter_upwards [TwoAverages.no_ties hx (T := T)] with p hp hK
    have hK : p ∈ KA r x A ∩ KA r x B := hK
    have win : ∀ A ∈ T, p ∈ KA r x A → p ∈ WA x T A ∨ p ∈ ⋃ v ∈ A, Ev r x T A v := by
      intro A hA hk
      obtain ⟨v, hv, m⟩ := A.exists_max_image (fun v => ⟪p, nx x v⟫_ℝ ^ 2) (TwoAverages.clique hT A hA).1
      have w : p ∈ WinA x A v := fun w hw ne => lt_of_le_of_ne (m w hw)
        (hp ⟨w, mem hA hw⟩ ⟨v, mem hA hv⟩ ((hT A hA).isClique hw hv ne))
      by_cases h : p ∈ Wb x T A v
      · exact Or.inl (Set.mem_iUnion₂.2 ⟨v, hv, h⟩)
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨v, hv, ⟨hk, w⟩, h⟩)
    rcases win A hA hK.1 with a | a
    · rcases win B hB hK.2 with b | b
      · exact Or.inl (Or.inl ⟨a, b⟩)
      · exact Or.inr b
    · exact Or.inl (Or.inr a)
  have h1 := ENNReal.toReal_mono (measure_ne_top dir _) (measure_mono_ae sub)
  have h2 := measureReal_union_le (μ := dir) (WA x T A ∩ WA x T B ∪ ⋃ v ∈ A, Ev r x T A v) (⋃ v ∈ B, Ev r x T B v)
  have h3 := measureReal_union_le (μ := dir) (WA x T A ∩ WA x T B) (⋃ v ∈ A, Ev r x T A v)
  have h4 := measureReal_biUnion_finset_le (μ := dir) A fun v => Ev r x T A v
  have h5 := measureReal_biUnion_finset_le (μ := dir) B fun v => Ev r x T B v
  unfold eA
  change dir.real _ ≤ dir.real _ at h1
  linarith

/-- **Charging the correlated errors**, any number of bases, any radius. -/
theorem charge (hx : BowTies.IsRays x) (hT : Bases x T) (hN : NoChoice (orthGraph x) T) (r : ℝ) {M l : ℝ} (hl : 0 ≤ l)
    (hM : l * T.card ≤ 2 * M) : M ≤ M * ∑ A ∈ T, ∑ v ∈ A, dir.real (Wb x T A v) + l * ∑ A ∈ T, missAt x T A * eA r x T A
      - l / 2 * ∑ q ∈ MM x T, dir.real (KA r x q.1 ∩ KA r x q.2) := by
  have h1 := first_average hx hT hN hl hM
  have h2 : ∑ A ∈ T, dir.real (WA x T A) ≤ ∑ A ∈ T, ∑ v ∈ A, dir.real (Wb x T A v) :=
    Finset.sum_le_sum fun A _ => measureReal_biUnion_finset_le _ _
  have h3 : ∑ q ∈ MM x T, dir.real (KA r x q.1 ∩ KA r x q.2) ≤
      ∑ q ∈ MM x T, (dir.real (WA x T q.1 ∩ WA x T q.2) + eA r x T q.1 + eA r x T q.2) :=
    Finset.sum_le_sum fun q hq => by have := (mem_MM.1 hq).1; exact replace hx hT r this.1 this.2.1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_MM_fst (eA r x T)] at h3
  have h4 := sum_MM_swap (x := x) (T := T) fun q => eA r x T q.1
  simp only [Prod.fst_swap] at h4
  rw [h4, sum_MM_fst (eA r x T)] at h3
  have M0 : 0 ≤ M := by have : 0 ≤ l * T.card := by positivity
                        linarith
  have a := mul_le_mul_of_nonneg_left h2 M0
  have b := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ l / 2)
  linarith

/-! ### `Pr(E_v)` -/

/-- `K(A)` in a list of the base. -/
lemma KA_list {A : Finset V} {b : Fin 3 → V} (hb : Lists x A b) (r : ℝ) : KA r x A = KF r fun i => nx x (b i) := by
  have : ∀ f : V → ℝ, ∑ v ∈ A, f v = ∑ i, f (b i) := fun f => by
    have e : A = Finset.univ.image b := by ext v; rw [hb.mem]; simp
    rw [e, Finset.sum_image fun _ _ _ _ h => hb.inj h]
  unfold KA KF
  simp only [this fun v => |⟪_, nx x v⟫_ℝ|]

lemma on_list (h0 : ∀ v, x v ≠ 0) {A : Finset V} {b : Fin 3 → V} (hb : Lists x A b) : Orthonormal ℝ fun i => nx x (b i) :=
  ⟨fun i => nx_norm h0 _, fun i j hij => nx_zero (hb.orth i j hij)⟩

/-- The share of `K(A)` is at most `4 (1 - cos ρ)`. -/
lemma KF_le {a : Fin 3 → E} (ha : Orthonormal ℝ a) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) : dir.real (KF r a) ≤ 4 * (1 - √(1 - r ^ 2)) := by
  rw [KF_eq]
  refine (measureReal_iUnion_fintype_le _).trans (le_of_eq ?_)
  have : ∀ k, dir.real (capR r (dg a k)) = 1 - √(1 - r ^ 2) := fun k => by
    rw [PatternRule.dir_real]; exact StarBases.sh_cone _ (by nlinarith) (by nlinarith) _ (dg_norm ha k)
  simp [this]; ring

/-- "By symmetry": the three rays of a base win in equal parts of `K(A)`. -/
lemma win_third (h0 : ∀ v, x v ≠ 0) {A : Finset V} (hA : (orthGraph x).IsNClique 3 A) (r : ℝ) {v : V} (hv : v ∈ A) :
    3 * dir.real (KA r x A ∩ WinA x A v) ≤ dir.real (KA r x A) := by
  obtain ⟨b, hb⟩ := exists_list hA
  have mK : MeasurableSet (KA r x A) := by rw [KA_list hb]; exact measurable_KF _ _
  -- all three shares are equal
  have eq : ∀ i j, dir.real (KA r x A ∩ WinA x A (b i)) = dir.real (KA r x A ∩ WinA x A (b j)) := by
    intro i j
    obtain ⟨-, L, -, hL⟩ := PatternRule.frame_iso (on_list h0 hb)
    obtain ⟨-, L', -, hL'⟩ := PatternRule.frame_iso (((on_list h0 hb).comp (Equiv.swap i j) (Equiv.injective _)))
    let R := L.symm.trans L'
    have hR : ∀ k, R (nx x (b k)) = nx x (b (Equiv.swap i j k)) := fun k => by
      have : L.symm (nx x (b k)) = PatternRule.ax k := by rw [← hL k]; exact L.symm_apply_apply _
      show L' (L.symm (nx x (b k))) = _
      rw [this]; exact hL' k
    have hRi : ∀ p k, ⟪R p, nx x (b (Equiv.swap i j k))⟫_ℝ = ⟪p, nx x (b k)⟫_ℝ := fun p k => by rw [← hR, R.inner_map_map]
    have pre : R ⁻¹' (KA r x A ∩ WinA x A (b j)) = KA r x A ∩ WinA x A (b i) := by
      ext p
      show R p ∈ KA r x A ∧ R p ∈ WinA x A (b j) ↔ p ∈ KA r x A ∧ p ∈ WinA x A (b i)
      refine and_congr ?_ ?_
      · rw [KA_list hb]
        show 3 * (1 - r ^ 2) * ‖R p‖ ^ 2 < (∑ k, |⟪R p, nx x (b k)⟫_ℝ|) ^ 2 ↔ 3 * (1 - r ^ 2) * ‖p‖ ^ 2 < (∑ k, |⟪p, nx x (b k)⟫_ℝ|) ^ 2
        rw [R.norm_map, ← Equiv.sum_comp (Equiv.swap i j) fun k => |⟪R p, nx x (b k)⟫_ℝ|]
        simp only [hRi]
      · have ej : ⟪R p, nx x (b j)⟫_ℝ = ⟪p, nx x (b i)⟫_ℝ := by have := hRi p i; rwa [Equiv.swap_apply_left] at this
        constructor
        · intro h w hw ne
          obtain ⟨k, rfl⟩ := (hb.mem _).1 hw
          have := h (b (Equiv.swap i j k)) ((hb.mem _).2 ⟨_, rfl⟩) (fun e => ne (by
            have := hb.inj e
            rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at this; rw [this]))
          rwa [hRi, ej] at this
        · intro h w hw ne
          obtain ⟨k, rfl⟩ := (hb.mem _).1 hw
          obtain ⟨l, rfl⟩ := (Equiv.swap i j).surjective k
          rw [hRi, ej]
          exact h (b l) ((hb.mem _).2 ⟨_, rfl⟩) fun e => ne (by rw [hb.inj e, Equiv.swap_apply_left])
    rw [← pre]
    exact congrArg ENNReal.toReal ((PatternRule.dir_preserving R).measure_preimage
      (mK.inter (measurable_WinA A (b j))).nullMeasurableSet)
  have un : ∑ i, dir.real (KA r x A ∩ WinA x A (b i)) ≤ dir.real (KA r x A) := by
    rw [← measureReal_iUnion_fintype (fun i j hij => ?_) fun i => mK.inter (measurable_WinA A (b i))]
    · exact measureReal_mono (Set.iUnion_subset fun i => Set.inter_subset_left)
    · rw [Function.onFun, Set.disjoint_left]
      intro p h1 h2
      have a := h1.2 (b j) ((hb.mem _).2 ⟨_, rfl⟩) (fun e => hij (hb.inj e).symm)
      have c := h2.2 (b i) ((hb.mem _).2 ⟨_, rfl⟩) (fun e => hij (hb.inj e))
      exact lt_asymm a c
  obtain ⟨i, rfl⟩ := (hb.mem _).1 hv
  rw [Finset.sum_congr rfl fun j _ => eq j i, Finset.sum_const] at un
  simpa using un

/-- `Pr(E_v) ≤ 4 (1 - cos ρ)/3`. -/
lemma Ev_le (h0 : ∀ v, x v ≠ 0) {A : Finset V} (hA : (orthGraph x).IsNClique 3 A) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) {v : V} (hv : v ∈ A) :
    dir.real (Ev r x T A v) ≤ 4 * (1 - √(1 - r ^ 2)) / 3 := by
  obtain ⟨b, hb⟩ := exists_list hA
  have h1 := win_third h0 hA r hv
  have h2 : dir.real (KA r x A) ≤ 4 * (1 - √(1 - r ^ 2)) := by rw [KA_list hb]; exact KF_le (on_list h0 hb) r0 r1
  have h3 : dir.real (Ev r x T A v) ≤ dir.real (KA r x A ∩ WinA x A v) := measureReal_mono Set.sdiff_subset
  linarith

end LensEstimate
