import OddHoles.Weights

/-! # The cost of a hitting set, and the type statement (052, sections 1 and 2), for any graph -/

open Classical

namespace OddHoles
variable {V : Type} {G : SimpleGraph V}

/-! ### No four-cycle: only the odd holes matter -/

lemma cyc {k : ℕ} (hk : 5 ≤ k) (u v : Fin k) :
    (SimpleGraph.cycleGraph k).Adj u v ↔ (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨ (u.val = 0 ∧ v.val + 1 = k) ∨ (v.val = 0 ∧ u.val + 1 = k)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj']
  have hu := u.2
  have hv := v.2
  rw [Fin.val_sub, Fin.val_sub]
  constructor
  · rintro (h | h)
    · rcases Nat.lt_or_ge v.val u.val with g | g
      · rw [show n + 2 - v.val + u.val = (u.val - v.val) + (n + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
      · rcases Nat.eq_or_lt_of_le g with g | g
        · rw [show n + 2 - v.val + u.val = n + 2 by omega, Nat.mod_self] at h; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · rcases Nat.lt_or_ge u.val v.val with g | g
      · rw [show n + 2 - u.val + v.val = (v.val - u.val) + (n + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
      · rcases Nat.eq_or_lt_of_le g with g | g
        · rw [show n + 2 - u.val + v.val = n + 2 by omega, Nat.mod_self] at h; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · rintro (h | h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · right; rw [show n + 2 - u.val + v.val = 1 + (n + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · left; rw [show n + 2 - v.val + u.val = 1 + (n + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · left; rw [show n + 2 - v.val + u.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · right; rw [show n + 2 - u.val + v.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]

/-- **No four-cycle, then an odd hole of the complement gives one of the graph** (it is a ring of five). -/
theorem hole_of_antihole (h4 : NoFourCycle G) {C : Finset V} (h : IsOddHole Gᶜ C) : IsOddHole G C := by
  obtain ⟨k, hk, ho, e, he⟩ := h
  have adj : ∀ i j : Fin k, i ≠ j → ¬(SimpleGraph.cycleGraph k).Adj i j → G.Adj (e i) (e j) := by
    intro i j hij hn
    by_contra hG
    exact hn (e.map_adj_iff.1 ((SimpleGraph.compl_adj _ _ _).2 ⟨fun q => hij (e.injective q), hG⟩))
  have nadj : ∀ i j : Fin k, (SimpleGraph.cycleGraph k).Adj i j → ¬G.Adj (e i) (e j) := fun i j h =>
    ((SimpleGraph.compl_adj _ _ _).1 (e.map_adj_iff.2 h)).2
  rcases Nat.lt_or_ge k 7 with h7 | h7
  · obtain rfl : k = 5 := by obtain ⟨m, rfl⟩ := ho; omega
    have key : ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j ↔ (2 * i ≠ 2 * j ∧ ¬(SimpleGraph.cycleGraph 5).Adj (2 * i) (2 * j)) := by
      simp only [cyc (le_refl 5)]; decide
    refine ⟨5, le_refl 5, ho, ⟨⟨fun i => e (2 * i), ?_⟩, ?_⟩, ?_⟩
    · intro i j hij
      have h2 := e.injective hij; clear hij
      revert h2; revert i j; decide
    · intro i j
      show G.Adj (e (2 * i)) (e (2 * j)) ↔ _
      rw [key]
      constructor
      · intro h
        exact ⟨fun q => h.ne (by rw [q]), fun q => nadj _ _ q h⟩
      · rintro ⟨h1, h2⟩; exact adj _ _ h1 h2
    · intro v
      rw [he]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨3 * i, ?_⟩
        show e (2 * (3 * i)) = e i
        congr 1; revert i; decide
      · rintro ⟨i, rfl⟩; exact ⟨2 * i, rfl⟩
  · exfalso
    let q : ∀ n, n < 5 → Fin k := fun n h => ⟨n, by omega⟩
    have A : ∀ m n (hm : m < 2) (hn : n < 5) (_ : 3 ≤ n), G.Adj (e (q m (by omega))) (e (q n hn)) := by
      intro m n hm hn h3
      refine adj _ _ (fun h => by have := congrArg Fin.val h; simp only [q] at this; omega) ?_
      rw [cyc hk]; simp only [q]; omega
    have := e.injective (h4 (e (q 0 (by omega))) (e (q 1 (by omega))) (fun h => by simpa [q] using congrArg Fin.val (e.injective h)) (e (q 3 (by omega)))
      (e (q 4 (by omega))) (A 0 3 (by omega) (by omega) (by omega)) (A 1 3 (by omega) (by omega) (by omega)) (A 0 4 (by omega) (by omega) (by omega)) (A 1 4 (by omega) (by omega) (by omega)))
    simpa [q] using congrArg Fin.val this

lemma hole_of_induce {W : Set V} {C : Finset W} (h : IsOddHole (G.induce W) C) : IsOddHole G (C.image Subtype.val) := by
  obtain ⟨k, hk, ho, e, he⟩ := h
  refine ⟨k, hk, ho, e.trans (SimpleGraph.Embedding.induce W), fun v => ?_⟩
  simp only [Finset.mem_image, he]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩

/-- Without a four-cycle and without an odd hole inside `W`, the graph on `W` is perfect. -/
theorem perfectOn [Finite V] (spg : StrongPerfectGraph) (h4 : NoFourCycle G) {W : Set V} (hW : ∀ C, IsOddHole G C → ∃ v ∈ C, v ∉ W) :
    PerfectOn G W := by
  have no : ¬∃ C, IsOddHole (G.induce W) C := by
    rintro ⟨C, hC⟩
    obtain ⟨v, hv, hn⟩ := hW _ (hole_of_induce hC)
    simp only [Finset.mem_image] at hv
    obtain ⟨a, -, rfl⟩ := hv
    exact hn a.2
  have h4' : NoFourCycle (G.induce W) := fun a b hab c d h1 h2 h3 h4' =>
    Subtype.ext (h4 a.1 b.1 (fun e => hab (Subtype.ext e)) c.1 d.1 h1 h2 h3 h4')
  exact ((spg (G.induce W)).2 ⟨no, fun ⟨C, hC⟩ => no ⟨C, hole_of_antihole h4' hC⟩⟩).on

/-! ### Contexts -/

variable [Fintype V]

/-- `∑ₜ ∑_{v ∈ t} f v` over the members `t` of `F`: for `f = ind A` the number of members that `A` meets (each at most once). -/
noncomputable def hits (F : Finset (Finset V)) : (V → ℝ) →ₗ[ℝ] ℝ := ∑ t ∈ F, ∑ v ∈ t, LinearMap.proj v

omit [Fintype V] in
lemma hits_apply (F : Finset (Finset V)) (f : V → ℝ) : hits F f = ∑ t ∈ F, ∑ v ∈ t, f v := by
  simp [hits, LinearMap.sum_apply]

omit [Fintype V] in
lemma ind_clique {A K : Finset V} (hA : Indep G A) (hK : G.IsClique K) : ∑ v ∈ K, ind A v ≤ 1 := by
  simp only [ind]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  exact_mod_cast indep_clique hA hK

omit [Fintype V] in
lemma ind_nonneg (A : Finset V) (v : V) : 0 ≤ ind A v := by unfold ind; split_ifs <;> norm_num

omit [Fintype V] in
/-- If fewer than one member of `F` is missed, none is. -/
lemma all_hit {F : Finset (Finset V)} (hF : ∀ t ∈ F, G.IsClique t) {A : Finset V} (hA : Indep G A) (h : (F.card : ℝ) - 1 < hits F (ind A)) :
    ∀ t ∈ F, ∃ v ∈ t, v ∈ A := by
  intro t ht
  by_contra hn
  push Not at hn
  have h1 : ∑ v ∈ t, ind A v = 0 := Finset.sum_eq_zero fun v hv => by simp [ind, hn v hv]
  rw [hits_apply, ← Finset.add_sum_erase _ _ ht, h1, zero_add] at h
  have := Finset.sum_le_card_nsmul (F.erase t) (fun t => ∑ v ∈ t, ind A v) 1 (fun s hs => ind_clique hA (hF s (Finset.mem_of_mem_erase hs)))
  rw [Finset.card_erase_of_mem ht, nsmul_eq_mul, mul_one, Nat.cast_sub (Finset.card_pos.2 ⟨t, ht⟩)] at this
  push_cast at this
  linarith

omit [Fintype V] in
lemma sum_mult (F : Finset (Finset V)) (S : Finset V) (w : V → ℝ) : ∑ t ∈ F, ∑ v ∈ t ∩ S, w v = ∑ v ∈ S, (mult F v : ℝ) * w v := by
  have : ∀ t ∈ F, ∑ v ∈ t ∩ S, w v = ∑ v ∈ S, if v ∈ t then w v else 0 := by
    intro t _
    rw [← Finset.sum_filter, Finset.inter_comm, Finset.filter_mem_eq_inter]
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl

/-- **The cost of a hitting set** (052, section 2), for any graph and any weights: `F` a list of cliques of weight exactly
one.  If the rest of the support, outside `S`, induces a perfect graph and has no independent set that meets every
member of `F`, then the weight of `S`, counted with multiplicity, is at least one. -/
theorem cost {w : V → ℝ} (hw : CliqueWeights G w) {F : Finset (Finset V)} (hF : ∀ t ∈ F, G.IsClique t ∧ ∑ v ∈ t, w v = 1)
    (S : Finset V) (hP : PerfectOn G {v | v ∉ S ∧ w v ≠ 0})
    (unc : ∀ A, Indep G A → (∀ v ∈ A, v ∉ S ∧ w v ≠ 0) → ∃ t ∈ F, ∀ v ∈ t, v ∉ A) : 1 ≤ ∑ v ∈ S, (mult F v : ℝ) * w v := by
  by_contra hlt
  push Not at hlt
  let w' : V → ℝ := fun v => if v ∈ S then 0 else w v
  have w'0 : ∀ v, 0 ≤ w' v := fun v => by simp only [w']; split_ifs; exacts [le_refl _, hw.nonneg v]
  have w'le : ∀ v, w' v ≤ w v := fun v => by simp only [w']; split_ifs; exacts [hw.nonneg v, le_refl _]
  have hw' : CliqueWeights G w' := ⟨w'0, fun K hK => (Finset.sum_le_sum fun v _ => w'le v).trans (hw.clique K hK)⟩
  have hm := marginal hP hw' (fun v hv => by
    simp only [w'] at hv
    split_ifs at hv with h
    · exact absurd rfl hv
    · exact ⟨h, hv⟩)
  -- the members of the mixture lie in the support
  let Z : Finset V := {v | w' v = 0}
  let L : (V → ℝ) →ₗ[ℝ] ℝ := (∑ v ∈ Z, LinearMap.proj v) - hits F
  have L_app : ∀ f, L f = ∑ v ∈ Z, f v - hits F f := fun f => by simp [L, LinearMap.sum_apply]
  obtain ⟨A, hA, hL⟩ := hm.exists_le L
  have h1 : ∑ v ∈ Z, w' v = 0 := Finset.sum_eq_zero fun v hv => by simpa [Z] using hv
  have h2 : hits F w' = F.card - ∑ v ∈ S, (mult F v : ℝ) * w v := by
    rw [hits_apply, ← sum_mult, eq_sub_iff_add_eq, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Nat.cast_one, ← (hF t ht).2, ← Finset.filter_mem_eq_inter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by simp only [w']; split_ifs <;> simp
  rw [L_app, L_app, h1, h2] at hL
  have h3 : 0 ≤ ∑ v ∈ Z, ind A v := Finset.sum_nonneg fun v _ => ind_nonneg A v
  have h4 : hits F (ind A) ≤ F.card := by
    rw [hits_apply]
    simpa using Finset.sum_le_card_nsmul F (fun t => ∑ v ∈ t, ind A v) 1 fun t ht => ind_clique hA (hF t ht).1
  obtain ⟨t, ht, hmiss⟩ := unc A hA (by
    intro v hv
    have : w' v ≠ 0 := by
      intro e
      have : ind A v ≤ ∑ v ∈ Z, ind A v := Finset.single_le_sum (fun v _ => ind_nonneg A v) (by simpa [Z] using e)
      rw [show ind A v = 1 by simp [ind, hv]] at this
      linarith
    simp only [w'] at this
    split_ifs at this with h
    · exact absurd rfl this
    · exact ⟨h, this⟩)
  obtain ⟨v, hv, hvA⟩ := all_hit (fun t ht => (hF t ht).1) hA (by linarith) t ht
  exact hmiss v hv hvA

/-- **The type statement**, first half (052, section 2): in a perfect graph with contexts `F` of weight one, every `y` of
positive weight lies in an independent set of vertices of positive weight that meets every context. -/
theorem extends_member {w : V → ℝ} (hw : CliqueWeights G w) {F : Finset (Finset V)} (hF : ∀ t ∈ F, G.IsClique t ∧ ∑ v ∈ t, w v = 1)
    (hP : PerfectOn G {v | w v ≠ 0}) {y : V} (hy : 0 < w y) :
    ∃ A, Indep G A ∧ (∀ v ∈ A, w v ≠ 0) ∧ (∀ t ∈ F, ∃ v ∈ t, v ∈ A) ∧ y ∈ A := by
  have hm := marginal hP hw (fun v hv => hv)
  let Z : Finset V := {v | w v = 0}
  let L : (V → ℝ) →ₗ[ℝ] ℝ := (∑ v ∈ Z, LinearMap.proj v) - hits F - LinearMap.proj y
  have L_app : ∀ f, L f = ∑ v ∈ Z, f v - hits F f - f y := fun f => by simp [L, LinearMap.sum_apply]
  obtain ⟨A, hA, hL⟩ := hm.exists_le L
  have h1 : ∑ v ∈ Z, w v = 0 := Finset.sum_eq_zero fun v hv => by simpa [Z] using hv
  have h2 : hits F w = F.card := by
    rw [hits_apply, Finset.sum_congr rfl fun t ht => (hF t ht).2]; simp
  rw [L_app, L_app, h1, h2] at hL
  have h3 : 0 ≤ ∑ v ∈ Z, ind A v := Finset.sum_nonneg fun v _ => ind_nonneg A v
  have h4 : hits F (ind A) ≤ F.card := by
    rw [hits_apply]
    simpa using Finset.sum_le_card_nsmul F (fun t => ∑ v ∈ t, ind A v) 1 fun t ht => ind_clique hA (hF t ht).1
  have yA : y ∈ A := by
    by_contra h
    rw [show ind A y = 0 by simp [ind, h]] at hL
    linarith
  rw [show ind A y = 1 by simp [ind, yA]] at hL
  refine ⟨A, hA, fun v hv e => ?_, all_hit (fun t ht => (hF t ht).1) hA (by linarith), yA⟩
  have : ind A v ≤ ∑ v ∈ Z, ind A v := Finset.single_le_sum (fun v _ => ind_nonneg A v) (by simpa [Z] using e)
  rw [show ind A v = 1 by simp [ind, hv]] at this
  linarith

/-- **The type statement**, second half: a set `Q` (for example a clique) of weight less than one can also be missed. -/
theorem extends_empty {w : V → ℝ} (hw : CliqueWeights G w) {F : Finset (Finset V)} (hF : ∀ t ∈ F, G.IsClique t ∧ ∑ v ∈ t, w v = 1)
    (hP : PerfectOn G {v | w v ≠ 0}) {Q : Finset V} (hy : ∑ v ∈ Q, w v < 1) :
    ∃ A, Indep G A ∧ (∀ v ∈ A, w v ≠ 0) ∧ (∀ t ∈ F, ∃ v ∈ t, v ∈ A) ∧ ∀ v ∈ Q, v ∉ A := by
  have hm := marginal hP hw (fun v hv => hv)
  let Z : Finset V := {v | w v = 0}
  let L : (V → ℝ) →ₗ[ℝ] ℝ := (∑ v ∈ Z, LinearMap.proj v) - hits F + ∑ v ∈ Q, LinearMap.proj v
  have L_app : ∀ f, L f = ∑ v ∈ Z, f v - hits F f + ∑ v ∈ Q, f v := fun f => by simp [L, LinearMap.sum_apply]
  obtain ⟨A, hA, hL⟩ := hm.exists_le L
  have h1 : ∑ v ∈ Z, w v = 0 := Finset.sum_eq_zero fun v hv => by simpa [Z] using hv
  have h2 : hits F w = F.card := by
    rw [hits_apply, Finset.sum_congr rfl fun t ht => (hF t ht).2]; simp
  rw [L_app, L_app, h1, h2] at hL
  have h3 : 0 ≤ ∑ v ∈ Z, ind A v := Finset.sum_nonneg fun v _ => ind_nonneg A v
  have h5 : 0 ≤ ∑ v ∈ Q, ind A v := Finset.sum_nonneg fun v _ => ind_nonneg A v
  have h4 : hits F (ind A) ≤ F.card := by
    rw [hits_apply]
    simpa using Finset.sum_le_card_nsmul F (fun t => ∑ v ∈ t, ind A v) 1 fun t ht => ind_clique hA (hF t ht).1
  refine ⟨A, hA, fun v hv e => ?_, all_hit (fun t ht => (hF t ht).1) hA (by linarith), fun v hv hvA => ?_⟩
  · have : ind A v ≤ ∑ v ∈ Z, ind A v := Finset.single_le_sum (fun v _ => ind_nonneg A v) (by simpa [Z] using e)
    rw [show ind A v = 1 by simp [ind, hv]] at this
    linarith
  · have : ind A v ≤ ∑ v ∈ Q, ind A v := Finset.single_le_sum (fun v _ => ind_nonneg A v) hv
    rw [show ind A v = 1 by simp [ind, hvA]] at this
    linarith

end OddHoles
