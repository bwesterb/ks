import WindingNumber.Statement
import WindingNumber.Switch.Duality
import WindingNumber.Switch.Generic

/-! Section 1: covers of a weight by simple rings, integral circulations, the dual. -/

open Classical
attribute [-instance] Sum.instBEq instDecidableEqSum instBEqProd instDecidableEqProd
set_option linter.unusedSectionVars false

namespace WindingNumber

/-! ### Directed multigraphs without return loops -/

section arcs
variable {N A : Type} [Fintype N] [Fintype A] {s t : A → N}

theorem closed_perm {l : List A} {u : N} (h : IsWalk s t u l u) : (l.map t).Perm (l.map s) := by
  have h1 := walk_shift h
  have h2 : (u :: l.map t).Perm (u :: l.map s) := by rw [h1]; exact List.perm_append_comm
  exact h2.cons_inv

/-- How often the lists of `L` contain `a`. -/
noncomputable def uses {B : Type} (L : List (List B)) (a : B) : ℕ := (L.map fun l => l.count a).sum

theorem sum_uses {B : Type} [Fintype B] {M : Type} [CommRing M] (q : B → M) (L : List (List B)) :
    ∑ a, (uses L a : M) * q a = (L.map fun l => (l.map q).sum).sum := by
  have one : ∀ l : List B, ∑ a, (l.count a : M) * q a = (l.map q).sum := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.count_cons, List.map_cons, List.sum_cons, ← ih, beq_iff_eq]
      push_cast
      simp only [add_mul, Finset.sum_add_distrib]
      rw [add_comm]; congr 1; simp
  unfold uses
  induction L with
  | nil => simp
  | cons l L ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih, one]

theorem visits_uses (r : A → N) (L : List (List A)) (g : N) : (visits r L g : ℤ) = ∑ e with r e = g, (uses L e : ℤ) := by
  have k := sum_visits (fun g' => if g' = g then (1 : ℤ) else 0) r L
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at k
  rw [k, Finset.sum_filter, ← sum_uses (fun e => if r e = g then (1 : ℤ) else 0) L]
  simp

theorem visits_closed {L : List (List A)} (h : ∀ l ∈ L, IsCycle s t l) (g : N) : visits t L g = visits s L g := by
  unfold visits
  refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
  obtain ⟨-, -, u, hu⟩ := h l hl
  exact (closed_perm hu).count_eq g

theorem split_sum (s t : A → N) (f : N ⊕ A → ℤ) (g : N) :
    (∑ a with (Sum.elim Sum.inl (fun e => Sum.inr (s e)) : N ⊕ A → N ⊕ N) a = Sum.inl g, f a) = f (Sum.inl g) ∧
    (∑ a with (Sum.elim Sum.inr (fun e => Sum.inl (t e)) : N ⊕ A → N ⊕ N) a = Sum.inr g, f a) = f (Sum.inl g) ∧
    (∑ a with (Sum.elim Sum.inl (fun e => Sum.inr (s e)) : N ⊕ A → N ⊕ N) a = Sum.inr g, f a) = ∑ e with s e = g, f (Sum.inr e) ∧
    (∑ a with (Sum.elim Sum.inr (fun e => Sum.inl (t e)) : N ⊕ A → N ⊕ N) a = Sum.inl g, f a) = ∑ e with t e = g, f (Sum.inr e) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Finset.sum_filter, Fintype.sum_sum_type] <;> simp [Finset.sum_filter]

/-- **Strong duality without return loops**: if some list of simple cycles covers the demand `c`, there are such a cover `L` and
integers `h`, `z ≥ 0` with `h + z ≤ h + ℓ` along every arrow and the same value.  Costs `ℓ ≥ 0`, any finite directed multigraph. -/
theorem strong_free (s t : A → N) (ℓ : A → ℤ) (c : N → ℕ) (hℓ : ∀ a, 0 ≤ ℓ a) (hf : ∃ L, IsCover s t c L) :
    ∃ (L : List (List A)) (h z : N → ℤ), IsCover s t c L ∧ (∀ g, 0 ≤ z g) ∧ (∀ a, h (t a) + z (t a) ≤ h (s a) + ℓ a) ∧
      totalCost ℓ L = ∑ g, (c g : ℤ) * z g := by
  let S : N ⊕ A → N ⊕ N := Sum.elim Sum.inl (fun e => Sum.inr (s e))
  let D : N ⊕ A → N ⊕ N := Sum.elim Sum.inr (fun e => Sum.inl (t e))
  let low : N ⊕ A → ℤ := Sum.elim (fun g => (c g : ℤ)) fun _ => 0
  let q : N ⊕ A → ℤ := Sum.elim (fun _ => 0) ℓ
  obtain ⟨L₀, a1, a2⟩ := hf
  have start : IsCirculation S D low (Sum.elim (fun g => (visits s L₀ g : ℤ)) fun a => (uses L₀ a : ℤ)) := by
    constructor
    · rintro (g | a)
      · have : (c g : ℤ) ≤ visits s L₀ g := by exact_mod_cast a2 g
        exact this
      · simp [low]
    · rintro (g | g)
      · obtain ⟨h1, -, -, h4⟩ := split_sum s t (Sum.elim (fun g => (visits s L₀ g : ℤ)) fun a => (uses L₀ a : ℤ)) g
        have e : ∑ e with t e = g, (uses L₀ e : ℤ) = visits s L₀ g := by rw [← visits_closed a1 g]; exact (visits_uses t L₀ g).symm
        exact h4.trans (Eq.trans e h1.symm)
      · obtain ⟨-, h2, h3, -⟩ := split_sum s t (Sum.elim (fun g => (visits s L₀ g : ℤ)) fun a => (uses L₀ a : ℤ)) g
        exact h2.trans (Eq.trans (visits_uses s L₀ g) h3.symm)
  obtain ⟨f, hf, d, h1, h2⟩ := optimum q (by rintro (g | a) <;> simp [q, hℓ]) (by rintro (g | a) <;> simp [low]) ⟨_, start⟩
  have hs := slack hf h2
  have io : ∀ g, f (Sum.inl g) = ∑ e with s e = g, f (Sum.inr e) := fun g => by
    have := hf.conserved (Sum.inr g)
    exact (split_sum s t f g).2.1.symm.trans (this.trans (split_sum s t f g).2.2.1)
  have ii : ∀ g, ∑ e with t e = g, f (Sum.inr e) = f (Sum.inl g) := fun g => by
    have := hf.conserved (Sum.inl g)
    exact (split_sum s t f g).2.2.2.symm.trans (this.trans (split_sum s t f g).1)
  have hf' : IsCirculation s t 0 fun e => f (Sum.inr e) :=
    ⟨fun e => hf.low_le (Sum.inr e), fun g => by rw [ii, io]⟩
  obtain ⟨L, k1, k2⟩ := decompose _ _ hf' (Int.self_le_toNat _)
  have k2 : ∀ a, f (Sum.inr a) = (uses L a : ℤ) := k2
  have vis : ∀ g, (visits s L g : ℤ) = f (Sum.inl g) := fun g => by
    rw [visits_uses, io g]; exact Finset.sum_congr rfl fun a _ => (k2 a).symm
  refine ⟨L, fun g => d (Sum.inr g), fun g => d (Sum.inl g) - d (Sum.inr g), ⟨k1, fun g => ?_⟩, fun g => ?_, fun a => ?_, ?_⟩
  · have := hf.low_le (Sum.inl g)
    rw [← vis] at this
    have h : (c g : ℤ) ≤ visits s L g := this
    exact_mod_cast h
  · have : d (Sum.inr g) ≤ d (Sum.inl g) + 0 := h1 (Sum.inl g)
    linarith
  · have : d (Sum.inl (t a)) ≤ d (Sum.inr (s a)) + ℓ a := h1 (Sum.inr a)
    linarith
  · have e := sum_uses ℓ L
    change (L.map fun l => (l.map ℓ).sum).sum = _
    rw [← e]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type (fun a => low a * _)] at hs
    simp only [q, low, S, D, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add, zero_mul, add_zero] at hs
    rw [← hs]
    exact Finset.sum_congr rfl fun a _ => by rw [k2 a]

/-- A cover exists as soon as every vertex with a positive demand lies on a simple cycle. -/
theorem cover_exists (c : N → ℕ) (h : ∀ g, c g ≠ 0 → ∃ l, IsCycle s t l ∧ g ∈ l.map s) : ∃ L, IsCover s t c L := by
  have key : ∀ S : Finset N, ∃ L : List (List A), (∀ l ∈ L, IsCycle s t l) ∧ ∀ g ∈ S, c g ≤ visits s L g := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp⟩
    | insert g S _ ih =>
      obtain ⟨L, h1, h2⟩ := ih
      by_cases z : c g = 0
      · refine ⟨L, h1, fun g' hg' => ?_⟩
        rcases Finset.mem_insert.1 hg' with rfl | hg'
        · rw [z]; exact Nat.zero_le _
        · exact h2 g' hg'
      · obtain ⟨l, h3, h4⟩ := h g z
        have ev : ∀ g', visits s (List.replicate (c g) l ++ L) g' = c g * (l.map s).count g' + visits s L g' := fun g' => by
          simp [visits]
        refine ⟨List.replicate (c g) l ++ L, fun l' hl' => ?_, fun g' hg' => ?_⟩
        · rcases List.mem_append.1 hl' with hl' | hl'
          · rw [List.eq_of_mem_replicate hl']; exact h3
          · exact h1 l' hl'
        · rw [ev]
          rcases Finset.mem_insert.1 hg' with rfl | hg'
          · have := List.one_le_count_iff.2 h4
            exact (Nat.le_mul_of_pos_right _ this).trans (Nat.le_add_right _ _)
          · exact (h2 g' hg').trans (Nat.le_add_left _ _)
  obtain ⟨L, h1, h2⟩ := key Finset.univ
  exact ⟨L, h1, fun g => h2 g (Finset.mem_univ g)⟩

end arcs

/-! ### Rings of a graph -/

section rings
variable {V : Type} {G : SimpleGraph V} {r : V → ℕ} {L : List (List V)} {q : V → V → ℤ}

/-- The steps of `G`. -/
abbrev Step (G : SimpleGraph V) : Type := {e : V × V // G.Adj e.1 e.2}
def st (e : Step G) : V := e.1.1
def en (e : Step G) : V := e.1.2

theorem nexts_fst (C : List V) : (nexts C).map Prod.fst = C := by unfold nexts; rw [List.map_fst_zip (by simp)]
theorem nexts_snd (C : List V) : (nexts C).map Prod.snd = C.rotate 1 := by unfold nexts; rw [List.map_snd_zip (by simp)]

/-- Differences telescope along a ring. -/
theorem along_diff {M : Type} [AddCommGroup M] (d : V → M) (C : List V) : along (fun u w => d w - d u) C = 0 := by
  have h : ∀ L : List (V × V), (L.map fun e => d e.2 - d e.1).sum = ((L.map Prod.snd).map d).sum - ((L.map Prod.fst).map d).sum := by
    intro L; induction L with
    | nil => simp
    | cons e L ih => simp only [List.map_cons, List.sum_cons, ih]; abel
  unfold along
  rw [h, nexts_fst, nexts_snd, ((List.rotate_perm C 1).map d).sum_eq, sub_self]

theorem along_add {M : Type} [AddCommMonoid M] (q q' : V → V → M) (C : List V) :
    along (fun u w => q u w + q' u w) C = along q C + along q' C := by
  unfold along; exact List.sum_map_add

theorem along_target {M : Type} [AddCommMonoid M] (d : V → M) (C : List V) : along (fun _ w => d w) C = (C.map d).sum := by
  unfold along
  have : (nexts C).map (fun e => d e.2) = (C.rotate 1).map d := by rw [← nexts_snd, List.map_map]; rfl
  rw [this, ((List.rotate_perm C 1).map d).sum_eq]

theorem along_source {M : Type} [AddCommMonoid M] (d : V → M) (C : List V) : along (fun u _ => d u) C = (C.map d).sum := by
  unfold along
  have : (nexts C).map (fun e => d e.1) = C.map d := by conv_rhs => rw [← nexts_fst C, List.map_map]
                                                        rfl
  rw [this]

theorem along_congr {M : Type} [AddCommMonoid M] {q q' : V → V → M} {C : List V} (hC : IsRing G C)
    (h : ∀ u w, G.Adj u w → q u w = q' u w) : along q C = along q' C := by
  unfold along; exact congrArg _ (List.map_congr_left fun e he => h _ _ (hC.2.2 e he))

theorem along_mono {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {q q' : V → V → M} {C : List V} (hC : IsRing G C)
    (h : ∀ u w, G.Adj u w → q u w ≤ q' u w) : along q C ≤ along q' C := by
  unfold along; exact List.sum_le_sum fun e he => h _ _ (hC.2.2 e he)

theorem along_cast (q : V → V → ℤ) (C : List V) : ((along q C : ℤ) : ℝ) = along (fun u w => (q u w : ℝ)) C := by
  unfold along; push_cast [List.map_map]; rfl

theorem total_congr {M : Type} [AddCommMonoid M] {q q' : V → V → M} (hL : ∀ C ∈ L, IsRing G C)
    (h : ∀ u w, G.Adj u w → q u w = q' u w) : total q L = total q' L := by
  unfold total; exact congrArg _ (List.map_congr_left fun C hC => along_congr (hL C hC) h)

theorem total_mono {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {q q' : V → V → M} (hL : ∀ C ∈ L, IsRing G C)
    (h : ∀ u w, G.Adj u w → q u w ≤ q' u w) : total q L ≤ total q' L := by
  unfold total; exact List.sum_le_sum fun C hC => along_mono (hL C hC) h

theorem total_add {M : Type} [AddCommMonoid M] (q q' : V → V → M) (L : List (List V)) :
    total (fun u w => q u w + q' u w) L = total q L + total q' L := by
  unfold total; rw [← List.sum_map_add]; exact congrArg _ (List.map_congr_left fun C _ => along_add q q' C)

theorem total_diff {M : Type} [AddCommGroup M] (d : V → M) (L : List (List V)) : total (fun u w => d w - d u) L = 0 := by
  unfold total; exact List.sum_eq_zero fun z hz => by obtain ⟨C, -, rfl⟩ := List.mem_map.1 hz; exact along_diff d C

theorem total_cast (q : V → V → ℤ) (L : List (List V)) : ((total q L : ℤ) : ℝ) = total (fun u w => (q u w : ℝ)) L := by
  unfold total; push_cast [List.map_map]
  exact congrArg _ (List.map_congr_left fun C _ => along_cast q C)

theorem ring_of_steps {l : List (Step G)} (h : IsCycle st en l) : IsRing G (l.map st) ∧
    ∀ {M : Type} [AddCommMonoid M] (q : V → V → M), along q (l.map st) = (l.map fun e => q e.1.1 e.1.2).sum := by
  obtain ⟨h1, h2, u, h3⟩ := h
  refine ⟨⟨by simpa using h1, h2, ?_⟩, fun q => ?_⟩
  · rw [nexts_map h3]
    intro e he
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 he
    exact a.2
  · unfold along; rw [nexts_map h3, List.map_map]; rfl

variable [Fintype V]

theorem sum_ringVisits {M : Type} [CommRing M] (d : V → M) (L : List (List V)) :
    ∑ u, (ringVisits L u : M) * d u = total (fun _ w => d w) L := by
  rw [show total (fun _ w => d w) L = (L.map fun C => (C.map d).sum).sum from
    congrArg _ (List.map_congr_left fun C _ => along_target d C)]
  exact sum_uses d L

theorem cover_of_steps {L : List (List (Step G))} (h : IsCover st en r L) : RingCover G r (L.map fun l => l.map st) ∧
    ∀ {M : Type} [AddCommMonoid M] (q : V → V → M), total q (L.map fun l => l.map st) = (L.map fun l => (l.map fun e => q e.1.1 e.1.2).sum).sum := by
  refine ⟨⟨fun C hC => ?_, fun u => ?_⟩, fun q => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hC; exact (ring_of_steps (h.1 l hl)).1
  · have := h.2 u; unfold ringVisits; rw [List.map_map]; exact this
  · unfold total; rw [List.map_map]
    exact congrArg _ (List.map_congr_left fun l hl => (ring_of_steps (h.1 l hl)).2 q)

/-- **The cover and its dual.**  Any costs `q ≥ 0` on the steps.  If every vertex of positive weight has a neighbour, there are a cover by
simple rings and integers `h`, `s` with the same value, so the cover is as cheap as possible (`weak_rings`). -/
theorem strong_rings (hq : ∀ u w, G.Adj u w → 0 ≤ q u w) (hr : ∀ u, r u ≠ 0 → ∃ w, G.Adj u w) :
    ∃ (L : List (List V)) (h s : V → ℤ), RingCover G r L ∧ IsPotential G q h s ∧ total q L = ∑ u, (r u : ℤ) * s u := by
  have ex : ∃ L, IsCover (st (G := G)) en r L := by
    refine cover_exists r fun u hu => ?_
    obtain ⟨w, a⟩ := hr u hu
    exact ⟨[⟨(u, w), a⟩, ⟨(w, u), a.symm⟩], ⟨by simp, by simp [st, a.ne], u, rfl, rfl, rfl⟩, by simp [st]⟩
  obtain ⟨L, h, z, c, h1, h2, h3⟩ := strong_free (st (G := G)) en (fun e => q e.1.1 e.1.2) r (fun e => hq _ _ e.2) ex
  obtain ⟨k1, k2⟩ := cover_of_steps c
  exact ⟨_, h, z, k1, ⟨h1, fun a b ab => h2 ⟨(a, b), ab⟩⟩, by rw [k2 q, ← h3]; rfl⟩

/-- **The converse**: any integers `h`, `s` with the displayed properties bound every cover from below. -/
theorem weak_rings {h s : V → ℤ} (hp : IsPotential G q h s) (hL : RingCover G r L) : ∑ u, (r u : ℤ) * s u ≤ total q L := by
  calc ∑ u, (r u : ℤ) * s u ≤ ∑ u, (ringVisits L u : ℤ) * s u :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hL.2 u) (hp.nonneg u)
    _ = total (fun _ w => s w) L := sum_ringVisits s L
    _ = total (fun u w => s w + (h w - h u)) L := by rw [total_add, total_diff, add_zero]
    _ ≤ total q L := total_mono hL.1 fun u w a => by linarith [hp.step_le u w a]

/-! ### Rings and circulations -/

/-- How often the rings of `L` take the step from `u` to `w`. -/
noncomputable def stepCount (L : List (List V)) (u w : V) : ℕ := uses (L.map nexts) (u, w)

theorem total_steps {M : Type} [CommRing M] (q : V → V → M) (L : List (List V)) :
    total q L = ∑ u, ∑ w, (stepCount L u w : M) * q u w := by
  have := sum_uses (fun e : V × V => q e.1 e.2) (L.map nexts)
  rw [Fintype.sum_prod_type] at this
  unfold stepCount
  rw [this, List.map_map]; rfl

theorem step_out (L : List (List V)) (u : V) : ∑ w, stepCount L u w = ringVisits L u := by
  have h1 := total_steps (fun a _ => if a = u then (1 : ℤ) else 0) L
  have h2 := sum_ringVisits (fun a => if a = u then (1 : ℤ) else 0) L
  have h3 : total (fun a _ => if a = u then (1 : ℤ) else 0) L = total (fun _ a => if a = u then (1 : ℤ) else 0) L := by
    unfold total; exact congrArg _ (List.map_congr_left fun C _ => by rw [along_source, along_target])
  rw [h3, ← h2] at h1
  have h4 : (ringVisits L u : ℤ) = ∑ w, (stepCount L u w : ℤ) := by
    refine Eq.trans (by simp) (h1.trans ?_)
    rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp)]; simp
  exact_mod_cast h4.symm

theorem step_in (L : List (List V)) (u : V) : ∑ w, stepCount L w u = ringVisits L u := by
  have h1 := total_steps (fun _ a => if a = u then (1 : ℤ) else 0) L
  have h2 := sum_ringVisits (fun a => if a = u then (1 : ℤ) else 0) L
  rw [← h2] at h1
  have h4 : (ringVisits L u : ℤ) = ∑ w, (stepCount L w u : ℤ) := by
    refine Eq.trans (by simp) (h1.trans ?_)
    exact Finset.sum_congr rfl fun w _ => by simp
  exact_mod_cast h4.symm

theorem step_adj (hL : ∀ C ∈ L, IsRing G C) {u w : V} (h : stepCount L u w ≠ 0) : G.Adj u w := by
  unfold stepCount uses at h
  rw [List.map_map] at h
  obtain ⟨z, hz, n⟩ := List.exists_mem_ne_zero_of_sum_ne_zero h
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hz
  exact (hL C hC).2.2 (u, w) (List.count_pos_iff.1 (Nat.pos_of_ne_zero n))

/-- The steps of a cover are an integral circulation. -/
theorem flow_of_cover (hL : RingCover G r L) : IsFlow G r (stepCount L) :=
  ⟨fun _ _ => step_adj hL.1, fun u => by rw [step_in, step_out], fun u => by rw [step_out]; exact hL.2 u⟩

/-- **An integral circulation splits into simple rings.** -/
theorem cover_of_flow {f : V → V → ℕ} (hf : IsFlow G r f) : ∃ L, RingCover G r L ∧ stepCount L = f := by
  have key : ∀ (F : V → V → ℤ), (∀ u w, ¬G.Adj u w → F u w = 0) → ∀ g, (∑ e : Step G with st e = g, F e.1.1 e.1.2 = ∑ w, F g w) ∧
      (∑ e : Step G with en e = g, F e.1.1 e.1.2 = ∑ w, F w g) := by
    intro F hF g
    have sub : ∀ q : V × V → ℤ, (∀ e, ¬G.Adj e.1 e.2 → q e = 0) → ∑ e : Step G, q e.1 = ∑ e, q e := by
      intro q hq
      rw [← Finset.sum_subtype (Finset.univ.filter fun e : V × V => G.Adj e.1 e.2) (by simp) q]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => hq e (by simpa using he)
    constructor
    · rw [Finset.sum_filter]
      refine (sub (fun e => if e.1 = g then F e.1 e.2 else 0) fun e he => by simp [hF _ _ he]).trans ?_
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single g (fun b _ hb => by simp [hb]) (by simp)]; simp
    · rw [Finset.sum_filter]
      refine (sub (fun e => if e.2 = g then F e.1 e.2 else 0) fun e he => by simp [hF _ _ he]).trans ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun u _ => by simp
  have hf0 : ∀ u w, ¬G.Adj u w → ((f u w : ℕ) : ℤ) = 0 := fun u w h => by
    by_contra n; exact h (hf.support u w (by exact_mod_cast n))
  have circ : IsCirculation (st (G := G)) en 0 fun e => (f e.1.1 e.1.2 : ℤ) :=
    ⟨fun e => by simp, fun g => by
      rw [(key (fun u w => (f u w : ℤ)) hf0 g).1, (key (fun u w => (f u w : ℤ)) hf0 g).2]; exact_mod_cast hf.conserved g⟩
  obtain ⟨L, k1, k2⟩ := decompose _ _ circ (Int.self_le_toNat _)
  have cov : IsCover (st (G := G)) en r L := ⟨k1, fun u => by
    have h1 := visits_uses st L u
    have h2 : (visits (st (G := G)) L u : ℤ) = ∑ w, (f u w : ℤ) := by
      rw [h1, ← (key (fun u w => (f u w : ℤ)) hf0 u).1]; exact Finset.sum_congr rfl fun e _ => (k2 e).symm
    have h3 := hf.weight_le u
    have : (r u : ℤ) ≤ visits (st (G := G)) L u := by rw [h2]; exact_mod_cast h3
    exact_mod_cast this⟩
  obtain ⟨c1, c2⟩ := cover_of_steps cov
  refine ⟨_, c1, funext fun u => funext fun w => ?_⟩
  by_cases a : G.Adj u w
  · have h1 := c2 (fun u' w' => if u' = u ∧ w' = w then (1 : ℤ) else 0)
    rw [total_steps, ← sum_uses (fun e : Step G => if e.1.1 = u ∧ e.1.2 = w then (1 : ℤ) else 0) L] at h1
    rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp), Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp),
      Finset.sum_eq_single ⟨(u, w), a⟩ (fun b _ hb => ?_) (by simp)] at h1
    · have h2 : (f u w : ℤ) = (uses L ⟨(u, w), a⟩ : ℕ) := k2 ⟨(u, w), a⟩
      simp only [and_self, ite_true, mul_one] at h1
      rw [← h2] at h1; exact_mod_cast h1
    · rw [ite_eq_right, mul_zero]
      rintro ⟨h1, h2⟩; exact hb (Subtype.ext (Prod.ext h1 h2))
  · have h1 : f u w = 0 := by by_contra n; exact a (hf.support u w n)
    rw [h1]; by_contra n; exact a (step_adj c1.1 n)

end rings

end WindingNumber
