import OneFullTriple.Rays

/-!
# One full triple and eight binary pairs always extend: main theorems (math-model 056ah)

No hypothesis is left; everything is by hand.  Section 1 with its sharp bound: `overlap_le` in `Turns.lean`, `Sharp.lean`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace OneFullTriple

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {v : H}

theorem active_smul {r : ℝ} (hr : r ≠ 0) (t : Finset H) : active (r • v) t = active v t := by
  unfold active
  refine Finset.filter_congr fun y _ => ?_
  rw [real_inner_smul_left, mul_ne_zero_iff]
  simp [hr]

/-- **The general theorem**, in any real inner product space `H`.  Let `v ≠ 0`, and let `F` be a finite list of orthogonal sets, each with
`v` in its span and with at most three members that are not orthogonal to `v`; at most one of them has three.  If there is such a
one, let at most eight members of `F` have exactly two rays that are not orthogonal to `v`.  Then some selection of rays contains
`v` and exactly one ray of every member of `F`. -/
theorem select (hv : v ≠ 0) (F : Finset (Finset H)) (hF : ∀ t ∈ F, Spans v t) (h3 : ∀ t ∈ F, (active v t).card ≤ 3)
    (h1 : ∀ s ∈ F, ∀ t ∈ F, (active v s).card = 3 → (active v t).card = 3 → s = t)
    (h8 : (∃ t ∈ F, (active v t).card = 3) → (pairSets v F).card ≤ 8) :
    ∃ c : H → Prop, IsSelection c ∧ c v ∧ ∀ t ∈ F, ∃! y, y ∈ t ∧ c y := by
  have n0 := norm_pos_iff.2 hv
  have i0 := inv_ne_zero n0.ne'
  obtain ⟨c, h, hc, hm⟩ := select_unit (e := ‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']) F
    (fun t ht => ⟨(hF t ht).ne_zero, (hF t ht).orth, Submodule.smul_mem _ _ (hF t ht).span⟩) (by simpa only [active_smul i0] using h3)
    (by simpa only [active_smul i0] using h1) (by simpa only [pairSets, active_smul i0] using h8)
  exact ⟨c, h, (h.line _ v i0).1 hc, hm⟩

/-- With one full member, a list of at most nine has at most eight binary pairs. -/
theorem pairs_le {F : Finset (Finset H)} (h : ∃ t ∈ F, (active v t).card = 3) (h9 : F.card ≤ 9) : (pairSets v F).card ≤ 8 := by
  classical
  obtain ⟨t, ht, t3⟩ := h
  have : (pairSets v F).card ≤ (F.erase t).card := Finset.card_le_card fun s hs => by
    obtain ⟨hs, s2⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_erase.2 ⟨by rintro rfl; omega, hs⟩
  rw [Finset.card_erase_of_mem ht] at this
  omega

/-- **Section 1 (1) for rays.**  Let no member of `F` have more than two rays that are not orthogonal to `v`, and let `r` be a ray not orthogonal
to `v`.  If no selection contains `v`, `r` and a ray of every member of `F`, then `F` has at least two members, and the squared
cosine of `v` and `r` is at most `c_b`, `b = |F|`. -/
theorem overlap_rays (hv : v ≠ 0) (F : Finset (Finset H)) (hF : ∀ t ∈ F, Spans v t) (h2 : ∀ t ∈ F, (active v t).card ≤ 2)
    {r : H} (hr : ⟪v, r⟫_ℝ ≠ 0) (h : ¬∃ c : H → Prop, IsSelection c ∧ c v ∧ c r ∧ ∀ t ∈ F, ∃! y, y ∈ t ∧ c y) :
    2 ≤ F.card ∧ ⟪v, r⟫_ℝ ^ 2 / (‖v‖ ^ 2 * ‖r‖ ^ 2) ≤ bound F.card := by
  have n0 := norm_pos_iff.2 hv
  have i0 := inv_ne_zero n0.ne'
  have := overlap_unit (e := ‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']) F
    (fun t ht => ⟨(hF t ht).ne_zero, (hF t ht).orth, Submodule.smul_mem _ _ (hF t ht).span⟩) (by simpa only [active_smul i0] using h2)
    (r := r) (by rw [real_inner_smul_left]; exact mul_ne_zero i0 hr)
    fun ⟨c, a, b, d, f⟩ => h ⟨c, a, (a.line _ v i0).1 b, d, f⟩
  refine ⟨this.1, le_trans (le_of_eq ?_) this.2⟩
  rw [real_inner_smul_left, mul_pow, inv_pow]
  field_simp

/-- **Without a full triple any number of bases extends**: if every member of `F` has at most two rays that are not orthogonal to `v`,
then `v` can be selected. -/
theorem select_pairs (hv : v ≠ 0) (F : Finset (Finset H)) (hF : ∀ t ∈ F, Spans v t) (h2 : ∀ t ∈ F, (active v t).card ≤ 2) :
    ∃ c : H → Prop, IsSelection c ∧ c v ∧ ∀ t ∈ F, ∃! y, y ∈ t ∧ c y :=
  select hv F hF (fun t ht => (h2 t ht).trans (by norm_num)) (fun s hs _ _ h _ => absurd (h2 s hs) (by omega))
    fun ⟨t, ht, h⟩ => absurd (h2 t ht) (by omega)

end General

/-! ### Three dimensions -/

/-- Three nonzero orthogonal vectors span ℝ³. -/
theorem spans_of_base {b : Fin 3 → E} (hb : TenRequired.IsBase b) (v : E) : Spans v (Finset.univ.image b) := by
  refine ⟨fun y hy => ?_, fun y hy z hz ne => ?_, ?_⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy; exact hb.ne_zero k
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hz
    exact hb.orth k l fun e => ne (congrArg b e)
  · have li : LinearIndependent ℝ b := linearIndependent_of_ne_zero_of_inner_eq_zero hb.ne_zero fun k l h => hb.orth k l h
    have := li.span_eq_top_of_card_eq_finrank (by simp)
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, this]
    trivial

/-- **Math-model 056ah.**  A ray `v` of ℝ³ and a list of at most nine orthogonal triples (they may share rays or coincide), of which at
most one consists entirely of rays distinct from `v` and not orthogonal to `v`.  Then there is a colouring of all rays of ℝ³, no two
orthogonal rays selected, in which `v` is selected and exactly one ray of every listed triple is. -/
theorem one_full_triple {v : E} (hv : v ≠ 0) {n : ℕ} (hn : n ≤ 9) (b : Fin n → Fin 3 → E) (hb : ∀ i, TenRequired.IsBase (b i))
    (h1 : ∀ i j, (∀ k, ⟪v, b i k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b i k ≠ r • v) → (∀ k, ⟪v, b j k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b j k ≠ r • v) → i = j) :
    ∃ c : E → Prop, TenRequired.IsColouring c ∧ c v ∧ ∀ i, ∃! k, c (b i k) := by
  classical
  have inj : ∀ i, Function.Injective (b i) := by
    intro i k l e
    by_contra hne
    have := (hb i).orth k l hne
    rw [e, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at this
    exact (hb i).ne_zero l this
  have c3 : ∀ i, (Finset.univ.image (b i)).card = 3 := fun i => by rw [Finset.card_image_of_injective _ (inj i)]; simp
  have full : ∀ i, (active v (Finset.univ.image (b i))).card = 3 → ∀ k, ⟪v, b i k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b i k ≠ r • v := by
    intro i h
    have e : active v (Finset.univ.image (b i)) = Finset.univ.image (b i) := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [h, c3])
    have a : ∀ k, ⟪v, b i k⟫_ℝ ≠ 0 := fun k => (Finset.mem_filter.1 (show b i k ∈ active _ _ from e ▸ Finset.mem_image_of_mem (b i) (Finset.mem_univ k))).2
    refine fun k => ⟨a k, fun r hr => a (k + 1) ?_⟩
    have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at hr; exact (hb i).ne_zero k hr
    have := (hb i).orth k (k + 1) ((by decide : ∀ k : Fin 3, k ≠ k + 1) k)
    rw [hr, real_inner_smul_left] at this
    exact (mul_eq_zero.1 this).resolve_left r0
  obtain ⟨c, h, hc, hm⟩ := select hv (Finset.univ.image fun i => Finset.univ.image (b i))
    (fun t ht => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; exact spans_of_base (hb i) v)
    (fun t ht => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; exact (Finset.card_filter_le _ _).trans (c3 i).le)
    (fun s hs t ht h h' => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
      rw [h1 i j (full i h) (full j h')])
    fun h => pairs_le h (Finset.card_image_le.trans (by simpa using hn))
  refine ⟨c, ⟨h.line, h.orth⟩, hc, fun i => ?_⟩
  obtain ⟨y, ⟨hy, cy⟩, u⟩ := hm _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨k, cy, fun l hl => inj i (u _ ⟨Finset.mem_image_of_mem _ (Finset.mem_univ l), hl⟩)⟩

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)}

open Classical in
/-- Both cases together: at most one full base, and at most nine bases if there is a full one. -/
theorem not_forces' (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : (∃ t ∈ F, IsFull x v t) → F.card ≤ 9)
    (h1 : (F.filter (IsFull x v)).card ≤ 1) : ¬Forces x F v := by
  have inj : Function.Injective x := fun a b h => by
    by_contra hne
    exact hx.not_parallel a b hne 1 (by rw [one_smul, h])
  have orth : ∀ t ∈ F, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ⟪x a, x b⟫_ℝ = 0 := fun t ht a ha b hb ne => ((hF t ht).isClique ha hb ne).2
  have full : ∀ t ∈ F, (active (x v) (t.image x)).card = 3 → IsFull x v t := by
    intro t ht h a ha
    have c3 : (t.image x).card = 3 := by rw [Finset.card_image_of_injective _ inj]; exact (hF t ht).card_eq
    have e : active (x v) (t.image x) = t.image x := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [h, c3])
    have act : ∀ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0 := fun a ha => (Finset.mem_filter.1 (show x a ∈ active _ _ from e ▸ Finset.mem_image_of_mem x ha)).2
    refine ⟨?_, act a ha⟩
    rintro rfl
    obtain ⟨b, hb, ne⟩ := Finset.exists_mem_ne (by rw [(hF t ht).card_eq]; norm_num) a
    exact act b hb (orth t ht a ha b hb ne.symm)
  obtain ⟨c, h, hc, hm⟩ := select (hx.ne_zero v) (F.image fun t => t.image x)
    (fun t ht => by
      replace ht := Finset.mem_image.1 ht
      obtain ⟨t, ht, rfl⟩ := ht
      obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := Finset.card_eq_three.1 (hF t ht).card_eq
      have O := orth _ ht
      have hb : TenRequired.IsBase ![x a, x b, x d] := by
        have h1 := O a (by simp) b (by simp) ab
        have h2 := O a (by simp) d (by simp) ad
        have h3 := O b (by simp) d (by simp) bd
        refine ⟨fun k => by fin_cases k <;> exact hx.ne_zero _, fun k l hkl => ?_⟩
        fin_cases k <;> fin_cases l
        exacts [absurd rfl hkl, h1, h2, (real_inner_comm _ _).trans h1, absurd rfl hkl, h3, (real_inner_comm _ _).trans h2,
          (real_inner_comm _ _).trans h3, absurd rfl hkl]
      have := spans_of_base hb (x v)
      convert this using 1
      ext y
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and, Fin.exists_fin_succ, exists_eq_or_imp,
        exists_eq_left]
      simp)
    (fun t ht => by
      replace ht := Finset.mem_image.1 ht
      obtain ⟨t, ht, rfl⟩ := ht
      exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (hF t ht).card_eq.le))
    (fun s hs t ht h h' => by
      replace hs := Finset.mem_image.1 hs
      obtain ⟨s, hs, rfl⟩ := hs
      replace ht := Finset.mem_image.1 ht
      obtain ⟨t, ht, rfl⟩ := ht
      rw [Finset.card_le_one.1 h1 s (Finset.mem_filter.2 ⟨hs, full s hs h⟩) t (Finset.mem_filter.2 ⟨ht, full t ht h'⟩)])
    fun ⟨t, ht, h⟩ => pairs_le ⟨t, ht, h⟩ <| by
      replace ht := Finset.mem_image.1 ht
      obtain ⟨t, ht, rfl⟩ := ht
      exact Finset.card_image_le.trans (h9 ⟨t, ht, full t ht h⟩)
  intro hf
  obtain ⟨t, ht, miss⟩ := hf {a | c (x a)} (fun a ha b hb _ hab => h.orth _ _ (hx.ne_zero a) (hx.ne_zero b) hab ⟨ha, hb⟩) hc
  obtain ⟨y, ⟨hy, cy⟩, -⟩ := hm _ (Finset.mem_image_of_mem _ ht)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
  exact miss a ha cy

open Classical in
/-- **056ah in the terms of `Cutting` and `NineRequired`**: at most nine bases, of which at most one is full, do not forbid `v` at one.
(Bases through `v` are allowed.) -/
theorem not_forces (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card ≤ 9) (h1 : (F.filter (IsFull x v)).card ≤ 1) : ¬Forces x F v :=
  not_forces' hx hF (fun _ => h9) h1

open Classical in
/-- **Corollary**: nine bases (or fewer) that forbid `v` at one contain at least two full ones.  Any number of rays. -/
theorem two_full (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card ≤ 9) (hf : Forces x F v) : 2 ≤ (F.filter (IsFull x v)).card := by
  by_contra h
  exact not_forces hx hF h9 (by omega) hf

open Classical in
/-- **Without a full base nothing is forced**, whatever the number of bases. -/
theorem one_full_of_forces (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hf : Forces x F v) : 1 ≤ (F.filter (IsFull x v)).card := by
  by_contra h
  have h0 : (F.filter (IsFull x v)).card = 0 := by omega
  refine not_forces' hx hF (fun ⟨t, ht, hh⟩ => ?_) (by omega) hf
  exact absurd (Finset.mem_filter.2 ⟨ht, hh⟩) (by rw [Finset.card_eq_zero.1 h0]; exact Finset.notMem_empty t)

open Classical in
/-- **Corollary**: bases that forbid `v` at one, with just one full base, contain at least nine others that are not full and miss `v`
(each leaves a pair of active choices). -/
theorem nine_pairs (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hf : Forces x F v) (h1 : (F.filter (IsFull x v)).card = 1) :
    9 ≤ (F.filter fun t => ¬IsFull x v t ∧ v ∉ t).card := by
  by_contra h
  have e : F.filter (fun t => v ∉ t) = F.filter (IsFull x v) ∪ F.filter fun t => ¬IsFull x v t ∧ v ∉ t := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter]
    have : IsFull x v t → v ∉ t := fun h hv => (h v hv).1 rfl
    tauto
  have c := Finset.card_union_le (F.filter (IsFull x v)) (F.filter fun t => ¬IsFull x v t ∧ v ∉ t)
  rw [← e] at c
  refine not_forces (v := v) (F := F.filter fun t => v ∉ t) hx (fun t ht => hF t (Finset.mem_filter.1 ht).1) (by omega) ?_ fun d hd hv => ?_
  · refine le_trans (Finset.card_le_card fun t ht => ?_) h1.le
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1, h2⟩
  · obtain ⟨t, ht, hm⟩ := hf d hd hv
    exact ⟨t, by simpa using ⟨ht, fun h => hm v h hv⟩, hm⟩

end OneFullTriple
