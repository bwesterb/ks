import FrameCover.Local

/-! # Counting: missing labels and gaps in bases (no geometry) -/

open Classical

namespace FrameCover

variable {V : Type} {T : Finset (Finset V)}

/-- A partial labelling with three labels, at most once each in every base, each missing from some base. -/
structure Lab (T : Finset (Finset V)) (lab : V → Option (Fin 3)) : Prop where
  three : ∀ t ∈ T, t.card = 3
  inj : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, ∀ i, lab v = some i → lab w = some i → v = w
  miss : ∀ i, ∃ t ∈ T, ∀ v ∈ t, lab v ≠ some i

/-- The bases without label `i`. -/
noncomputable def Mi (T : Finset (Finset V)) (lab : V → Option (Fin 3)) (i : Fin 3) : Finset (Finset V) :=
  {t ∈ T | ∀ v ∈ t, lab v ≠ some i}

/-- The unlabelled rays in bases. -/
noncomputable def gaps (T : Finset (Finset V)) (lab : V → Option (Fin 3)) : Finset V := {v ∈ rays T | lab v = none}

lemma mem_rays {v : V} : v ∈ rays T ↔ ∃ t ∈ T, v ∈ t := by simp [rays]

lemma r_pos {v : V} (h : v ∈ rays T) : 1 ≤ r T v := by
  obtain ⟨t, ht, hv⟩ := mem_rays.1 h
  exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hv⟩⟩

variable {lab : V → Option (Fin 3)}

namespace Lab

/-- In every base there are as many gaps as missing labels. -/
lemma per_base (h : Lab T lab) {t : Finset V} (ht : t ∈ T) :
    (t.filter fun v => lab v = none).card = (Finset.univ.filter fun i => ∀ v ∈ t, lab v ≠ some i).card := by
  have a := Finset.card_eq_sum_card_fiberwise (f := lab) (s := t) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [h.three t ht, Fintype.sum_option] at a
  have b : ∀ i, (t.filter fun v => lab v = some i).card + (if ∀ v ∈ t, lab v ≠ some i then 1 else 0) = 1 := by
    intro i
    by_cases q : ∀ v ∈ t, lab v ≠ some i
    · rw [if_pos q, Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v hv => q v hv)]
    · rw [if_neg q]
      push Not at q
      obtain ⟨v, hv, e⟩ := q
      rw [add_zero, Finset.card_eq_one]
      refine ⟨v, Finset.ext fun w => ?_⟩
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun k => h.inj t ht w k.1 v hv i k.2 e, fun k => k ▸ ⟨hv, e⟩⟩
  have c := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => b i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at c
  rw [Finset.card_filter (fun i => ∀ v ∈ t, lab v ≠ some i)]
  simp only [smul_eq_mul, mul_one] at c
  omega

/-- The number of pairs (gap, base through it) is the number of pairs (label, base without it). -/
lemma total (h : Lab T lab) : ∑ v ∈ gaps T lab, r T v = ∑ i, (Mi T lab i).card := by
  have l : ∑ v ∈ gaps T lab, r T v = ∑ t ∈ T, (t.filter fun v => lab v = none).card := by
    unfold r OneMistake.through
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← Finset.card_filter, ← Finset.card_filter]
    congr 1; ext v
    simp only [gaps, Finset.mem_filter, mem_rays]
    exact ⟨fun k => ⟨k.2, k.1.2⟩, fun k => ⟨⟨⟨t, ht, k.1⟩, k.2⟩, k.1⟩⟩
  rw [l, Finset.sum_congr rfl fun t ht => h.per_base ht]
  unfold Mi
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

lemma Mi_pos (h : Lab T lab) (i : Fin 3) : 1 ≤ (Mi T lab i).card := by
  obtain ⟨t, ht, k⟩ := h.miss i
  exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, k⟩⟩

lemma total_ge (h : Lab T lab) : (Mi T lab 0).card + 2 ≤ ∑ v ∈ gaps T lab, r T v := by
  rw [h.total, Fin.sum_univ_three]
  have := h.Mi_pos 1; have := h.Mi_pos 2; omega

/-- **All missing occurrences**, multiplicities truncated at `m + 2`. -/
lemma trunc (h : Lab T lab) : (Mi T lab 0).card + 2 ≤ ∑ v ∈ gaps T lab, min ((Mi T lab 0).card + 2) (r T v) := by
  by_cases q : ∃ v ∈ gaps T lab, (Mi T lab 0).card + 2 ≤ r T v
  · obtain ⟨v, hv, k⟩ := q
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv)
    rw [min_eq_left k]
  · push Not at q
    rw [Finset.sum_congr rfl fun v hv => min_eq_right (q v hv).le]
    exact h.total_ge

lemma gaps_ne (h : Lab T lab) : (gaps T lab).Nonempty := by
  by_contra q
  have := h.total_ge
  rw [Finset.not_nonempty_iff_eq_empty.1 q] at this; simp at this

/-- Two gaps or more: at least three pairs, also with multiplicities truncated at 2. -/
lemma two (h : Lab T lab) (g : 2 ≤ (gaps T lab).card) : 3 ≤ ∑ v ∈ gaps T lab, min 2 (r T v) := by
  have pos : ∀ v ∈ gaps T lab, 1 ≤ min 2 (r T v) := fun v hv =>
    le_min (by norm_num) (r_pos (Finset.mem_filter.1 hv).1)
  by_cases q : ∃ v ∈ gaps T lab, 2 ≤ r T v
  · obtain ⟨v, hv, k⟩ := q
    rw [← Finset.add_sum_erase _ _ hv, min_eq_left k]
    have : ((gaps T lab).erase v).card ≤ ∑ v ∈ (gaps T lab).erase v, min 2 (r T v) := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun w hw => pos w (Finset.mem_of_mem_erase hw)
    rw [Finset.card_erase_of_mem hv] at this
    omega
  · push Not at q
    have e := h.total_ge
    have := h.Mi_pos 0
    rw [Finset.sum_congr rfl fun v hv => min_eq_right (q v hv).le]
    exact le_trans (by omega) e

/-- A single gap: it is in every base that misses something, and in at least `m + 2` bases. -/
lemma one (h : Lab T lab) {v : V} (g : gaps T lab = {v}) :
    (Mi T lab 0).card + 2 ≤ r T v ∧ ∀ i, ∀ t ∈ Mi T lab i, v ∈ t := by
  refine ⟨by simpa [g] using h.total_ge, fun i t ht => ?_⟩
  rw [Mi, Finset.mem_filter] at ht
  have a := h.per_base ht.1
  have b : 0 < (Finset.univ.filter fun i => ∀ v ∈ t, lab v ≠ some i).card :=
    Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht.2⟩⟩
  rw [← a, Finset.card_pos] at b
  obtain ⟨w, hw⟩ := b
  rw [Finset.mem_filter] at hw
  have : w ∈ gaps T lab := Finset.mem_filter.2 ⟨mem_rays.2 ⟨t, ht.1, hw.1⟩, hw.2⟩
  rw [g, Finset.mem_singleton] at this
  exact this ▸ hw.1

/-- A single gap: a base without label `i` consists of the gap and one ray for each of the other labels. -/
lemma star (h : Lab T lab) {v : V} (g : gaps T lab = {v}) {i : Fin 3} {t : Finset V} (ht : t ∈ Mi T lab i) :
    ∃ m : Fin 3 → V, Function.Injective m ∧ Finset.univ.image m = t ∧ m i = v ∧ ∀ j, j ≠ i → lab (m j) = some j := by
  have hv := (h.one g).2 i t ht
  have hn : lab v = none := (Finset.mem_filter.1 (g ▸ Finset.mem_singleton_self v : v ∈ gaps T lab)).2
  rw [Mi, Finset.mem_filter] at ht
  have a := h.per_base ht.1
  have one' : (t.filter fun v => lab v = none) = {v} := by
    ext w; rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun k => ?_, fun k => k ▸ ⟨hv, hn⟩⟩
    have : w ∈ gaps T lab := Finset.mem_filter.2 ⟨mem_rays.2 ⟨t, ht.1, k.1⟩, k.2⟩
    rwa [g, Finset.mem_singleton] at this
  rw [one', Finset.card_singleton] at a
  obtain ⟨i', hi'⟩ := Finset.card_eq_one.1 a.symm
  have mi : ∀ j, (∀ v ∈ t, lab v ≠ some j) ↔ j = i' := fun j => by
    have := Finset.ext_iff.1 hi' j
    simpa using this
  obtain rfl := (mi i).1 ht.2
  have ex : ∀ j, ∃ w ∈ t, (j = i → w = v) ∧ (j ≠ i → lab w = some j) := by
    intro j
    by_cases q : j = i
    · exact ⟨v, hv, fun _ => rfl, fun k => absurd q k⟩
    · have := (mi j).not.2 q
      push Not at this
      obtain ⟨w, hw, e⟩ := this
      exact ⟨w, hw, fun k => absurd k q, fun _ => e⟩
  choose m m1 m2 m3 using ex
  have inj : Function.Injective m := by
    intro j k e
    by_cases p : j = i <;> by_cases q : k = i
    · rw [p, q]
    · have := m3 k q; rw [← e, m2 j p, hn] at this; cases this
    · have := m3 j p; rw [e, m2 k q, hn] at this; cases this
    · have := m3 j p; rw [e, m3 k q] at this; exact (Option.some.inj this).symm
  refine ⟨m, inj, Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_, m2 i rfl, m3⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw; exact m1 j
  · rw [Finset.card_image_of_injective _ inj, h.three t ht.1]; simp

end Lab

end FrameCover
