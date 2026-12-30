import TwoAverages.Statement
import Mathlib.Combinatorics.Hall.Basic

/-! # The second experiment: the charge is at least 1 (Hall's theorem) -/

set_option linter.unusedSectionVars false

open Classical

namespace TwoAverages

section
variable {ι V ε : Type} [Fintype ι] [Fintype ε] (S : ι → Finset V) (s t : ε → ι × V)

/-- The contacts with both ends in the bases of `J`. -/
noncomputable def inside (J : Finset ι) : Finset ε := {e | (s e).1 ∈ J ∧ (t e).1 ∈ J}

/-- The bases of `J` with two candidates. -/
noncomputable def twos (J : Finset ι) : Finset ι := {i ∈ J | (S i).card = 2}

/-- Every choice of candidates chooses both ends of a contact inside `J`. -/
def Bad (J : Finset ι) : Prop :=
  ∀ f : ι → V, (∀ i, f i ∈ S i) → ∃ e ∈ inside s t J, f (s e).1 = (s e).2 ∧ f (t e).1 = (t e).2

variable {S s t}

/-- In a smallest bad collection every candidate of a base with two candidates has a contact. -/
lemma involved {J : Finset ι} (hJ : Bad S s t J) (hmin : ∀ J' ⊂ J, ¬Bad S s t J') {i : ι} (hi : i ∈ J)
    {v : V} (hv : v ∈ S i) : ∃ e ∈ inside s t J, s e = (i, v) ∨ t e = (i, v) := by
  by_contra hc
  push Not at hc
  have := hmin _ (Finset.erase_ssubset hi)
  unfold Bad at this
  push Not at this
  obtain ⟨f, hf, no⟩ := this
  obtain ⟨e, he, h1, h2⟩ := hJ (Function.update f i v) (fun j => by
    by_cases h : j = i
    · subst h; simpa using hv
    · simpa [Function.update_of_ne h] using hf j)
  have ne1 : (s e).1 ≠ i := fun h => (hc e he).1 (Prod.ext h (by rw [← h1, h]; simp))
  have ne2 : (t e).1 ≠ i := fun h => (hc e he).2 (Prod.ext h (by rw [← h2, h]; simp))
  rw [Function.update_of_ne ne1] at h1
  rw [Function.update_of_ne ne2] at h2
  refine no e ?_ h1 h2
  simp only [inside, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact ⟨Finset.mem_erase.2 ⟨ne1, he.1⟩, Finset.mem_erase.2 ⟨ne2, he.2⟩⟩

/-- **More contacts than bases with two candidates**, in a smallest bad collection. -/
lemma more (hS : ∀ i, (S i).card = 1 ∨ (S i).card = 2) (st : ∀ e, (s e).1 ≠ (t e).1) {J : Finset ι}
    (hJ : Bad S s t J) (hmin : ∀ J' ⊂ J, ¬Bad S s t J') : (twos S J).card + 1 ≤ (inside s t J).card := by
  by_contra hc
  have hc : (inside s t J).card ≤ (twos S J).card := by omega
  have ne : ∀ i, (S i).Nonempty := fun i => Finset.card_pos.1 (by rcases hS i with h | h <;> omega)
  let exc : Finset ι → ℤ := fun I => (inside s t I).card - (twos S I).card
  -- a proper part with the greatest excess
  obtain ⟨I, hIJ, hImax⟩ : ∃ I ⊂ J, ∀ I' ⊆ J, exc I' ≤ exc I := by
    obtain ⟨I, hI, hm⟩ := J.powerset.exists_max_image exc ⟨∅, by simp⟩
    have hI := Finset.mem_powerset.1 hI
    by_cases h : I = J
    · subst h
      refine ⟨∅, ?_, fun I' h' => (hm I' (Finset.mem_powerset.2 h')).trans ?_⟩
      · rw [Finset.empty_ssubset]
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        subst he
        obtain ⟨e, he, -⟩ := hJ (fun i => (ne i).choose) fun i => (ne i).choose_spec
        simp [inside] at he
      · simp only [exc]
        have : (inside s t ∅).card = 0 := by simp [inside]
        have : (twos S ∅).card = 0 := by simp [twos]
        omega
    · exact ⟨I, lt_of_le_of_ne hI h, fun I' h' => hm I' (Finset.mem_powerset.2 h')⟩
  have := hmin I hIJ
  unfold Bad at this
  push Not at this
  obtain ⟨f, hf, no⟩ := this
  -- the remaining contacts get different bases outside `I`
  let R := {e : ε // e ∈ inside s t J ∧ e ∉ inside s t I}
  let nb : R → Finset ι := fun e => {i ∈ J | i ∉ I ∧ (S i).card = 2 ∧ (i = (s e.1).1 ∨ i = (t e.1).1)}
  obtain ⟨g, ginj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nb).1 (by
    intro F
    let I' := I ∪ (F.image fun e => (s e.1).1) ∪ (F.image fun e => (t e.1).1)
    have sub : I' ⊆ J := by
      intro i hi
      simp only [I', Finset.mem_union, Finset.mem_image] at hi
      rcases hi with (h | ⟨e, -, rfl⟩) | ⟨e, -, rfl⟩
      · exact hIJ.1 h
      · exact (Finset.mem_filter.1 e.2.1).2.1
      · exact (Finset.mem_filter.1 e.2.1).2.2
    have h := hImax I' sub
    have h1 : (inside s t I).card + F.card ≤ (inside s t I').card := by
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩ (s := F), ← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card fun e he => ?_
        rcases Finset.mem_union.1 he with h | h
        · have := (Finset.mem_filter.1 h).2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [I', this.1], by simp [I', this.2]⟩
        · obtain ⟨e', h', rfl⟩ := Finset.mem_map.1 h
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h'))
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun e : R => (t e.1).1) h')
      · rw [Finset.disjoint_left]
        intro e h h'
        obtain ⟨e', -, rfl⟩ := Finset.mem_map.1 h'
        exact e'.2.2 h
    have h2 : (twos S I').card ≤ (twos S I).card + (F.biUnion nb).card := by
      refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_union_le _ _)
      obtain ⟨hi, c2⟩ := Finset.mem_filter.1 hi
      by_cases iI : i ∈ I
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨iI, c2⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ?_)
        have iJ := sub hi
        simp only [I', Finset.mem_union, Finset.mem_image] at hi
        rcases hi with (h | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
        · exact absurd h iI
        · exact ⟨e, he, Finset.mem_filter.2 ⟨iJ, iI, c2, Or.inl rfl⟩⟩
        · exact ⟨e, he, Finset.mem_filter.2 ⟨iJ, iI, c2, Or.inr rfl⟩⟩
    simp only [exc] at h
    omega)
  have ch : ∀ i, ∃ v ∈ S i, (i ∈ I → v = f i) ∧ ∀ e, g e = i → (i = (s e.1).1 → v ≠ (s e.1).2) ∧
      (i = (t e.1).1 → v ≠ (t e.1).2) := by
    intro i
    by_cases h : ∃ e, g e = i
    · obtain ⟨e, rfl⟩ := h
      obtain ⟨-, nI, c2, en⟩ := Finset.mem_filter.1 (hg e)
      have other : ∀ w, ∃ v ∈ S (g e), v ≠ w := fun w =>
        Finset.exists_mem_ne (by omega) w
      rcases en with h | h
      · obtain ⟨v, hv, ne⟩ := other (s e.1).2
        refine ⟨v, hv, fun h => absurd h nI, fun e' h' => ?_⟩
        rw [ginj h']
        exact ⟨fun _ => ne, fun h' => absurd (h.symm.trans h') (st e.1)⟩
      · obtain ⟨v, hv, ne⟩ := other (t e.1).2
        refine ⟨v, hv, fun h => absurd h nI, fun e' h' => ?_⟩
        rw [ginj h']
        exact ⟨fun h' => absurd (h'.symm.trans h) (st e.1), fun _ => ne⟩
    · exact ⟨f i, hf i, fun _ => rfl, fun e he => absurd ⟨e, he⟩ h⟩
  choose f' hf' h1 h2 using ch
  obtain ⟨e, he, a, b⟩ := hJ f' hf'
  by_cases hI : e ∈ inside s t I
  · obtain ⟨-, i1, i2⟩ := Finset.mem_filter.1 hI
    exact no e hI (by rw [← h1 _ i1]; exact a) (by rw [← h1 _ i2]; exact b)
  · have hh := h2 _ ⟨e, he, hI⟩ rfl
    rcases (Finset.mem_filter.1 (hg ⟨e, he, hI⟩)).2.2.2 with h | h
    · exact hh.1 h (by rw [h]; exact a)
    · exact hh.2 h (by rw [h]; exact b)

/-- The number of contacts inside `J` at an occurrence. -/
noncomputable def cnt (s t : ε → ι × V) (J : Finset ι) (a : ι × V) : ℕ :=
  ((inside s t J).filter fun e => s e = a).card + ((inside s t J).filter fun e => t e = a).card

lemma sum_cnt (hs : ∀ e, (s e).2 ∈ S (s e).1) (ht : ∀ e, (t e).2 ∈ S (t e).1) (J : Finset ι) :
    ∑ i ∈ J, ∑ v ∈ S i, cnt s t J (i, v) = 2 * (inside s t J).card := by
  have h : ∀ u : ε → ι × V, (∀ e, (u e).2 ∈ S (u e).1) → (∀ e ∈ inside s t J, (u e).1 ∈ J) →
      ∑ i ∈ J, ∑ v ∈ S i, ((inside s t J).filter fun e => u e = (i, v)).card = (inside s t J).card := by
    intro u hu hJ
    rw [Finset.sum_sigma', Finset.card_eq_sum_card_fiberwise (f := fun e => (⟨(u e).1, (u e).2⟩ : (_ : ι) × V))
      (t := J.sigma S)]
    · refine Finset.sum_congr rfl fun a _ => ?_
      congr 1; ext e
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      obtain ⟨i, v⟩ := a
      rw [Prod.ext_iff]; simp
    · intro e he
      exact Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨hJ e he, hu e⟩)
  unfold cnt
  simp only [Finset.sum_add_distrib]
  rw [h s hs fun e he => (Finset.mem_filter.1 he).2.1, h t ht fun e he => (Finset.mem_filter.1 he).2.2]
  ring

/-- The abstract form: any finite list of contacts between candidates. -/
theorem charge_edges (hS : ∀ i, (S i).card = 1 ∨ (S i).card = 2) (st : ∀ e, (s e).1 ≠ (t e).1)
    (hs : ∀ e, (s e).2 ∈ S (s e).1) (ht : ∀ e, (t e).2 ∈ S (t e).1)
    (no : ∀ f : ι → V, (∀ i, f i ∈ S i) → ∃ e, f (s e).1 = (s e).2 ∧ f (t e).1 = (t e).2) :
    2 ≤ ∑ i, ∑ v ∈ S i, (if (S i).card = 1 then cnt s t Finset.univ (i, v) else cnt s t Finset.univ (i, v) - 1) := by
  have bad : Bad S s t Finset.univ := fun f hf => by
    obtain ⟨e, he⟩ := no f hf; exact ⟨e, by simp [inside], he⟩
  obtain ⟨J, hJ, hmin⟩ : ∃ J, Bad S s t J ∧ ∀ J' ⊂ J, ¬Bad S s t J' := by
    have wf := Finset.isWellFounded_ssubset (α := ι)
    obtain ⟨J, h, m⟩ := wf.has_min {J | Bad S s t J} ⟨_, bad⟩
    exact ⟨J, h, fun J' h' b => m J' b h'⟩
  have m := more hS st hJ hmin
  have mono : ∀ a, cnt s t J a ≤ cnt s t Finset.univ a := fun a =>
    Nat.add_le_add (Finset.card_le_card (Finset.filter_subset_filter _ fun e _ => by simp [inside]))
      (Finset.card_le_card (Finset.filter_subset_filter _ fun e _ => by simp [inside]))
  have pos : ∀ i ∈ J, ∀ v ∈ S i, 1 ≤ cnt s t J (i, v) := by
    intro i hi v hv
    obtain ⟨e, he, h⟩ := involved hJ hmin hi hv
    unfold cnt
    rcases h with h | h
    · have : 0 < ((inside s t J).filter fun e => s e = (i, v)).card := Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, h⟩⟩
      omega
    · have : 0 < ((inside s t J).filter fun e => t e = (i, v)).card := Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, h⟩⟩
      omega
  have one : ∀ i ∈ J, ∑ v ∈ S i, cnt s t J (i, v) ≤ (∑ v ∈ S i, (if (S i).card = 1 then
      cnt s t Finset.univ (i, v) else cnt s t Finset.univ (i, v) - 1)) + if (S i).card = 2 then 2 else 0 := by
    intro i hi
    rcases hS i with h | h
    · simp only [h, ite_true]
      exact (Finset.sum_le_sum fun v _ => mono _).trans (Nat.le_add_right _ _)
    · simp only [h, ite_true, show ¬((2:ℕ) = 1) by omega, ite_false]
      have : (∑ v ∈ S i, (cnt s t Finset.univ (i, v) - 1)) + 2 = ∑ v ∈ S i, (cnt s t Finset.univ (i, v) - 1 + 1) := by
        rw [Finset.sum_add_distrib]; simp [h]
      rw [this]
      refine Finset.sum_le_sum fun v hv => ?_
      have := pos i hi v hv; have := mono (i, v); omega
  have tot := Finset.sum_le_sum one
  rw [sum_cnt hs ht, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at tot
  have : {i ∈ J | (S i).card = 2}.card = (twos S J).card := rfl
  rw [this] at tot
  have big := Finset.sum_le_sum_of_subset (f := fun i => ∑ v ∈ S i, (if (S i).card = 1 then
      cnt s t Finset.univ (i, v) else cnt s t Finset.univ (i, v) - 1)) (Finset.subset_univ J)
  omega

end

/-- **The charge is at least 1.** -/
theorem charge : ChargeTheorem := by
  intro ι V _ S C hS sy ne no
  let e := Fintype.equivFin ι
  let ε := {q : (ι × V) × (ι × V) // e q.1.1 < e q.2.1 ∧ q.1.2 ∈ S q.1.1 ∧ q.2.2 ∈ S q.2.1 ∧ C q.1 q.2}
  have : Finite ε := by
    let g : ε → (Σ i, {v // v ∈ S i}) × (Σ i, {v // v ∈ S i}) := fun q =>
      (⟨q.1.1.1, q.1.1.2, q.2.2.1⟩, ⟨q.1.2.1, q.1.2.2, q.2.2.2.1⟩)
    let g' : (Σ i, {v // v ∈ S i}) × (Σ i, {v // v ∈ S i}) → (ι × V) × (ι × V) := fun r => ((r.1.1, r.1.2.1), (r.2.1, r.2.2.1))
    exact Finite.of_injective g fun q q' h => Subtype.ext (congrArg g' h)
  have := Fintype.ofFinite ε
  have h := charge_edges (S := S) (s := fun q : ε => q.1.1) (t := fun q : ε => q.1.2) hS
    (fun q h => by have := q.2.1; rw [h] at this; exact lt_irrefl _ this) (fun q => q.2.2.1) (fun q => q.2.2.2.1)
    (fun f hf => by
      obtain ⟨i, j, h⟩ := no f hf
      rcases lt_trichotomy (e i) (e j) with l | l | l
      · exact ⟨⟨((i, f i), (j, f j)), l, hf i, hf j, h⟩, rfl, rfl⟩
      · exact absurd (e.injective l) (ne _ _ h)
      · exact ⟨⟨((j, f j), (i, f i)), l, hf j, hf i, sy _ _ h⟩, rfl, rfl⟩)
  refine h.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v hv => ?_)
  have key : cnt (fun q : ε => q.1.1) (fun q : ε => q.1.2) Finset.univ (i, v) ≤ load S C (i, v) := by
    have e : load S C (i, v) = ((Finset.univ.sigma S).filter fun b => C (i, v) (b.1, b.2)).card := by
      unfold load
      rw [← Finset.card_sigma]
      congr 1; ext ⟨j, w⟩; simp
    rw [e, ← Finset.card_map ⟨fun b : (_ : ι) × V => (b.1, b.2), fun b b' h => by
      obtain ⟨j, w⟩ := b; obtain ⟨j', w'⟩ := b'; simpa using h⟩]
    unfold cnt
    rw [← Finset.card_image_of_injOn (s := Finset.filter (fun q : ε => q.1.1 = (i, v)) _) (f := fun q : ε => q.1.2),
      ← Finset.card_image_of_injOn (s := Finset.filter (fun q : ε => q.1.2 = (i, v)) _) (f := fun q : ε => q.1.1),
      ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun b hb => Finset.mem_map.2 ⟨⟨b.1, b.2⟩, Finset.mem_filter.2 ?_, rfl⟩
      rw [Finset.mem_sigma]
      rcases Finset.mem_union.1 hb with h | h
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
        have := (Finset.mem_filter.1 hq).2
        exact ⟨⟨Finset.mem_univ _, q.2.2.2.1⟩, by rw [← this]; exact q.2.2.2.2⟩
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
        have := (Finset.mem_filter.1 hq).2
        exact ⟨⟨Finset.mem_univ _, q.2.2.1⟩, by rw [← this]; exact sy _ _ q.2.2.2.2⟩
    · rw [Finset.disjoint_left]
      intro b h1 h2
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨q', hq', h⟩ := Finset.mem_image.1 h2
      have a := (Finset.mem_filter.1 hq).2
      have a' := (Finset.mem_filter.1 hq').2
      have l := q.2.1; have l' := q'.2.1
      rw [a] at l; rw [a', h] at l'
      exact lt_asymm l l'
    · intro q hq q' hq' h
      have a := (Finset.mem_filter.1 hq).2; have a' := (Finset.mem_filter.1 hq').2
      exact Subtype.ext (Prod.ext h (a.trans a'.symm))
    · intro q hq q' hq' h
      have a := (Finset.mem_filter.1 hq).2; have a' := (Finset.mem_filter.1 hq').2
      exact Subtype.ext (Prod.ext (a.trans a'.symm) h)
  unfold twiceCharge
  simp only
  split <;> omega

end TwoAverages
