import Specialize.Statement
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Constructions

/-! # Compactness and minimal lists of triples, for any relation -/

namespace Specialize

variable {V : Type}

/-- Three different, pairwise related labels. -/
def Tri (R : V → V → Prop) (b : Fin 3 → V) : Prop := ∀ i j, i ≠ j → b i ≠ b j ∧ R (b i) (b j)

/-- Finitely many triples have no colouring already, also if `V` is infinite. -/
theorem exists_finite {R : V → V → Prop} (hs : ∀ v w, R v w → R w v) (h : NoColouring R) : ∃ T : Finset (Fin 3 → V),
    (∀ b ∈ T, Tri R b) ∧ ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ¬R v w) → ∃ b ∈ T, ∀ i, b i ∉ c := by
  classical
  let K : Set (V → Bool) := {c | ∀ v w, c v = true → c w = true → v ≠ w → ¬R v w}
  let B := {b : Fin 3 → V // Tri R b}
  let Z : B → Set (V → Bool) := fun b => {c | ∃ i, c (b.1 i) = true}
  have ev : ∀ v, IsClosed {c : V → Bool | c v = true} := fun v => isClosed_eq (continuous_apply v) continuous_const
  have ev' : ∀ v, IsClosed {c : V → Bool | ¬c v = true} := fun v => by
    have : {c : V → Bool | ¬c v = true} = {c | c v = false} := by ext c; simp
    rw [this]; exact isClosed_eq (continuous_apply v) continuous_const
  have hK : IsClosed K := by
    have : K = ⋂ v, ⋂ w, ({c | ¬c v = true} ∪ ({c | ¬c w = true} ∪ {_c | v ≠ w → ¬R v w})) := by
      ext c; simp only [K, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
      exact forall_congr' fun v => forall_congr' fun w => by tauto
    rw [this]
    exact isClosed_iInter fun v => isClosed_iInter fun w => (ev' v).union ((ev' w).union isClosed_const)
  have hZ : ∀ b, IsClosed (Z b) := fun b => by
    have : Z b = ⋃ i, {c | c (b.1 i) = true} := by ext c; simp [Z]
    rw [this]; exact isClosed_iUnion_of_finite fun i => ev _
  have e : K ∩ ⋂ b, Z b = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro c ⟨hc, hb⟩
    obtain ⟨p, q, r, npq, npr, nqr, pq, pr, qr, hp, hq, hr⟩ := h {v | c v = true} (fun v hv w hw => hc v w hv hw)
    have ax : Tri R ![p, q, r] := by
      have := hs _ _ pq; have := hs _ _ pr; have := hs _ _ qr
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact ⟨‹_›, ‹_›⟩ | exact ⟨Ne.symm ‹_›, ‹_›⟩
    obtain ⟨i, hi⟩ := Set.mem_iInter.1 hb ⟨_, ax⟩
    fin_cases i
    exacts [hp hi, hq hi, hr hi]
  obtain ⟨T, hT⟩ := hK.isCompact.elim_finite_subfamily_closed Z hZ (Set.disjoint_iff_inter_eq_empty.2 e)
  refine ⟨T.image Subtype.val, fun b hb => ?_, fun c hc => ?_⟩
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hb; exact b.2
  · by_contra h
    push Not at h
    have : (fun v => decide (v ∈ c)) ∈ K ∩ ⋂ b ∈ T, Z b := by
      refine ⟨fun v w hv hw => hc v (by simpa using hv) w (by simpa using hw), ?_⟩
      simp only [Set.mem_iInter]
      intro b hb
      obtain ⟨i, hi⟩ := h b.1 (Finset.mem_image_of_mem _ hb)
      exact ⟨i, by simpa using hi⟩
    rw [Set.disjoint_iff_inter_eq_empty.1 hT] at this
    exact this

/-- An inclusion-minimal list of triples without a colouring. -/
theorem exists_minimal {R : V → V → Prop} (hs : ∀ v w, R v w → R w v) (h : NoColouring R) : ∃ T : Finset (Fin 3 → V),
    (∀ b ∈ T, Tri R b) ∧ (∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ¬R v w) → ∃ b ∈ T, ∀ i, b i ∉ c) ∧
    ∀ a ∈ T, ∃ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ¬R v w) ∧ ∀ b ∈ T, b ≠ a → ∃ i, b i ∈ c := by
  classical
  let P : Finset (Fin 3 → V) → Prop := fun T => (∀ b ∈ T, Tri R b) ∧
    ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ¬R v w) → ∃ b ∈ T, ∀ i, b i ∉ c
  obtain ⟨T, hT⟩ := WellFounded.has_min (r := fun a b : Finset (Fin 3 → V) => a < b) wellFounded_lt {T | P T}
    (exists_finite hs h)
  refine ⟨T, hT.1.1, hT.1.2, fun a ha => ?_⟩
  have := hT.2 (T.erase a)
  by_contra h
  push Not at h
  refine this ⟨fun b hb => hT.1.1 b (Finset.mem_of_mem_erase hb), fun c hc => ?_⟩ (Finset.erase_ssubset ha)
  obtain ⟨b, hb, hne, hi⟩ := h c (fun v hv w hw e => hc v hv w hw e)
  exact ⟨b, Finset.mem_erase.2 ⟨hne, hb⟩, hi⟩

end Specialize
