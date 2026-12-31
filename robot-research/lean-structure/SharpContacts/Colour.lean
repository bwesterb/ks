import SharpContacts.Outside
import ExtremeEights.Restore

/-!
# The colour test with hidden supports, for any old graph (056bp37, sections 4 and 5; 056bp40, section 3)

READ THIS.  Nothing is assumed and no geometry is used.  `Partial.test`: a successful partial test gives a full one, so (`ExtremeEights.Test.extend`) a colouring of `Q ∪ O`.
-/

open TriangleRules SevenAndThree Finset

namespace SharpContacts

variable {V : Type} {G : SimpleGraph V} {Q O : Finset V} {c D H I : Set V}

/-- **The selection that is kept**: a hidden vertex is dropped if its unknown old supporter is selected. -/
def kept (G : SimpleGraph V) (Q : Finset V) (c I : Set V) : Set V := {v | v ∈ I ∧ ∀ p ∈ sup G Q v, p ∉ c}

/-- A dropped vertex is hidden, and its only old supporter is selected. -/
theorem Partial.dropped (h : Partial G Q O c D H I) {v : V} (hv : v ∈ I) (k : v ∉ kept G Q c I) : v ∈ H ∧ ∀ p ∈ sup G Q v, p ∈ c := by
  have ex : ∃ p ∈ sup G Q v, p ∈ c := by
    by_contra m; push Not at m; exact k ⟨hv, m⟩
  obtain ⟨j, hj, jc⟩ := ex
  have vH : v ∈ H := by_contra fun m => h.zero v hv m j hj jc
  refine ⟨vH, fun i hi => ?_⟩
  rw [card_le_one.1 (h.hidden v vH).2.1.le i hi j hj]; exact jc

/-- **Hiding is harmless**: the kept vertices pass the test with all supports known, whatever the hidden labels are. -/
theorem Partial.test (h : Partial G Q O c D H I) : ExtremeEights.Test G Q O c (kept G Q c I) where
  old := h.old
  sub v hv := h.assigned (h.sub hv.1)
  independent v hv w hw := h.independent v hv.1 w hw.1
  zero v hv p hp a := hv.2 p (mem_sup.2 ⟨by exact_mod_cast h.old.1 hp, by first | exact a | exact a.symm⟩) hp
  anchor v vO k p pQ q qQ vp vq pq := by
    have hp := mem_sup.2 ⟨pQ, vp⟩; have hq := mem_sup.2 ⟨qQ, vq⟩
    by_cases vI : v ∈ I
    · exact absurd (card_le_one.1 (h.hidden v (h.dropped vI k).1).2.1.le p hp q hq) pq.ne
    · exact h.anchor v vO vI p hp q hq pq
  edge u uO v vO ku kv uv p pQ pu pv := by
    have m : Mixed G Q O u v := ⟨uO, vO, uv, p, pQ, pu.symm, pv.symm⟩
    have hu := mem_sup.2 ⟨pQ, pu.symm⟩; have hv := mem_sup.2 ⟨pQ, pv.symm⟩
    by_cases uI : u ∈ I
    · exact (h.dropped uI ku).2 p hu
    by_cases vI : v ∈ I
    · exact (h.dropped vI kv).2 p hv
    rcases h.ready u v m with d | d
    · exact h.missed u v m uI vI d p hu fun _ => hv
    · exact h.missed v u m.symm vI uI d p hv fun _ => hu
  triangle T hT cl := by
    classical
    obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := SimpleGraph.is3Clique_iff.1 cl
    have ou := hT (show u ∈ _ by simp); have ov := hT (show v ∈ _ by simp); have ow := hT (show w ∈ _ by simp)
    have keep : ∀ {z}, z ∈ I → InTriangle G O z → z ∈ kept G Q c I := fun hz t => by_contra fun k => (h.hidden _ (h.dropped hz k).1).2.2 t
    rcases h.triangle u ou v ov w ow uv uw vw with k | k | k
    · exact ⟨u, by simp, keep k ⟨v, ov, w, ow, uv, uw, vw⟩⟩
    · exact ⟨v, by simp, keep k ⟨u, ou, w, ow, uv.symm, vw, uw⟩⟩
    · exact ⟨w, by simp, keep k ⟨u, ou, v, ov, uw.symm, vw.symm, uv⟩⟩

end SharpContacts
