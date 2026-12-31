import CompleteSeven.Outside

/-!
# 056bp37, sections 4 and 5: a successful test is a colouring

READ THIS.  Nothing is assumed and no geometry is used: any graph `G` with 21 marked vertices `old`, and an independent set `c` of old ones that hits all triangles of old vertices.  `Test.colouring`: a partial
assignment `D`, some supports hidden (`H`), and a successful test: there is a colouring.  `Test.known`: the same test with everything assigned and nothing hidden.  `step_ahead`: the test one step ahead.
-/

open TriangleRules SevenAndThree Finset

namespace CompleteSeven

variable {V : Type} {G : SimpleGraph V} {old : Fin 21 → V} {c D H I : Set V}

/-- **The selection that is kept**: a hidden ray is dropped if its unknown old supporter is selected. -/
def kept (G : SimpleGraph V) (old : Fin 21 → V) (c I : Set V) : Set V := {v | v ∈ I ∧ ∀ i ∈ sup G old v, old i ∉ c}

theorem not_outside {v : V} (k : ¬Outside old v) : ∃ i, v = old i := by unfold Outside at k; push Not at k; exact k

namespace Test
variable (h : Test G old c D H I)
include h

/-- A dropped ray is hidden, and its only old supporter is selected. -/
theorem dropped {v : V} (hv : v ∈ I) (k : v ∉ kept G old c I) : v ∈ H ∧ ∀ i ∈ sup G old v, old i ∈ c := by
  have ex : ∃ j ∈ sup G old v, old j ∈ c := by
    by_contra m; push Not at m; exact k ⟨hv, m⟩
  obtain ⟨j, hj, jc⟩ := ex
  have vH : v ∈ H := by_contra fun m => h.zero v hv m j hj jc
  refine ⟨vH, fun i hi => ?_⟩
  rw [card_le_one.1 (h.hidden v vH).2.1.le i hi j hj]; exact jc

/-- **Hiding is harmless**: the kept rays pass the test with every support known, whatever the hidden labels are. -/
theorem known : Test G old c {v | Outside old v} ∅ (kept G old c I) where
  assigned _ hv := hv
  anchor_mem _ a := a.1
  ready _ _ m := Or.inl m.1
  hidden _ hv := absurd hv (Set.notMem_empty _)
  sub v hv := h.assigned v (h.sub hv.1)
  independent v hv w hw := h.independent v hv.1 w hw.1
  triangle u v w ou ov ow uv uw vw := by
    have keep : ∀ {z}, z ∈ I → InTriangle G old z → z ∈ kept G old c I := fun hz t => by_contra fun k => (h.hidden _ (h.dropped hz k).1).2.2 t
    rcases h.triangle u v w ou ov ow uv uw vw with k | k | k
    · exact Or.inl (keep k ⟨ou, v, w, ov, ow, uv, uw, vw⟩)
    · exact Or.inr (Or.inl (keep k ⟨ov, u, w, ou, ow, uv.symm, vw, uw⟩))
    · exact Or.inr (Or.inr (keep k ⟨ow, u, v, ou, ov, uw.symm, vw.symm, uv⟩))
  zero v hv _ := hv.2
  anchor v a k i hi j hj ij := by
    by_cases vI : v ∈ I
    · have := (h.hidden v (h.dropped vI k).1).2.1
      exact absurd (card_le_one.1 this.le i hi j hj) fun e => ij.ne (by rw [e])
    · exact h.anchor v a vI i hi j hj ij
  hit _ _ _ k := absurd k (Set.notMem_empty _)
  missed u v m ku kv _ i hi hv := by
    have hv := hv m.2.1
    by_cases uI : u ∈ I
    · exact (h.dropped uI ku).2 i hi
    by_cases vI : v ∈ I
    · exact (h.dropped vI kv).2 i hv
    rcases h.ready u v m with d | d
    · exact h.missed u v m uI vI d i hi fun _ => hv
    · exact h.missed v u m.symm vI uI d i hv fun _ => hi

/-- **Every success is a colouring**: together with the old selection, the kept rays have no right angle and hit every base. -/
theorem colouring (hc : ∀ v ∈ c, ∃ i, v = old i) (ind : Independent G c) (hit : ∀ i j k, G.Adj (old i) (old j) → G.Adj (old i) (old k) → G.Adj (old j) (old k) → old i ∈ c ∨ old j ∈ c ∨ old k ∈ c) :
    Independent G (c ∪ kept G old c I) ∧ ∀ B : Finset V, G.IsNClique 3 B → ∃ v ∈ B, v ∈ c ∪ kept G old c I := by
  have K := h.known
  refine ⟨?_, fun B hB => ?_⟩
  · rintro v (hv | hv) w (hw | hw) a
    · exact ind v hv w hw a
    · obtain ⟨i, rfl⟩ := hc v hv; exact hw.2 i (mem_sup'.2 a.symm) hv
    · obtain ⟨i, rfl⟩ := hc w hw; exact hv.2 i (mem_sup'.2 a) hw
    · exact K.independent v hv w hw a
  · -- one, two or three outside rays
    have one : ∀ {v i j}, Outside old v → G.Adj v (old i) → G.Adj v (old j) → G.Adj (old i) (old j) → v ∈ kept G old c I ∨ old i ∈ c ∨ old j ∈ c := fun {v i j} o a b ij => by
      by_cases k : v ∈ kept G old c I
      · exact Or.inl k
      · exact Or.inr (K.anchor v ⟨o, i, j, mem_sup'.2 a, mem_sup'.2 b, ij⟩ k i (mem_sup'.2 a) j (mem_sup'.2 b) ij)
    have two : ∀ {u v i}, Outside old u → Outside old v → G.Adj u v → G.Adj u (old i) → G.Adj v (old i) → u ∈ kept G old c I ∨ v ∈ kept G old c I ∨ old i ∈ c := fun {u v i} o o' uv a b => by
      by_cases k : u ∈ kept G old c I
      · exact Or.inl k
      by_cases k' : v ∈ kept G old c I
      · exact Or.inr (Or.inl k')
      exact Or.inr (Or.inr (K.missed u v ⟨o, o', uv, i, mem_sup'.2 a, mem_sup'.2 b⟩ k k' o i (mem_sup'.2 a) fun _ => mem_sup'.2 b))
    classical
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 hB
    have fin : (p ∈ c ∪ kept G old c I ∨ q ∈ c ∪ kept G old c I ∨ r ∈ c ∪ kept G old c I) → ∃ v ∈ ({p, q, r} : Finset V), v ∈ c ∪ kept G old c I := by
      rintro (k | k | k)
      exacts [⟨p, by simp, k⟩, ⟨q, by simp, k⟩, ⟨r, by simp, k⟩]
    apply fin
    simp only [Set.mem_union]
    by_cases op : Outside old p <;> by_cases oq : Outside old q <;> by_cases or' : Outside old r
    · have := K.triangle p q r op oq or' pq pr qr; tauto
    · obtain ⟨i, rfl⟩ := not_outside or'; have := two op oq pq pr qr; tauto
    · obtain ⟨i, rfl⟩ := not_outside oq; have := two op or' pr pq qr.symm; tauto
    · obtain ⟨i, rfl⟩ := not_outside oq; obtain ⟨j, rfl⟩ := not_outside or'; have := one op pq pr qr; tauto
    · obtain ⟨i, rfl⟩ := not_outside op; have := two oq or' qr pq.symm pr.symm; tauto
    · obtain ⟨i, rfl⟩ := not_outside op; obtain ⟨j, rfl⟩ := not_outside or'; have := one oq pq.symm qr pr; tauto
    · obtain ⟨i, rfl⟩ := not_outside op; obtain ⟨j, rfl⟩ := not_outside oq; have := one or' pr.symm qr.symm pq; tauto
    · obtain ⟨i, rfl⟩ := not_outside op; obtain ⟨j, rfl⟩ := not_outside oq; obtain ⟨k, rfl⟩ := not_outside or'; have := hit i j k pq pr qr; tauto

end Test

/-- **The test one step ahead** (section 4): `x` is a further outside ray, put into `D` and selected.  All conditions but 1 at `x` are required without mention of `x` where its support would be needed; if the support
of `x` avoids the old selection, the test succeeds.  So every such support can be dropped from the search. -/
theorem step_ahead {x : V} (hx : x ∈ I) (avoid : ∀ i ∈ sup G old x, old i ∉ c) (assigned : ∀ v ∈ D, Outside old v) (anchor_mem : ∀ v, Anchor G old v → v ∈ D)
    (ready : ∀ u v, Mixed G old u v → u ∈ D ∨ v ∈ D) (hidden : ∀ v ∈ H, v ∈ D ∧ (sup G old v).card = 1 ∧ ¬InTriangle G old v) (sub : I ⊆ D) (independent : Independent G I)
    (triangle : ∀ u v w, Outside old u → Outside old v → Outside old w → G.Adj u v → G.Adj u w → G.Adj v w → u ∈ I ∨ v ∈ I ∨ w ∈ I)
    (zero : ∀ v ∈ I, v ≠ x → v ∉ H → ∀ i ∈ sup G old v, old i ∉ c)
    (anchor : ∀ v, Anchor G old v → v ≠ x → v ∉ I → ∀ i ∈ sup G old v, ∀ j ∈ sup G old v, G.Adj (old i) (old j) → old i ∈ c ∨ old j ∈ c)
    (hit : ∀ u v, Mixed G old u v → u ∈ H → u ∈ I ∨ v ∈ I)
    (missed : ∀ u v, Mixed G old u v → u ≠ x → v ≠ x → u ∉ I → v ∉ I → u ∈ D → ∀ i ∈ sup G old u, (v ∈ D → i ∈ sup G old v) → old i ∈ c) : Test G old c D H I where
  assigned := assigned
  anchor_mem := anchor_mem
  ready := ready
  hidden := hidden
  sub := sub
  independent := independent
  triangle := triangle
  zero v hv k := by
    by_cases e : v = x
    · subst e; exact avoid
    · exact zero v hv e k
  anchor v a k := anchor v a (fun e => k (e ▸ hx)) k
  hit := hit
  missed u v m ku kv := missed u v m (fun e => ku (e ▸ hx)) (fun e => kv (e ▸ hx)) ku kv

end CompleteSeven
