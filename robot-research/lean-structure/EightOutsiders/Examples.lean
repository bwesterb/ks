import EightOutsiders.Main

/-! # Controls: three, six and nine are sharp in space; the two hypotheses on the graph are needed -/

open Classical
open scoped InnerProductSpace
open TriangleRules

namespace EightOutsiders.Examples

/-- Three frames (`false`) and a private neighbour for each of the nine rays (`true`), in whole numbers. -/
def table : Fin 3 → Fin 3 → Bool → Fin 3 → ℤ := fun i j b => match i, b with
  | 0, false => ![![-1, -1, 0], ![-1, 1, 2], ![1, -1, 1]] j
  | 1, false => ![![0, -1, 1], ![2, -1, -1], ![2, 2, 2]] j
  | 2, false => ![![-1, 2, -2], ![2, -1, -2], ![2, 2, 1]] j
  | 0, true => ![![0, 0, -1], ![-2, 0, -1], ![-2, -1, 1]] j
  | 1, true => ![![-2, -1, -1], ![-2, -1, -3], ![-1, 2, -1]] j
  | 2, true => ![![-2, 0, 1], ![-1, 0, -1], ![0, -1, 2]] j

abbrev P := Fin 3 × Fin 3 × Bool

def vec (p : P) : Fin 3 → ℤ := table p.1 p.2.1 p.2.2

def dot (u v : Fin 3 → ℤ) : ℤ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- The only right angles: inside a frame, and between a ray and its private neighbour. -/
def Joined (p q : P) : Prop := p.1 = q.1 ∧ ((p.2.2 = false ∧ q.2.2 = false ∧ p.2.1 ≠ q.2.1) ∨ (p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2))

instance (p q : P) : Decidable (Joined p q) := by unfold Joined; infer_instance

lemma dot_iff : ∀ p q : P, dot (vec p) (vec q) = 0 ↔ Joined p q := by decide +kernel

lemma cross_ne : ∀ p q : P, p ≠ q → vec p 1 * vec q 2 - vec p 2 * vec q 1 ≠ 0 ∨ vec p 2 * vec q 0 - vec p 0 * vec q 2 ≠ 0 ∨
    vec p 0 * vec q 1 - vec p 1 * vec q 0 ≠ 0 := by decide +kernel

noncomputable def ray (p : P) : E := !₂[(vec p 0 : ℝ), (vec p 1 : ℝ), (vec p 2 : ℝ)]

lemma inner_ray (p q : P) : ⟪ray p, ray q⟫_ℝ = 0 ↔ Joined p q := by
  rw [← dot_iff, ← Int.cast_eq_zero (α := ℝ)]
  simp [ray, dot, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

lemma not_joined_self (p : P) : ¬Joined p p := by simp [Joined]

lemma ray_ne (p : P) : ray p ≠ 0 := fun h => not_joined_self p ((inner_ray p p).1 (by rw [h]; simp))

lemma ray_not_parallel {p q : P} (h : p ≠ q) (r : ℝ) : ray q ≠ r • ray p := by
  intro e
  have e0 : (vec q 0 : ℝ) = r * vec p 0 := by simpa [ray] using congrArg (fun v : E => v 0) e
  have e1 : (vec q 1 : ℝ) = r * vec p 1 := by simpa [ray] using congrArg (fun v : E => v 1) e
  have e2 : (vec q 2 : ℝ) = r * vec p 2 := by simpa [ray] using congrArg (fun v : E => v 2) e
  rcases cross_ne p q h with h | h | h <;> apply h <;> apply Int.cast_injective (α := ℝ) <;>
    push_cast <;> simp only [e0, e1, e2] <;> ring

/-- The first `k` frames with their private neighbours. -/
abbrev W (k : ℕ) := {p : P // p.1.val < k}

theorem sharp : Sharp := by
  intro k h1 h3
  let x : W k → E := fun p => ray p.1
  let Q : Set (W k) := {p | p.1.2.2 = true}
  have adj : ∀ p q : W k, (orthGraph x).Adj p q ↔ Joined p.1 q.1 := fun p q => by
    rw [orthGraph_adj, inner_ray]
    exact ⟨fun h => h.2, fun h => ⟨by rintro rfl; exact not_joined_self _ h, h⟩⟩
  have ind : ∀ v ∈ Q, ∀ w ∈ Q, ¬(orthGraph x).Adj v w := by
    intro v hv w hw h
    rw [adj] at h
    have hv : v.1.2.2 = true := hv
    have hw : w.1.2.2 = true := hw
    simp [Joined, hv, hw] at h
  refine ⟨W k, x, Q, ⟨fun v => ray_ne _, fun v w h r => ray_not_parallel (fun e => h (Subtype.ext e)) r⟩, ?_, ind, ?_, ?_⟩
  · intro a ha b hb hab v va vb
    have va := (inner_ray _ _).1 va
    have vb := (inner_ray _ _).1 vb
    have ha : a.1.2.2 = true := ha
    have hb : b.1.2.2 = true := hb
    change v.1.2.2 = true
    by_contra hv
    simp only [Joined, ha, hb, hv] at va vb
    simp at va vb
    refine hab (Subtype.ext (Prod.ext (va.1.symm.trans vb.1) (Prod.ext (va.2.1.symm.trans vb.2.1) (ha.trans hb.symm))))
  · have : Qᶜ = ((Finset.univ.filter fun p : W k => p.1.2.2 = false : Finset (W k)) : Set (W k)) := by
      ext p; simp [Q]
    rw [this, Set.encard_coe_eq_coe_finsetCard]
    norm_cast
    interval_cases k <;> decide +kernel
  · intro S hS hk hE
    -- a frame none of whose private neighbours is omitted
    obtain ⟨i, hi⟩ : ∃ i : Fin k, ∀ p ∈ S, p.1.1.val ≠ i := by
      by_contra hc
      push Not at hc
      have h1 : (Set.univ : Set (Fin k)) ⊆ (fun p : W k => (⟨p.1.1.val, p.2⟩ : Fin k)) '' S := by
        intro i _
        obtain ⟨p, hp, e⟩ := hc i
        exact ⟨p, hp, Fin.ext e⟩
      have h2 := (Set.encard_le_encard h1).trans (Set.encard_image_le _ _)
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h2
      exact absurd hk (not_lt.2 h2)
    let i' : Fin 3 := ⟨i, i.2.trans_le h3⟩
    let c : Set (W k) := {p | p ∈ Q ∧ p.1.1 = i'}
    obtain ⟨d, hd, hdQ⟩ := hE c ⟨fun p hp => hp.1, fun v hv w hw h => absurd h (ind v hv w hw), fun u hu v hv w _ h => absurd h (ind u hu v hv)⟩
      (Set.disjoint_left.2 fun p hp hpS => hi p hpS (congrArg Fin.val hp.2))
    let f : Fin 3 → W k := fun j => ⟨(i', j, false), i.2⟩
    have ff : ∀ j l, j ≠ l → (orthGraph x).Adj (f j) (f l) := fun j l h => (adj _ _).2 ⟨rfl, .inl ⟨rfl, rfl, h⟩⟩
    have no : ∀ j, f j ∉ d := by
      intro j hj
      have hq : (⟨(i', j, true), i.2⟩ : W k) ∈ d := by
        have : (⟨(i', j, true), i.2⟩ : W k) ∈ c := ⟨rfl, rfl⟩
        rw [← hdQ] at this; exact this.1
      exact hd.edge _ trivial _ trivial ((adj (f j) ⟨(i', j, true), i.2⟩).2 ⟨rfl, .inr ⟨rfl, by simp [f]⟩⟩) ⟨hj, hq⟩
    obtain ⟨z, ⟨rfl | rfl | rfl, hz⟩, -⟩ := hd.triangle (f 0) trivial (f 1) trivial (f 2) trivial (ff _ _ (by decide)) (ff _ _ (by decide))
      (ff _ _ (by decide))
    exacts [no 0 hz, no 1 hz, no 2 hz]

/-- **"No four-cycle" is needed**: four outsiders, pairwise joined, and `Q` empty: no number of omissions suffices. -/
theorem four_cycle_needed : OneNeighbour (⊤ : SimpleGraph (Fin 4)) ∅ ∧ (∅ᶜ : Set (Fin 4)).encard = 4 ∧
    ∀ s, ¬Suffice (⊤ : SimpleGraph (Fin 4)) ∅ s := by
  refine ⟨fun v _ a ha => absurd ha (Set.notMem_empty a), by simp [Set.encard_univ], ?_⟩
  rintro s ⟨S, -, -, h⟩
  obtain ⟨d, hd, -⟩ := h ∅ ⟨le_rfl, fun v hv => absurd hv (Set.notMem_empty v), fun v hv => absurd hv (Set.notMem_empty v)⟩ (Set.empty_disjoint _)
  have t : ∀ u v w : Fin 4, u ≠ v → u ≠ w → v ≠ w → u ∈ d ∨ v ∈ d ∨ w ∈ d := fun u v w a b c => by
    obtain ⟨z, ⟨rfl | rfl | rfl, hz⟩, -⟩ := hd.triangle u trivial v trivial w trivial a b c <;> tauto
  have e : ∀ u v : Fin 4, u ≠ v → u ∈ d → v ∉ d := fun u v a hu hv => hd.edge u trivial v trivial a ⟨hu, hv⟩
  have key : ∀ u v w z : Fin 4, u ≠ v → u ≠ w → u ≠ z → v ≠ w → v ≠ z → w ≠ z → u ∉ d := fun u v w z a b c a' b' c' hu =>
    (t v w z a' b' c').elim (e u v a hu) fun h => h.elim (e u w b hu) (e u z c hu)
  rcases t 0 1 2 (by decide) (by decide) (by decide) with h | h | h
  · exact key 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact key 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact key 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h

/-- Two triangles `0 1 2` and `0 3 4`. -/
def bow : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun a b => (a = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4)

instance : DecidableRel bow.Adj := by unfold bow; infer_instance

/-- **"At most one neighbour in `Q`" is needed**: a single outsider, the centre of two triangles; some colouring of `Q` does not extend. -/
theorem one_neighbour_needed : NoFourCycle bow ∧ ({0}ᶜᶜ : Set (Fin 5)).encard = 1 ∧ ¬Suffice bow {0}ᶜ 0 := by
  refine ⟨by unfold NoFourCycle; decide +kernel, by simp, ?_⟩
  rintro ⟨S, -, hS, h⟩
  have hS : S = ∅ := by simpa using hS
  subst hS
  have q : ∀ v : Fin 5, v ∈ ({0}ᶜ : Set (Fin 5)) ↔ v ≠ 0 := fun v => by simp
  obtain ⟨d, hd, hdQ⟩ := h {1} ⟨by simp, fun v hv w hw vw ⟨h1, h2⟩ => vw.ne (h1.trans h2.symm), fun u hu v hv w hw uv uw vw => by
    rw [q] at hu hv hw
    revert u v w; decide +kernel⟩ (Set.disjoint_empty _)
  have h1 : (1 : Fin 5) ∈ d := by have : (1 : Fin 5) ∈ d ∩ {0}ᶜ := by rw [hdQ]; rfl
                                  exact this.1
  have h3 : ∀ v : Fin 5, v ≠ 0 → v ≠ 1 → v ∉ d := fun v h0 hv hd' => hv (by
    have : v ∈ d ∩ {0}ᶜ := ⟨hd', (q v).2 h0⟩
    rw [hdQ] at this; exact this)
  obtain ⟨z, ⟨rfl | rfl | rfl, hz⟩, -⟩ := hd.triangle 0 trivial 3 trivial 4 trivial (by decide) (by decide) (by decide)
  · exact hd.edge 0 trivial 1 trivial (by decide) ⟨hz, h1⟩
  · exact h3 3 (by decide) (by decide) hz
  · exact h3 4 (by decide) (by decide) hz

end EightOutsiders.Examples
