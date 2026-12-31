import ProjectedSigns.Main
import Exchange.Examples
import SixResidual.Peres

/-!
# Conway-Kochen and Peres seen from each of their rays

`ofSystem adj v` lists all active rays, all bases and all right angles of a finite system, seen from its ray `v`; `adj` is its table of right
angles.  For the 31 rays of Conway and Kochen and the 33 of Peres no certificate refutes any of these lists.
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches

namespace ProjectedSigns.Systems

variable {n : ℕ} (adj : Fin n → Fin n → Bool) (v : Fin n)

/-- The active rays. -/
def act : List (Fin n) := (List.finRange n).filter fun w => !(w == v) && !adj v w
/-- The ray in slot `a`. -/
def ray (l : List (Fin n)) (a : ℕ) : Fin n := l.getD a v
/-- All pairs of slots. -/
def two (l : List (Fin n)) : List (ℕ × ℕ) := (List.range l.length).flatMap fun i => (List.range i).map fun j => (j, i)

/-- The slots, contexts and contacts of the system seen from `v`. -/
def ofList (l : List (Fin n)) : Slots where
  n := l.length
  full := (two l).flatMap fun q => ((List.range q.1).filter fun k =>
    adj (ray v l k) (ray v l q.1) && adj (ray v l k) (ray v l q.2) && adj (ray v l q.1) (ray v l q.2)).map fun k => (k, q.1, q.2)
  pairs := (two l).filter fun q => adj (ray v l q.1) (ray v l q.2) &&
    (List.finRange n).any fun h => adj v h && adj h (ray v l q.1) && adj h (ray v l q.2)
  contacts := (two l).filter fun q => adj (ray v l q.1) (ray v l q.2)
  different := two l
  sides := []

/-- All active rays. -/
def ofSystem : Slots := ofList adj v (act adj v)

theorem mem_two {q : ℕ × ℕ} (h : q ∈ two (act adj v)) : q.1 < q.2 ∧ q.2 < (act adj v).length := by
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.1 h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  exact ⟨List.mem_range.1 hj, List.mem_range.1 hi⟩

theorem ray_mem {a : ℕ} (h : a < (act adj v).length) : ray v (act adj v) a ∈ act adj v := by
  unfold ray; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem ray_inj {a b : ℕ} (ha : a < (act adj v).length) (hb : b < (act adj v).length) (e : ray v (act adj v) a = ray v (act adj v) b) : a = b := by
  unfold ray at e
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at e
  exact (((List.nodup_finRange n).filter _).getElem_inj_iff).1 e

theorem fromSystem {x : Fin n → E} (hx : IsRays x) (H : ∀ u w, adj u w = true → ⟪x u, x w⟫_ℝ = 0)
    (H' : ∀ u w, ⟪x u, x w⟫_ℝ = 0 → adj u w = true) (h0 : 0 < (act adj v).length) : FromSystem x (x v) (ofSystem adj v) (ray v (act adj v)) where
  active := fun a ha o => by
    have := (List.mem_filter.1 (ray_mem adj v ha)).2
    rw [H' _ _ o] at this; simp at this
  bounds := by
    unfold Slots.ok
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    have t := fun q (hq : q ∈ two (act adj v)) => mem_two adj v hq
    refine ⟨⟨⟨⟨⟨h0, fun q hq => ?_⟩, fun q hq => ?_⟩, fun q hq => ?_⟩, fun q hq => ?_⟩, fun c hc => absurd hc List.not_mem_nil⟩
    · obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hq
      have h1 := t r hr
      have h2 := List.mem_range.1 (List.mem_filter.1 hk).1
      exact ⟨(h2.trans h1.1).trans h1.2, h1.1.trans h1.2, h1.2⟩
    · have := t q (List.mem_filter.1 hq).1; exact ⟨this.1.trans this.2, this.2⟩
    · have := t q (List.mem_filter.1 hq).1; exact ⟨this.1.trans this.2, this.2⟩
    · have := t q hq; exact ⟨this.1.trans this.2, this.2⟩
  full := fun q hq => by
    obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hq
    have := (List.mem_filter.1 hk).2
    simp only [Bool.and_eq_true] at this
    exact ⟨H _ _ this.1.1, H _ _ this.1.2, H _ _ this.2⟩
  pairs := fun q hq => by
    have := (List.mem_filter.1 hq).2
    simp only [Bool.and_eq_true, List.any_eq_true] at this
    obtain ⟨h1, h, -, ⟨h2, h3⟩, h4⟩ := this
    exact ⟨H _ _ h1, x h, hx.ne_zero h, H _ _ h2, H _ _ h3, H _ _ h4⟩
  contacts := fun q hq => H _ _ (List.mem_filter.1 hq).2
  different := fun q hq e => by
    have := mem_two adj v hq
    exact this.1.ne (ray_inj adj v (this.1.trans this.2) this.2 e)
  sides := fun c hc => absurd hc List.not_mem_nil

def ckAdj (u w : Fin 31) : Bool := decide (Exchange.Examples.dot (Exchange.Examples.z u) (Exchange.Examples.z w) = 0)

/-- **Conway and Kochen, seen from any of its 31 rays: nothing is refuted.** -/
theorem ck_every_pole (v : Fin 31) (c : Cert) : check (ofSystem ckAdj v) c = false := by
  have hx : IsRays Exchange.Examples.ck := ⟨Exchange.Examples.ck_isKS.ne_zero, Exchange.Examples.ck_isKS.not_parallel⟩
  exact system_not_refuted hx (fromSystem ckAdj v hx (fun u w h => Exchange.Examples.ck_orth.2 (of_decide_eq_true h))
    (fun u w h => decide_eq_true (Exchange.Examples.ck_orth.1 h)) (by revert v; decide +kernel)) c

/-- **Peres, seen from any of its 33 rays: nothing is refuted.** -/
theorem peres_every_pole (v : Fin 33) (c : Cert) : check (ofSystem SixResidual.Peres.od v) c = false := by
  have hx : IsRays SixResidual.Peres.ray := ⟨SixResidual.Peres.isKS.ne_zero, SixResidual.Peres.isKS.not_parallel⟩
  exact system_not_refuted hx (fromSystem SixResidual.Peres.od v hx (fun _ _ h => SixResidual.Peres.orth.2 h)
    (fun _ _ h => SixResidual.Peres.orth.1 h) (by revert v; decide +kernel)) c

end ProjectedSigns.Systems
