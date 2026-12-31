import SharedPair.Sole
import ForcedOne.Main

/-!
# Only one boundary ray: at least fifteen bases

A colouring of a part contains one of its boundary rays, so an only boundary ray is 1 in every colouring.  By math-model 037b (`ForcedOne`,
here only the bound 21, which needs only the search at fifteen active rays) the part has at least 21 rays, so at least fifteen bases and 23 rays.
-/

open Classical
open SharedDegree ThreeExtraEnds
open TwoExtraEnds hiding Inside
open TriangleRules Exchange Cutting
open scoped InnerProductSpace

namespace SharedPair

/-- A ray of the list `F` that is 1 in every colouring of the list needs `N` rays, if it needs them for all bases of the rays. -/
theorem forced_list {N : ℕ} (H : ForcedOne.OneNeeds N) {V : Type} {x : V → E} {F : Finset (Finset V)} (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t)
    {u : V} (hu : u ∈ F.biUnion id) (hc : ∀ c : Set V, Ind (orthGraph x) c → (∀ A ∈ F, ∃ v ∈ A, v ∈ c) → u ∈ c) : N ≤ (F.biUnion id).card := by
  have := H {v // v ∈ F.biUnion id} (fun v => x v) ⟨u, hu⟩ ⟨fun v => hx.ne_zero v, fun v w n => hx.not_parallel v w fun e => n (Subtype.ext e)⟩ fun c h => by
    have k := hc (Subtype.val '' c) ?_ ?_
    · obtain ⟨v, hv, e⟩ := k
      exact (Subtype.ext e : v = ⟨u, hu⟩) ▸ hv
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
      exact h.not_orth a ha b hb (fun k => e.1 (congrArg _ k)) e.2
    · intro A hA
      obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := Finset.card_eq_three.1 (hF A hA).2
      have m : ∀ v ∈ ({a, b, d} : Finset V), v ∈ F.biUnion id := fun v hv => mem_biU.2 ⟨_, hA, hv⟩
      have q : ∀ v ∈ ({a, b, d} : Finset V), ∀ w ∈ ({a, b, d} : Finset V), v ≠ w → ⟪x v, x w⟫_ℝ = 0 := fun v hv w hw n => ((hF _ hA).1 hv hw n).2
      obtain ⟨i, hi⟩ := h.meets ![⟨a, m a (by simp)⟩, ⟨b, m b (by simp)⟩, ⟨d, m d (by simp)⟩] (by
        intro i j n
        fin_cases i <;> fin_cases j <;> first | exact (n rfl).elim | exact q _ (by simp) _ (by simp) (by first | exact ab | exact ad | exact bd | exact ab.symm | exact ad.symm | exact bd.symm)) fun _ => trivial
      fin_cases i
      · exact ⟨a, by simp, _, hi, rfl⟩
      · exact ⟨b, by simp, _, hi, rfl⟩
      · exact ⟨d, by simp, _, hi, rfl⟩
  rwa [Fintype.card_coe] at this

/-- **`SoleBoundary`** from the bound 21 for a forced one. -/
theorem soleBoundary_of_21 (H : ForcedOne.OneNeeds 21) : SoleBoundary := fun {V} x T h g p q P F J hx hT L ⟨e, hb, hc⟩ => by
  subst e
  have hs := L.strict
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hb
  have hub : u ∈ bd F := by rw [hu]; simp
  have h21 : 21 ≤ rho F := forced_list H hx (fun t ht => hT t (Two.subD hs L.hF ht)) (mem_biU.2 (mem_bd.1 hub).1) fun c hc hm => by
    obtain ⟨v, v1, v2⟩ := L.two.bd_of hs L.hF hc hm
    have := mem_bd.2 v1
    rw [hu, Finset.mem_singleton] at this
    exact this ▸ v2
  have cr := (L.two.setting.mono (Two.subD hs L.hF)).card_rays subset_rfl
  obtain ⟨k, hk⟩ := (hs.parts.part F L.hF).2
  have h23 : 23 ≤ rho F := by unfold rho at h21 ⊢; omega
  have r := L.rays
  have e1 := Finset.add_sum_erase _ rho L.hF
  have e6 := Finset.card_nsmul_le_sum (P.erase F) rho 3 fun D hD => by have := L.table (Finset.mem_of_mem_erase hD); omega
  rw [smul_eq_mul] at e6
  change _ ≤ ∑ x ∈ P.erase F, rho x at e6
  rcases hc with ⟨-, h3⟩ | ⟨a, b⟩
  · omega
  · exact soleRay x T h g p q P F F hx hT L ⟨rfl, hb, a, b, h23, by omega⟩

/-- **`SoleBoundary`** from the search at fifteen active rays (math-model 028, 028b). -/
theorem soleBoundary_of_search (H : FifteenActive.Enumeration) : SoleBoundary := soleBoundary_of_21 (ForcedOne.oneNeeds_21 H)

end SharedPair
