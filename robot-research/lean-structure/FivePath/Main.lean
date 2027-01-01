import FivePath.Rules
import FivePath.Shape

/-!
# Line 33 is excluded (087)

READ THIS.  `line33_excluded`, `path_excluded`: **the theorem**, in both forms, from the finite search `FivePathSearch` and the hypotheses of `OrdinaryMatching` (066i): `Earlier`, `PairSearch`, `LinkSearch`.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate
open OrdinaryInteriors (Arranged line)
open OrdinaryMatching (PairSearch LinkSearch)

namespace FivePath

variable {V : Type} [Fintype V] {x : V → E}

/-- Renaming the rays: triangles. -/
theorem bases_comp (e : Fin 29 ↪ V) {t : Finset (Fin 29)} : t ∈ bases (orthGraph fun i => x (e i)) ↔ t.map e ∈ bases (orthGraph x) := by
  rw [mem_bases, mem_bases, Finset.card_map]
  refine and_congr_left fun _ => ⟨fun h a ha b hb ab => ?_, fun h a ha b hb ab => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ha; obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hb
    exact ⟨ab, (h i hi j hj fun k => ab (by rw [k])).2⟩
  · exact ⟨ab, (h (e a) (Finset.mem_map_of_mem _ ha) (e b) (Finset.mem_map_of_mem _ hb) fun k => ab (e.injective k)).2⟩

/-- Renaming the rays of an uncolourable family. -/
theorem ks_comp (h : IsKS x) {e : Fin 29 ↪ V} (hs : Function.Surjective e) : IsKS fun i => x (e i) := by
  refine ⟨fun i => h.ne_zero _, fun i j ij => h.not_parallel _ _ fun k => ij (e.injective k), fun c hc => ?_⟩
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, cu, cv, cw⟩ := h.uncolourable (e '' c) (by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ n
    exact hc i hi j hj fun k => n (by rw [k]))
  obtain ⟨u, rfl⟩ := hs u; obtain ⟨v, rfl⟩ := hs v; obtain ⟨w, rfl⟩ := hs w
  exact ⟨u, v, w, fun k => uv (by rw [k]), fun k => uw (by rw [k]), fun k => vw (by rw [k]), o1, o2, o3, fun k => cu ⟨u, k, rfl⟩, fun k => cv ⟨v, k, rfl⟩, fun k => cw ⟨w, k, rfl⟩⟩

/-- **The hand part of 087 for a family with the bases of line 33**: the rules hold, and there is no colouring. -/
theorem form_of_line (A : OrdinaryMatching.Earlier) (H : PairSearch) (L : LinkSearch) (K : IsKS x) (h29 : Fintype.card V = 29) (h : Arranged x 29 (line 33)) :
    ∃ (G : SimpleGraph (Fin 29)) (place : Fin 29 → Place) (l : Fin 3 → Fin 29 → ℝ), Rules G place l ∧ GraphUncolourable G (bases G) := by
  obtain ⟨e, he⟩ := h
  rw [line_eq] at he
  have hs : Function.Surjective e := ((Fintype.bijective_iff_injective_and_card e).2 ⟨e.injective, by simp [h29]⟩).2
  have K' := ks_comp K hs
  have hb : bases (orthGraph fun i => x (e i)) = list33.toFinset := by
    ext t
    rw [bases_comp, he, Finset.mem_map]
    exact ⟨fun ⟨s, hs, k⟩ => (Finset.map_injective e k : s = t) ▸ hs, fun k => ⟨t, k, rfl⟩⟩
  obtain ⟨place, l, R⟩ := rules_of K' hb A H L
  exact ⟨_, place, l, R, TwoThreefold.unc K'⟩

/-- **THEOREM 087**, for the list: no uncolourable family of 29 rays has exactly the bases of `flat12` line 33. -/
theorem line33_excluded (A : OrdinaryMatching.Earlier) (H : PairSearch) (L : LinkSearch) (S : FivePathSearch) : Line33Excluded := fun _ K h29 h => by
  obtain ⟨G, place, l, R, hU⟩ := form_of_line A H L K h29 h
  exact S G place l R hU

/-- **The systems of the text have the bases of line 33.** -/
theorem PathSystem.arranged (S : PathSystem x) : Arranged x 29 (line 33) := by
  obtain ⟨φ⟩ := S.shaped
  obtain ⟨e, he⟩ := arranged_of_shape S.order S.cover φ
  exact ⟨e, by rw [he, line_eq]⟩

/-- **THEOREM 087**, for the graph of bases: 29 rays covered by exactly twelve bases, whose graph is a path of five, three separate edges and an isolated vertex, have a colouring. -/
theorem path_excluded (A : OrdinaryMatching.Earlier) (H : PairSearch) (L : LinkSearch) (S : FivePathSearch) : PathExcluded := fun x P => by
  by_contra n
  push Not at n
  refine line33_excluded A H L S x ⟨P.rays.1, P.rays.2, fun c hc => ?_⟩ P.order P.arranged
  obtain ⟨t, ht, m⟩ := n c hc
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 (mem_bases.1 ht).2
  have a := (mem_bases.1 ht).1
  exact ⟨u, v, w, uv, uw, vw, (a u (by simp) v (by simp) uv).2, (a u (by simp) w (by simp) uw).2, (a v (by simp) w (by simp) vw).2, m u (by simp), m v (by simp), m w (by simp)⟩

end FivePath
