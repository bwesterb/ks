import TwentySevenExtra.Shape
import TwentySevenExtra.Block
import TenAway.Main

/-!
# Main theorems

`tree_excluded` (one hypothesis: the lemma on three winners of 056r), `internal_pairs`, `crossing_conditions`, `blocked_base` (no hypothesis), `pentagon_excluded` (the two calculations),
`two_cases : TenAway.TwoCases`, `twenty_seven` (the theorem of 056w).
-/

open scoped InnerProductSpace

namespace TwentySevenExtra

open Classical TriangleRules BlockedCandidates
open FlatBudget (numExtra extraGraph)
open ReflectedRepairs (ex priv)
open TenAway (Listed)

/-- **Section 2.** -/
theorem tree_excluded (h : ThreeWinners jText) : TreeExcluded := fun _ _ _ S e => tree_out h S e

section
variable {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)} {y f : Fin 5 → V} {u w : V} {L : Fin 6 → Finset V}

/-- **Section 4, internal pairs**: at most one, and after a symmetry of the pentagon it is `f₂, u` or `x₃, u`. -/
theorem internal_pairs (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (C : Core T y f u w L) :
    ∃ (y' f' : Fin 5 → V) (u' w' : V) (k : Fin 3), Core T y' f' u' w' L ∧ Internal G T y' f' u' w' k := exists_type hx hT C

/-- **Section 4, condition (2).** -/
theorem crossing_conditions (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (unc : GraphUncolourable G T) (C : Core T y f u w L) {S : Finset (Fin 12)}
    (hS : Choice G T y f u w S) : 3 ≤ ∑ i ∈ S, cross G L (ray y f u w i) ∧ 2 ≤ {i ∈ S | 0 < cross G L (ray y f u w i)}.card := two_conditions hx hT unc C hS

/-- **Section 3, condition (1).** -/
theorem blocked_base (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (C : Core T y f u w L) {j : Fin 6} (h : ∀ v ∈ L j, G.Adj (y 2) v ∨ G.Adj (y 4) v ∨ G.Adj (f 0) v) :
    csq x (f 0) (y 4) + csq x (f 0) (y 2) + 3 * (csq x (f 0) (y 4) * csq x (f 0) (y 2)) ≤ 1 := condition_one hx hT C h
end

/-- **Sections 3 to 5**, from the two calculations. -/
theorem pentagon_excluded (hA : AngleRecords) (hC : CrossingsRefuted) : PentagonExcluded := by
  intro V _ x G T S e hc
  obtain ⟨i, hi, B, ct, Lb⟩ := lab_of S e
  have hL := FlatBudget.linear_of_embedding S.emb S.tri
  obtain rfl := pentagon_index i hi (by rw [← Lb.codes_eq hL S.flat]; exact hc)
  rw [eP_eq] at Lb
  obtain ⟨y, f, u, w, L, C⟩ := core_of S.emb S.tri S.flat Lb
  obtain ⟨y, f, u, w, k, C, I⟩ := exists_type S.emb S.tri C
  obtain ⟨r1, r2⟩ := hA x G T S e y f u w L C
  exact hC x G T y f u w L k ⟨S.emb, S.tri, C, S.unc, e, fun v hv => ReflectedRepairs.private_pos S.unc S.crit (ReflectedRepairs.mem_priv.1 hv), r1, I,
    fun _ hS => two_conditions S.emb S.tri S.unc C hS, fun ⟨_, h⟩ => r2 (condition_one S.emb S.tri C h)⟩

/-- **The hypothesis `TwoCases` of `TenAway`.** -/
theorem two_cases (N : Calculations) : TenAway.TwoCases := fun x G T S e => ⟨tree_excluded N.winners x G T S e, pentagon_excluded N.angles N.crossings x G T S e⟩

/-- **The theorem of 056w**: at least 27 extra pairs and 63 perpendicular pairs.  `MarkTurn` is the estimate of 056r, section 5, for the ring of six bases. -/
theorem twenty_seven (N : Calculations) (hM : MarkTurn) : TenAway.TwentySevenListed := TenAway.twenty_seven_listed ⟨N.winners, hM⟩ (two_cases N)

/-- The same without that estimate: the ring of six bases (all codes `11`) is a third exception at `E = 26`. -/
theorem twenty_seven_or_ring (N : Calculations) {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)) (S : Listed x G T) :
    27 ≤ numExtra G T ∨ (numExtra G T = 26 ∧ codes T = [0, 0, 6, 0, 0, 0]) := by
  rcases TwentyFiveExtra.thirty_six N.winners x G T S.emb S.tri S.flat S.unc S.crit S.twelve S.rays with h | ⟨h, c | c | c⟩
  · exact Or.inl h
  · exact ((two_cases N x G T S h).1 c).elim
  · exact ((two_cases N x G T S h).2 c).elim
  · exact Or.inr ⟨h, c⟩

end TwentySevenExtra
