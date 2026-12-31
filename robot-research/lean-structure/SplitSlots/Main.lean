import SplitSlots.Core
import SplitSlots.Rings

/-!
# Splitting repeated rays into independent slots: the theorems of math-model 056al, sections 1 and 2

No hypothesis is left open.  The list `T` of bases may be finite or infinite and may repeat a base; the graph may be infinite.
-/

open scoped InnerProductSpace

namespace SplitSlots

open NoFourfold (NoSquare)
open SevenStarts (perpGraph)

/-! ### 1. The equivalence, in graphs -/

section
variable {ι V : Type*} {G : SimpleGraph V} {T : ι → Finset V} {D : Set V} {x : V}

theorem elig_finite (i : ι) : (elig T D i).Finite := (T i).finite_toSet.subset fun _ h => h.1

/-- **Section 1.**  `T` is a list of sets of pairwise joined vertices, of any size, such that a vertex outside a listed set is joined to at most
one vertex of it; `D` is any set of discarded vertices, the same for all occurrences.  If no simple cycle of the incidence graph of the contexts
and the eligible vertices has an odd number of contexts, then a colouring with zeros on `D` (no two joined vertices, exactly one vertex in every
listed set) exists if and only if the easier problem has a solution. -/
theorem split (hc : ∀ i, G.IsClique (T i)) (hs : Separate G T) (odd : NoOddRing (elig T D)) :
    (∃ S, Free G S ∧ Disjoint S D ∧ ∀ i, ∃! a, a ∈ T i ∧ a ∈ S) ↔ ∃ f, SlotChoice G T D f := by
  constructor
  · rintro ⟨S, S1, S2, S3⟩
    choose f h1 _ using S3
    exact ⟨f, fun i => ⟨(h1 i).1, Set.disjoint_left.1 S2 (h1 i).2⟩, fun i j _ => S1 _ (h1 i).2 _ (h1 j).2⟩
  · rintro ⟨f, h1, h2⟩
    obtain ⟨S, S0, S1, S2⟩ := resolve (G := G) (fun i => elig_finite i) f h1 (fun i j h => by
      rcases hs.near hc (i := i) (j := j) (h1 i).1 (h1 j).1 h (fun d => h2 i j d h) with a | a
      · exact Or.inl ⟨a, (h1 i).2⟩
      · exact Or.inr ⟨a, (h1 j).2⟩) fun k k1 ko c r h _ => odd k k1 ko c r h
    refine ⟨S, S1, Set.disjoint_left.2 fun a ha hD => ?_, fun i => ?_⟩
    · obtain ⟨i, rfl⟩ := S0 ha
      exact (h1 i).2 hD
    · obtain ⟨a, ha, aS⟩ := S2 i
      refine ⟨a, ⟨ha.1, aS⟩, fun b hb => ?_⟩
      by_contra ne
      exact S1 b hb.2 a aS (hc i hb.1 ha.1 ne)

/-- **Section 1 with a vertex prescribed.**  A colouring with `x` at one, for all listed sets including those through `x`, exists if and only if
one can pick, in every listed set that misses `x`, a member not joined to `x`, such that no two picks from disjoint sets are joined. -/
theorem split_at (hc : ∀ i, G.IsClique (T i)) (hs : Separate G T) (odd : NoOddRing (ctx G T x)) :
    (∃ S, ColouringAt G T x S) ↔ ∃ f, SlotChoice G (miss T x) (nbr G x) f := by
  have h := split (G := G) (T := miss T x) (D := nbr G x) (fun i => hc i.1) (fun i => hs i.1) odd
  rw [← h]
  constructor
  · rintro ⟨S, S1, S2, S3⟩
    exact ⟨S, S1, Set.disjoint_left.2 fun a ha => S1 x S2 a ha, fun i => S3 i.1⟩
  · rintro ⟨S, S1, S2, S3⟩
    have nx : ∀ a ∈ S, ¬G.Adj x a := fun a ha => Set.disjoint_left.1 S2 ha
    have fr : Free G (insert x S) := by
      rintro a (rfl | ha) b (rfl | hb) hab
      · exact G.irrefl hab
      · exact nx b hb hab
      · exact nx a ha hab.symm
      · exact S1 a ha b hb hab
    refine ⟨insert x S, fr, Set.mem_insert _ _, fun i => ?_⟩
    obtain ⟨a, ha, aS⟩ : ∃ a ∈ T i, a ∈ insert x S := by
      by_cases hi : x ∈ T i
      · exact ⟨x, hi, Set.mem_insert _ _⟩
      · obtain ⟨a, ha, -⟩ := S3 ⟨i, hi⟩; exact ⟨a, ha.1, Or.inr ha.2⟩
    refine ⟨a, ⟨ha, aS⟩, fun b hb => ?_⟩
    by_contra ne
    exact fr b hb.2 a aS (hc i hb.1 ha ne)

end

/-! ### 2. At most two full contexts, in graphs without a cycle of four vertices -/

section
variable {ι : Type*} {V : Type} {G : SimpleGraph V} {T : ι → Finset V} {x : V}

/-- **Section 2.**  `T` a list of triangles in a graph without a cycle of four vertices.  With at most two (different) full contexts and any number
of binary ones, a colouring with `x` at one exists if and only if the easier problem has a solution. -/
theorem split_two_full (hG : NoSquare G) (hT : ∀ i, G.IsNClique 3 (T i)) (h2 : (fulls G T x).encard ≤ 2) :
    (∃ S, ColouringAt G T x S) ↔ ∃ f, SlotChoice G (miss T x) (nbr G x) f :=
  split_at (fun i => (hT i).isClique) (separate_of_noSquare hG hT) (noOddRing_of_two hG hT h2)

/-- **The same with any number of full contexts, if no two of them have a common member.**  (Not in the text.) -/
theorem split_disjoint_full (hG : NoSquare G) (hT : ∀ i, G.IsNClique 3 (T i)) (hd : (fulls G T x).PairwiseDisjoint id) :
    (∃ S, ColouringAt G T x S) ↔ ∃ f, SlotChoice G (miss T x) (nbr G x) f :=
  split_at (fun i => (hT i).isClique) (separate_of_noSquare hG hT) (noOddRing_of_disjoint hG hT hd)

/-- **Exactly three full contexts**: the same, unless five contexts with all three full ones form a ring. -/
theorem split_three_full (hG : NoSquare G) (hT : ∀ i, G.IsNClique 3 (T i)) (h3 : (fulls G T x).encard = 3)
    (hn : ¬∃ c r, Ring (ctx G T x) 5 c r ∧ ∀ t ∈ fulls G T x, ∃ i, T (c i) = t) :
    (∃ S, ColouringAt G T x S) ↔ ∃ f, SlotChoice G (miss T x) (nbr G x) f :=
  split_at (fun i => (hT i).isClique) (separate_of_noSquare hG hT) ((noOddRing_iff_of_three hG hT h3).2 hn)

end

/-! ### Rays of a real or complex 3-space -/

section
variable {ι : Type*} {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {V : Type}
  {v : V → H} {G : SimpleGraph V} {T : ι → Finset V} {x : V}

theorem _root_.NoFourfold.NoSquare.sub {G' : SimpleGraph V} (h : NoSquare G') (hG : G ≤ G') : NoSquare G :=
  fun a b c d ab bc cd da => h a b c d (hG ab) (hG bc) (hG cd) (hG da)

variable (h3 : Module.finrank 𝕜 H = 3) (h0 : ∀ a, v a ≠ 0) (hp : ∀ a b, a ≠ b → ∀ r : 𝕜, v b ≠ r • v a)
  (hG : G ≤ perpGraph 𝕜 v) (hT : ∀ i, G.IsNClique 3 (T i))
include h3 h0 hp hG hT

/-- **The hand theorem without a prescribed ray**, `𝕜 = ℝ` or `ℂ`.  `v` gives different rays of a 3-space, `G` a list of right angles among them
(all of them, `G = perpGraph 𝕜 v`, or fewer), `T` a list of bases with their right angles in `G`; the rays of `D` are discarded. -/
theorem rays_split {D : Set V} (odd : NoOddRing (elig T D)) :
    (∃ S, Free G S ∧ Disjoint S D ∧ ∀ i, ∃! a, a ∈ T i ∧ a ∈ S) ↔ ∃ f, SlotChoice G T D f :=
  split (fun i => (hT i).isClique) (separate_of_noSquare ((SevenStarts.noSquare_perp h3 h0 hp).sub hG) hT) odd

/-- **The hand theorem with the ray `x` prescribed at one.** -/
theorem rays_split_at (odd : NoOddRing (ctx G T x)) :
    (∃ S, ColouringAt G T x S) ↔ ∃ f, SlotChoice G (miss T x) (nbr G x) f :=
  split_at (fun i => (hT i).isClique) (separate_of_noSquare ((SevenStarts.noSquare_perp h3 h0 hp).sub hG) hT) odd

/-- **It applies with at most two full contexts and any number of binary ones.** -/
theorem rays_two_full (h2 : (fulls G T x).encard ≤ 2) :
    (∃ S, ColouringAt G T x S) ↔ ∃ f, SlotChoice G (miss T x) (nbr G x) f :=
  split_two_full ((SevenStarts.noSquare_perp h3 h0 hp).sub hG) hT h2

/-- **It applies if no two full contexts have a common ray.** -/
theorem rays_disjoint_full (hd : (fulls G T x).PairwiseDisjoint id) :
    (∃ S, ColouringAt G T x S) ↔ ∃ f, SlotChoice G (miss T x) (nbr G x) f :=
  split_disjoint_full ((SevenStarts.noSquare_perp h3 h0 hp).sub hG) hT hd

/-- **It applies with exactly three full contexts, unless five contexts with all three of them form a ring.** -/
theorem rays_three_full (h3' : (fulls G T x).encard = 3)
    (hn : ¬∃ c r, Ring (ctx G T x) 5 c r ∧ ∀ t ∈ fulls G T x, ∃ i, T (c i) = t) :
    (∃ S, ColouringAt G T x S) ↔ ∃ f, SlotChoice G (miss T x) (nbr G x) f :=
  split_three_full ((SevenStarts.noSquare_perp h3 h0 hp).sub hG) hT h3' hn

/-- **An odd ring at a prescribed ray**: at least five contexts, at least `(k+1)/2 ≥ 3` of them full, and two consecutive ones full. -/
theorem rays_odd_ring {k : ℕ} [NeZero k] {c : ZMod k → {i // x ∉ T i}} {r : ZMod k → V} (h : Ring (ctx G T x) k c r) (k1 : 1 < k)
    (ho : Odd k) : 5 ≤ k ∧ 3 ≤ {i | Full G x (T (c i))}.ncard ∧ k + 1 ≤ 2 * {i | Full G x (T (c i))}.ncard ∧
      ∃ i, Full G x (T (c i)) ∧ Full G x (T (c (i + 1))) := by
  classical
  have sq := (SevenStarts.noSquare_perp h3 h0 hp).sub hG
  have a := h.half sq hT k1 ho
  have b := h.five_le sq hT k1 ho
  have e : {i | Full G x (T (c i))}.ncard = (Finset.univ.filter fun i => Full G x (T (c i))).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext i; simp
  rw [e]
  exact ⟨b, by omega, a, h.two_consecutive sq hT k1 ho⟩

end

end SplitSlots
