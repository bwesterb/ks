import TwelveThroughThirty.Main

/-!
# Generalisations, and the symmetries that the programs use

* `eleven_needs_31`: at most eleven bases need at least 31 rays;
* `missing_sum`: the identity (1) for any number of centres;
* `placed_swap`, `placed_sign`: `Placed` is invariant under an exchange of two axes and under changes of the signs of coordinates.  The three programs
  keep one of several graphs that differ in this way.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwelveThroughThirty

open EndPrices
open TwoMoreLines (Covered11)
open EndpointCaps (Sh)
open ThreeLoose (numExtra)
open TwoThreefold (Place Placed)
open TwoThreefold.Place
open SixResidual (pos)

/-- An uncolourable family with at most eleven bases has at least 31 rays. -/
theorem eleven_needs_31 (H : TwelveBases) {V : Type} [Fintype V] (x : V → E) (h : IsKS x) (h11 : (bases (orthGraph x)).card ≤ 11) : 31 ≤ Fintype.card V := by
  by_contra hn
  have := H x h (by omega)
  omega

/-- **The number of missing contacts at eleven bases**, any number of rays, any pattern of centres: twice the number is
`110 - 2 E - 2 M - ∑ (z + q) - 2 (number of centres)`. -/
theorem missing_sum {V : Type} [Fintype V] {x : V → E} (S : Covered11 x) :
    ∑ t ∈ bases (orthGraph x), (missed (orthGraph x) t).card + 2 * numExtra (orthGraph x) + 2 * ∑ v ∈ Sh (orthGraph x), mm (orthGraph x) v +
      ∑ v ∈ Sh (orthGraph x), (zz (orthGraph x) v + qq (orthGraph x) v) = 110 - 2 * (Sh (orthGraph x)).card := total_missed_sum S

variable {V : Type} [Fintype V] {G : SimpleGraph V} {place : V → Place} {p : Fin 3 → V} {l : Fin 3 → V → ℝ}

/-- The octants under an exchange of axes. -/
def octSwap (σ : Fin 3 → Fin 3) (q : Fin 4) : Fin 4 := Fin.cases 0 (fun i => (σ i).succ) q

/-- The places under an exchange of axes. -/
def placeSwap (σ : Fin 3 → Fin 3) : Place → Place
  | axis i => axis (σ i)
  | plane i s => plane (σ i) s
  | Place.inner q => Place.inner (octSwap σ q)

/-- **Exchange of two axes.** -/
theorem placed_swap (P : Placed G place p l) {j k : Fin 3} (hjk : j ≠ k) :
    Placed G (fun v => placeSwap (Equiv.swap j k) (place v)) (fun i => p (Equiv.swap j k i)) (fun i v => -l (Equiv.swap j k i) v) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin 3 → Fin 3, σ = Equiv.swap j k := ⟨_, rfl⟩
  have s2 : ∀ i, σ (σ i) = i := by rw [hσ]; exact (by decide : ∀ j k : Fin 3, j ≠ k → ∀ i, Equiv.swap j k (Equiv.swap j k i) = i) j k hjk
  have r1 : ∀ i, σ (i + 1) = σ i + 2 := by rw [hσ]; exact (by decide : ∀ j k : Fin 3, j ≠ k → ∀ i, Equiv.swap j k (i + 1) = Equiv.swap j k i + 2) j k hjk
  have r2 : ∀ i, σ (i + 2) = σ i + 1 := by rw [hσ]; exact (by decide : ∀ j k : Fin 3, j ≠ k → ∀ i, Equiv.swap j k (i + 2) = Equiv.swap j k i + 1) j k hjk
  have hp : ∀ q i, pos (octSwap σ q) i = pos q (σ i) := by
    rw [hσ]; exact (by decide : ∀ j k : Fin 3, j ≠ k → ∀ q i, pos (octSwap (Equiv.swap j k) q) i = pos q (Equiv.swap j k i)) j k hjk
  have o2 : ∀ q, octSwap σ (octSwap σ q) = q := by
    rw [hσ]; exact (by decide : ∀ j k : Fin 3, j ≠ k → ∀ q, octSwap (Equiv.swap j k) (octSwap (Equiv.swap j k) q) = q) j k hjk
  have ax : ∀ a i, placeSwap σ a = axis i ↔ a = axis (σ i) := by
    intro a i
    rcases a with b | ⟨b, s⟩ | q <;> simp only [placeSwap, reduceCtorEq, axis.injEq]
    exact ⟨fun h => by rw [← h, s2], fun h => by rw [h, s2]⟩
  have pl : ∀ a i s, placeSwap σ a = plane i s ↔ a = plane (σ i) s := by
    intro a i s
    rcases a with b | ⟨b, s'⟩ | q <;> simp only [placeSwap, reduceCtorEq, plane.injEq]
    exact and_congr_left fun _ => ⟨fun h => by rw [← h, s2], fun h => by rw [h, s2]⟩
  have inn : ∀ a q, placeSwap σ a = inner q ↔ a = inner (octSwap σ q) := by
    intro a q
    rcases a with b | ⟨b, s'⟩ | q' <;> simp only [placeSwap, reduceCtorEq, inner.injEq]
    exact ⟨fun h => by rw [← h, o2], fun h => by rw [h, o2]⟩
  have ho : ∀ q i, pos (octSwap σ q) (σ i) = pos q i := fun q i => by rw [hp, s2]
  rw [← hσ]
  constructor
  · exact P.square
  · intro i v; rw [ax]; exact P.axis_iff (σ i) v
  · intro i v
    rw [P.axis_adj]
    refine or_congr ⟨fun ⟨j', h1, h2⟩ => ⟨σ j', fun h => h1 (by rw [← h, s2]), by rw [s2]; exact h2⟩, fun ⟨j', h1, h2⟩ => ⟨σ j', fun h => h1 ?_, h2⟩⟩ ?_
    · rw [← s2 j', h, s2]
    · exact exists_congr fun s => (pl _ _ _).symm
  · intro v w i j' s s' h h1 h2
    rw [pl] at h1 h2
    obtain ⟨k1, k2⟩ := P.plane_adj v w _ _ s s' h h1 h2
    exact ⟨by rw [← s2 i, k1, s2], k2⟩
  · intro h u i s q a h1 h2
    rw [pl] at h1; rw [inn] at h2
    rw [← ho]; exact P.normal_adj h u (σ i) s _ a h1 h2
  · intro u v q q' a h1 h2 h
    rw [inn] at h1 h2
    exact P.inner_adj u v _ _ a h1 h2 (by rw [h])
  · intro u q h
    rw [inn] at h
    have h3 := P.sum_zero u _ h
    have : ∀ f : Fin 3 → ℝ, f (σ 0) + f (σ 1) + f (σ 2) = f 0 + f 1 + f 2 := fun f => by
      have := Equiv.sum_comp (Equiv.swap j k) f
      rwa [← hσ, Fin.sum_univ_three, Fin.sum_univ_three] at this
    linarith [this fun i => l i u]
  · intro u v q q' i a h1 h2 h
    rw [inn] at h1 h2
    have := P.edge u v _ _ (σ i) a h1 h2 (by rw [ho, ho]; exact h)
    rw [r1, r2]
    constructor <;> linarith [this.1, this.2]
  · intro u v u' v' q q' r r' i a h1 h2 h b h3 h4 h'
    rw [inn] at h1 h2 h3 h4
    obtain ⟨k1, k2⟩ := P.order u v u' v' _ _ _ _ (σ i) a h1 h2 (by rw [ho, ho]; exact h) b h3 h4 (by rw [ho, ho]; exact h')
    obtain ⟨k3, k4⟩ := P.order u' v' u v _ _ _ _ (σ i) b h3 h4 (by rw [ho, ho]; exact h') a h1 h2 (by rw [ho, ho]; exact h)
    rw [r1, r2]
    constructor
    · constructor <;> intro z
      · linarith [k4.1 (by linarith)]
      · linarith [k4.2 (by linarith)]
    · constructor <;> intro z
      · linarith [k3.1 (by linarith)]
      · linarith [k3.2 (by linarith)]
  · intro h u v i s q q' h1 h2 h3 a b
    rw [pl] at h1; rw [inn] at h2 h3
    rw [P.same h u v (σ i) s _ _ h1 h2 h3 a b]
  · intro h h' u v i s s' q q' h1 h1' h2 h3 a b c
    rw [pl] at h1 h1'; rw [inn] at h2 h3
    rw [P.opposite h h' u v (σ i) s s' _ _ h1 h1' h2 h3 a b c]

/-- The product of two octants as sign patterns (`xor` of the numbers `0, 1, 2, 3`). -/
def octMul (d q : Fin 4) : Fin 4 := if d = 0 then q else if q = 0 then d else if d = q then 0 else ⟨(6 - d.val - q.val) % 4, Nat.mod_lt _ (by omega)⟩

/-- The places after changing the signs of coordinates. -/
def placeSign (d : Fin 4) : Place → Place
  | axis i => axis i
  | plane i s => plane i (s == pos d i)
  | Place.inner q => Place.inner (octMul d q)

/-- **Changes of signs of coordinates.** -/
theorem placed_sign (P : Placed G place p l) (d : Fin 4) : Placed G (fun v => placeSign d (place v)) p l := by
  have hp : ∀ q i, pos (octMul d q) i = (pos q i == pos d i) := by revert d; decide
  have o2 : ∀ q, octMul d (octMul d q) = q := by revert d; decide
  have b2 : ∀ s t : Bool, ((s == t) == t) = s := by decide
  have ax : ∀ a i, placeSign d a = axis i ↔ a = axis i := by
    intro a i; rcases a with b | ⟨b, s⟩ | q <;> simp only [placeSign, reduceCtorEq]
  have pl : ∀ a i s, placeSign d a = plane i s ↔ a = plane i (s == pos d i) := by
    intro a i s
    rcases a with b | ⟨b, s'⟩ | q <;> simp only [placeSign, reduceCtorEq, plane.injEq]
    exact and_congr_right fun e => by subst e; exact ⟨fun h => by rw [← h, b2], fun h => by rw [h, b2]⟩
  have inn : ∀ a q, placeSign d a = inner q ↔ a = inner (octMul d q) := by
    intro a q
    rcases a with b | ⟨b, s'⟩ | q' <;> simp only [placeSign, reduceCtorEq, inner.injEq]
    exact ⟨fun h => by rw [← h, o2], fun h => by rw [h, o2]⟩
  have eqv : ∀ {q q' i}, pos q i = pos q' i → pos (octMul d q) i = pos (octMul d q') i := fun h => by rw [hp, hp, h]
  constructor
  · exact P.square
  · intro i v; rw [ax]; exact P.axis_iff i v
  · intro i v
    rw [P.axis_adj]
    refine or_congr Iff.rfl ⟨fun ⟨s, h⟩ => ⟨s == pos d i, (pl _ _ _).2 (by rw [b2]; exact h)⟩, fun ⟨s, h⟩ => ⟨_, (pl _ _ _).1 h⟩⟩
  · intro v w i j s s' h h1 h2
    rw [pl] at h1 h2
    obtain ⟨rfl, k2⟩ := P.plane_adj v w _ _ _ _ h h1 h2
    exact ⟨rfl, fun e => k2 (by rw [e])⟩
  · intro h u i s q a h1 h2
    rw [pl] at h1; rw [inn] at h2
    have := P.normal_adj h u i _ _ a h1 h2
    rw [hp] at this
    rw [← b2 (pos q i) (pos d i), this, b2]
  · intro u v q q' a h1 h2 h
    rw [inn] at h1 h2
    exact P.inner_adj u v _ _ a h1 h2 (by rw [h])
  · intro u q h; exact P.sum_zero u _ ((inn _ _).1 h)
  · intro u v q q' i a h1 h2 h
    exact P.edge u v _ _ i a ((inn _ _).1 h1) ((inn _ _).1 h2) (eqv h)
  · intro u v u' v' q q' r r' i a h1 h2 h b h3 h4 h'
    exact P.order u v u' v' _ _ _ _ i a ((inn _ _).1 h1) ((inn _ _).1 h2) (eqv h) b ((inn _ _).1 h3) ((inn _ _).1 h4) (eqv h')
  · intro h u v i s q q' h1 h2 h3 a b
    exact P.same h u v i _ _ _ ((pl _ _ _).1 h1) ((inn _ _).1 h2) ((inn _ _).1 h3) a b
  · intro h h' u v i s s' q q' h1 h1' h2 h3 a b c
    exact P.opposite h h' u v i _ _ _ _ ((pl _ _ _).1 h1) ((pl _ _ _).1 h1') ((inn _ _).1 h2) ((inn _ _).1 h3) a b c

end TwelveThroughThirty
