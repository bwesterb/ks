import UsefulAngles.Main

/-!
# Controls

* `axes`: the hypotheses of `Inequality` are met by one base of real rays.
* `sharp`: a graph with 36 vertices (search/sharp.py), twelve disjoint bases and 54 extra edges, without a ring of four: there `lower = totalCharge = totalWeight = 0`.  So as a statement about flat graphs without a ring of four, (1) is
  sharp; whether real rays reach equality is not claimed.
* `not_all_types`: total charge zero for the types `O,P` with `k = 4, 3`, the example of the text.
-/

open scoped InnerProductSpace
open Classical TriangleRules
open EndPrices hiding PairTheorem
open ThreeLoose (numExtra extraGraph)

namespace UsefulAngles.Examples

/-- If every vertex is in one base and has `m` extra neighbours, the two sides of (1). -/
theorem regular {V : Type} [Fintype V] {G : SimpleGraph V} (hF : Flat G) {m : ℕ} (h1 : ∀ v, numBases G v = 1) (hm : ∀ v, mm G v = m) :
    lower G = 2 * m * Fintype.card V - 6 * Fintype.card V ∧ totalWeight G = weight m m * numExtra G := by
  have s : ∀ v, ¬IsShared G v := fun v k => by have := numBases_eq hF v; rw [ite_eq_left k, h1] at this; omega
  have z : ∀ v, zz G v = 0 := fun v => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u _ => s u)
  have q : ∀ v, qq G v = 0 := fun v => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u _ => s u)
  have k : ∀ v, kk G v = m := fun v => by unfold kk; rw [z, q, hm]; omega
  have O : numShared G = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u _ => s u)
  have C : corr G = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u _ h => s u h.1)
  have D : delta G = 0 := by unfold delta; rw [Finset.filter_eq_empty_iff.2 fun u _ => s u, Finset.sum_empty]
  have l : loose G = (bases G).card := by unfold loose; rw [Finset.filter_true_of_mem fun t _ v _ => s v]
  obtain ⟨c1, c2⟩ := counts hF
  have E := sum_mm (G := G)
  rw [Finset.sum_congr rfl fun v _ => hm v, Finset.sum_const, Finset.card_univ, smul_eq_mul] at E
  constructor
  · unfold lower; rw [O, C, D, l]
    have c : (Fintype.card V : ℤ) = 3 * (bases G).card := by omega
    have E' : (Fintype.card V : ℤ) * m = 2 * numExtra G := by exact_mod_cast E
    push_cast; linear_combination (-2 : ℤ) * E' + 6 * c
  · unfold totalWeight
    rw [Finset.sum_congr rfl fun e he => show pairWeight G e = weight m m from by induction e with | _ v u => (change weight (kk G v) (kk G u) = _; rw [k, k]), Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl

/-- Graphs from bit masks. -/
def bit {n : ℕ} (A : List ℕ) (v u : Fin n) : Bool := (A.getD v.1 0).testBit u.1

def graph {n : ℕ} (A : List ℕ) (sy : ∀ v u : Fin n, bit A v u = bit A u v) (ir : ∀ v : Fin n, bit A v v = false) : SimpleGraph (Fin n) where
  Adj v u := bit A v u = true
  symm := ⟨fun v u h => by rw [sy]; exact h⟩
  loopless := ⟨fun v h => by rw [ir] at h; exact Bool.false_ne_true h⟩

theorem graph_facts {n m : ℕ} {A : List ℕ} (sy : ∀ v u : Fin n, bit A v u = bit A u v) (ir : ∀ v : Fin n, bit A v v = false) (deg : ∀ v : Fin n, ((List.finRange n).filter fun u => bit A v u).length = m + 2)
    (ex : ∀ v : Fin n, ((List.finRange n).filter fun u => bit A v u && !(List.finRange n).any fun z => bit A v z && bit A u z).length = m) :
    (∀ v, mm (graph A sy ir) v = m) ∧ ∀ v, (graph A sy ir).degree v = m + 2 := by
  constructor
  · intro v
    rw [← ex v, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    unfold mm; congr 1; ext u
    simp [mem_partners, Partner, graph]
  · intro v
    rw [← deg v, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext u; rw [SimpleGraph.mem_neighborFinset]; simp [graph]

set_option maxRecDepth 100000

def masks : List ℕ := [33554710, 8594129413, 4296019971, 16793776, 17179871273, 4587544, 8589940096, 4295491912, 134348993, 2281704450, 69208640, 1058320, 90180, 41965568, 1342189576, 612564992, 34360430592, 2147582240, 9128378400, 3473536, 17565700, 281543680, 1084227618, 17186201600, 235929608, 34443632641, 1124107264, 822084352, 35032940544, 4697915392, 6513770496, 22548709888, 3758096516, 51539869762, 45105545232, 26071859200]

theorem sy : ∀ v u : Fin 36, bit masks v u = bit masks u v := by decide +kernel
theorem ir : ∀ v : Fin 36, bit masks v v = false := by decide +kernel
theorem ring : ∀ a b : Fin 36, a ≠ b → ((List.finRange 36).filter fun c => bit masks a c && bit masks b c).length ≤ 1 := by decide +kernel

theorem no_ring : NoSquare (graph masks sy ir) := fun a b c d ab cd h1 h2 h3 h4 => cd (by
  have hc : c ∈ (List.finRange 36).filter fun c => bit masks a c && bit masks b c := by simp [show bit masks a c = true from h1, show bit masks b c = true from h3]
  have hd : d ∈ (List.finRange 36).filter fun c => bit masks a c && bit masks b c := by simp [show bit masks a d = true from h2, show bit masks b d = true from h4]
  have := ring a b ab
  generalize (List.finRange 36).filter (fun c => bit masks a c && bit masks b c) = L at *
  match L, this with
  | [z], _ => rw [List.mem_singleton] at hc hd; rw [hc, hd]
  | [], _ => exact absurd hc List.not_mem_nil)

/-- **(1) is sharp for graphs.** -/
theorem sharp : ∃ G : SimpleGraph (Fin 36), NoSquare G ∧ Flat G ∧ (bases G).card = 12 ∧ numExtra G = 54 ∧ lower G = 0 ∧ totalCharge G = 0 ∧ totalWeight G = 0 := by
  obtain ⟨m, d⟩ := graph_facts (m := 3) sy ir (by decide +kernel) (by decide +kernel)
  have n1 : ∀ v, numBases (graph masks sy ir) v = 1 := fun v => by have := degree_eq no_ring v; rw [d, m] at this; omega
  have hF : Flat (graph masks sy ir) := fun v => Or.inl (n1 v)
  obtain ⟨a, b⟩ := regular hF n1 m
  have a' : lower (graph masks sy ir) = 0 := by rw [a, Fintype.card_fin]; norm_num
  have b' : totalWeight (graph masks sy ir) = 0 := by rw [b]; simp [weight]
  have c := count no_ring hF; have t := total_le (G := graph masks sy ir)
  have E := sum_mm (G := graph masks sy ir)
  rw [Finset.sum_congr rfl fun v _ => m v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at E
  obtain ⟨c1, c2⟩ := counts hF
  have O : numShared (graph masks sy ir) = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u _ k => by have := numBases_eq hF u; rw [ite_eq_left k, n1] at this; omega)
  rw [Fintype.card_fin] at c1
  exact ⟨_, no_ring, hF, by omega, by omega, a', by omega, b'⟩

/-- **One base**: the hypotheses can be met. -/
theorem axes : ∃ x : Fin 3 → E, BowTies.IsRays x ∧ Flat (orthGraph x) := by
  have o : ∀ v w : Fin 3, v ≠ w → ⟪(EuclideanSpace.single v 1 : E), EuclideanSpace.single w 1⟫_ℝ = 0 := fun v w h => by simp [EuclideanSpace.inner_single_left, h]
  have ne : ∀ v : Fin 3, (EuclideanSpace.single v 1 : E) ≠ 0 := fun v => by simp
  let x : Fin 3 → E := fun v => EuclideanSpace.single v 1
  have hx : BowTies.IsRays x := ⟨ne, fun v w h r e => by
    have k := o v w h
    change EuclideanSpace.single w 1 = r • EuclideanSpace.single v 1 at e
    rw [e, inner_smul_right, mul_eq_zero, inner_self_eq_zero] at k
    rcases k with k | k
    · exact ne w (by rw [e, k, zero_smul])
    · exact ne v k⟩
  have b : bases (orthGraph x) = {Finset.univ} := by
    ext t; rw [mem_bases, Finset.mem_singleton]
    constructor
    · exact fun h => (Finset.card_eq_iff_eq_univ t).1 (by rw [h.card_eq]; rfl)
    · rintro rfl; exact ⟨fun a _ b _ ab => ⟨ab, o a b ab⟩, rfl⟩
  exact ⟨x, hx, fun v => Or.inl (by unfold numBases SharedWinner.basesAt; rw [b, Finset.filter_singleton, ite_eq_left (Finset.mem_univ v), Finset.card_singleton])⟩

/-- The type `O,P` with `k = 4, 3` has total charge zero, with `3, 4` one. -/
theorem not_all_types : charge true false 4 + charge false true 3 = 0 ∧ charge true false 3 + charge false true 4 = 1 := by decide +kernel

end UsefulAngles.Examples
