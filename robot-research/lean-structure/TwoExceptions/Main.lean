import TwoExceptions.Real
import TwoExceptions.Numbers

/-!
# Only two exceptions to reconstruction by the selection alone (math-model 064e)

* **`only_two_exceptions`**: the theorem, from 064d (`ThirteenFourteen`) and the search of 064e (`LargeSearch`).  `Searches` lists the results of other texts used before.
* `only_two_exceptions'`: the same with the search of 064d as a statement about graphs (`MiddleSearch`); `thirteen_fourteen`: this implies 064d.
* `shared_ray_suffices`, `degree_suffices`: the two sufficient tests.  * `just_F_below`: fewer than thirty rays or fewer than fourteen bases.
-/

open TriangleRules OneCut OneFailure
open SevenPairs (reached subset_reached)

namespace TwoExceptions

open UnreachedComponent

variable {V : Type} [Fintype V] {x : V → E} {S : Set V} {F : Fin 3 → V}

/-! ### Private rays and degrees -/

section
variable (hx : RayCritical x) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F)
include hx h o

/-- An axis without a partner lies in no other base. -/
theorem private_of {i : Fin 3} (hm : mu x S (F i) = F i) : mult (orthGraph x) (F i) = 1 := by
  classical
  have e : {t : Finset V | (orthGraph x).IsNClique 3 t ∧ F i ∈ t} = {Finset.univ.image F} := by
    have cF : (orthGraph x).IsNClique 3 (Finset.univ.image F) := by
      rw [show Finset.univ.image F = {F 0, F 1, F 2} by ext w; simp [Fin.exists_fin_succ, eq_comm]]
      exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, h.base 0 1 (by decide), h.base 0 2 (by decide), h.base 1 2 (by decide), rfl⟩
    ext t
    constructor
    · rintro ⟨ht, hi⟩
      obtain ⟨p, q, h1, h2, h3, rfl⟩ := TriangleRules.tri_mem ht hi
      rcases base_through hx.ks h o (o.axes i) ⟨h1, h2, h3⟩ with m | ⟨n, -⟩
      · refine (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_).symm
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
          simpa using m j
        · rw [ht.card_eq, cF.card_eq]
      · exact absurd hm n
    · rintro rfl
      exact ⟨cF, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  rw [mult, e, Set.ncard_singleton]

theorem axis_degree {i : Fin 3} (hd : ∀ w ∈ outside x S, (orthGraph x).Adj (F i) w → w ∈ Set.range F) : {w | (orthGraph x).Adj (F i) w}.ncard = 3 := by
  have e : {w | (orthGraph x).Adj (F i) w} = insert (blk x S (F i)) (F '' {j | j ≠ i}) := by
    ext w; constructor
    · intro a
      by_cases hw : w ∈ outside x S
      · obtain ⟨j, rfl⟩ := hd w hw a
        exact Or.inr ⟨j, fun k => (show (orthGraph x).Adj (F i) (F j) from a).ne (by rw [k]), rfl⟩
      · exact Or.inl (nbr o (o.axes i) (not_out.1 hw) a)
    · rintro (rfl | ⟨j, hj, rfl⟩)
      exacts [(blk_spec o (o.axes i)).2, h.base i j (Ne.symm hj)]
  have n : blk x S (F i) ∉ F '' {j | j ≠ i} := fun ⟨j, _, k⟩ => o.axes j (k ▸ blk_in o (o.axes i))
  have c : ({j | j ≠ i} : Set (Fin 3)).ncard = 2 := by
    have := Set.ncard_add_ncard_compl ({i} : Set (Fin 3))
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    rw [show ({j | j ≠ i} : Set (Fin 3)) = {i}ᶜ from rfl]; omega
  rw [e, Set.ncard_insert_of_notMem n (Set.toFinite _), Set.ncard_image_of_injective _ (F_inj h), c]

/-- The first exception, complete. -/
theorem justF (e : OnlyF x S F) : JustF x S F := by
  obtain ⟨e, u⟩ := e
  refine ⟨e, fun i => private_of hx h o (mu_axis hx.ks h o ⟨i, rfl⟩ (e ▸ mu_maps hx.ks o (o.axes i))), fun i => axis_degree hx h o fun w hw _ => e ▸ hw, u⟩

/-- In the pentagon case the axes have no partners, and two of them no other neighbour in `O`. -/
theorem pentagon_axes (h7 : (outside x S).ncard = 7) (T0 : Tests (orthGraph x) (outside x S) (Set.range F) (mu x S)) :
    (∀ i, mult (orthGraph x) (F i) = 1) ∧ ∃ i j, i ≠ j ∧ {w | (orthGraph x).Adj (F i) w}.ncard = 3 ∧ {w | (orthGraph x).Adj (F j) w}.ncard = 3 := by
  have hf : Found C20.cfg (orthGraph x) (outside x S) (Set.range F) (mu x S) := by
    rcases exhaust T0 (by omega) with k | ⟨-, k⟩ | k | k | k
    · omega
    · exact k
    all_goals omega
  have ex := (seven T0 h7 hf).1
  obtain ⟨φ, L, -⟩ := hf
  constructor
  · intro i
    refine private_of hx h o ?_
    obtain ⟨a, ha, e⟩ := L.surj _ (o.axes i)
    have a3 : a < 3 := (L.axis a ha).1 (e ▸ ⟨i, rfl⟩)
    have k := (L.pt a ha).2
    have : C20.cfg.pt a = a := by interval_cases a <;> decide
    rw [this] at k
    rw [← e, k]
  · obtain ⟨ψ, b1, b2, b3⟩ := ex
    have ax : ∀ k < 3, ∃ i, F i = ψ k := fun k hk => by
      have : ψ k ∈ Set.range F := b2 ▸ ⟨k, hk, rfl⟩
      exact this
    have deg : ∀ k, k = 1 ∨ k = 2 → ∀ i, F i = ψ k → {w | (orthGraph x).Adj (F i) w}.ncard = 3 := fun k hk i hi => axis_degree hx h o fun w hw a => by
      obtain ⟨l, hl, rfl⟩ := b1.surjOn hw
      rw [hi] at a
      have hl : l < 7 := hl
      have := (b3 k (by omega) l hl).1 a
      have l3 : l < 3 := by
        have t1 : ∀ k < 3, ∀ l < 7, (k, l) ∈ pentagon → l < 3 ∨ k = 0 := by decide
        have t2 : ∀ k < 3, ∀ l < 7, (l, k) ∈ pentagon → l < 3 ∨ k = 0 := by decide
        rcases this with m | m
        · have := t1 k (by omega) l hl m; omega
        · have := t2 k (by omega) l hl m; omega
      exact b2 ▸ ⟨l, l3, rfl⟩
    obtain ⟨i, hi⟩ := ax 1 (by norm_num)
    obtain ⟨j, hj⟩ := ax 2 (by norm_num)
    refine ⟨i, j, fun e => ?_, deg 1 (Or.inl rfl) i hi, deg 2 (Or.inr rfl) j hj⟩
    have := b1.injOn (show (1 : ℕ) ∈ {i | i < 7} by simp) (show (2 : ℕ) ∈ {i | i < 7} by simp) (by rw [← hi, ← hj, e])
    omega

theorem withPentagon (H1 : ForcedOne.OneNeeds 23) (hn : Fintype.card V ≤ 30) (s : Seven x S F) (hT : (Cutting.bases x).card = 14) : WithPentagon x S F := by
  have T0 := tests H1 hn hx h o fun k => by have := s.1; omega
  obtain ⟨h7, h30, h23, ex, b1, b2, f⟩ := s
  obtain ⟨p1, p2⟩ := pentagon_axes hx h o h7 T0
  exact ⟨h30, hT, ex, p1, p2, h23, by omega, f⟩

/-- `R ∪ F` contains at most `T - q` bases, `2 q ≥ m - 3`. -/
theorem side_eight : (outside x S).ncard + 2 * (inside x (reached x S ∪ Set.range F)).card ≤ 2 * (Cutting.bases x).card + 3 := by
  have h1 := side_bases hx h o
  have h2 := (sides hx h o).count_pairs
  have : (paired (outside x S) (mu x S)).ncard = {v | v ∈ outside x S ∧ mu x S v ≠ v}.ncard := rfl
  omega

end

/-! ### The theorem -/

/-- **064d follows from its search on graphs** (and 056bm for the individual selections). -/
theorem thirteen_fourteen (H : Searches) (M : MiddleSearch) : ThirteenFourteen := by
  intro V _ x S F hx hn hT h hpos
  rcases obstacle_of H hx hn h with e | o
  · rw [e, Set.ncard_empty]; omega
  by_contra hno
  have hm : (outside x S).ncard = 13 ∨ (outside x S).ncard = 14 := by omega
  have sp := split (x := x) (S := S)
  have h8 := side_eight hx h o
  have := M V (orthGraph x) S (outside x S) F (mu x S) (blk x S) hn (by rw [triangles_card]; exact hT) (config hx h o hpos)
    (selectable hx h o (Or.inr ⟨H.external, by omega, by omega⟩))
  omega

section
variable (H : Searches) (H' : ThirteenFourteen) (L : LargeSearch) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) (h : IsOneFailure (orthGraph x) S F)
  (hT : (Cutting.bases x).card ≤ 14) (hpos : IslandField.Positive x S)
include H H' L hx hn h hT hpos

/-- **The theorem.**  A ray-critical system of at most thirty rays and at most fourteen bases; `S` independent, meeting every base but `F`, orientable with positive products (every
island selection).  Then `S` reaches everything, or exactly `F` is left out (private rays of degree three, three forced ones), or, at thirty rays and fourteen bases, `F` with a pentagon. -/
theorem only_two_exceptions : reached x S = Set.univ ∨ JustF x S F ∨ WithPentagon x S F := by
  rcases obstacle_of H hx hn h with e | o
  · exact Or.inl (Set.compl_empty_iff.1 e)
  rcases component_sizes H hx hn h hT hpos with e | e | ⟨e, e'⟩ | ⟨e, -⟩
  · exact Or.inl (Set.compl_empty_iff.1 e)
  · exact Or.inr (Or.inl (justF hx h o e))
  · exact Or.inr (Or.inr (withPentagon hx h o H.one hn e e'))
  · exfalso
    have h1 := H' V x S F hx hn hT h hpos
    have h15 : 15 ≤ (outside x S).ncard := by omega
    have h8 := side_eight hx h o
    exact L V (orthGraph x) S (outside x S) F (mu x S) (blk x S) hn (by rw [triangles_card]; exact hT) (config hx h o hpos)
      (selectable hx h o (Or.inl (by omega))) h15

/-- **A single shared ray in the missed base suffices.** -/
theorem shared_ray_suffices (hs : ∃ i, 2 ≤ mult (orthGraph x) (F i)) : reached x S = Set.univ := by
  obtain ⟨i, hi⟩ := hs
  rcases only_two_exceptions H H' L hx hn h hT hpos with e | e | e
  · exact e
  · have := e.2.1 i; omega
  · have := e.2.2.2.1 i; omega

/-- **Unless the missed base has two rays of degree three, everything is reached.** -/
theorem degree_suffices (hd : ∀ i j, i ≠ j → {w | (orthGraph x).Adj (F i) w}.ncard = 3 → {w | (orthGraph x).Adj (F j) w}.ncard ≠ 3) : reached x S = Set.univ := by
  rcases only_two_exceptions H H' L hx hn h hT hpos with e | e | e
  · exact e
  · exact absurd (e.2.2.1 1) (hd 0 1 (by decide) (e.2.2.1 0))
  · obtain ⟨i, j, hij, h1, h2⟩ := e.2.2.2.2.1
    exact absurd h2 (hd i j hij h1)

/-- With fewer than thirty rays or fewer than fourteen bases only the first exception is left. -/
theorem just_F_below (hlt : Fintype.card V < 30 ∨ (Cutting.bases x).card < 14) : reached x S = Set.univ ∨ JustF x S F := by
  rcases only_two_exceptions H H' L hx hn h hT hpos with e | e | e
  · exact Or.inl e
  · exact Or.inr e
  · have h1 := e.1; have h2 := e.2.1; omega

end

/-- **The theorem with both searches as statements about graphs.** -/
theorem only_two_exceptions' (H : Searches) (M : MiddleSearch) (L : LargeSearch) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) (h : IsOneFailure (orthGraph x) S F)
    (hT : (Cutting.bases x).card ≤ 14) (hpos : IslandField.Positive x S) : reached x S = Set.univ ∨ JustF x S F ∨ WithPentagon x S F :=
  only_two_exceptions H (thirteen_fourteen H M) L hx hn h hT hpos

/-- **For islands**: all rays of `S` at less than 45 degrees from a pole `p`. -/
theorem island_recovers (H : Searches) (H' : ThirteenFourteen) (L : LargeSearch) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) (hT : (Cutting.bases x).card ≤ 14)
    (h : IsOneFailure (orthGraph x) S F) {p : E} (hp : ∀ v ∈ S, inner ℝ p p * inner ℝ (x v) (x v) < 2 * inner ℝ p (x v) ^ 2) :
    reached x S = Set.univ ∨ JustF x S F ∨ WithPentagon x S F :=
  only_two_exceptions H H' L hx hn h hT (positive_of_island hp)

end TwoExceptions
