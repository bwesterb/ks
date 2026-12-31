import DenseFifteen.Eleven
import DenseFifteen.Fifteen

/-!
# Main theorems of 046e

Statements in `Statement.lean`.  `edge_table`, `fewest_rays`, `equal_ten`, `equal_eleven` are proved in `Edges.lean` and `Eleven.lean`.
-/

open scoped InnerProductSpace

namespace DenseFifteen

open Classical TriangleRules SinksCandidates
open NoFourfold (Shared through)
open FlatBudget (Flat numShared mem_through shared_iff sharedIn)
open FourLoose (Mates tenBases one_parameter loose)

/-- **The covering test of section 2.** -/
theorem cover_test15 : CoverTest15 := by
  intro x y x0 y0 xp yp xyp el yo
  have tn := fun b hb => el _ (eleven_of_ten b hb)
  obtain ⟨u, h1, h2, L, hL, par⟩ := one_parameter (fun i => x i.castSucc) (fun _ => x0 _) (fun i j ij => xp _ _ fun e => ij (Fin.castSucc_injective _ e)) tn
  obtain ⟨o1, o2, o3⟩ := el (15, 16, 17) (by decide)
  have ac := act_of (z := x) x0 xp h1 h2 hL par (fun i j m => by
    obtain ⟨b, hb, m1, m2⟩ := mates_ten i j m
    obtain ⟨o1, o2, o3⟩ := tn b hb
    have ij := m.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m1 m2
    rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl <;>
      first | exact absurd rfl ij | assumption | (rw [real_inner_comm]; assumption)) o1 (sw o2) (sw o3)
  obtain ⟨s, c, e1, e2, e3, e4, e5⟩ := con15 (y := y) ⟨ac, fun a => ⟨y0 a, yo a, fun i _ j => xyp _ a j⟩, fun a b ab j k => yp a j b k (by simp [ab])⟩
  have oi : ∀ i : Fin 18, Fin.ofNat 18 i.1 = i := fun i => Fin.ext (by simp only [Fin.val_ofNat]; omega)
  refine ⟨Finset.univ.filter fun i : Fin 18 => i.1 ∈ s, c, fun b hb => ?_, fun i hi j hj ij => ?_, fun i hi a => ?_, e5⟩
  · have := e2 (b.1.1, b.2.1.1, b.2.2.1) (by rw [elevens_eq]; exact List.mem_map_of_mem hb)
    simpa using this
  · have := e3 i (Finset.mem_filter.1 hi).2 j (Finset.mem_filter.1 hj).2 fun h => ij (Fin.ext h)
    simpa only [oi] using this
  · have := e4 i (Finset.mem_filter.1 hi).2 a
    simpa only [oi] using this

variable {V : Type} [Fintype V] {x : V → E} {T L : Finset (Finset V)}

lemma flat_sub (hF : Flat T) {T' : Finset (Finset V)} (h : T' ⊆ T) : Flat T' := fun v =>
  (Finset.card_le_card (Finset.filter_subset_filter _ h)).trans (hF v)

/-- A ray of a loose base lies in no other base. -/
lemma alone {t s : Finset V} (ht : t ∈ loose T) (hs : s ∈ T) {v : V} (vt : v ∈ t) (vs : v ∈ s) : s = t := by
  obtain ⟨tT, h0⟩ := Finset.mem_filter.1 ht
  by_contra n
  exact absurd h0 (Finset.card_pos.2 ⟨v, SixCycles.mem_sharedIn.2 ⟨vt, ⟨s, hs, t, tT, n, vs, vt⟩⟩⟩).ne'

/-- **Without some loose bases**: three rays less for each. -/
theorem without (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) (hL : L ⊆ loose T) : ((T \ L).biUnion id).card + 3 * L.card = (T.biUnion id).card := by
  have LT : L ⊆ T := hL.trans (Finset.filter_subset _ _)
  have e : numShared (T \ L) = numShared T := by
    unfold numShared; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, t, ht, h⟩
      exact ⟨s, (Finset.mem_sdiff.1 hs).1, t, (Finset.mem_sdiff.1 ht).1, h⟩
    · rintro ⟨s, hs, t, ht, st, vs, vt⟩
      exact ⟨s, Finset.mem_sdiff.2 ⟨hs, fun h => st (alone (hL h) ht vs vt).symm⟩, t, Finset.mem_sdiff.2 ⟨ht, fun h => st (alone (hL h) hs vt vs)⟩, st, vs, vt⟩
  obtain ⟨c1, -⟩ := SinksCandidates.cover_count hT hF
  obtain ⟨c2, -⟩ := SinksCandidates.cover_count (T := T \ L) (fun t ht => hT t (Finset.mem_sdiff.1 ht).1) (flat_sub hF Finset.sdiff_subset)
  have := Finset.card_sdiff_add_card_eq_card LT
  rw [e] at c2; omega

/-- At least `k + l` bases, `l` of them loose: at least `m + 3 l` rays, `m` the number for `k` bases. -/
theorem many (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) {l k m : ℕ} (hl : l ≤ (loose T).card) (hk : l + k ≤ T.card)
    (hm : ∀ T' : Finset (Finset V), (∀ t ∈ T', (orthGraph x).IsNClique 3 t) → Flat T' → T'.card = k → m ≤ (T'.biUnion id).card) : m + 3 * l ≤ (T.biUnion id).card := by
  obtain ⟨L, hL, rfl⟩ := Finset.exists_subset_card_eq hl
  have LT : L ⊆ T := hL.trans (Finset.filter_subset _ _)
  have := Finset.card_sdiff_add_card_eq_card LT
  obtain ⟨T', h', rfl⟩ := Finset.exists_subset_card_eq (show k ≤ (T \ L).card by omega)
  have sub : T' ⊆ T := h'.trans Finset.sdiff_subset
  have := hm T' (fun t ht => hT t (sub ht)) (flat_sub hF sub) rfl
  have := Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left id h')
  have := without hT hF hL
  omega

/-- **What geometry alone gives.** -/
theorem geometry_alone : GeometryAlone := by
  intro V _ x T hx hT hF
  have few := fun (T' : Finset (Finset V)) h1 h2 => fewest_rays x T' hx h1 h2
  refine ⟨fun n t => ?_, fun n t => ?_, fun n t => ?_, fun n t => ?_⟩ <;> by_contra c
  · have := many hx hT hF (l := 3) (k := 13) (m := 21) (by omega) (by omega) fun T' h1 h2 => (few T' h1 h2).2.2.2.2
    omega
  · have := many hx hT hF (l := 4) (k := 12) (m := 20) (by omega) (by omega) fun T' h1 h2 => (few T' h1 h2).2.2.2.1
    omega
  · have := many hx hT hF (l := 4) (k := 11) (m := 18) (by omega) (by omega) fun T' h1 h2 => (few T' h1 h2).2.2.1
    omega
  · have := many hx hT hF (l := 4) (k := 10) (m := 17) (by omega) (by omega) fun T' h1 h2 => (few T' h1 h2).2.1
    omega

/-- **15 bases on at most 30 rays, four of them loose, have a colouring.** -/
theorem fifteen (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) (h15 : T.card = 15) (h30 : (T.biUnion id).card ≤ 30)
    (h4 : 4 ≤ (loose T).card) : ¬GraphUncolourable (orthGraph x) T := by
  intro unc
  obtain ⟨L, hL, c4⟩ := Finset.exists_subset_card_eq h4
  have LT : L ⊆ T := hL.trans (Finset.filter_subset _ _)
  have cT := Finset.card_sdiff_add_card_eq_card LT
  have w := without hT hF hL
  have hT' : ∀ t ∈ T \ L, (orthGraph x).IsNClique 3 t := fun t ht => hT t (Finset.mem_sdiff.1 ht).1
  have hF' : Flat (T \ L) := flat_sub hF Finset.sdiff_subset
  have few := (fewest_rays x (T \ L) hx hT' hF').2.2.1 (by omega)
  obtain ⟨c, -⟩ := SinksCandidates.cover_count hT' hF'
  obtain ⟨r, ri, rS, u, Lm, ac⟩ := eleven_shape hx hT' hF' subset_rfl (by omega) (inner_self.trans (by omega))
  let q : Fin 4 ≃ L := (Finset.equivFinOfCardEq c4).symm
  have qT : ∀ a, (q a).1 ∈ T := fun a => LT (q a).2
  let w : ∀ a, Fin 3 ≃ (q a).1 := fun a => (Finset.equivFinOfCardEq (hT _ (qT a)).card_eq).symm
  let Y : Fin 4 → Fin 3 → V := fun a j => (w a j).1
  have Ym : ∀ a j, Y a j ∈ (q a).1 := fun a j => (w a j).2
  have Yi : ∀ a j b k, (a, j) ≠ (b, k) → Y a j ≠ Y b k := fun a j b k h e => by
    have ab : a = b := q.injective (Subtype.ext (alone (hL (q b).2) (qT a) (Ym b k) (e ▸ Ym a j)))
    subst ab
    exact h (by rw [(w a).injective (Subtype.ext e)])
  have XY : ∀ i a j, r i ≠ Y a j := fun i a j e => by
    obtain ⟨b, hb, hi⟩ := eleven_all i
    have t1 := Finset.mem_sdiff.1 ((rS _).2 ⟨b, hb, rfl⟩)
    exact t1.2 (alone (hL (q a).2) t1.1 (Ym a j) (e ▸ tri_mem.2 ⟨i, hi, rfl⟩) ▸ (q a).2)
  obtain ⟨s, c, -, h1, h2, h3, h4⟩ := con15 (y := fun a j => x (Y a j)) ⟨ac, fun a => ⟨fun _ => hx.ne_zero _,
      fun j k jk => ((hT _ (qT a)).isClique (Ym a j) (Ym a k) (Yi _ _ _ _ (by simp [jk]))).2, fun i _ j => hx.not_parallel _ _ (XY _ a j)⟩,
    fun a b ab j k => hx.not_parallel _ _ (Yi a j b k (by simp [ab]))⟩
  obtain ⟨t, ht, no⟩ := unc ({v | ∃ i ∈ s, r (Fin.ofNat 18 i) = v} ∪ {v | ∃ a, Y a (c a) = v}) (by
    rintro v (⟨i, hi, rfl⟩ | ⟨a, rfl⟩) v' (⟨j, hj, rfl⟩ | ⟨b, rfl⟩) adj
    · exact h2 i hi j hj (fun e => adj.1 (by rw [e])) adj.2
    · exact h3 i hi b adj.2
    · exact h3 j hj a (by rw [real_inner_comm]; exact adj.2)
    · exact h4 a b (fun e => adj.1 (by rw [e])) adj.2)
  by_cases h0 : t ∈ L
  · obtain ⟨a, ha⟩ := q.surjective ⟨t, h0⟩
    have e : (q a).1 = t := by rw [ha]
    exact no _ (e ▸ Ym a (c a)) (Or.inr ⟨a, rfl⟩)
  · obtain ⟨b, hb, rfl⟩ := (rS t).1 (Finset.mem_sdiff.2 ⟨ht, h0⟩)
    have oi : ∀ i : Fin 18, Fin.ofNat 18 i.1 = i := fun i => Fin.ext (by simp only [Fin.val_ofNat]; omega)
    rcases h1 (b.1.1, b.2.1.1, b.2.2.1) (by rw [elevens_eq]; exact List.mem_map_of_mem hb) with h | h | h
    · exact no _ (tri_mem.2 ⟨b.1, by simp, rfl⟩) (Or.inl ⟨_, h, by rw [oi]⟩)
    · exact no _ (tri_mem.2 ⟨b.2.1, by simp, rfl⟩) (Or.inl ⟨_, h, by rw [oi]⟩)
    · exact no _ (tri_mem.2 ⟨b.2.2, by simp, rfl⟩) (Or.inl ⟨_, h, by rw [oi]⟩)

/-- **The theorem of 046e.** -/
theorem the_theorem : TheTheorem := by
  intro V _ x G T hx hT hF unc
  have hr := FlatBudget.rays_of hx
  have hT' : ∀ t ∈ T, (orthGraph x).IsNClique 3 t := fun t ht => ⟨fun v hv w hw n => ⟨n, hx.orth v w ((hT t ht).isClique hv hw n)⟩, (hT t ht).card_eq⟩
  have unc' : GraphUncolourable (orthGraph x) T := fun c hc => unc c fun v hv w hw a => hc v hv w hw ⟨a.ne, hx.orth v w a⟩
  obtain ⟨g1, g2, g3, g4⟩ := geometry_alone x T hr hT' hF
  refine ⟨fun n t => ?_, g1, fun n t => ?_⟩
  · rcases Nat.lt_or_ge T.card 16 with l | l
    · by_contra c
      exact fifteen hr hT' hF (by omega) n (by omega) unc'
    · exact g2 (by omega) l
  · rcases Nat.lt_or_ge T.card 15 with l | l
    · rcases Nat.lt_or_ge (T.biUnion id).card 29 with m | m
      · exact g4 (by omega) t
      · by_contra c
        exact FourLoose.the_theorem x T hr hT' hF (by omega) (by omega) (by omega) unc'
    · exact g3 n l

end DenseFifteen
