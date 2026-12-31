import UnreachedComponent.Costs
import UnreachedComponent.Exclude

/-!
# How many rays can one selection fail to reconstruct?  (math-model 064c)

* **`component_sizes`**: the theorem.  * `recovers_all`: the corollary for at most 13 bases.
* `below_ten`: any number of bases, no condition on signs.  * `without_signs`: at most 14 bases, no condition on signs.
The enumeration of section 3 is `exhaust` (`Combine.lean`), section 4 is `Hand.lean`.  No search over graphs is a hypothesis; `Searches` lists results of other texts.
-/

open scoped InnerProductSpace
open TriangleRules OneCut OneFailure
open SevenPairs (reached subset_reached)
open CubicArrows (cover)

namespace UnreachedComponent

variable {V : Type} {x : V → E}

/-! ### The patterns -/

section
variable {G : SimpleGraph V} {O A : Set V} {μ : V → V} {c : Cfg} {φ : ℕ → V}

theorem Lab.bij (L : Lab c O A μ φ) (H : Outer G O A μ) (h3 : 2 < c.m) : Set.BijOn φ {i | i < c.m} O ∧ φ '' {i | i < 3} = A := by
  refine ⟨⟨fun i hi => L.mem i hi, fun i hi j hj e => L.inj i hi j hj e, fun v hv => L.surj v hv⟩, ?_⟩
  ext v
  constructor
  · rintro ⟨i, hi, rfl⟩; exact (L.axis i (lt_of_lt_of_le hi h3)).2 hi
  · intro hv
    obtain ⟨i, hi, rfl⟩ := L.surj v (H.axes hv)
    exact ⟨i, (L.axis i hi).1 hv, rfl⟩

theorem Lab.occurs (L : Lab c O A μ φ) (H : Outer G O A μ) (h3 : 2 < c.m) {p : List ℕ} (hp : ∀ e ∈ p, e / 16 < c.m ∧ e % 16 < c.m ∧ G.Adj (φ (e / 16)) (φ (e % 16))) {K : List (ℕ × ℕ)}
    (hK : ∀ e ∈ K, 16 * e.1 + e.2 ∈ p ∧ e.2 < 16) : Occurs G O A c.m K := by
  refine ⟨φ, (L.bij H h3).1, (L.bij H h3).2, fun e he => ?_⟩
  obtain ⟨h1, h2⟩ := hK e he
  have := (hp _ h1).2.2
  rwa [show (16 * e.1 + e.2) / 16 = e.1 by omega, show (16 * e.1 + e.2) % 16 = e.2 by omega] at this

/-- The pentagon as a node of the checker. -/
def node7 : Node := ⟨1 + 256 * (2 + 256 * (18 + 256 * (4 + 256 * (52 + 256 * (53 + 256 * (6 + 256 * 86)))))), 0, 0, 0, 0, 0⟩

/-- **Seven vertices**: exactly `A` with a pentagon at one axis; the other two axes are available. -/
theorem seven (T0 : Tests G O A μ) (h7 : O.ncard = 7) (h : Found C20.cfg G O A μ) : Exactly G O A 7 pentagon ∧ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ¬Shut G O μ a ∧ ¬Shut G O μ b := by
  obtain ⟨φ, L, p, hp, he⟩ := h
  have H := T0.outer
  have HH : Hyp C20.cfg G O A μ := hyp_of T0 (by decide) (by decide) (fun _ _ a ha => absurd ha (by simp [C20.cfg])) (fun _ _ v hv => absurd hv (by simp [C20.cfg])) (fun _ => by omega) (fun h => absurd h (by decide))
  obtain ⟨h16, h3, h0⟩ := okCfg_sound C20.ok HH L
  simp only [C20.cfg, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hM : Holds C20.cfg G φ (mask C20.cfg node7) := holds_mask h16 h0 fun e h => he e (hp ▸ (show ∀ e ∈ eds node7, e ∈ [1, 2, 18, 4, 52, 53, 6, 86] by decide +kernel) e h)
  have ap : ∀ i < 7, ∀ j < 7, apart C20.cfg (mask C20.cfg node7) i j = true → ¬G.Adj (φ i) (φ j) := fun i hi j hj h => apart_sound h16 HH L hM hi hj h
  have no : ∀ a T, tok C20.cfg (axc a) T = true → (prs (members C20.cfg T)).all (fun q => apart C20.cfg (mask C20.cfg node7) q.1 q.2) = true → ¬Shut G O μ (φ a) := fun a T h1 h2 hs => by
    obtain ⟨q, hq, k⟩ := tok_joined HH L h1 (fail_shut hs) h3
    rw [List.all_eq_true] at h2
    exact ap _ (mem_members.1 (prs_sub hq).1).1 _ (mem_members.1 (prs_sub hq).2).1 (h2 q hq) k
  refine ⟨⟨φ, (L.bij H h3).1, (L.bij H h3).2, fun i hi j hj => ?_⟩, φ 1, (L.axis 1 (by decide)).2 (by norm_num), φ 2, (L.axis 2 (by decide)).2 (by norm_num),
    fun e => absurd (L.inj 1 (by decide) 2 (by decide) e) (by norm_num), no 1 (2 + 8 + 64) (by decide +kernel) (by decide +kernel), no 2 (4 + 8 + 64) (by decide +kernel) (by decide +kernel)⟩
  have t1 : ∀ i < 7, ∀ j < 7, ((i, j) ∈ pentagon ∨ (j, i) ∈ pentagon) → has (mask C20.cfg node7) i j = true := by decide +kernel
  have t2 : ∀ i < 7, ∀ j < 7, ((i, j) ∈ pentagon ∨ (j, i) ∈ pentagon) ∨ i = j ∨ apart C20.cfg (mask C20.cfg node7) i j = true := by decide +kernel
  refine ⟨fun k => ?_, fun k => (hM i j (by omega) (t1 i hi j hj k)).2.2⟩
  rcases t2 i hi j hj with h | rfl | h
  exacts [h, absurd rfl k.ne, absurd k (ap i hi j hj h)]

end

/-! ### Forcing a one: the number of bases -/

section
variable [Fintype V] (hx : IsKS x) {Y : Set V} {u y z : V}
include hx

/-- Bases of `Y` that force `u` to one, `u` in one of them: ten at least, and ten need 24 rays. -/
theorem forced_bases (hy : u ∈ Y ∧ y ∈ Y ∧ z ∈ Y) (hb : Base (orthGraph x) u y z) (hf : ForcesOne (orthGraph x) Y u) (H : ForcedCosts.TenRays) (h23 : Y.ncard ≤ 23) :
    11 ≤ (inside x Y).card := by
  classical
  by_contra hlt
  by_cases h9 : (inside x Y).card ≤ 9
  · have := missing_lt hy.2.1 hy.1 hy.2.2 (Base.rot hb)
    obtain ⟨c, hc, h1⟩ := one_of_eight hx hy.2.1 (by omega)
    exact hc.indep _ (hf c hc) _ h1 hb.1
  have cY : cover (inside x Y) ⊆ Y := fun v ⟨t, ht, k⟩ => (mem_inside.1 ht).2 v k
  have := H V x (inside x Y) u ⟨rays_of hx, fun t ht => (mem_inside.1 ht).1, fun t ht k => mem_inside.2 ⟨ht, fun a ha => cY (k a ha)⟩⟩ (by omega) fun c hc =>
    (hf _ (restrict hc.indep hc.meets)).1
  have := Set.ncard_le_ncard cY (Set.toFinite _)
  omega

end

/-! ### The theorems -/

/-- **Case `m = 3`**: only `F` is missing; each axis has just three neighbours, and its blocker is forced to one by the other rays; the three blockers are different. -/
def OnlyF (x : V → E) (S : Set V) (F : Fin 3 → V) : Prop :=
  outside x S = Set.range F ∧ ∃ u : Fin 3 → V, Function.Injective u ∧
    ∀ i, u i ∈ S ∧ {w | (orthGraph x).Adj (F i) w} = insert (u i) {w | ∃ j, j ≠ i ∧ F j = w} ∧ ForcesOne (orthGraph x) (reached x S) (u i)

/-- **Case `m = 7`**: `F` with a pentagon at one axis; 30 rays; `R` has 23 rays and forces two of them to one; `T - 3` bases of `R`, at least eleven. -/
def Seven [Fintype V] (x : V → E) (S : Set V) (F : Fin 3 → V) : Prop :=
  (outside x S).ncard = 7 ∧ Fintype.card V = 30 ∧ (reached x S).ncard = 23 ∧ Exactly (orthGraph x) (outside x S) (Set.range F) 7 pentagon ∧
    11 ≤ (inside x (reached x S)).card ∧ (inside x (reached x S)).card + 3 ≤ (Cutting.bases x).card ∧
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ForcesOne (orthGraph x) (reached x S) u ∧ ForcesOne (orthGraph x) (reached x S) v

section
variable [Fintype V] {S : Set V} {F : Fin 3 → V} (H : Searches) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) (h : IsOneFailure (orthGraph x) S F)

include hx h in
theorem onlyF (o : Obstacle x S F) (h3 : (outside x S).ncard = 3) : OnlyF x S F := by
  have hO : outside x S = Set.range F := (Set.eq_of_subset_of_ncard_le (axes_out o) (by rw [h3, axes_card h]) (Set.toFinite _)).symm
  refine ⟨hO, fun i => blk x S (F i), fun i j e => ?_, fun i => ⟨(blk_spec o (o.axes i)).1, ?_, ?_⟩⟩
  · by_contra hij
    simp only at e
    exact blocker_one (square_of_ks hx.ks) h (blk_spec o (o.axes i)).1 hij (blk_spec o (o.axes i)).2 (e ▸ (blk_spec o (o.axes j)).2)
  · ext w
    constructor
    · intro a
      by_cases hw : w ∈ outside x S
      · rw [hO] at hw
        obtain ⟨j, rfl⟩ := hw
        exact Or.inr ⟨j, fun e => (show (orthGraph x).Adj (F i) (F j) from a).ne (by rw [e]), rfl⟩
      · exact Or.inl (nbr o (o.axes i) (not_out.1 hw) a)
    · rintro (rfl | ⟨j, hj, rfl⟩)
      exacts [(blk_spec o (o.axes i)).2, h.base i j hj.symm]
  · refine forces_of_available hx.ks h o ⟨i, rfl⟩ fun hs => ?_
    obtain ⟨v, hv, n, -⟩ := hs {F i} (by rintro _ rfl; exact o.axes i) (by rintro _ rfl _ rfl; exact (orthGraph x).loopless.irrefl _) rfl
    exact n (mu_axis hx.ks h o (hO ▸ hv) (hO ▸ mu_maps hx.ks o hv))

include H hx hn h in
theorem seven_case (o : Obstacle x S F) (h7 : (outside x S).ncard = 7) (T0 : Tests (orthGraph x) (outside x S) (Set.range F) (mu x S))
    (hf : Found C20.cfg (orthGraph x) (outside x S) (Set.range F) (mu x S)) : Seven x S F := by
  classical
  have out := outer_of hx h o
  obtain ⟨ex, a, ha, b, hb, hab, na, nb⟩ := seven T0 h7 hf
  have fa := forces_of_available hx.ks h o ha na
  have fb := forces_of_available hx.ks h o hb nb
  have sp := split (x := x) (S := S)
  have r23 := forced_card hx.ks H.one (blk_in o (axes_out o ha)) fa
  have b11 : 11 ≤ (inside x (reached x S)).card := by
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨y, z, hy, hz, hB⟩ := blk_covered hx.ks h o i
    exact forced_bases hx.ks ⟨blk_in o (o.axes i), hy, hz⟩ hB fa H.ten (by omega)
  have mt : 4 ≤ {v | v ∈ outside x S ∧ mu x S v ≠ v}.ncard := by
    have : (outside x S).ncard ≤ {v | v ∈ outside x S ∧ mu x S v ≠ v}.ncard + 3 := by
      rw [← axes_card h]
      refine (Set.ncard_le_ncard (fun v hv => ?_) (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      by_cases k : v ∈ Set.range F
      · exact Or.inr k
      · exact Or.inl ⟨hv, out.mate v hv k⟩
    omega
  have hF : (inside x (reached x S)).card < (inside x (reached x S ∪ Set.range F)).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun t ht => mem_inside.2 ⟨(mem_inside.1 ht).1, fun a ha => Or.inl ((mem_inside.1 ht).2 a ha)⟩)|>.2
      ⟨{F 0, F 1, F 2}, mem_inside.2 ⟨base_iff.2 ⟨_, _, _, ⟨h.base 0 1 (by decide), h.base 0 2 (by decide), h.base 1 2 (by decide)⟩, rfl⟩, ?_⟩, fun k => o.axes 0 ((mem_inside.1 k).2 _ (by simp))⟩)
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact Or.inr ⟨_, rfl⟩
  have hB := side_bases hx h o
  refine ⟨h7, by omega, by omega, ex, b11, by omega, _, (blk_spec o (axes_out o ha)).1, _, (blk_spec o (axes_out o hb)).1, fun e => ?_, fa, fb⟩
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  exact blocker_one (square_of_ks hx.ks) h (blk_spec o (o.axes i)).1 (fun k => hab (congrArg F k)) (blk_spec o (o.axes i)).2 (e ▸ (blk_spec o (o.axes j)).2)

include H hx hn h

theorem obstacle_of : outside x S = ∅ ∨ Obstacle x S F :=
  (alone_or_obstacle H.zeroRule H.placement H.eight H.nine hx hn h).imp_left fun e => by unfold outside; rw [e, Set.compl_univ]

/-- **Below ten, at any number of bases and without a condition on signs: only `m = 0, 3, 7`**; and seven needs 30 rays and 14 bases. -/
theorem below_ten : outside x S = ∅ ∨ OnlyF x S F ∨ (Seven x S F ∧ 14 ≤ (Cutting.bases x).card) ∨ 10 ≤ (outside x S).ncard := by
  rcases obstacle_of H hx hn h with e | o
  · exact Or.inl e
  by_cases h10 : 10 ≤ (outside x S).ncard
  · exact Or.inr (Or.inr (Or.inr h10))
  have T0 := tests H.one hn hx h o fun k => absurd k h10
  rcases exhaust T0 (by omega) with k | ⟨k, k'⟩ | k | k | k
  · exact Or.inr (Or.inl (onlyF hx h o k))
  · have s := seven_case H hx hn h o k T0 k'
    exact Or.inr (Or.inr (Or.inl ⟨s, by have := s.2.2.2.2; omega⟩))
  all_goals omega

/-- **At most fourteen bases, without a condition on signs**: four graphs with ten, eleven and twelve vertices remain. -/
theorem without_signs (hT : (Cutting.bases x).card ≤ 14) : outside x S = ∅ ∨ OnlyF x S F ∨ (Seven x S F ∧ (Cutting.bases x).card = 14) ∨
    Occurs (orthGraph x) (outside x S) (Set.range F) 10 graph10 ∨ Occurs (orthGraph x) (outside x S) (Set.range F) 11 graph11 ∨
    Occurs (orthGraph x) (outside x S) (Set.range F) 12 graph12 ∨ Occurs (orthGraph x) (outside x S) (Set.range F) 12 graph12' ∨ 13 ≤ (outside x S).ncard := by
  rcases obstacle_of H hx hn h with e | o
  · exact Or.inl e
  by_cases h13 : 13 ≤ (outside x S).ncard
  · tauto
  have out := outer_of hx h o
  have T0 := tests H.one hn hx h o fun _ => ⟨hT, H.external, H.zero⟩
  rcases exhaust T0 (by omega) with k | ⟨k, k'⟩ | ⟨-, φ, L, p, hp, he⟩ | ⟨-, φ, L, p, hp, he⟩ | ⟨-, k | ⟨φ, L, p, hp, he⟩⟩
  · exact Or.inr (Or.inl (onlyF hx h o k))
  · have s := seven_case H hx hn h o k T0 k'
    exact Or.inr (Or.inr (Or.inl ⟨s, by have := s.2.2.2.2; omega⟩))
  · have := L.occurs out (by decide) he (K := graph10) (by simp only [C41.cfg, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; decide)
    exact Or.inr (Or.inr (Or.inr (Or.inl this)))
  · have := L.occurs out (by decide) he (K := graph11) (by simp only [C40.cfg, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl this))))
  · exact absurd k (no51 hx.ks h o)
  · simp only [C63.cfg, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (L.occurs out (by decide) he (K := graph12) (by decide)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (L.occurs out (by decide) he (K := graph12') (by decide))))))))

/-- **The theorem.**  A ray-critical system of at most thirty rays and at most fourteen bases; `S` independent, meeting every base but `F`, orientable with positive products.  Then everything is
reached; or all but `F` (with three forced ones); or the seven-ray case, at 30 rays and 14 bases; or at least thirteen rays are not reached. -/
theorem component_sizes (hT : (Cutting.bases x).card ≤ 14) (hpos : IslandField.Positive x S) :
    outside x S = ∅ ∨ OnlyF x S F ∨ (Seven x S F ∧ (Cutting.bases x).card = 14) ∨ (13 ≤ (outside x S).ncard ∧ (reached x S).ncard ≤ 17) := by
  rcases obstacle_of H hx hn h with e | o
  · exact Or.inl e
  by_cases h13 : 13 ≤ (outside x S).ncard
  · have := split (x := x) (S := S)
    exact Or.inr (Or.inr (Or.inr ⟨h13, by omega⟩))
  have T0 := tests H.one hn hx h o fun _ => ⟨hT, H.external, H.zero⟩
  rcases exhaust T0 (by omega) with k | ⟨k, k'⟩ | ⟨-, k⟩ | ⟨-, k⟩ | ⟨-, k | k⟩
  · exact Or.inr (Or.inl (onlyF hx h o k))
  · have s := seven_case H hx hn h o k T0 k'
    exact Or.inr (Or.inr (Or.inl ⟨s, by have := s.2.2.2.2; omega⟩))
  · exact absurd k (no41 hx.ks h o hpos)
  · exact absurd k (no40 hx.ks h o hpos)
  · exact absurd k (no51 hx.ks h o)
  · exact absurd k (no63 hx.ks h o hpos)

/-- **The corollary**: at most 13 bases (in the text 12 or 13): eighteen recovered rays give everything except possibly `F`. -/
theorem recovers_all (hT : (Cutting.bases x).card ≤ 13) (hpos : IslandField.Positive x S) (h18 : 18 ≤ (reached x S).ncard) :
    reached x S = Set.univ ∨ reached x S = (Set.range F)ᶜ := by
  rcases component_sizes H hx hn h (by omega) hpos with e | e | e | e
  · exact Or.inl (Set.compl_empty_iff.1 e)
  · exact Or.inr (by rw [← e.1, outside, compl_compl])
  · omega
  · omega

/-- The sizes alone. -/
theorem sizes (hT : (Cutting.bases x).card ≤ 14) (hpos : IslandField.Positive x S) :
    (outside x S).ncard = 0 ∨ (outside x S).ncard = 3 ∨ ((outside x S).ncard = 7 ∧ Fintype.card V = 30 ∧ (Cutting.bases x).card = 14) ∨ 13 ≤ (outside x S).ncard := by
  rcases component_sizes H hx hn h hT hpos with e | e | e | e
  · exact Or.inl (by rw [e]; exact Set.ncard_empty _)
  · exact Or.inr (Or.inl (by rw [e.1]; exact axes_card h))
  · exact Or.inr (Or.inr (Or.inl ⟨e.1.1, e.1.2.1, e.2⟩))
  · exact Or.inr (Or.inr (Or.inr e.1))

end

end UnreachedComponent
