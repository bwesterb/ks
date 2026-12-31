import TwoExceptions.Interface

/-! # Every system gives a configuration (064c sections 1 and 2, 064e sections 1 and 2), at any order -/

open scoped InnerProductSpace
open TriangleRules OneCut OneFailure
open SevenPairs (reached subset_reached)

namespace TwoExceptions

open UnreachedComponent

variable {V : Type} {x : V → E} {S : Set V} {F : Fin 3 → V}

/-! ### Signs -/

theorem unit_of_neg {a b k : ℝ} {c : ℝ} (hk : 0 < k) (h : a * k = -(b * c)) (hb : b ≠ 0) (hc : c ≠ 0) :
    (if a < 0 then (-1 : ℤˣ) else 1) = -((if b < 0 then -1 else 1) * (if c < 0 then -1 else 1)) := by
  rcases lt_or_gt_of_ne hb with b1 | b1 <;> rcases lt_or_gt_of_ne hc with c1 | c1
  · have : a < 0 := by have := mul_pos_of_neg_of_neg b1 c1; by_contra hn; nlinarith
    simp [this, b1, c1]
  · have : ¬a < 0 := by have := mul_neg_of_neg_of_pos b1 c1; intro hn; nlinarith
    simp [this, b1, not_lt.2 c1.le]
  · have : ¬a < 0 := by have := mul_neg_of_pos_of_neg b1 c1; intro hn; nlinarith
    simp [this, c1, not_lt.2 b1.le]
  · have : a < 0 := by have := mul_pos b1 c1; by_contra hn; nlinarith
    simp [this, not_lt.2 b1.le, not_lt.2 c1.le]

/-- **The sign equations hold in space**: a system that contains a base, `S` with positive products. -/
theorem signs_fit (hx : IsKS x) (hb : ∀ i j, i ≠ j → (orthGraph x).Adj (F i) (F j)) (hpos : IslandField.Positive x S) : SignsFit (orthGraph x) S := by
  classical
  obtain ⟨ε, hε⟩ := hpos
  let δ : V → ℝ := fun v => if v ∈ S then ε v else 1
  have δ0 : ∀ v, δ v ≠ 0 := fun v => by
    by_cases h : v ∈ S
    · simp only [δ, h, if_true]
      intro e
      have := hε v h v h
      rw [e] at this; simp at this
    · simp [δ, h]
  have f0 : ∀ i, (x ∘ F) i ≠ 0 := fun i => hx.ne_zero _
  have fo : ∀ i j, i ≠ j → ⟪(x ∘ F) i, (x ∘ F) j⟫_ℝ = 0 := fun i j h => (hb i j h).2
  have he : ∀ i : Fin 3, (fun _ => (1 : ℝ)) i * (fun _ => (1 : ℝ)) i = 1 := fun _ => one_mul _
  let w : V → Fin 3 → ℝ := fun v => co (x ∘ F) (fun _ => 1) (δ v • x v)
  have dw : ∀ v u, Hand.dt (w v) (w u) = ⟪δ v • x v, δ u • x u⟫_ℝ := fun v u => dt_co f0 fo he _ _
  have o : ∀ {v u}, (orthGraph x).Adj v u → Hand.dt (w v) (w u) = 0 := fun {v u} a => by
    rw [dw, inner_smul_left, inner_smul_right, a.2]; simp
  have n0 : ∀ v, w v ≠ 0 := fun v => co_ne f0 fo he (smul_ne_zero (δ0 v) (hx.ne_zero v))
  have cr : ∀ {v u}, v ≠ u → Hand.crs (w v) (w u) ≠ 0 := fun {v u} n => by
    refine crs_co f0 fo he (smul_ne_zero (δ0 v) (hx.ne_zero v)) fun r e => ?_
    refine hx.not_parallel v u n ((δ u)⁻¹ * (r * δ v)) ?_
    rw [mul_smul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ (δ0 u), one_smul]
  have dn : ∀ {a b p}, (orthGraph x).Adj a b → (orthGraph x).Adj a p → b ≠ p → Signs.det (w a) (w b) (w p) ≠ 0 := fun h1 h2 n => Signs.det_ne (o h1) (o h2) (n0 _) (cr n)
  have ps : ∀ p, 0 < Hand.dt (w p) (w p) := fun p => Signs.dt_self (n0 p)
  refine ⟨fun p q => if Hand.dt (w p) (w q) < 0 then -1 else 1, fun a b p => if Signs.det (w a) (w b) (w p) < 0 then -1 else 1, fun p q => by simp only [Signs.dt_comm (w p)],
    fun p => if_neg (not_lt.2 (ps p).le), fun p hp q hq => if_neg (not_lt.2 ?_), fun a b p h1 h2 n => ?_, fun a b p _ _ _ => ?_, fun p a b q h1 h2 h3 n m => ?_⟩
  · rw [dw]; simp only [δ, hp, hq, if_true]; exact (hε p hp q hq).le
  · have d := dn h1 h2 n
    have e := Signs.det_swap (w a) (w b) (w p)
    simp only [e]
    rcases lt_or_gt_of_ne d with d | d
    · rw [if_neg (by linarith), if_pos d]; simp
    · rw [if_pos (by linarith), if_neg (by linarith)]
  · have : Signs.det (w b) (w p) (w a) = Signs.det (w a) (w b) (w p) := by unfold Signs.det Hand.dt Hand.crs; simp; ring
    simp only [this]
  · exact unit_of_neg (mul_pos (ps a) (ps b)) (Signs.path (o h2) (o h1.symm) (o h3)) (dn h2 h1.symm n.symm) (dn h2.symm h3 m.symm)

/-- **An island selection has positive products**: all rays of `S` at less than 45 degrees from a pole `p`. -/
theorem positive_of_island {p : E} (hp : ∀ v ∈ S, ⟪p, p⟫_ℝ * ⟪x v, x v⟫_ℝ < 2 * ⟪p, x v⟫_ℝ ^ 2) : IslandField.Positive x S := by
  refine ⟨fun v => ⟪p, x v⟫_ℝ, fun v hv w hw => ?_⟩
  rw [inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have h1 := hp v hv; have h2 := hp w hw
  set P := ⟪p, p⟫_ℝ with hP
  set s := ⟪p, x v⟫_ℝ with hs
  set t := ⟪p, x w⟫_ℝ with ht
  have P0 : 0 ≤ P := real_inner_self_nonneg
  have v0 : 0 ≤ ⟪x v, x v⟫_ℝ := real_inner_self_nonneg
  have w0 : 0 ≤ ⟪x w, x w⟫_ℝ := real_inner_self_nonneg
  have s0 : 0 < s ^ 2 := by nlinarith [mul_nonneg P0 v0]
  have t0 : 0 < t ^ 2 := by nlinarith [mul_nonneg P0 w0]
  have P1 : 0 < P := lt_of_le_of_ne P0 fun e => by
    have hp0 : p = 0 := inner_self_eq_zero.1 e.symm
    rw [hs, hp0, inner_zero_left] at s0; simp at s0
  have sv : ⟪x v, p⟫_ℝ = s := real_inner_comm _ _
  have sw : ⟪x w, p⟫_ℝ = t := real_inner_comm _ _
  have e1 : ⟪P • x v - s • p, P • x w - t • p⟫_ℝ = P * (P * ⟪x v, x w⟫_ℝ - s * t) := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, sv, ← ht, ← hP]; ring
  have e2 : ⟪P • x v - s • p, P • x v - s • p⟫_ℝ = P * (P * ⟪x v, x v⟫_ℝ - s ^ 2) := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, sv, ← hs, ← hP]; ring
  have e3 : ⟪P • x w - t • p, P • x w - t • p⟫_ℝ = P * (P * ⟪x w, x w⟫_ℝ - t ^ 2) := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, sw, ← ht, ← hP]; ring
  have cs := real_inner_mul_inner_self_le (P • x v - s • p) (P • x w - t • p)
  have n2 : 0 ≤ ⟪P • x v - s • p, P • x v - s • p⟫_ℝ := real_inner_self_nonneg
  have n3 : 0 ≤ ⟪P • x w - t • p, P • x w - t • p⟫_ℝ := real_inner_self_nonneg
  rw [e1, e2, e3] at cs
  rw [e2] at n2; rw [e3] at n3
  have a1 : 0 ≤ P * ⟪x v, x v⟫_ℝ - s ^ 2 := by by_contra hn; nlinarith
  have a2 : 0 ≤ P * ⟪x w, x w⟫_ℝ - t ^ 2 := by by_contra hn; nlinarith
  have c : (P * ⟪x v, x w⟫_ℝ - s * t) ^ 2 < (s * t) ^ 2 := by
    have k : (P * ⟪x v, x w⟫_ℝ - s * t) ^ 2 ≤ (P * ⟪x v, x v⟫_ℝ - s ^ 2) * (P * ⟪x w, x w⟫_ℝ - t ^ 2) := by
      have : 0 < P ^ 2 := by positivity
      nlinarith
    calc _ ≤ _ := k
      _ < s ^ 2 * t ^ 2 := by nlinarith
      _ = _ := by ring
  have d : 0 < P * ⟪x v, x w⟫_ℝ * (s * t) := by nlinarith [mul_nonneg P0 (sq_nonneg ⟪x v, x w⟫_ℝ), sq_nonneg (P * ⟪x v, x w⟫_ℝ)]
  have d' : 0 < P * (s * (t * ⟪x v, x w⟫_ℝ)) := by linarith [show P * ⟪x v, x w⟫_ℝ * (s * t) = P * (s * (t * ⟪x v, x w⟫_ℝ)) by ring]
  exact (pos_iff_pos_of_mul_pos d').1 P1

/-! ### Counting bases -/

theorem triangles_eq [Fintype V] : triangles (orthGraph x) = ↑(Cutting.bases x) := by
  ext t; rw [Finset.mem_coe, Cutting.mem_bases]; rfl

theorem triangles_card [Fintype V] : (triangles (orthGraph x)).ncard = (Cutting.bases x).card := by
  rw [triangles_eq, Set.ncard_coe_finset]

theorem mult_card [Fintype V] (v : V) : mult (orthGraph x) v = (Cutting.through x v).card := by
  classical
  rw [mult, ← Set.ncard_coe_finset]
  congr 1; ext t
  rw [Finset.mem_coe, Cutting.through, Finset.mem_filter, Cutting.mem_bases]; rfl

/-! ### The graph -/

section
variable [Fintype V] (hx : RayCritical x) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F)
include h o

omit h in
/-- `O` is connected. -/
theorem connected : ((orthGraph x).induce (outside x S)).Preconnected := by
  have hF : F 0 ∈ outside x S := o.axes 0
  have key : ∀ (a b : ↥Sᶜ), Relation.ReflTransGen ((orthGraph x).induce Sᶜ).Adj a b → ∀ ha : a.1 ∈ outside x S, ∃ hb : b.1 ∈ outside x S,
      ((orthGraph x).induce (outside x S)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := fun a b r ha => by
    induction r with
    | refl => exact ⟨ha, SimpleGraph.Reachable.refl _⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hb, r⟩ := ih
      have hc : c.1 ∈ outside x S := by
        have e := o.component 0
        have hb' : b.1 ∈ LinearRelations.component x S (F 0) := e ▸ hb
        obtain ⟨h1, h2, h3⟩ := hb'
        have : c.1 ∈ LinearRelations.component x S (F 0) := ⟨h1, c.2, h3.trans (SimpleGraph.Adj.reachable hbc)⟩
        show c.1 ∈ (reached x S)ᶜ; rw [e]; exact this
      exact ⟨hc, r.trans (SimpleGraph.Adj.reachable (show ((orthGraph x).induce (outside x S)).Adj ⟨b, hb⟩ ⟨c, hc⟩ from hbc))⟩
  have one : ∀ v (hv : v ∈ outside x S), ((orthGraph x).induce (outside x S)).Reachable ⟨F 0, hF⟩ ⟨v, hv⟩ := fun v hv => by
    have hv' : v ∈ LinearRelations.component x S (F 0) := o.component 0 ▸ hv
    obtain ⟨h1, h2, h3⟩ := hv'
    exact (key _ _ ((SimpleGraph.reachable_iff_reflTransGen _ _).1 h3) hF).2
  exact fun a b => (one a.1 a.2).symm.trans (one b.1 b.2)

include hx

theorem sides : Sides (orthGraph x) S (outside x S) F (mu x S) (blk x S) := by
  have rc : ∀ {v}, v ∉ outside x S → v ∈ reached x S := fun {v} hv => not_out.1 hv
  have ax := blk_covered hx.ks h o
  refine ⟨h, square_of_ks hx.ks, inBase_of_critical hx, third_neighbour hx, outer_of hx h o, connected o, fun v hv => ⟨(blk_spec o hv).1, not_out.2 (blk_in o hv), (blk_spec o hv).2,
    fun r hr a => nbr o hv (rc hr) a⟩, fun v hv => blk_mu hx.ks o hv, fun s hs => not_out.2 (subset_reached hs), fun i j hij e => ?_, fun i => ?_, fun r hr hno => ?_⟩
  · exact blocker_one (square_of_ks hx.ks) h (blk_spec o (o.axes i)).1 hij (blk_spec o (o.axes i)).2 (e ▸ (blk_spec o (o.axes j)).2)
  · obtain ⟨y, z, hy, hz, hb⟩ := ax i
    exact ⟨y, z, not_out.2 hy, not_out.2 hz, hb⟩
  · have key : ∀ {p q}, p ∈ outside x S → Base (orthGraph x) p r q → r ∈ S ∧ ∃ v ∈ outside x S, v ∉ Set.range F ∧ mu x S v ∉ Set.range F ∧ blk x S v = r := fun {p q} hp hb => by
      rcases base_through hx.ks h o hp hb with m | ⟨n, ⟨e, -⟩ | ⟨-, e⟩⟩
      · obtain ⟨-, ⟨i, hi⟩, -⟩ := base_is_F h m
        exact absurd (o.axes i) (hi ▸ fun k => k (rc hr))
      · have no : ∀ i, blk x S (F i) ≠ r := fun i k => by
          obtain ⟨y, z, hy, hz, hb⟩ := ax i
          exact hno y z (not_out.2 hy) (not_out.2 hz) (k ▸ hb)
        refine ⟨e ▸ (blk_spec o hp).1, p, hp, ?_, ?_, e.symm⟩
        · rintro ⟨i, rfl⟩; exact no i e.symm
        · rintro ⟨i, hi⟩; exact no i (by rw [hi, blk_mu hx.ks o hp]; exact e.symm)
      · exact absurd (mu_maps hx.ks o hp) (e ▸ hr)
    obtain ⟨p, q, hb⟩ := inBase_of_critical hx r
    by_cases hp : p ∈ outside x S
    · exact key hp ⟨hb.1.symm, hb.2.2, hb.2.1⟩
    by_cases hq : q ∈ outside x S
    · exact key hq ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩
    exact absurd hb (hno p q hp hq)

theorem blocked : Blocked (orthGraph x) (outside x S) F (mu x S) (blk x S) := by
  intro c hc T hT h0 ⟨i, hi⟩ hp
  by_contra hn
  push Not at hn
  have hc' : ColoursOn (orthGraph x) (reached x S) c := by rwa [outside, compl_compl] at hc
  refine glue hx.ks h o hc' hT hn h0 ⟨_, ⟨i, rfl⟩, hi⟩ fun v hv n => ?_
  by_cases k : blk x S v ∈ c
  · exact Or.inl k
  · exact Or.inr (hp v hv n k)

/-- **Every ray-critical system in which `S` does not reach everything (but reaches it with an axis) gives a configuration**: any number of rays and bases. -/
theorem config (hpos : IslandField.Positive x S) : Config (orthGraph x) S (outside x S) F (mu x S) (blk x S) := by
  classical
  have C := sides hx h o
  have B := blocked hx h o
  have h4 := four_selected hx.ks h
  refine ⟨⟨C, h4, ?_, fun v => ?_, C.lost B, C.active B, B⟩, signs_fit hx.ks h.base hpos⟩
  · obtain ⟨A, hA, hA', -⟩ := four_interiors hx.ks h
    have d : Disjoint S (A : Set V) := Set.disjoint_right.2 fun v hv => (hA' v hv).1
    have sub : S ∪ (A : Set V) ⊆ (outside x S)ᶜ := by
      rw [outside, compl_compl]
      exact Set.union_subset subset_reached fun v hv => (hA' v hv).2.2
    have := Set.ncard_le_ncard sub (Set.toFinite _)
    rw [Set.ncard_union_eq d (Set.toFinite _) (Set.toFinite _), Set.ncard_coe_finset] at this
    omega
  · rw [mult_card, triangles_card]; exact NineRequired.through_le hx.ks v

/-- **Each ray of `S` can be selected** (027c), when `R ∪ F` contains at most eight bases; with 056bm also at nine bases and at most nineteen rays reached. -/
theorem selectable (hB : (inside x (reached x S ∪ Set.range F)).card ≤ 8 ∨
    (NineTransfer.ExternalNine ∧ (inside x (reached x S ∪ Set.range F)).card ≤ 9 ∧ (reached x S).ncard ≤ 19)) :
    Selectable (orthGraph x) S (outside x S) F (blk x S) := by
  classical
  intro s hs
  have hY : s ∈ reached x S ∪ Set.range F := Or.inl (subset_reached hs)
  have hc : ∃ c, ColoursOn (orthGraph x) (reached x S ∪ Set.range F) c ∧ s ∈ c := by
    have ml := Finset.card_filter_le (inside x (reached x S ∪ Set.range F)) fun t => s ∉ t
    rcases hB with h8 | ⟨H, h9, hr⟩
    · exact one_of_eight hx.ks hY (ml.trans h8)
    · exact one_of_nine hx.ks H hY (ml.trans h9) (by rw [side_card h o]; omega)
  obtain ⟨c, hc, hsc⟩ := hc
  have e : (outside x S)ᶜ = reached x S := by rw [outside, compl_compl]
  refine ⟨c ∩ reached x S, e.symm ▸ hc.mono Set.subset_union_left, ⟨hsc, subset_reached hs⟩, ?_⟩
  have hF : ∀ i, F i ∈ reached x S ∪ Set.range F := fun i => Or.inr ⟨i, rfl⟩
  have key : ∀ i, F i ∈ c → ∃ i, blk x S (F i) ∉ c ∩ reached x S := fun i hi => ⟨i, fun k => hc.indep _ hi _ k.1 (blk_spec o (o.axes i)).2⟩
  rcases hc.meets _ (hF 0) _ (hF 1) _ (hF 2) ⟨h.base 0 1 (by decide), h.base 0 2 (by decide), h.base 1 2 (by decide)⟩ with k | k | k
  exacts [key _ k, key _ k, key _ k]

end

end TwoExceptions
