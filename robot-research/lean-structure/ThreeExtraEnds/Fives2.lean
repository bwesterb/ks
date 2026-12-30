import ThreeExtraEnds.Fives

/-!
# `h` and `g` in different parts of five bases, `p` and `q` in single bases; `Loose.split_fives`

The row lemmas are written by gen_fives2.py: the points are the rays of the three single bases and the five rays of the two bases through
`h` and through `g`; the choice takes a boundary ray of a base through `h`, one of a base through `g`, and a ray of each single base.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Classical
open SharedDegree TwoExtraEnds
open NoFourfold (NoSquare)

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g p q : V}
variable {P : Finset (Finset (Finset V))} {F J : Finset (Finset V)}

/-- Five lists in disjoint sets. -/
theorem nodup5 {l₁ l₂ l₃ l₄ l₅ : List V} (n1 : l₁.Nodup) (n2 : l₂.Nodup) (n3 : l₃.Nodup) (n4 : l₄.Nodup) (n5 : l₅.Nodup)
    (h12 : ∀ v ∈ l₁, v ∉ l₂) (h13 : ∀ v ∈ l₁, v ∉ l₃) (h14 : ∀ v ∈ l₁, v ∉ l₄) (h15 : ∀ v ∈ l₁, v ∉ l₅) (h23 : ∀ v ∈ l₂, v ∉ l₃)
    (h24 : ∀ v ∈ l₂, v ∉ l₄) (h25 : ∀ v ∈ l₂, v ∉ l₅) (h34 : ∀ v ∈ l₃, v ∉ l₄) (h35 : ∀ v ∈ l₃, v ∉ l₅) (h45 : ∀ v ∈ l₄, v ∉ l₅) :
    (l₁ ++ (l₂ ++ (l₃ ++ (l₄ ++ l₅)))).Nodup := by
  have k : ∀ {l l' : List V}, l.Nodup → l'.Nodup → (∀ v ∈ l, v ∉ l') → (l ++ l').Nodup := fun a b c => List.nodup_append.2 ⟨a, b, fun x hx y hy e => c x hx (e ▸ hy)⟩
  refine k n1 (k n2 (k n3 (k n4 n5 h45) fun v hv h => ?_) fun v hv h => ?_) fun v hv h => ?_
  · rcases List.mem_append.1 h with h | h; exacts [h34 v hv h, h35 v hv h]
  · rcases List.mem_append.1 h with h | h
    · exact h23 v hv h
    · rcases List.mem_append.1 h with h | h; exacts [h24 v hv h, h25 v hv h]
  · rcases List.mem_append.1 h with h | h
    · exact h12 v hv h
    · rcases List.mem_append.1 h with h | h
      · exact h13 v hv h
      · rcases List.mem_append.1 h with h | h; exacts [h14 v hv h, h15 v hv h]

namespace Loose
variable (L : Loose G T h g p q P F J)
include L

theorem bd5 {D : Finset (Finset V)} (hD : D ∈ P) (h5 : D.card = 5) : (bd D).card = 5 := by have := L.table hD; omega

/-- Different parts have no ray in common. -/
theorem apart_ray {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (n : D ≠ D') {v : V} (h1 : v ∈ D.biUnion id) (h2 : v ∈ D'.biUnion id) : False := by
  obtain ⟨A, hA, a⟩ := mem_biU.1 h1
  obtain ⟨B, hB, b⟩ := mem_biU.1 h2
  exact n (L.two.disj L.strict hD hD' hA hB a b)

omit L in
theorem bd_biU {D : Finset (Finset V)} {v : V} (hv : v ∈ bd D) : v ∈ D.biUnion id := mem_biU.2 (mem_bd.1 hv).1

section Split
variable (n : F ≠ J) (hF5 : F.card = 5 ∧ (bd F).card = 5) (hJ5 : J.card = 5 ∧ (bd J).card = 5)
include n

theorem nodup19 {K₁ K₂ K₃ : Finset (Finset V)} (m1 : K₁ ∈ (P.erase F).erase J) (m2 : K₂ ∈ (P.erase F).erase J) (m3 : K₃ ∈ (P.erase F).erase J)
    (n12 : K₁ ≠ K₂) (n13 : K₁ ≠ K₃) (n23 : K₂ ≠ K₃) {l₁ l₂ l₃ l₄ l₅ : List V} (ha : ∀ v ∈ l₁, v ∈ bd K₁) (hb : ∀ v ∈ l₂, v ∈ bd K₂) (hd : ∀ v ∈ l₃, v ∈ bd K₃)
    (na : l₁.Nodup) (nb : l₂.Nodup) (nd : l₃.Nodup) (nF : l₄.Nodup) (hF : ∀ v ∈ l₄, v ∈ F.biUnion id) (nJ : l₅.Nodup) (hJ : ∀ v ∈ l₅, v ∈ J.biUnion id) :
    (l₁ ++ (l₂ ++ (l₃ ++ (l₄ ++ l₅)))).Nodup := by
  obtain ⟨p1, p2, p3⟩ := mem_O.1 m1
  obtain ⟨q1, q2, q3⟩ := mem_O.1 m2
  obtain ⟨r1, r2, r3⟩ := mem_O.1 m3
  exact nodup5 na nb nd nF nJ (fun v a b => L.apart_ray p1 q1 n12 (bd_biU (ha v a)) (bd_biU (hb v b)))
    (fun v a b => L.apart_ray p1 r1 n13 (bd_biU (ha v a)) (bd_biU (hd v b))) (fun v a b => L.apart_ray p1 L.hF p2 (bd_biU (ha v a)) (hF v b))
    (fun v a b => L.apart_ray p1 L.hJ p3 (bd_biU (ha v a)) (hJ v b)) (fun v a b => L.apart_ray q1 r1 n23 (bd_biU (hb v a)) (bd_biU (hd v b)))
    (fun v a b => L.apart_ray q1 L.hF q2 (bd_biU (hb v a)) (hF v b)) (fun v a b => L.apart_ray q1 L.hJ q3 (bd_biU (hb v a)) (hJ v b))
    (fun v a b => L.apart_ray r1 L.hF r2 (bd_biU (hd v a)) (hF v b)) (fun v a b => L.apart_ray r1 L.hJ r3 (bd_biU (hd v a)) (hJ v b))
    (fun v a b => L.apart_ray L.hF L.hJ n (hF v a) (hJ v b))

/-- From the choice to a colouring. -/
theorem finE {K₁ K₂ K₃ : Finset (Finset V)} (hall : ∀ D ∈ (P.erase F).erase J, D = K₁ ∨ D = K₂ ∨ D = K₃)
    {a₁ a₂ a₃ b₁ b₂ b₃ d₁ d₂ d₃ a b x y a' b' x' y' : V} (ha : ∀ v ∈ [a₁, a₂, a₃], v ∈ bd K₁) (hb : ∀ v ∈ [b₁, b₂, b₃], v ∈ bd K₂) (hd : ∀ v ∈ [d₁, d₂, d₃], v ∈ bd K₃)
    (sa : Two.Safe h F a) (sb : Two.Safe h F b) (sa' : Two.Safe g J a') (sb' : Two.Safe g J b') {c : Set V} (hc : Ind G c)
    (h1 : ∃ i, 0 ≤ i ∧ i < 3 ∧ ([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, a', b', g, x', y'] : List V).getD i h ∈ c)
    (h2 : ∃ i, 3 ≤ i ∧ i < 6 ∧ ([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, a', b', g, x', y'] : List V).getD i h ∈ c)
    (h3 : ∃ i, 6 ≤ i ∧ i < 9 ∧ ([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, a', b', g, x', y'] : List V).getD i h ∈ c)
    (h4 : ∃ i, 9 ≤ i ∧ i < 11 ∧ ([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, a', b', g, x', y'] : List V).getD i h ∈ c)
    (h5 : ∃ i, 14 ≤ i ∧ i < 16 ∧ ([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, a', b', g, x', y'] : List V).getD i h ∈ c) : False := by
  have hu : ∃ u ∈ c, Two.Safe h F u := by
    obtain ⟨i, i1, i2, i3⟩ := h4
    interval_cases i
    exacts [⟨a, i3, sa⟩, ⟨b, i3, sb⟩]
  have hv : ∃ u ∈ c, Two.Safe g J u := by
    obtain ⟨i, i1, i2, i3⟩ := h5
    interval_cases i
    exacts [⟨a', i3, sa'⟩, ⟨b', i3, sb'⟩]
  obtain ⟨u, u1, u2⟩ := hu
  obtain ⟨v, v1, v2⟩ := hv
  refine L.finR hc ⟨u, u1, L.okF n u2.1 fun _ => u2⟩ ⟨v, v1, ?_⟩ fun D hD n1 n2 => ?_
  · have := L.swap.okF (c := c) n.symm v2.1 fun _ => v2
    unfold Ok at this ⊢; simpa only [and_comm] using this
  · rcases hall D (mem_O.2 ⟨hD, n1, n2⟩) with rfl | rfl | rfl
    · obtain ⟨i, i1, i2, i3⟩ := h1
      interval_cases i
      exacts [⟨a₁, ha _ (by simp), i3⟩, ⟨a₂, ha _ (by simp), i3⟩, ⟨a₃, ha _ (by simp), i3⟩]
    · obtain ⟨i, i1, i2, i3⟩ := h2
      interval_cases i
      exacts [⟨b₁, hb _ (by simp), i3⟩, ⟨b₂, hb _ (by simp), i3⟩, ⟨b₃, hb _ (by simp), i3⟩]
    · obtain ⟨i, i1, i2, i3⟩ := h3
      interval_cases i
      exacts [⟨d₁, hd _ (by simp), i3⟩, ⟨d₂, hd _ (by simp), i3⟩, ⟨d₃, hd _ (by simp), i3⟩]

include hF5 hJ5

/-- The row `RowE0`. -/
theorem split_RowE0 {K₁ K₂ K₃ : Finset (Finset V)} (m1 : K₁ ∈ (P.erase F).erase J) (m2 : K₂ ∈ (P.erase F).erase J) (m3 : K₃ ∈ (P.erase F).erase J)
    (n12 : K₁ ≠ K₂) (n13 : K₁ ≠ K₃) (n23 : K₂ ≠ K₃) (hall : ∀ D ∈ (P.erase F).erase J, D = K₁ ∨ D = K₂ ∨ D = K₃)
    {a₂ a₃ b₁ b₂ b₃ d₁ d₂ d₃ : V} (ha : ∀ v ∈ [p, a₂, a₃], v ∈ bd K₁) (hb : ∀ v ∈ [b₁, b₂, b₃], v ∈ bd K₂) (hd : ∀ v ∈ [d₁, d₂, d₃], v ∈ bd K₃)
    (na : [p, a₂, a₃].Nodup) (nb : [b₁, b₂, b₃].Nodup) (nd : [d₁, d₂, d₃].Nodup) (a12 : G.Adj p a₂) (a13 : G.Adj p a₃) (a23 : G.Adj a₂ a₃)
    (b12 : G.Adj b₁ b₂) (b13 : G.Adj b₁ b₃) (b23 : G.Adj b₂ b₃) (d12 : G.Adj d₁ d₂) (d13 : G.Adj d₁ d₃) (d23 : G.Adj d₂ d₃) (hpq : q = p) : False := by
  obtain ⟨a, b, x, y, nF, hF, sa, sb, e1, e2, e3, e4, e5, e6⟩ := L.two.ends L.strict L.hF hF5 L.inh
  obtain ⟨a', b', x', y', nJ, hJ, sa', sb', f1, f2, f3, f4, f5, f6⟩ := L.two.swap.ends L.strict L.hJ hJ5 L.ing
  have nd' := L.nodup19 n m1 m2 m3 n12 n13 n23 ha hb hd na nb nd nF hF nJ hJ
  obtain ⟨c, c1, -, c3⟩ := Rows.use L.square (fun g => Rows.RowE0.choice) (fun i => ([p, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, a', b', g, x', y'] : List V).getD i h)
    (inj_of_nodup nd' h) (fun c hc => by
      simp only [Rows.RowE0.shape, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [
        ⟨by decide, by decide, a12⟩, ⟨by decide, by decide, a13⟩, ⟨by decide, by decide, a23⟩, ⟨by decide, by decide, b12⟩,
        ⟨by decide, by decide, b13⟩, ⟨by decide, by decide, b23⟩, ⟨by decide, by decide, d12⟩, ⟨by decide, by decide, d13⟩,
        ⟨by decide, by decide, d23⟩, ⟨by decide, by decide, e1⟩, ⟨by decide, by decide, e2⟩, ⟨by decide, by decide, e3⟩,
        ⟨by decide, by decide, e4⟩, ⟨by decide, by decide, e5⟩, ⟨by decide, by decide, e6⟩, ⟨by decide, by decide, f1⟩,
        ⟨by decide, by decide, f2⟩, ⟨by decide, by decide, f3⟩, ⟨by decide, by decide, f4⟩, ⟨by decide, by decide, f5⟩,
        ⟨by decide, by decide, f6⟩, ⟨by decide, by decide, L.two.adj_h.symm⟩, ⟨by decide, by decide, (hpq ▸ L.two.adj_g.symm)⟩]) (fun m hm => by simp [Rows.RowE0.shape] at hm) (by decide)
  exact L.finE n hall ha hb hd sa sb sa' sb' c1 (c3 (0, 3) (by decide)) (c3 (3, 6) (by decide)) (c3 (6, 9) (by decide)) (c3 (9, 11) (by decide)) (c3 (14, 16) (by decide))

/-- The row `RowE1`. -/
theorem split_RowE1 {K₁ K₂ K₃ : Finset (Finset V)} (m1 : K₁ ∈ (P.erase F).erase J) (m2 : K₂ ∈ (P.erase F).erase J) (m3 : K₃ ∈ (P.erase F).erase J)
    (n12 : K₁ ≠ K₂) (n13 : K₁ ≠ K₃) (n23 : K₂ ≠ K₃) (hall : ∀ D ∈ (P.erase F).erase J, D = K₁ ∨ D = K₂ ∨ D = K₃)
    {a₃ b₁ b₂ b₃ d₁ d₂ d₃ : V} (ha : ∀ v ∈ [p, q, a₃], v ∈ bd K₁) (hb : ∀ v ∈ [b₁, b₂, b₃], v ∈ bd K₂) (hd : ∀ v ∈ [d₁, d₂, d₃], v ∈ bd K₃)
    (na : [p, q, a₃].Nodup) (nb : [b₁, b₂, b₃].Nodup) (nd : [d₁, d₂, d₃].Nodup) (a12 : G.Adj p q) (a13 : G.Adj p a₃) (a23 : G.Adj q a₃)
    (b12 : G.Adj b₁ b₂) (b13 : G.Adj b₁ b₃) (b23 : G.Adj b₂ b₃) (d12 : G.Adj d₁ d₂) (d13 : G.Adj d₁ d₃) (d23 : G.Adj d₂ d₃) : False := by
  obtain ⟨a, b, x, y, nF, hF, sa, sb, e1, e2, e3, e4, e5, e6⟩ := L.two.ends L.strict L.hF hF5 L.inh
  obtain ⟨a', b', x', y', nJ, hJ, sa', sb', f1, f2, f3, f4, f5, f6⟩ := L.two.swap.ends L.strict L.hJ hJ5 L.ing
  have nd' := L.nodup19 n m1 m2 m3 n12 n13 n23 ha hb hd na nb nd nF hF nJ hJ
  obtain ⟨c, c1, -, c3⟩ := Rows.use L.square (fun g => Rows.RowE1.choice) (fun i => ([p, q, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, a', b', g, x', y'] : List V).getD i h)
    (inj_of_nodup nd' h) (fun c hc => by
      simp only [Rows.RowE1.shape, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [
        ⟨by decide, by decide, a12⟩, ⟨by decide, by decide, a13⟩, ⟨by decide, by decide, a23⟩, ⟨by decide, by decide, b12⟩,
        ⟨by decide, by decide, b13⟩, ⟨by decide, by decide, b23⟩, ⟨by decide, by decide, d12⟩, ⟨by decide, by decide, d13⟩,
        ⟨by decide, by decide, d23⟩, ⟨by decide, by decide, e1⟩, ⟨by decide, by decide, e2⟩, ⟨by decide, by decide, e3⟩,
        ⟨by decide, by decide, e4⟩, ⟨by decide, by decide, e5⟩, ⟨by decide, by decide, e6⟩, ⟨by decide, by decide, f1⟩,
        ⟨by decide, by decide, f2⟩, ⟨by decide, by decide, f3⟩, ⟨by decide, by decide, f4⟩, ⟨by decide, by decide, f5⟩,
        ⟨by decide, by decide, f6⟩, ⟨by decide, by decide, L.two.adj_h.symm⟩, ⟨by decide, by decide, L.two.adj_g.symm⟩]) (fun m hm => by simp [Rows.RowE1.shape] at hm) (by decide)
  exact L.finE n hall ha hb hd sa sb sa' sb' c1 (c3 (0, 3) (by decide)) (c3 (3, 6) (by decide)) (c3 (6, 9) (by decide)) (c3 (9, 11) (by decide)) (c3 (14, 16) (by decide))

/-- The row `RowE2`. -/
theorem split_RowE2 {K₁ K₂ K₃ : Finset (Finset V)} (m1 : K₁ ∈ (P.erase F).erase J) (m2 : K₂ ∈ (P.erase F).erase J) (m3 : K₃ ∈ (P.erase F).erase J)
    (n12 : K₁ ≠ K₂) (n13 : K₁ ≠ K₃) (n23 : K₂ ≠ K₃) (hall : ∀ D ∈ (P.erase F).erase J, D = K₁ ∨ D = K₂ ∨ D = K₃)
    {a₂ a₃ b₂ b₃ d₁ d₂ d₃ : V} (ha : ∀ v ∈ [p, a₂, a₃], v ∈ bd K₁) (hb : ∀ v ∈ [q, b₂, b₃], v ∈ bd K₂) (hd : ∀ v ∈ [d₁, d₂, d₃], v ∈ bd K₃)
    (na : [p, a₂, a₃].Nodup) (nb : [q, b₂, b₃].Nodup) (nd : [d₁, d₂, d₃].Nodup) (a12 : G.Adj p a₂) (a13 : G.Adj p a₃) (a23 : G.Adj a₂ a₃)
    (b12 : G.Adj q b₂) (b13 : G.Adj q b₃) (b23 : G.Adj b₂ b₃) (d12 : G.Adj d₁ d₂) (d13 : G.Adj d₁ d₃) (d23 : G.Adj d₂ d₃) : False := by
  obtain ⟨a, b, x, y, nF, hF, sa, sb, e1, e2, e3, e4, e5, e6⟩ := L.two.ends L.strict L.hF hF5 L.inh
  obtain ⟨a', b', x', y', nJ, hJ, sa', sb', f1, f2, f3, f4, f5, f6⟩ := L.two.swap.ends L.strict L.hJ hJ5 L.ing
  have nd' := L.nodup19 n m1 m2 m3 n12 n13 n23 ha hb hd na nb nd nF hF nJ hJ
  obtain ⟨c, c1, -, c3⟩ := Rows.use L.square (fun g => Rows.RowE2.choice) (fun i => ([p, a₂, a₃, q, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, a', b', g, x', y'] : List V).getD i h)
    (inj_of_nodup nd' h) (fun c hc => by
      simp only [Rows.RowE2.shape, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [
        ⟨by decide, by decide, a12⟩, ⟨by decide, by decide, a13⟩, ⟨by decide, by decide, a23⟩, ⟨by decide, by decide, b12⟩,
        ⟨by decide, by decide, b13⟩, ⟨by decide, by decide, b23⟩, ⟨by decide, by decide, d12⟩, ⟨by decide, by decide, d13⟩,
        ⟨by decide, by decide, d23⟩, ⟨by decide, by decide, e1⟩, ⟨by decide, by decide, e2⟩, ⟨by decide, by decide, e3⟩,
        ⟨by decide, by decide, e4⟩, ⟨by decide, by decide, e5⟩, ⟨by decide, by decide, e6⟩, ⟨by decide, by decide, f1⟩,
        ⟨by decide, by decide, f2⟩, ⟨by decide, by decide, f3⟩, ⟨by decide, by decide, f4⟩, ⟨by decide, by decide, f5⟩,
        ⟨by decide, by decide, f6⟩, ⟨by decide, by decide, L.two.adj_h.symm⟩, ⟨by decide, by decide, L.two.adj_g.symm⟩]) (fun m hm => by simp [Rows.RowE2.shape] at hm) (by decide)
  exact L.finE n hall ha hb hd sa sb sa' sb' c1 (c3 (0, 3) (by decide)) (c3 (3, 6) (by decide)) (c3 (6, 9) (by decide)) (c3 (9, 11) (by decide)) (c3 (14, 16) (by decide))

/-- **Two parts of five bases, one with `h` and one with `g`, and three single bases.** -/
theorem split_fives (hO : ∀ D ∈ (P.erase F).erase J, D.card = 1) (h3 : ((P.erase F).erase J).card = 3) : False := by
  have hO' : ∀ D ∈ (P.erase J).erase F, D.card = 1 := fun D hD => hO D (by rw [Finset.erase_right_comm]; exact hD)
  have h3' : ((P.erase J).erase F).card = 3 := by rw [Finset.erase_right_comm]; exact h3
  have cl : ∀ {D}, D ∈ (P.erase F).erase J → Cl G (bd D) := fun h => L.sing (mem_O.1 h).1 (hO _ h)
  by_cases hp : ∃ K ∈ (P.erase F).erase J, p ∈ bd K
  · obtain ⟨K₁, m1, hp⟩ := hp
    by_cases hq : ∃ K ∈ (P.erase F).erase J, q ∈ bd K
    · obtain ⟨K', m', hq⟩ := hq
      -- the other two parts, the first of them with `q` if possible
      obtain ⟨K₂, K₃, n23, hKe⟩ := Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem m1, h3] : (((P.erase F).erase J).erase K₁).card = 2)
      obtain ⟨n2, m2⟩ := Finset.mem_erase.1 (show K₂ ∈ ((P.erase F).erase J).erase K₁ by rw [hKe]; simp)
      obtain ⟨n3, m3⟩ := Finset.mem_erase.1 (show K₃ ∈ ((P.erase F).erase J).erase K₁ by rw [hKe]; simp)
      have hall : ∀ D ∈ (P.erase F).erase J, D = K₁ ∨ D = K₂ ∨ D = K₃ := fun D hD => by
        by_cases e : D = K₁
        · exact Or.inl e
        · have := Finset.mem_erase.2 ⟨e, hD⟩
          rw [hKe] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact Or.inr this
      have mem3 : ∀ {X : Finset V} {a b c : V}, a ∈ X → b ∈ X → c ∈ X → ∀ v ∈ [a, b, c], v ∈ X := fun a b c v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption
      have diff : ∀ {K₂ K₃}, K₂ ∈ (P.erase F).erase J → K₃ ∈ (P.erase F).erase J → K₁ ≠ K₂ → K₁ ≠ K₃ → K₂ ≠ K₃ →
          (∀ D ∈ (P.erase F).erase J, D = K₁ ∨ D = K₂ ∨ D = K₃) → q ∈ bd K₂ → False := fun {K₂ K₃} m2 m3 n12 n13 n23 hall hq => by
        obtain ⟨a₂, a₃, ha2, ha3, na, -, a12, a13, a23⟩ := (cl m1).list hp
        obtain ⟨b₂, b₃, hb2, hb3, nb, -, b12, b13, b23⟩ := (cl m2).list hq
        obtain ⟨d₁, hd1⟩ := Finset.card_pos.1 (by rw [(cl m3).1]; norm_num : 0 < (bd K₃).card)
        obtain ⟨d₂, d₃, hd2, hd3, nd, -, d12, d13, d23⟩ := (cl m3).list hd1
        exact L.split_RowE2 n hF5 hJ5 m1 m2 m3 n12 n13 n23 hall (mem3 hp ha2 ha3) (mem3 hq hb2 hb3) (mem3 hd1 hd2 hd3) na nb nd a12 a13 a23 b12 b13 b23 d12 d13 d23
      rcases hall K' m' with rfl | rfl | rfl
      · obtain ⟨b₁, hb1⟩ := Finset.card_pos.1 (by rw [(cl m2).1]; norm_num : 0 < (bd K₂).card)
        obtain ⟨b₂, b₃, hb2, hb3, nb, -, b12, b13, b23⟩ := (cl m2).list hb1
        obtain ⟨d₁, hd1⟩ := Finset.card_pos.1 (by rw [(cl m3).1]; norm_num : 0 < (bd K₃).card)
        obtain ⟨d₂, d₃, hd2, hd3, nd, -, d12, d13, d23⟩ := (cl m3).list hd1
        by_cases e : p = q
        · obtain ⟨a₂, a₃, ha2, ha3, na, -, a12, a13, a23⟩ := (cl m1).list hp
          exact L.split_RowE0 n hF5 hJ5 m1 m2 m3 n2.symm n3.symm n23 hall (mem3 hp ha2 ha3) (mem3 hb1 hb2 hb3) (mem3 hd1 hd2 hd3) na nb nd a12 a13 a23 b12 b13 b23 d12 d13 d23 e.symm
        · obtain ⟨a₃, ha3, na, -, a12, a13, a23⟩ := (cl m1).list2 hp hq e
          exact L.split_RowE1 n hF5 hJ5 m1 m2 m3 n2.symm n3.symm n23 hall (mem3 hp hq ha3) (mem3 hb1 hb2 hb3) (mem3 hd1 hd2 hd3) na nb nd a12 a13 a23 b12 b13 b23 d12 d13 d23
      · exact diff m2 m3 n2.symm n3.symm n23 hall hq
      · exact diff m3 m2 n3.symm n2.symm n23.symm (fun D hD => by have := hall D hD; tauto) hq
    · push Not at hq
      exact L.split_pB n hF5 hJ5 hO h3 m1 hp hq
  · push Not at hp
    have hp' : ∀ D ∈ (P.erase J).erase F, p ∉ bd D := fun D hD => hp D (by rw [Finset.erase_right_comm]; exact hD)
    by_cases hq : ∃ K ∈ (P.erase F).erase J, q ∈ bd K
    · obtain ⟨K, m, hq⟩ := hq
      exact L.swap.split_pB n.symm hJ5 hF5 hO' h3' (by rw [Finset.erase_right_comm]; exact m) hq hp'
    push Not at hq
    by_cases p1 : p ∈ bd J
    · exact L.split_pJ n hF5 hJ5 hO h3 p1 hq
    by_cases q1 : q ∈ bd F
    · exact L.swap.split_pJ n.symm hJ5 hF5 hO' h3' q1 hp'
    · exact L.split_none n hF5 hJ5 hO h3 p1 q1 hp hq

end Split

end Loose

end ThreeExtraEnds
