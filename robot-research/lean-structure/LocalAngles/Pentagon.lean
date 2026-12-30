import LocalAngles.Statement

/-! # Two starts, a triangle and a seed, or a pentagon (049f, section 2); graphs only -/

namespace LocalAngles

variable {V : Type} {G : SimpleGraph V}

theorem Known.trans {S T : Set V} (h : ∀ v ∈ S, Known G T v) {v : V} (hv : Known G S v) : Known G T v := by
  induction hv with
  | start hv => exact h _ hv
  | step _ _ ab va vb iha ihb => exact .step iha ihb ab va vb

theorem Generates.trans {S T : Set V} (h : ∀ v ∈ S, Known G T v) (hS : Generates G S) : Generates G T :=
  fun v => (hS v).trans h

/-- A property of the starts that is kept by every step holds everywhere. -/
theorem Generates.all {S : Set V} (h : Generates G S) {P : V → Prop} (h0 : ∀ v ∈ S, P v)
    (h1 : ∀ v a b, P a → P b → a ≠ b → G.Adj v a → G.Adj v b → P v) (v : V) : P v := by
  induction h v with
  | start hv => exact h0 _ hv
  | step _ _ ab va vb iha ihb => exact h1 _ _ _ iha ihb ab va vb

/-- Every five-cycle is induced. -/
theorem five_induced (hq : SquareFree G) {c : Fin 5 → V} (hc : IsCycle G c) : IsInducedCycle G c := by
  refine ⟨hc.inj, fun i j => ⟨fun h => ?_, ?_⟩⟩
  · by_contra hn
    have key : ∀ i : Fin 5, ¬G.Adj (c i) (c (i + 2)) := by
      intro i h
      have a := hc.adj (i + 2)
      have b := hc.adj (i + 2 + 1)
      have d := hc.adj (i + 2 + 1 + 1)
      rw [show i + 2 + 1 + 1 + 1 = i by clear * - i; revert i; decide] at d
      rcases hq _ _ _ _ h a b d with e | e
      · exact absurd (hc.inj e) (by clear * - i; revert i; decide)
      · exact absurd (hc.inj e) (by clear * - i; revert i; decide)
    have : ∀ i j : Fin 5, ¬(j = i + 1 ∨ i = j + 1) → i = j ∨ j = i + 2 ∨ i = j + 2 := by decide
    rcases this i j hn with e | e | e
    · exact h.ne (congrArg c e)
    · subst e; exact key i h
    · subst e; exact key j h.symm
  · rintro (rfl | rfl)
    · exact hc.adj _
    · exact (hc.adj _).symm

/-- Condition 1: a triangle and one more vertex generate the graph. -/
def TriangleAndSeed (G : SimpleGraph V) : Prop :=
  ∃ a b c y, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ Generates G {a, b, c, y}

/-- Condition 2: an edge and one start on each side generate the graph. -/
def EdgeAndTwoStarts (G : SimpleGraph V) : Prop :=
  ∃ u v a b, G.Adj u v ∧ SideStart G u v a ∧ SideStart G v u b ∧ Generates G {u, v, a, b}

/-- Condition 3: a five-cycle generates the graph. -/
def Pentagon (G : SimpleGraph V) : Prop :=
  ∃ c : Fin 5 → V, IsCycle G c ∧ Generates G (Set.range c)

/-- At most one common neighbour. -/
theorem SquareFree.common (hq : SquareFree G) {u v p q : V} (huv : u ≠ v) (a : G.Adj p u) (b : G.Adj p v)
    (c : G.Adj q u) (d : G.Adj q v) : p = q :=
  (hq p u q v a c.symm d b.symm).resolve_right huv

/-- 3 implies 1. -/
theorem triangle_of_pentagon (hq : SquareFree G) (hd : MinDegThree G) (h : Pentagon G) :
    TriangleAndSeed G := by
  obtain ⟨c, hc, hg⟩ := h
  have hi := five_induced hq hc
  -- a first addition, on an edge of the cycle
  obtain ⟨w, i, hw, w1, w2⟩ : ∃ w i, w ∉ Set.range c ∧ G.Adj w (c i) ∧ G.Adj w (c (i + 1)) := by
    by_contra hn
    push Not at hn
    have all : ∀ v, v ∈ Set.range c := by
      refine hg.all (fun v hv => hv) ?_
      rintro v _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hij vi vj
      by_contra hv
      have : ∀ i j : Fin 5, i ≠ j → j = i + 1 ∨ i = j + 1 ∨ j = i + 1 + 1 ∨ i = j + 1 + 1 := by decide
      rcases this i j (fun e => hij (congrArg c e)) with e | e | e | e <;> subst e
      · exact hn v _ hv vi vj
      · exact hn v _ hv vj vi
      · exact hv ⟨i + 1, (hq.common hij vi vj (hc.adj i).symm (hc.adj _)).symm⟩
      · exact hv ⟨j + 1, (hq.common hij vi vj (hc.adj _) (hc.adj j).symm).symm⟩
    obtain ⟨p, q, r, pq, pr, qr, p1, q1, r1⟩ := hd (c 0)
    obtain ⟨p, rfl⟩ := all p; obtain ⟨q, rfl⟩ := all q; obtain ⟨r, rfl⟩ := all r
    have p2 := (hi.adj _ _).1 p1; have q2 := (hi.adj _ _).1 q1; have r2 := (hi.adj _ _).1 r1
    have a : p ≠ q := fun e => pq (congrArg c e)
    have b : p ≠ r := fun e => pr (congrArg c e)
    have d : q ≠ r := fun e => qr (congrArg c e)
    clear * - p2 q2 r2 a b d
    revert p q r; decide
  refine ⟨c i, c (i + 1), w, c (i + 3), hc.adj i, w1.symm, w2.symm, ?_, ?_, fun e => hw ⟨_, e⟩, ?_⟩
  · exact hc.inj.ne (by clear * - i; revert i; decide)
  · exact hc.inj.ne (by clear * - i; revert i; decide)
  refine hg.trans ?_
  have k0 : Known G {c i, c (i + 1), w, c (i + 3)} (c i) := .start (by simp)
  have k1 : Known G {c i, c (i + 1), w, c (i + 3)} (c (i + 1)) := .start (by simp)
  have k3 : Known G {c i, c (i + 1), w, c (i + 3)} (c (i + 3)) := .start (by simp)
  rintro _ ⟨j, rfl⟩
  have : ∀ i j : Fin 5, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by decide
  rcases this i j with e | e | e | e | e <;> subst e
  · exact k0
  · exact k1
  · exact .step k1 k3 (hc.inj.ne (by clear * - i; revert i; decide)) ((hi.adj _ _).2 (by clear * - i; revert i; decide))
      ((hi.adj _ _).2 (by clear * - i; revert i; decide))
  · exact k3
  · exact .step k0 k3 (hc.inj.ne (by clear * - i; revert i; decide)) ((hi.adj _ _).2 (by clear * - i; revert i; decide))
      ((hi.adj _ _).2 (by clear * - i; revert i; decide))

/-- A closed neighbourhood does not generate more than itself, and it is not everything. -/
theorem not_generates_nbhd (hq : SquareFree G) (hd : MinDegThree G) {u : V} {S : Set V}
    (hS : ∀ v ∈ S, v = u ∨ G.Adj u v) : ¬Generates G S := by
  intro hg
  have all : ∀ v, v = u ∨ G.Adj u v := by
    refine hg.all hS ?_
    rintro v p q (rfl | hp) hq' pq vp vq
    · exact Or.inr vp.symm
    · rcases hq' with rfl | hq'
      · exact Or.inr vq.symm
      · exact Or.inl (hq.common pq vp vq hp hq')
  obtain ⟨a, -, -, -, -, -, ua, -, -⟩ := hd u
  obtain ⟨p, q, r, pq, pr, qr, p1, q1, r1⟩ := hd a
  have two : ∀ p q, p ≠ q → p ≠ u → q ≠ u → G.Adj a p → G.Adj a q → False := fun p q pq pu qu ap aq =>
    pq (hq.common ua.ne' ap.symm (((all p).resolve_left pu).symm) aq.symm (((all q).resolve_left qu).symm))
  by_cases hp : p = u
  · exact two q r qr (fun e => pq (hp.trans e.symm)) (fun e => pr (hp.trans e.symm)) q1 r1
  by_cases hq : q = u
  · exact two p r pr hp (fun e => qr (hq.trans e.symm)) p1 r1
  · exact two p q pq hp hq p1 q1

/-- 1 implies 2. -/
theorem starts_of_triangle (hq : SquareFree G) (hd : MinDegThree G) (h : TriangleAndSeed G) :
    EdgeAndTwoStarts G := by
  obtain ⟨a, b, c, y, ab, ac, bc, ya, yb, yc, hg⟩ := h
  have na : ¬G.Adj a y := fun h => not_generates_nbhd hq hd (u := a) (by
    rintro v (rfl | rfl | rfl | rfl) <;> simp [*]) hg
  have nb : ¬G.Adj b y := fun h => not_generates_nbhd hq hd (u := b) (by
    rintro v (rfl | rfl | rfl | rfl) <;> simp [*, ab.symm]) hg
  have nc : ¬G.Adj c y := fun h => not_generates_nbhd hq hd (u := c) (by
    rintro v (rfl | rfl | rfl | rfl) <;> simp [*, ac.symm, bc.symm]) hg
  -- the step from a vertex `v` joined to `y` and to the triangle vertex `u`
  have key : ∀ u p q v, G.Adj u p → G.Adj u q → G.Adj p q → ¬G.Adj u y → ¬G.Adj p y → ¬G.Adj q y → y ≠ u →
      G.Adj v y → G.Adj v u → Generates G {u, p, q, y} → EdgeAndTwoStarts G := by
    intro u p q v up uq pq nu np nq yu vy vu hg
    refine ⟨u, v, p, y, vu.symm, ⟨up, fun vp => ?_, ?_⟩, ⟨vy, nu, yu⟩, hg.trans ?_⟩
    · exact nq (hq.common up.ne uq.symm pq.symm vu vp ▸ vy)
    · rintro rfl; exact np vy
    · have k1 : Known G {u, v, p, y} u := .start (by simp)
      have k2 : Known G {u, v, p, y} p := .start (by simp)
      rintro z (rfl | rfl | rfl | rfl)
      · exact k1
      · exact k2
      · exact .step k1 k2 up.ne uq.symm pq.symm
      · exact .start (by simp)
  by_cases hv : ∃ v, G.Adj v y ∧ (G.Adj v a ∨ G.Adj v b ∨ G.Adj v c)
  · obtain ⟨v, vy, h | h | h⟩ := hv
    · exact key a b c v ab ac bc na nb nc ya vy h hg
    · exact key b a c v ab.symm bc ac nb na nc yb vy h (hg.trans fun z hz => .start (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto))
    · exact key c a b v ac.symm bc.symm ab nc na nb yc vy h (hg.trans fun z hz => .start (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto))
  · push Not at hv
    exfalso
    have all : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = y := by
      refine hg.all (fun v hv => hv) fun v p q hp hq' pq vp vq => ?_
      have hy : ∀ p q, (p = a ∨ p = b ∨ p = c ∨ p = y) → q = y → p ≠ q → G.Adj v p → G.Adj v q → False := by
        rintro p q (rfl | rfl | rfl | rfl) rfl pq vp vq
        · exact (hv v vq).1 vp
        · exact (hv v vq).2.1 vp
        · exact (hv v vq).2.2 vp
        · exact pq rfl
      by_cases q1 : q = y
      · exact (hy p q hp q1 pq vp vq).elim
      by_cases p1 : p = y
      · exact (hy q p hq' p1 pq.symm vq vp).elim
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl | rfl <;> first
        | exact absurd rfl pq
        | exact absurd rfl p1
        | exact absurd rfl q1
        | exact Or.inl (hq.common pq vp vq (by first | assumption | exact SimpleGraph.Adj.symm ‹_›) (by first | assumption | exact SimpleGraph.Adj.symm ‹_›))
        | exact Or.inr (Or.inl (hq.common pq vp vq (by first | assumption | exact SimpleGraph.Adj.symm ‹_›) (by first | assumption | exact SimpleGraph.Adj.symm ‹_›)))
        | exact Or.inr (Or.inr (Or.inl (hq.common pq vp vq (by first | assumption | exact SimpleGraph.Adj.symm ‹_›) (by first | assumption | exact SimpleGraph.Adj.symm ‹_›))))
    obtain ⟨p, -, -, -, -, -, yp, -, -⟩ := hd y
    rcases all p with rfl | rfl | rfl | rfl
    · exact na yp.symm
    · exact nb yp.symm
    · exact nc yp.symm
    · exact yp.ne rfl

/-- 2 implies 3. -/
theorem pentagon_of_starts (hq : SquareFree G) (hd : MinDegThree G) (h : EdgeAndTwoStarts G) :
    Pentagon G := by
  obtain ⟨u, v, a, b, uv, ⟨ua, va, av⟩, ⟨vb, ub, bu⟩, hg⟩ := h
  -- first addition outside the two neighbourhoods
  obtain ⟨w, p, q, wu, wv, nuw, nvw, up, vp, hp, vq, uq, hq', wp, wq⟩ : ∃ w p q, w ≠ u ∧ w ≠ v ∧
      ¬G.Adj u w ∧ ¬G.Adj v w ∧ G.Adj u p ∧ ¬G.Adj v p ∧ (p = a ∨ G.Adj a p) ∧
      G.Adj v q ∧ ¬G.Adj u q ∧ (q = b ∨ G.Adj b q) ∧ G.Adj w p ∧ G.Adj w q := by
    by_contra hn
    have all : ∀ z, z = u ∨ z = v ∨ (G.Adj u z ∧ G.Adj v z) ∨ (G.Adj u z ∧ (z = a ∨ G.Adj a z)) ∨
        (G.Adj v z ∧ (z = b ∨ G.Adj b z)) := by
      refine hg.all ?_ fun w p q hp hq' pq wp wq => ?_
      · rintro z (rfl | rfl | rfl | rfl) <;> simp [*]
      by_cases w1 : w = u
      · exact Or.inl w1
      by_cases w2 : w = v
      · exact Or.inr (Or.inl w2)
      by_cases w3 : G.Adj u w <;> by_cases w4 : G.Adj v w
      · exact Or.inr (Or.inr (Or.inl ⟨w3, w4⟩))
      · -- only joined to `u`
        have key : ∀ p, p ≠ u → G.Adj w p → (p = u ∨ p = v ∨ (G.Adj u p ∧ G.Adj v p) ∨
            (G.Adj u p ∧ (p = a ∨ G.Adj a p)) ∨ (G.Adj v p ∧ (p = b ∨ G.Adj b p))) → w = a ∨ G.Adj a w := by
          rintro p pu wp (h | rfl | ⟨-, h⟩ | ⟨h1, h⟩ | ⟨h, -⟩)
          · exact absurd h pu
          · exact absurd wp.symm w4
          · exact absurd (hq.common pu wp w3.symm h uv.symm) w2
          · rcases h with rfl | h
            · exact Or.inr wp.symm
            · exact Or.inl (hq.common pu wp w3.symm h ua.symm)
          · exact absurd (hq.common pu wp w3.symm h uv.symm) w2
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨w3, ?_⟩)))
        by_cases pu : p = u
        · exact key q (fun e => pq (pu.trans e.symm)) wq hq'
        · exact key p pu wp hp
      · have key : ∀ p, p ≠ v → G.Adj w p → (p = u ∨ p = v ∨ (G.Adj u p ∧ G.Adj v p) ∨
            (G.Adj u p ∧ (p = a ∨ G.Adj a p)) ∨ (G.Adj v p ∧ (p = b ∨ G.Adj b p))) → w = b ∨ G.Adj b w := by
          rintro p pu wp (rfl | h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h1, h⟩)
          · exact absurd wp.symm w3
          · exact absurd h pu
          · exact absurd (hq.common pu wp w4.symm h uv) w1
          · exact absurd (hq.common pu wp w4.symm h uv) w1
          · rcases h with rfl | h
            · exact Or.inr wp.symm
            · exact Or.inl (hq.common pu wp w4.symm h vb.symm)
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨w4, ?_⟩)))
        by_cases pu : p = v
        · exact key q (fun e => pq (pu.trans e.symm)) wq hq'
        · exact key p pu wp hp
      · exfalso
        have pu : p ≠ u := fun e => w3 (e ▸ wp.symm)
        have pv : p ≠ v := fun e => w4 (e ▸ wp.symm)
        have qu : q ≠ u := fun e => w3 (e ▸ wq.symm)
        have qv : q ≠ v := fun e => w4 (e ▸ wq.symm)
        have n1 : ¬(G.Adj u p ∧ G.Adj u q) := fun h => w1 (hq.common pq wp wq h.1 h.2)
        have n2 : ¬(G.Adj v p ∧ G.Adj v q) := fun h => w2 (hq.common pq wp wq h.1 h.2)
        have A := fun h1 h2 h3 h4 h5 h6 => hn ⟨w, p, q, w1, w2, w3, w4, h1, h2, h3, h4, h5, h6, wp, wq⟩
        have B := fun h1 h2 h3 h4 h5 h6 => hn ⟨w, q, p, w1, w2, w3, w4, h1, h2, h3, h4, h5, h6, wq, wp⟩
        rcases hp with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact pu h
        · exact pv h
        all_goals
          rcases hq' with k | k | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> first
            | exact qu k
            | exact qv k
            | exact n1 ⟨h1, k1⟩
            | exact n2 ⟨h1, k1⟩
            | exact n2 ⟨h2, k1⟩
            | exact n2 ⟨h1, k2⟩
            | exact A h1 (fun h => n2 ⟨h, k1⟩) h2 k1 (fun h => n1 ⟨h1, h⟩) k2
            | exact B k1 (fun h => n2 ⟨h1, h⟩) k2 h1 (fun h => n1 ⟨h, k1⟩) h2
    -- but `a` has a neighbour outside
    obtain ⟨p, q, r, pq, pr, qr, p1, q1, r1⟩ := hd a
    have mate : ∀ p, p ≠ u → G.Adj a p → G.Adj u p := by
      intro p pu ap
      have nv : ¬G.Adj v p := fun h => av (hq.common pu ap ua.symm h uv.symm)
      have pv : p ≠ v := fun e => va (e ▸ ap.symm)
      have := all p
      tauto
    have two : ∀ p q, p ≠ q → p ≠ u → q ≠ u → G.Adj a p → G.Adj a q → False := fun p q pq pu qu ap aq =>
      pq (hq.common ua.ne' ap.symm (mate p pu ap).symm aq.symm (mate q qu aq).symm)
    by_cases hp : p = u
    · exact two q r qr (fun e => pq (hp.trans e.symm)) (fun e => pr (hp.trans e.symm)) q1 r1
    by_cases hq : q = u
    · exact two p r pr hp (fun e => qr (hq.trans e.symm)) p1 r1
    · exact two p q pq hp hq p1 q1
  have pq : p ≠ q := fun e => uq (e ▸ up)
  have pv : p ≠ v := fun e => nvw (e ▸ wp.symm)
  have qu : q ≠ u := fun e => nuw (e ▸ wq.symm)
  refine ⟨![u, p, w, q, v], ⟨?_, ?_⟩, hg.trans ?_⟩
  · intro i j h
    have := up.ne; have := uv.ne; have := wp.ne; have := wq.ne; have := vq.ne
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; simp at h; first | (exact absurd h ‹_›) | (exact absurd h.symm ‹_›))
  · intro i; fin_cases i
    · exact up
    · exact wp.symm
    · exact wq
    · exact vq.symm
    · exact uv.symm
  · have m : ∀ i : Fin 5, Known G (Set.range ![u, p, w, q, v]) ((![u, p, w, q, v] : Fin 5 → V) i) :=
      fun i => .start ⟨i, rfl⟩
    rintro z (rfl | rfl | rfl | rfl)
    · exact m 0
    · exact m 4
    · rcases hp with rfl | h
      · exact m 1
      · exact .step (m 0) (m 1) up.ne ua.symm h
    · rcases hq' with rfl | h
      · exact m 3
      · exact .step (m 4) (m 3) vq.ne vb.symm h

/-- **Section 2.**  Without four-cycles and with all degrees at least three the three conditions
are equivalent.  The graph may be infinite. -/
theorem generators_tfae (hq : SquareFree G) (hd : MinDegThree G) :
    [TriangleAndSeed G, EdgeAndTwoStarts G, Pentagon G].TFAE := by
  tfae_have 1 → 2 := starts_of_triangle hq hd
  tfae_have 2 → 3 := pentagon_of_starts hq hd
  tfae_have 3 → 1 := triangle_of_pentagon hq hd
  tfae_finish

end LocalAngles
