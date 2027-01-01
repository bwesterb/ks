import PentagonsFromDegrees.Statement

/-! # The identity (2) of 052i

Ordered pairs of adjacent vertices are counted, so every number is doubled.  `inner_eq`: the pairs inside the second sphere; `same_eq`: those with a common parent; `pentAt_eq`: the others are
the pentagons through `x`, each twice; `far_card`: the number of remote vertices; `identity`. -/

open Classical Finset
open Pentagons OddHoles

namespace PentagonsFromDegrees

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The indicator of a proposition. -/
noncomputable def I (p : Prop) : ℤ := if p then 1 else 0

theorem sum_I (p : V → Prop) : ∑ v, I (p v) = ((univ.filter p).card : ℤ) := by unfold I; rw [card_filter]; push_cast; rfl

theorem deg_I (x : V) : ∑ y, I (G.Adj x y) = G.degree x := by
  rw [sum_I, ← SimpleGraph.card_neighborFinset_eq_degree]; congr 2; ext; simp

theorem nb_sum (x : V) (f : V → ℤ) : ∑ y ∈ G.neighborFinset x, f y = ∑ y, I (G.Adj x y) * f y := by
  rw [SimpleGraph.neighborFinset_eq_filter, sum_filter]
  exact sum_congr rfl fun y _ => by unfold I; split_ifs <;> simp

/-- The second sphere. -/
def Snd (G : SimpleGraph V) (x z : V) : Prop := z ≠ x ∧ ¬G.Adj x z ∧ ∃ u, G.Adj x u ∧ G.Adj u z

/-- Each vertex is `x`, a neighbour, in the second sphere or remote. -/
theorem parts (x z : V) : I (z = x) + I (G.Adj x z) + I (Snd G x z) + I (Far G x z) = 1 := by
  unfold I Snd Far
  by_cases a : z = x
  · subst a; simp
  · by_cases b : G.Adj x z
    · simp [a, b]
    · by_cases c : ∃ u, G.Adj x u ∧ G.Adj u z <;> simp [a, b, c]

/-- **The pairs inside the second sphere**, pointwise: no edge meets both the first sphere and the remote vertices. -/
theorem inner_pt (x b c : V) : I (G.Adj b c ∧ Snd G x b ∧ Snd G x c) =
    I (G.Adj b c) - I (G.Adj x b) * I (G.Adj b c) - I (G.Adj x c) * I (G.Adj c b) + I (G.Adj x b ∧ G.Adj x c ∧ G.Adj b c) -
      I (Far G x b) * I (G.Adj b c) - I (Far G x c) * I (G.Adj c b) + I (G.Adj b c ∧ Far G x b ∧ Far G x c) := by
  by_cases e : G.Adj b c
  · have e' := e.symm
    have pb := parts (G := G) x b
    have pc := parts (G := G) x c
    have z : ∀ {p q : Prop}, (p → ¬q) → I p * I q = 0 := fun {p q} h => by unfold I; by_cases k : p <;> simp [k, h]
    have k1 : I (G.Adj x b) * I (Far G x c) = 0 := z fun h k => k.2.2 ⟨b, h, e⟩
    have k2 : I (G.Adj x c) * I (Far G x b) = 0 := z fun h k => k.2.2 ⟨c, h, e'⟩
    have k3 : I (b = x) * I (Far G x c) = 0 := z fun h k => k.2.1 (h ▸ e)
    have k4 : I (c = x) * I (Far G x b) = 0 := z fun h k => k.2.1 (h ▸ e')
    have k5 : I (b = x) * I (c = x) = 0 := z fun h k => e.ne (h.trans k.symm)
    have k6 : I (b = x) * (1 - I (G.Adj x c)) = 0 := by
      by_cases h : b = x
      · have : G.Adj x c := h ▸ e
        simp [I, this]
      · simp [I, h]
    have k7 : I (c = x) * (1 - I (G.Adj x b)) = 0 := by
      by_cases h : c = x
      · have : G.Adj x b := h ▸ e'
        simp [I, this]
      · simp [I, h]
    have m : ∀ {p q : Prop}, I (p ∧ q) = I p * I q := fun {p q} => by unfold I; by_cases k : p <;> simp [k]
    have one : I (G.Adj b c) = 1 := by simp [I, e]
    have one' : I (G.Adj c b) = 1 := by simp [I, e']
    rw [m, m, m, m, m, m, one, one']
    have sb : I (Snd G x b) = 1 - I (b = x) - I (G.Adj x b) - I (Far G x b) := by linarith
    have sc : I (Snd G x c) = 1 - I (c = x) - I (G.Adj x c) - I (Far G x c) := by linarith
    rw [sb, sc]
    linear_combination k1 + k2 + k3 + k4 + k5 - k6 - k7
  · have e' : ¬G.Adj c b := fun h => e h.symm
    unfold I; simp [e, e']

theorem edges_I : ∑ b, ∑ c, I (G.Adj b c) = 2 * (G.edgeFinset.card : ℤ) := by
  rw [← sum_deg]; exact sum_congr rfl fun b _ => deg_I b


/-- The ordered pairs of adjacent neighbours of `x`: `2 r`. -/
theorem tri_I (h4 : NoFourCycle G) (x : V) : ∑ b, ∑ c, I (G.Adj x b ∧ G.Adj x c ∧ G.Adj b c) = 2 * (rr G x : ℤ) := by
  have e : ∀ b, ∑ c, I (G.Adj x b ∧ G.Adj x c ∧ G.Adj b c) = I (Mate G x b) := fun b => by
    by_cases h : Mate G x b
    · obtain ⟨a, w, w1, w2⟩ := h
      rw [sum_eq_single w]
      · simp [I, a, w1, w2, show Mate G x b from ⟨a, w, w1, w2⟩]
      · intro c _ n
        have : ¬(G.Adj x b ∧ G.Adj x c ∧ G.Adj b c) := fun ⟨_, c1, c2⟩ => n (h4 x b a.ne c w c1 c2 w1 w2)
        simp [I, this]
      · simp
    · have : ∀ c, ¬(G.Adj x b ∧ G.Adj x c ∧ G.Adj b c) := fun c ⟨a, c1, c2⟩ => h ⟨a, c, c1, c2⟩
      simp [I, h, this]
  rw [sum_congr rfl fun b _ => e b, sum_I]
  exact_mod_cast card_mates h4 x

/-- The edges with both ends remote, as ordered pairs. -/
theorem far_edges (x : V) : ∑ b, ∑ c, I (G.Adj b c ∧ Far G x b ∧ Far G x c) = 2 * ((G.edgeFinset.filter fun e => ∀ u ∈ e, Far G x u).card : ℤ) := by
  let K : SimpleGraph V := ⟨fun b c => G.Adj b c ∧ Far G x b ∧ Far G x c, ⟨fun b c h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩, ⟨fun b h => h.1.ne rfl⟩⟩
  have k : K.edgeFinset = G.edgeFinset.filter fun e => ∀ u ∈ e, Far G x u := by
    ext e
    induction e with | _ b c
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp [K]
  rw [← k]
  convert edges_I (G := K)

/-- **Edges inside the second sphere.** -/
theorem inner_eq (h4 : NoFourCycle G) (x : V) : ∑ b, ∑ c, I (G.Adj b c ∧ Snd G x b ∧ Snd G x c) =
    2 * G.edgeFinset.card - 2 * ∑ y, I (G.Adj x y) * G.degree y + 2 * rr G x - 2 * ∑ y, I (Far G x y) * G.degree y +
      2 * ((G.edgeFinset.filter fun e => ∀ u ∈ e, Far G x u).card : ℤ) := by
  have s1 : ∀ f : V → ℤ, ∑ b, ∑ c, f b * I (G.Adj b c) = ∑ b, f b * G.degree b := fun f => sum_congr rfl fun b _ => by rw [← mul_sum, deg_I]
  have s2 : ∀ f : V → ℤ, ∑ b, ∑ c, f c * I (G.Adj c b) = ∑ b, f b * G.degree b := fun f => by rw [sum_comm]; exact s1 f
  rw [sum_congr rfl fun b _ => sum_congr rfl fun c _ => inner_pt x b c]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [edges_I, tri_I h4, far_edges, s1 fun b => I (G.Adj x b), s2 fun b => I (G.Adj x b), s1 fun b => I (Far G x b), s2 fun b => I (Far G x b)]
  ring

/-- Adjacent vertices `b`, `c` of the second sphere with a common parent `y`. -/
def Same (G : SimpleGraph V) (x b c : V) : Prop := ∃ y, G.Adj x y ∧ G.Adj y b ∧ G.Adj y c

/-- **Edges with a common parent**: `∑ r(y) - 2 r(x)`. -/
theorem same_eq (h4 : NoFourCycle G) (x : V) : ∑ b, ∑ c, I ((G.Adj b c ∧ Snd G x b ∧ Snd G x c) ∧ Same G x b c) = 2 * ∑ y, I (G.Adj x y) * rr G y - 4 * rr G x := by
  -- for each parent: the triangles at `y` without those through `x`
  have pt : ∀ b c, I ((G.Adj b c ∧ Snd G x b ∧ Snd G x c) ∧ Same G x b c) =
      ∑ y, I (G.Adj x y) * (I (G.Adj y b ∧ G.Adj y c ∧ G.Adj b c) - I (b = x) * I (G.Adj x y ∧ G.Adj x c ∧ G.Adj y c) - I (c = x) * I (G.Adj x y ∧ G.Adj x b ∧ G.Adj y b)) := fun b c => by
    have val : ∀ y, I (G.Adj x y) * (I (G.Adj y b ∧ G.Adj y c ∧ G.Adj b c) - I (b = x) * I (G.Adj x y ∧ G.Adj x c ∧ G.Adj y c) - I (c = x) * I (G.Adj x y ∧ G.Adj x b ∧ G.Adj y b)) =
        I (G.Adj x y ∧ G.Adj y b ∧ G.Adj y c ∧ G.Adj b c ∧ b ≠ x ∧ c ≠ x) := fun y => by
      by_cases a : G.Adj x y
      · by_cases bx : b = x
        · subst bx
          by_cases cx : c = b
          · subst cx; simp [I, a]
          · simp [I, a, a.symm, cx, and_comm]
        · by_cases cx : c = x
          · subst cx; simp [I, a, bx, a.symm, SimpleGraph.adj_comm, and_comm]
          · simp [I, a, bx, cx]
      · simp [I, a]
    rw [sum_congr rfl fun y _ => val y]
    by_cases h : (G.Adj b c ∧ Snd G x b ∧ Snd G x c) ∧ Same G x b c
    · obtain ⟨⟨e, sb, sc⟩, y, y1, y2, y3⟩ := h
      rw [sum_eq_single y]
      · simp [I, e, sb, sc, show Same G x b c from ⟨y, y1, y2, y3⟩, y1, y2, y3, sb.1, sc.1]
      · intro z _ n
        have : ¬(G.Adj x z ∧ G.Adj z b ∧ G.Adj z c ∧ G.Adj b c ∧ b ≠ x ∧ c ≠ x) := fun k => n (h4 x b sb.1.symm z y k.1 k.2.1.symm y1 y2.symm)
        simp [I, this]
      · simp
    · have none : ∀ y, ¬(G.Adj x y ∧ G.Adj y b ∧ G.Adj y c ∧ G.Adj b c ∧ b ≠ x ∧ c ≠ x) := fun y ⟨k1, k2, k3, k4, k5, k6⟩ =>
        h ⟨⟨k4, ⟨k5, fun a => k6 (h4 y b k2.ne c x k3 k4 k1.symm a.symm), y, k1, k2⟩, k6, fun a => k5 (h4 y c k3.ne b x k2 k4.symm k1.symm a.symm), y, k1, k3⟩, y, k1, k2, k3⟩
      simp [I, h, none]
  rw [sum_congr rfl fun b _ => sum_congr rfl fun c _ => pt b c]
  have sw : ∀ f : V → V → V → ℤ, ∑ b, ∑ c, ∑ y, f b c y = ∑ y, ∑ b, ∑ c, f b c y := fun f => by
    rw [sum_congr rfl fun b _ => sum_comm, sum_comm]
  rw [sw]
  have each : ∀ y, ∑ b, ∑ c, I (G.Adj x y) * (I (G.Adj y b ∧ G.Adj y c ∧ G.Adj b c) - I (b = x) * I (G.Adj x y ∧ G.Adj x c ∧ G.Adj y c) - I (c = x) * I (G.Adj x y ∧ G.Adj x b ∧ G.Adj y b)) =
      2 * (I (G.Adj x y) * rr G y) - 2 * ∑ c, I (G.Adj x y ∧ G.Adj x c ∧ G.Adj y c) := fun y => by
    have d1 : ∑ b, ∑ c, I (b = x) * I (G.Adj x y ∧ G.Adj x c ∧ G.Adj y c) = ∑ c, I (G.Adj x y ∧ G.Adj x c ∧ G.Adj y c) := by
      rw [sum_eq_single x]
      · exact sum_congr rfl fun c _ => by rw [show I (x = x) = 1 by simp [I], one_mul]
      · intro b _ n; simp [I, n]
      · simp
    have d2 : ∑ b, ∑ c, I (c = x) * I (G.Adj x y ∧ G.Adj x b ∧ G.Adj y b) = ∑ c, I (G.Adj x y ∧ G.Adj x c ∧ G.Adj y c) := by rw [sum_comm]; exact d1
    have i0 : I (G.Adj x y) * ∑ c, I (G.Adj x y ∧ G.Adj x c ∧ G.Adj y c) = ∑ c, I (G.Adj x y ∧ G.Adj x c ∧ G.Adj y c) := by
      by_cases a : G.Adj x y
      · rw [show I (G.Adj x y) = 1 by simp [I, a], one_mul]
      · rw [show I (G.Adj x y) = 0 by simp [I, a], zero_mul]
        exact (sum_eq_zero fun c _ => by simp [I, a]).symm
    simp only [← mul_sum, sum_sub_distrib]
    simp only [mul_sum] at d1 d2 ⊢
    simp only [← mul_sum] at d1 d2 ⊢
    rw [mul_sub, mul_sub, tri_I h4]
    have d1' : I (G.Adj x y) * ∑ b, I (b = x) * ∑ c, I (G.Adj x y ∧ G.Adj x c ∧ G.Adj y c) = ∑ c, I (G.Adj x y ∧ G.Adj x c ∧ G.Adj y c) := by rw [d1, i0]
    have d2' : I (G.Adj x y) * ∑ b, ∑ c, I (c = x) * I (G.Adj x y ∧ G.Adj x b ∧ G.Adj y b) = ∑ c, I (G.Adj x y ∧ G.Adj x c ∧ G.Adj y c) := by rw [d2, i0]
    linear_combination -d1' - d2'
  rw [sum_congr rfl fun y _ => each y, sum_sub_distrib, ← mul_sum, ← mul_sum, tri_I h4]
  ring

/-- **The remote vertices**: `n - 1 - ∑ d(y) + 2 r(x)`. -/
theorem far_card (h4 : NoFourCycle G) (x : V) : ∑ u, I (Far G x u) = Fintype.card V - 1 - ∑ y, I (G.Adj x y) * G.degree y + 2 * rr G x := by
  have p := sum_congr rfl fun u (_ : u ∈ (univ : Finset V)) => parts (G := G) x u
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at p
  have q : ∑ u, I (u = x) = 1 := by simp [I]
  have s := ss_eq h4 x
  have e : ∑ u, I (Snd G x u) = ss G x := by
    rw [sum_I]; congr 2; ext; simp [Snd, second]
  have d : (∑ y ∈ G.neighborFinset x, (G.degree y - 1) : ℕ) = ∑ y, I (G.Adj x y) * (G.degree y : ℤ) - G.degree x := by
    push_cast
    rw [nb_sum, ← deg_I x, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases a : G.Adj x y
    · have : 1 ≤ G.degree y := (G.degree_pos_iff_exists_adj y).2 ⟨x, a.symm⟩
      simp [I, a, Nat.cast_sub this]
    · simp [I, a]
  rw [q, deg_I, e] at p
  have s' : (ss G x : ℤ) + 2 * rr G x = ∑ y, I (G.Adj x y) * (G.degree y : ℤ) - G.degree x := by rw [← d]; exact_mod_cast s
  linarith

end PentagonsFromDegrees
