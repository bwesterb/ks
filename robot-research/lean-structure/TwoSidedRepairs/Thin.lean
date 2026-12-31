import TwoSidedRepairs.Repair

/-!
# Up to three repairs: the contacts between added rays form a forest (056ae section 3)

Each repaired pair context gets a colour, the direction of its free gap; a contact between added rays joins different colours.  So the graph is
bipartite, and up to three vertices a bipartite graph is a forest.
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace
open TriangleRules Exchange Cutting ThreeSquares ActivePairs
open NineRequired hiding arc arc_meas arc_vol arc_inter

namespace TwoSidedRepairs

variable {V : Type} {x : V → E} {v : V} {F M : Finset (Finset V)} {κ : Type} {Bl : Finset V → V → V → Prop} {K : Finset κ} {a b : κ → V}
  {A B : κ → Finset V → Prop} {u : Finset V → V} {up : Finset V → Bool} {h : Finset V → V}

theorem Repairs.touched (HM : Repairs x v F Bl M u up h) {t : Finset V} (ht : t ∈ M) : Touched x v t := ⟨h t, HM.memh t ht, HM.h0 t ht⟩

/-- **Two colours.** -/
theorem exists_colour (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (N : Net x v F Bl K a b A B) (HM : Repairs x v F Bl M u up h) :
    ∃ c : Finset V → Prop, ∀ k ∈ K, ∀ t ∈ M, ∀ s ∈ M, Joins a b A B u k t s → (c t ↔ ¬c s) := by
  classical
  obtain ⟨dir, pole, hd⟩ := exists_dirs hx v
  have co : ∀ t, ∃ η : ℝ, t ∈ M → (η = 1 ∨ η = -1) ∧ ∀ y, ⟪x v, x y⟫_ℝ ≠ 0 → ⟪x (u t), x y⟫_ℝ = 0 → Side x v (h t) (!up t) y →
      dir (x y) = pt (dir (x (u t))) (sg η (up t)) (-(D (cosSq (x v) (x (u t))) (cosSq (x v) (x y)) / 2)) ∧
        D (cosSq (x v) (x (u t))) (cosSq (x v) (x y)) < 1 := by
    intro t
    by_cases ht : t ∈ M
    · obtain ⟨w, T⟩ := exists_trio hx (hF t (HM.mem t ht)).1 (hF t (HM.mem t ht)).2 (HM.memu t ht) (HM.memh t ht) (HM.actu t ht) (HM.h0 t ht)
      obtain ⟨η, h1, -, h2⟩ := exists_coords hx hd T
      refine ⟨η, fun _ => ⟨h1, fun y a1 a2 a3 => ?_⟩⟩
      rw [← pt_neg_sg]; exact h2 y _ a1 a2 a3
    · exact ⟨0, fun h => absurd h ht⟩
  choose η hη using co
  have sd : ∀ t ∈ M, ∀ y, ⟪x v, x y⟫_ℝ ≠ 0 → ⟪x (u t), x y⟫_ℝ = 0 → y ∉ t → Bl t (u t) y → Side x v (h t) (!up t) y := by
    intro t ht y a1 a2 a3 bl
    exact (side_or hx (hF t (HM.mem t ht)).1 (HM.memu t ht) (HM.memh t ht) (fun e => HM.actu t ht (by rw [e]; exact HM.h0 t ht)) a3 a1 a2 (up t)).resolve_left
      (HM.lacks t ht y bl)
  have ne : ∀ t ∈ M, ∀ s ∈ M, ⟪x (u t), x (u s)⟫_ℝ = 0 → u s ∉ t := by
    intro t ht s hs o h1
    have e : s = t := only_pair hx hF (HM.mem s hs) (HM.mem t ht) (HM.touched hs) (HM.touched ht) (HM.actu s hs) (HM.memu s hs) h1
    rw [e] at o
    exact hx.ne_zero _ (inner_self_eq_zero.1 o)
  refine ⟨fun t => sg (η t) (up t) = 1, ?_⟩
  rintro k hk t ht s hs ⟨A1, e1, B1, e2⟩
  have o := N.orth k hk
  have o' : ⟪x (u s), x (u t)⟫_ℝ = 0 := by rw [e1, e2, real_inner_comm]; exact o
  rw [← e1, ← e2] at o
  have n1 := ne t ht s hs o
  have n2 := ne s hs t ht o'
  obtain ⟨k1, k2⟩ := hη t ht
  obtain ⟨k3, k4⟩ := hη s hs
  have b1 := N.blockA k hk t (HM.mem t ht) A1 (e1 ▸ HM.memu t ht) (e2 ▸ n1)
  have b2 := N.blockB k hk s (HM.mem s hs) B1 (e2 ▸ HM.memu s hs) (e1 ▸ n2)
  rw [← e1, ← e2] at b1 b2
  obtain ⟨p1, lt⟩ := k2 (u s) (HM.actu s hs) o (sd t ht _ (HM.actu s hs) o n1 b1)
  obtain ⟨p2, -⟩ := k4 (u t) (HM.actu t ht) o' (sd s hs _ (HM.actu t ht) o' n2 b2)
  rw [D_comm] at p2
  have := opp_dir (sg_or k1 _) (sg_or k3 _) D_lt.1 (by linarith) p1 p2
  beta_reduce
  rw [this]
  rcases sg_or k1 (up t) with e | e <;> rw [e] <;> norm_num

/-- **A two-coloured graph with at most three vertices is a forest**, if every contact is determined by the added rays that it joins. -/
theorem thin_of_colour {c : Finset V → Prop} (hc : ∀ k ∈ K, ∀ t ∈ M, ∀ s ∈ M, Joins a b A B u k t s → (c t ↔ ¬c s))
    (once : ∀ k ∈ K, ∀ l ∈ K, ∀ t ∈ M, ∀ s ∈ M, Joins a b A B u k t s → Joins a b A B u l t s ∨ Joins a b A B u l s t → k = l)
    (h3 : M.card ≤ 3) : Thin K a b A B u M := by
  classical
  intro S hS hn
  have key : ∀ k ∈ joined K a b A B u S, ∃ q : Finset V × Finset V, q ∈ (S.filter c) ×ˢ (S.filter fun t => ¬c t) ∧
      (Joins a b A B u k q.1 q.2 ∨ Joins a b A B u k q.2 q.1) := by
    intro k hk
    obtain ⟨hk, t, ht, s, hs, J⟩ := Finset.mem_filter.1 hk
    have := hc k hk t (hS ht) s (hS hs) J
    by_cases ct : c t
    · exact ⟨(t, s), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨ht, ct⟩, Finset.mem_filter.2 ⟨hs, this.1 ct⟩⟩, Or.inl J⟩
    · exact ⟨(s, t), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hs, by tauto⟩, Finset.mem_filter.2 ⟨ht, ct⟩⟩, Or.inr J⟩
  choose! q q1 q2 using key
  have inj : Set.InjOn q (joined K a b A B u S) := by
    intro k hk l hl e
    have m := Finset.mem_product.1 (q1 k hk)
    have m1 := hS (Finset.mem_filter.1 m.1).1
    have m2 := hS (Finset.mem_filter.1 m.2).1
    have k1 := (Finset.mem_filter.1 hk).1
    have l1 := (Finset.mem_filter.1 hl).1
    have l2 := q2 l hl
    rw [← e] at l2
    rcases q2 k hk with J | J
    · exact once k k1 l l1 _ m1 _ m2 J l2
    · exact once k k1 l l1 _ m2 _ m1 J l2.symm
  have c1 := Finset.card_le_card_of_injOn q q1 inj
  rw [Finset.card_product] at c1
  have c2 := Finset.card_filter_add_card_filter_not (s := S) c
  have c3 := (Finset.card_le_card hS).trans h3
  have c4 := hn.card_pos
  generalize (S.filter c).card = m at *
  generalize (S.filter fun t => ¬c t).card = n at *
  have : m ≤ 3 := by omega
  have : n ≤ 3 := by omega
  interval_cases m <;> interval_cases n <;> omega

/-- **Up to three repairs are always possible.** -/
theorem thin_three (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (N : Net x v F Bl K a b A B) (HM : Repairs x v F Bl M u up h)
    (h3 : M.card ≤ 3) : Thin K a b A B u M := by
  obtain ⟨c, hc⟩ := exists_colour hx hF N HM
  refine thin_of_colour hc (fun k hk l hl t ht s hs J J' => ?_) h3
  obtain ⟨A1, e1, B1, e2⟩ := J
  refine N.once k hk l hl t (HM.mem t ht) s (HM.mem s hs) A1 (e1 ▸ HM.memu t ht) B1 (e2 ▸ HM.memu s hs) ?_
  rcases J' with ⟨A2, e3, B2, e4⟩ | ⟨A2, e3, B2, e4⟩
  · exact Or.inl ⟨A2, e3.symm.trans e1, B2, e4.symm.trans e2⟩
  · exact Or.inr ⟨B2, e4.symm.trans e1, A2, e3.symm.trans e2⟩

end TwoSidedRepairs
