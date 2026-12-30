import SharedDegree.Parts

/-!
# Two parts of five bases and three single bases (math-model 041, section 5)
-/

open Classical
open NoFourfold (NoSquare)

namespace SharedDegree.FiveFive

variable {V : Type} {G : SimpleGraph V}

/-- `X`, `Y`: the boundaries of the two parts of five; `B 0, B 1, B 2`: the single bases. -/
structure Config (G : SimpleGraph V) (X Y : Finset V) (B : Fin 3 → Finset V) : Prop where
  square : NoSquare G
  cardX : X.card = 5
  cardY : Y.card = 5
  cardB : ∀ i, (B i).card = 3
  clique : ∀ i, ∀ a ∈ B i, ∀ b ∈ B i, a ≠ b → G.Adj a b
  XY : ∀ v ∈ X, v ∉ Y
  XB : ∀ v ∈ X, ∀ i, v ∉ B i
  YB : ∀ v ∈ Y, ∀ i, v ∉ B i
  BB : ∀ i j, i ≠ j → ∀ v ∈ B i, v ∉ B j
  hitX : ∀ z, (z ∈ Y ∨ ∃ i, z ∈ B i) → (X.filter fun u => G.Adj z u).card ≤ 2
  hitY : ∀ z, (z ∈ X ∨ ∃ i, z ∈ B i) → (Y.filter fun u => G.Adj z u).card ≤ 2

variable {X Y : Finset V} {B : Fin 3 → Finset V}

/-- The rays of `B i` that `p` and `q` leave. -/
noncomputable def left (G : SimpleGraph V) (B : Fin 3 → Finset V) (p q : V) (i : Fin 3) : Finset V :=
  (B i).filter fun a => ¬G.Adj p a ∧ ¬G.Adj q a

/-- The pairs `(p, q)` that force `B i` to `x`. -/
noncomputable def force (G : SimpleGraph V) (X Y : Finset V) (B : Fin 3 → Finset V) (i : Fin 3) (x : V) : Finset (V × V) :=
  (X ×ˢ Y).filter fun p => left G B p.1 p.2 i = {x}

namespace Config
variable (h : Config G X Y B)
include h

/-- Between two single bases there is at most one right angle. -/
theorem one_pair {i j : Fin 3} (hij : i ≠ j) : ∃ u v, u ∈ B i ∧ v ∈ B j ∧ ∀ a ∈ B i, ∀ b ∈ B j, G.Adj a b → a = u ∧ b = v := by
  by_cases hex : ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v
  · obtain ⟨u, hu, v, hv, huv⟩ := hex
    refine ⟨u, v, hu, hv, fun a ha b hb hab => ?_⟩
    have hBj : ∀ a ∈ B i, ∀ b ∈ B j, ∀ b' ∈ B j, G.Adj a b → G.Adj a b' → b = b' := fun a ha b hb b' hb' =>
      hit_le h.square (h.cardB j) (h.clique j) (h.BB i j hij a ha) hb hb'
    have hBi : ∀ b ∈ B j, ∀ a ∈ B i, ∀ a' ∈ B i, G.Adj b a → G.Adj b a' → a = a' := fun b hb a ha a' ha' =>
      hit_le h.square (h.cardB i) (h.clique i) (h.BB j i hij.symm b hb) ha ha'
    by_cases e : a = u
    · subst e; exact ⟨rfl, hBj a ha b hb v hv hab huv⟩
    · by_cases e' : b = v
      · subst e'; exact absurd (hBi b hb a ha u hu hab.symm huv.symm) e
      · exact (nosq h.square (a := a) (b := v) (u := u) (v := b) (fun e => h.BB i j hij a ha (e ▸ hv))
          (fun e => h.BB i j hij u hu (e ▸ hb)) (h.clique i a ha u hu e) hab huv.symm (h.clique j v hv b hb (Ne.symm e'))).elim
  · push Not at hex
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (by rw [h.cardB i]; norm_num : 0 < (B i).card)
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [h.cardB j]; norm_num : 0 < (B j).card)
    exact ⟨u, v, hu, hv, fun a ha b hb hab => absurd hab (hex a ha b hb)⟩

/-- `p` and `q` hit the two other rays, one each. -/
theorem force_cases {i : Fin 3} {x : V} (hx : x ∈ B i) : ∃ y ∈ B i, ∃ z ∈ B i, y ≠ z ∧
    ∀ p q, (p, q) ∈ force G X Y B i x → p ∈ X ∧ q ∈ Y ∧ (G.Adj p y ∧ G.Adj q z ∨ G.Adj p z ∧ G.Adj q y) := by
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ B i, y ≠ x := by
    by_contra! hcon
    have := Finset.card_le_card (fun a ha => by simpa using hcon a ha : B i ⊆ {x})
    rw [h.cardB i] at this
    simp at this
  obtain ⟨z, hz, hzx, hzy, -⟩ := third (h.cardB i) hx hy hyx.symm
  refine ⟨y, hy, z, hz, hzy.symm, fun p q hpq => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hpq
  obtain ⟨hp, hq⟩ := Finset.mem_product.1 h1
  simp only at h2 hp hq
  have hit : ∀ a ∈ B i, a ≠ x → G.Adj p a ∨ G.Adj q a := fun a ha hax => by
    by_contra! hcon
    have : a ∈ left G B p q i := Finset.mem_filter.2 ⟨ha, hcon⟩
    rw [h2] at this
    exact hax (by simpa using this)
  have hp1 : G.Adj p y → ¬G.Adj p z := fun a b =>
    hzy (hit_le h.square (h.cardB i) (h.clique i) (h.XB p hp i) hy hz a b).symm
  have hq1 : G.Adj q y → ¬G.Adj q z := fun a b =>
    hzy (hit_le h.square (h.cardB i) (h.clique i) (h.YB q hq i) hy hz a b).symm
  refine ⟨hp, hq, ?_⟩
  have := hit y hy hyx
  have := hit z hz hzx
  tauto

theorem card_force {i : Fin 3} {x : V} (hx : x ∈ B i) : (force G X Y B i x).card ≤ 8 := by
  obtain ⟨y, hy, z, hz, -, hall⟩ := h.force_cases hx
  have hsub : force G X Y B i x ⊆ ((X.filter fun u => G.Adj y u) ×ˢ (Y.filter fun u => G.Adj z u)) ∪
      ((X.filter fun u => G.Adj z u) ×ˢ (Y.filter fun u => G.Adj y u)) := by
    rintro ⟨p, q⟩ hpq
    obtain ⟨hp, hq, h1 | h1⟩ := hall p q hpq
    · exact Finset.mem_union_left _ (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hp, h1.1.symm⟩, Finset.mem_filter.2 ⟨hq, h1.2.symm⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hp, h1.1.symm⟩, Finset.mem_filter.2 ⟨hq, h1.2.symm⟩⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_product, Finset.card_product]
  have a := h.hitX y (Or.inr ⟨i, hy⟩)
  have b := h.hitY y (Or.inr ⟨i, hy⟩)
  have c := h.hitX z (Or.inr ⟨i, hz⟩)
  have d := h.hitY z (Or.inr ⟨i, hz⟩)
  have := Nat.mul_le_mul a d
  have := Nat.mul_le_mul c b
  omega

theorem card_force_two {i j : Fin 3} (hij : i ≠ j) {x x' : V} (hx : x ∈ B i) (hx' : x' ∈ B j) :
    (force G X Y B i x ∩ force G X Y B j x').card ≤ 2 := by
  obtain ⟨y, hy, z, hz, -, hall⟩ := h.force_cases hx
  obtain ⟨y', hy', z', hz', -, hall'⟩ := h.force_cases hx'
  -- one of the two ways to pair `y, z` with the rays `a, b` of the other base
  have key : ∀ a ∈ B j, ∀ b ∈ B j, ((X ×ˢ Y).filter fun p => (G.Adj p.1 y ∧ G.Adj p.1 a ∧ G.Adj p.2 z ∧ G.Adj p.2 b) ∨
      (G.Adj p.1 z ∧ G.Adj p.1 b ∧ G.Adj p.2 y ∧ G.Adj p.2 a)).card ≤ 1 := by
    intro a ha b hb
    have ya : y ≠ a := fun e => h.BB i j hij y hy (e ▸ ha)
    have zb : z ≠ b := fun e => h.BB i j hij z hz (e ▸ hb)
    have cn : ∀ {u v c d : V}, c ≠ d → G.Adj u c → G.Adj u d → G.Adj v c → G.Adj v d → u = v := fun hcd h1 h2 h3 h4 => by
      by_contra hne; exact nosq h.square hne hcd h1 h2 h3 h4
    refine Finset.card_le_one.2 ?_
    rintro ⟨p, q⟩ hp ⟨p', q'⟩ hp'
    obtain ⟨m1, c1⟩ := Finset.mem_filter.1 hp
    obtain ⟨m2, c2⟩ := Finset.mem_filter.1 hp'
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 m1
    obtain ⟨hp', hq'⟩ := Finset.mem_product.1 m2
    simp only at c1 c2 hp hq hp' hq'
    rcases c1 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;> rcases c2 with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
    · rw [cn ya a1 a2 b1 b2, cn zb a3 a4 b3 b4]
    · exact absurd hq' (cn ya a1 a2 b3 b4 ▸ h.XY p hp)
    · exact absurd hq' (cn zb a1 a2 b3 b4 ▸ h.XY p hp)
    · rw [cn zb a1 a2 b1 b2, cn ya a3 a4 b3 b4]
  refine (Finset.card_le_card (t := _ ∪ _) ?_).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (key y' hy' z' hz') (key z' hz' y' hy')))
  rintro ⟨p, q⟩ hpq
  obtain ⟨m1, m2⟩ := Finset.mem_inter.1 hpq
  obtain ⟨hp, hq, c1⟩ := hall p q m1
  obtain ⟨-, -, c2⟩ := hall' p q m2
  have hP := Finset.mem_product.2 (⟨hp, hq⟩ : (p, q).1 ∈ X ∧ (p, q).2 ∈ Y)
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  simp only
  tauto

theorem left_nonempty {p q : V} (hp : p ∈ X) (hq : q ∈ Y) (i : Fin 3) : (left G B p q i).Nonempty := by
  by_contra hcon
  rw [Finset.not_nonempty_iff_eq_empty] at hcon
  have hsub : B i ⊆ ((B i).filter fun a => G.Adj p a) ∪ ((B i).filter fun a => G.Adj q a) := fun a ha => by
    by_contra hc
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hc
    have : a ∈ left G B p q i := Finset.mem_filter.2 ⟨ha, by tauto⟩
    rw [hcon] at this
    simp at this
  have one : ∀ r, r ∉ B i → ((B i).filter fun a => G.Adj r a).card ≤ 1 := fun r hr => Finset.card_le_one.2 fun a ha b hb =>
    hit_le h.square (h.cardB i) (h.clique i) hr (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 ha).2
      (Finset.mem_filter.1 hb).2
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := one p (h.XB p hp i)
  have h3 := one q (h.YB q hq i)
  rw [h.cardB i] at h1
  omega

theorem card_free : 15 ≤ ((X ×ˢ Y).filter fun p => ¬G.Adj p.1 p.2).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := X ×ˢ Y) (fun p => G.Adj p.1 p.2)
  rw [Finset.card_product, h.cardX, h.cardY] at h1
  have h2 : ((X ×ˢ Y).filter fun p => G.Adj p.1 p.2).card ≤ 10 := by
    have e : ((X ×ˢ Y).filter fun p => G.Adj p.1 p.2) ⊆ X.biUnion fun p => (Y.filter fun u => G.Adj p u).image fun u => (p, u) := by
      rintro ⟨p, q⟩ hpq
      obtain ⟨m, a⟩ := Finset.mem_filter.1 hpq
      obtain ⟨hp, hq⟩ := Finset.mem_product.1 m
      exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, a⟩, rfl⟩⟩
    refine (Finset.card_le_card e).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 2 fun p hp => Finset.card_image_le.trans (h.hitY p (Or.inl hp))).trans ?_
    rw [h.cardX]; norm_num
  omega

end Config

/-- A choice from three lists in a cycle. -/
def Solved (G : SimpleGraph V) (L : Fin 3 → Finset V) : Prop :=
  ∃ i, ∃ a ∈ L i, ∃ b ∈ L (i + 1), ∃ c ∈ L (i + 2), ¬G.Adj a b ∧ ¬G.Adj b c ∧ ¬G.Adj c a

section Lists
variable {L : Fin 3 → Finset V} {hi lo : Fin 3 → V}

theorem cyc (i : Fin 3) : i + 2 + 1 = i := by revert i; decide
theorem ne12 (i : Fin 3) : i + 1 ≠ i + 2 := by revert i; decide
theorem cyc1 (i : Fin 3) : i + 1 + 1 = i + 2 := by revert i; decide

/-- A list with a ray that no prohibition touches: only the pair of the two other lists matters. -/
theorem solved_of_free (hne : ∀ i, (L i).Nonempty)
    (hf : ∀ i, ∀ a ∈ L i, ∀ b ∈ L (i + 1), G.Adj a b → a = hi i ∧ b = lo (i + 1)) {i : Fin 3} {a : V} (ha : a ∈ L i)
    (h1 : a ≠ hi i) (h2 : a ≠ lo i) (h3 : ¬(L (i + 1) = {hi (i + 1)} ∧ L (i + 2) = {lo (i + 2)})) : Solved G L := by
  have hab : ∀ b ∈ L (i + 1), ¬G.Adj a b := fun b hb e => h1 (hf i a ha b hb e).1
  have hca : ∀ c ∈ L (i + 2), ¬G.Adj c a := fun c hc e => h2 (by
    have := (hf (i + 2) c hc a (by rw [cyc]; exact ha) e).2
    rwa [cyc] at this)
  have hbc : ∀ b ∈ L (i + 1), ∀ c ∈ L (i + 2), G.Adj b c → b = hi (i + 1) ∧ c = lo (i + 2) := fun b hb c hc e => by
    have := hf (i + 1) b hb c (by rw [cyc1]; exact hc) e
    rwa [cyc1] at this
  by_cases hb : ∃ b ∈ L (i + 1), b ≠ hi (i + 1)
  · obtain ⟨b, hb, hb'⟩ := hb
    obtain ⟨c, hc⟩ := hne (i + 2)
    exact ⟨i, a, ha, b, hb, c, hc, hab b hb, fun e => hb' (hbc b hb c hc e).1, hca c hc⟩
  by_cases hc : ∃ c ∈ L (i + 2), c ≠ lo (i + 2)
  · obtain ⟨c, hc, hc'⟩ := hc
    obtain ⟨b, hb⟩ := hne (i + 1)
    exact ⟨i, a, ha, b, hb, c, hc, hab b hb, fun e => hc' (hbc b hb c hc e).2, hca c hc⟩
  push Not at hb hc
  exact absurd ⟨Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hne _, hb⟩, Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hne _, hc⟩⟩ h3

/-- All prohibitions touch different rays: failure needs two forced lists. -/
theorem two_forced (hne : ∀ i, (L i).Nonempty)
    (hf : ∀ i, ∀ a ∈ L i, ∀ b ∈ L (i + 1), G.Adj a b → a = hi i ∧ b = lo (i + 1)) (hd : ∀ i, hi i ≠ lo i)
    (hno : ¬Solved G L) : ∃ i j, i ≠ j ∧ L i = {hi i} ∧ L j = {lo j} := by
  by_cases hN : ∃ i, ∃ a ∈ L i, a ≠ hi i ∧ a ≠ lo i
  · obtain ⟨i, a, ha, h1, h2⟩ := hN
    by_contra hcon
    exact hno (solved_of_free hne hf ha h1 h2 fun h3 => hcon ⟨i + 1, i + 2, ne12 i, h3⟩)
  push Not at hN
  have h1 : ∃ i, lo i ∉ L i := by
    by_contra! hcon
    exact hno ⟨0, lo 0, hcon 0, lo (0 + 1), hcon _, lo (0 + 2), hcon _, fun e => hd 0 (hf 0 _ (hcon 0) _ (hcon _) e).1.symm,
      fun e => hd 1 (hf 1 _ (hcon 1) _ (hcon 2) e).1.symm, fun e => hd 2 (hf 2 _ (hcon 2) _ (hcon 0) e).1.symm⟩
  have h2 : ∃ i, hi i ∉ L i := by
    by_contra! hcon
    exact hno ⟨0, hi 0, hcon 0, hi (0 + 1), hcon _, hi (0 + 2), hcon _, fun e => hd 1 (hf 0 _ (hcon 0) _ (hcon _) e).2,
      fun e => hd 2 (hf 1 _ (hcon 1) _ (hcon 2) e).2, fun e => hd 0 (hf 2 _ (hcon 2) _ (hcon 0) e).2⟩
  obtain ⟨i, hi'⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have e1 : L i = {hi i} := Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hne i, fun a ha => by
    by_contra h
    exact hi' (hN i a ha h ▸ ha)⟩
  have e2 : L j = {lo j} := Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hne j, fun a ha => by
    by_contra h
    by_cases h' : a = hi j
    · exact hj (h' ▸ ha)
    · exact h (hN j a ha h')⟩
  exact ⟨i, j, fun e => by
    subst e
    rw [e1] at e2
    exact hd i (Finset.singleton_injective e2), e1, e2⟩

end Lists

/-- **Section 5.**  Some `p`, `q` that are not orthogonal leave a choice from the three single bases. -/
theorem Config.exists_choice (h : Config G X Y B) : ∃ p ∈ X, ∃ q ∈ Y, ¬G.Adj p q ∧ Solved G (left G B p q) := by
  have hne1 : ∀ i : Fin 3, i ≠ i + 1 := by decide
  choose hi lo' hhi hlo' hf' using fun i => h.one_pair (hne1 i)
  let lo : Fin 3 → V := fun i => lo' (i + 2)
  have hlo : ∀ i, lo i ∈ B i := fun i => by have := hlo' (i + 2); rwa [cyc] at this
  have hll : ∀ i, lo (i + 1) = lo' i := fun i => by
    have : i + 1 + 2 = i := by revert i; decide
    simp only [lo, this]
  have hf : ∀ p q i, ∀ a ∈ left G B p q i, ∀ b ∈ left G B p q (i + 1), G.Adj a b → a = hi i ∧ b = lo (i + 1) :=
    fun p q i a ha b hb e => by
      rw [hll]; exact hf' i a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 e
  by_contra! hno
  set N := (X ×ˢ Y).filter fun p => ¬G.Adj p.1 p.2
  have hN : 15 ≤ N.card := h.card_free
  have hN' : ∀ p ∈ N, p ∈ X ×ˢ Y ∧ ¬Solved G (left G B p.1 p.2) ∧ ∀ i, (left G B p.1 p.2 i).Nonempty := fun p hp => by
    obtain ⟨m, a⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 m
    exact ⟨m, hno _ hp _ hq a, h.left_nonempty hp hq⟩
  by_cases hd : ∀ i, hi i ≠ lo i
  · have hsub : N ⊆ (Finset.univ : Finset (Fin 3)).offDiag.biUnion fun ij => force G X Y B ij.1 (hi ij.1) ∩ force G X Y B ij.2 (lo ij.2) := by
      intro p hp
      obtain ⟨m, a, b⟩ := hN' p hp
      obtain ⟨i, j, hij, e1, e2⟩ := two_forced b (hf p.1 p.2) hd a
      exact Finset.mem_biUnion.2 ⟨(i, j), by simpa using hij, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨m, e1⟩, Finset.mem_filter.2 ⟨m, e2⟩⟩⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_card_nsmul _ _ 2 fun ij hij => h.card_force_two (by simpa using hij) (hhi _) (hlo _)))
    have h2 : (Finset.univ : Finset (Fin 3)).offDiag.card = 6 := by decide
    rw [h2] at h1
    simp only [smul_eq_mul] at h1
    omega
  · push Not at hd
    obtain ⟨i, hd⟩ := hd
    have hsub : N ⊆ force G X Y B i (hi i) ∪ (force G X Y B (i + 1) (hi (i + 1)) ∩ force G X Y B (i + 2) (lo (i + 2))) := by
      intro p hp
      obtain ⟨m, a, b⟩ := hN' p hp
      by_contra hcon
      rw [Finset.mem_union, not_or] at hcon
      have : ∃ c ∈ left G B p.1 p.2 i, c ≠ hi i := by
        by_contra! hc
        exact hcon.1 (Finset.mem_filter.2 ⟨m, Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨b i, hc⟩⟩)
      obtain ⟨c, hc, hc'⟩ := this
      exact a (solved_of_free b (hf p.1 p.2) hc hc' (hd ▸ hc') fun e =>
        hcon.2 (Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨m, e.1⟩, Finset.mem_filter.2 ⟨m, e.2⟩⟩))
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := h.card_force (hhi i)
    have h3 := h.card_force_two (ne12 i) (hhi (i + 1)) (hlo (i + 2))
    omega

end SharedDegree.FiveFive
