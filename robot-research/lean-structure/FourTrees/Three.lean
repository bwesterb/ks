import FourTrees.Groups

/-!
# Sections 1 to 3: what exactly three trees force

`V`: rays, `Φ`: frames, `S`: "in one class", `I`: "the turn at this ray is integral".  The hypotheses are collected in `Tight`.
-/

open SimpleGraph IntegralTurns
open Classical

namespace FourTrees

variable {V Φ : Type} [Fintype V] [Fintype Φ] {mem : V → Φ → Prop} {S : Φ → Φ → Prop} {I : V → Φ → Φ → Prop}

variable {K : V → Φ → Prop} (T : Tight mem S I) (hK : Selection mem I K)
include T hK

theorem Tight.size_le (c : Group mem S) : size mem S c ≤ 3 := T.three K hK ▸ FourTrees.size_le T.rigid (hK.thin T.agrees) c

/-- **Switching the kept incidence** (section 2).  At `v` the frames `B` (kept) and `C` are different and of one class.  Then every walk from `v` to a
frame of a full group starts with `B`. -/
theorem Tight.away {v : V} {B C F₀ G : Φ} (hB : K v B) (hC : mem v C) (ne : B ≠ C) (s : S B C) (hG : Full mem S G) (h0 : K v F₀)
    (q : (keptGraph K).Walk (.inr F₀) (.inr G)) (hq : .inl v ∉ q.support) : F₀ = B := by
  by_contra h
  have hr := T.rigid
  have hI := T.agrees
  have hT := hK.thin hI
  have mB := hK.sub _ _ hB
  have nC : ¬K v C := fun k => ne (hT.only _ _ _ hB k s)
  let K' : V → Φ → Prop := fun w F => (K w F ∧ ¬(w = v ∧ F = B)) ∨ (w = v ∧ F = C)
  have hK' : Selection mem I K' := by
    refine ⟨?_, fun w F hF => ?_, ?_⟩
    · rintro w F (⟨k, -⟩ | ⟨rfl, rfl⟩)
      exacts [hK.sub _ _ k, hC]
    · obtain ⟨H, k1, k2⟩ := hK.one w F hF
      by_cases e : w = v ∧ H = B
      · obtain ⟨rfl, rfl⟩ := e
        exact ⟨C, Or.inr ⟨rfl, rfl⟩, (hI _ _ _ hF hC).2 (hr.equiv.trans ((hI _ _ _ hF mB).1 k2) s)⟩
      · exact ⟨H, Or.inl ⟨k1, e⟩, k2⟩
    · rintro w F H (⟨k, a⟩ | ⟨rfl, rfl⟩) (⟨k', a'⟩ | ⟨e, rfl⟩) i
      · exact hK.only _ _ _ k k' i
      · subst e
        have := (hI _ _ _ (hK.sub _ _ k) hC).1 i
        exact absurd ⟨rfl, hT.only _ _ _ k hB (hr.equiv.trans this (hr.equiv.symm s))⟩ a
      · have := (hI _ _ _ hC (hK.sub _ _ k')).1 i
        exact absurd ⟨rfl, hT.only _ _ _ k' hB (hr.equiv.trans (hr.equiv.symm this) (hr.equiv.symm s))⟩ a'
      · rfl
  have same : ∀ w F, w ≠ v → K w F → K' w F := fun w F hw k => Or.inl ⟨k, fun e => hw e.1⟩
  have out := hT.left_out hr hC nC
  obtain ⟨G', g1, ⟨r⟩⟩ := meets hr hT (T.three K hK) hG (.inr C)
  have r1 := reach_change same r fun k => out ⟨(r.takeUntil _ k).reverse⟩
  have r2 := reach_change same q hq
  have e1 : (keptGraph K').Adj (.inl v) (.inr F₀) := Or.inl ⟨h0, fun e => h e.2⟩
  have e2 : (keptGraph K').Adj (.inl v) (.inr C) := Or.inr ⟨rfl, rfl⟩
  have e : G = G' := (hK'.thin hI).same_tree hr (r2.symm.trans (e1.reachable.symm.trans (e2.reachable.trans r1))) (group_class hr.equiv g1.symm)
  subst e
  exact out ((Adj.reachable (show (keptGraph K).Adj (.inl v) (.inr F₀) from h0)).trans (Reachable.trans ⟨q⟩ (Reachable.symm ⟨r⟩)))

/-- **`δ = 0` at every ray of a trimmed tree** (section 2): all its incidences are kept. -/
theorem Tight.kept {v : V} {F : Φ} (h : Trimmed mem S K v F) {C : Φ} (hC : mem v C) : K v C := by
  by_contra nC
  obtain ⟨B, hB, i⟩ := hK.one v C hC
  have s := T.rigid.equiv.symm ((T.agrees _ _ _ hC (hK.sub _ _ hB)).1 i)
  have ne : B ≠ C := fun e => nC (e ▸ hB)
  obtain ⟨G, H, hG, hH, -, p, hp, he⟩ := h
  obtain ⟨w₁, w₂, h12, e1, e2, ⟨q1, a1⟩, q2, a2⟩ := inner_sides p hp (.inl v) (p.fst_mem_support_of_mem_edges he) (by simp) (by simp)
  have k1 := p.adj_of_mem_edges e1
  have k2 := p.adj_of_mem_edges e2
  rcases w₁ with w | F₁
  · exact k1.elim
  rcases w₂ with w | F₂
  · exact k2.elim
  exact h12 (congrArg _ ((T.away hK hB hC ne s hG k1 q1 a1).trans (T.away hK hB hC ne s hH k2 q2 a2).symm))

theorem Tight.delta_zero {v : V} {F : Φ} (h : Trimmed mem S K v F) : delta mem I v = 0 := by
  rw [(delta_eq T.rigid.equiv T.agrees hK v).1, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  exact fun C hC => mem_framesAt.2 (T.kept hK h (mem_framesAt.1 hC))

omit T hK [Fintype V] in
theorem trimmed_sub {v : V} {F : Φ} (h : Trimmed mem S K v F) : K v F := by
  obtain ⟨G, H, -, -, -, p, -, he⟩ := h
  exact p.adj_of_mem_edges he

/-- A ray in two different frames of one class is in no trimmed tree. -/
theorem Tight.link_not {v : V} {F G H : Φ} (ne : F ≠ G) (s : S F G) (h1 : mem v F) (h2 : mem v G) : ¬Trimmed mem S K v H := fun h =>
  ne ((hK.thin T.agrees).only v F G (T.kept hK h h1) (T.kept hK h h2) s)

theorem Tight.delta_pos {v : V} {F G : Φ} (ne : F ≠ G) (s : S F G) (h1 : mem v F) (h2 : mem v G) : 0 < delta mem I v := by
  rw [(delta_eq T.rigid.equiv T.agrees hK v).1, Finset.card_pos]
  by_cases k : K v F
  · exact ⟨G, Finset.mem_sdiff.2 ⟨mem_framesAt.2 h2, fun k' => ne ((hK.thin T.agrees).only v F G k (mem_framesAt.1 k') s)⟩⟩
  · exact ⟨F, Finset.mem_sdiff.2 ⟨mem_framesAt.2 h1, fun k' => k (mem_framesAt.1 k')⟩⟩

omit hK in
/-- Three different rays of a frame are all its rays. -/
theorem Tight.rays {F : Φ} {a b c : V} (ha : mem a F) (hb : mem b F) (hc : mem c F) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ({v | mem v F} : Finset V) = {a, b, c} ∧ ({v | mem v F} : Finset V).card = 3 := by
  have e : ({a, b, c} : Finset V).card = 3 := Finset.card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩
  have : ({a, b, c} : Finset V) = ({v | mem v F} : Finset V) := by
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [e]; exact T.le_three F)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases hv with rfl | rfl | rfl <;> assumption
  exact ⟨this.symm, by rw [← this, e]⟩

/-- A frame has at most two incidences in the trimmed trees. -/
theorem Tight.degree_two (F : Φ) : ({v | Trimmed mem S K v F} : Finset V).card ≤ 2 := by
  by_contra hn
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := Finset.two_lt_card.1 (not_le.1 hn)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  have m := fun {v} (h : Trimmed mem S K v F) => hK.sub _ _ (trimmed_sub h)
  obtain ⟨e, e'⟩ := T.rays (m ha) (m hb) (m hc) ab ac bc
  have := T.two F e'
  rw [e, Finset.sum_eq_zero] at this
  · omega
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [T.delta_zero hK ha, T.delta_zero hK hb, T.delta_zero hK hc]

omit T hK [Fintype V] in
/-- From an incidence of a trimmed tree a walk leads away from the frame to a frame of a full group. -/
theorem trimmed_out {v : V} {F : Φ} (h : Trimmed mem S K v F) : ∃ G, Full mem S G ∧ ∃ q : (keptGraph K).Walk (.inl v) (.inr G), .inr F ∉ q.support := by
  obtain ⟨G, H, hG, hH, -, p, hp, he⟩ := h
  rcases edge_sides p hp _ _ he with ⟨q, r, h1, -⟩ | ⟨q, r, -, h2⟩
  exacts [⟨G, hG, q, h1⟩, ⟨H, hH, r, h2⟩]

/-- **Every frame of a full group is a leaf of its trimmed tree** (section 2). -/
theorem Tight.leaf {F : Φ} (hF : Full mem S F) : ({v | Trimmed mem S K v F} : Finset V).card ≤ 1 := by
  have hr := T.rigid
  have hT := hK.thin T.agrees
  refine Finset.card_le_one.2 fun y₁ h1 y₂ h2 => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  by_contra hne
  obtain ⟨P, FP, s, x, xF, xP⟩ := exists_link (mem := mem) (S := S) (F := F) (by rw [show size mem S _ = 3 from hF]; norm_num)
  have hx1 : y₁ ≠ x := fun e => T.link_not hK FP s xF xP (e ▸ h1)
  have hx2 : y₂ ≠ x := fun e => T.link_not hK FP s xF xP (e ▸ h2)
  have m1 := hK.sub _ _ (trimmed_sub h1)
  have m2 := hK.sub _ _ (trimmed_sub h2)
  have F3 := (T.rays m1 m2 xF hne hx1 hx2).2
  -- `P` is a pair
  have P2 : ∀ a b, mem a P → mem b P → a ≠ x → b ≠ x → a = b := fun a b ha hb hax hbx => by
    by_contra hab
    exact FP (T.single x F P (T.delta_pos hK FP s xF xP) xF xP F3 (T.rays ha hb xP hab hax hbx).2)
  have s' := hr.equiv.symm s
  -- from `P` all walks to full groups start with its other ray
  have start : ∀ (y : V) (Q' : Φ), Full mem S Q' → K y F → (∃ q : (keptGraph K).Walk (.inl y) (.inr Q'), .inr F ∉ q.support) →
      ∃ Q z a c, S Q Q' ∧ z ≠ x ∧ mem z P ∧ Chain mem S z a P Q ∧ Chain mem S y c F Q' := by
    rintro y Q' hQ hy ⟨q, hq⟩
    obtain ⟨c, hc⟩ := chain_start hT hy q hq
    obtain ⟨Q, g, r⟩ := meets hr hT (T.three K hK) hQ (.inr P)
    have sQ := group_class hr.equiv g
    have ne : P ≠ Q := fun e => hr.closed _ _ _ _ hc (hr.equiv.trans s (e ▸ sQ))
    obtain ⟨z, k1, q', hq'⟩ := first_ray ne r
    have hzx : z ≠ x := by
      rintro rfl
      obtain ⟨F₀, k2, q2, hq2⟩ := first_step ⟨q'⟩
      have hQ' : Full mem S Q := by unfold Full; rw [g]; exact hQ
      have e := T.away hK k1 xF FP.symm s' hQ' k2 q2 hq2
      -- `q2` starts at `P`, so `Q` is reached from `P` both ways
      subst e
      exact hq' (by
        have hac := hT.acyclic hr
        classical
        have p1 := q'.bypass_isPath
        have := (Walk.cons (show (keptGraph K).Adj (.inl z) (.inr F₀) from k2) q2.bypass)
        have p2 : (Walk.cons (show (keptGraph K).Adj (.inl z) (.inr F₀) from k2) q2.bypass).IsPath :=
          (Walk.cons_isPath_iff _ _).2 ⟨q2.bypass_isPath, fun k => hq2 (q2.support_bypass_subset k)⟩
        have e := hac.path_unique ⟨_, p1⟩ ⟨_, p2⟩
        have e := congrArg Subtype.val e
        refine q'.support_bypass_subset ?_
        rw [show q'.bypass = _ from e]; simp)
    obtain ⟨a, ha⟩ := chain_start hT k1 q' hq'
    exact ⟨Q, z, a, c, sQ, hzx, hK.sub _ _ k1, ha, hc⟩
  obtain ⟨R₁, f1, w1⟩ := trimmed_out h1
  obtain ⟨R₂, f2, w2⟩ := trimmed_out h2
  obtain ⟨Q₁, z₁, a₁, c₁, b1, b2, b3, b4, b5⟩ := start y₁ R₁ f1 (trimmed_sub h1) w1
  obtain ⟨Q₂, z₂, a₂, c₂, d1, d2, d3, d4, d5⟩ := start y₂ R₂ f2 (trimmed_sub h2) w2
  obtain rfl := P2 _ _ b3 d3 b2 d2
  exact hne (T.steers P F Q₁ R₁ Q₂ R₂ x z₁ y₁ y₂ _ _ _ _ xP xF s' b1 d1 b2 hx1 hx2 b4 d4 b5 d5)

/-- **An inner frame of a trimmed tree is a group of its own** (section 3). -/
theorem Tight.inner {F : Φ} (hF : ¬Full mem S F) {v : V} (h : Trimmed mem S K v F) : size mem S (groupOf mem S F) = 1 := by
  by_contra h1
  have hr := T.rigid
  have hT := hK.thin T.agrees
  obtain ⟨G₀, FG, s, x, xF, xG⟩ := exists_link h1
  obtain ⟨G, H, hG, hH, hGH, p, hp, he⟩ := h
  obtain ⟨w₁, w₂, h12, e1, e2, -⟩ := inner_sides p hp (.inr F) (p.snd_mem_support_of_mem_edges he)
    (fun e => hF (Sum.inr.inj e ▸ hG)) (fun e => hF (Sum.inr.inj e ▸ hH))
  have k1 := p.adj_of_mem_edges e1
  have k2 := p.adj_of_mem_edges e2
  rcases w₁ with v₁ | F₁
  swap; · exact k1.elim
  rcases w₂ with v₂ | F₂
  swap; · exact k2.elim
  have t1 : Trimmed mem S K v₁ F := ⟨G, H, hG, hH, hGH, p, hp, by rw [Sym2.eq_swap]; exact e1⟩
  have t2 : Trimmed mem S K v₂ F := ⟨G, H, hG, hH, hGH, p, hp, by rw [Sym2.eq_swap]; exact e2⟩
  have hx1 : x ≠ v₁ := fun e => T.link_not hK FG s xF xG (e ▸ t1)
  have hx2 : x ≠ v₂ := fun e => T.link_not hK FG s xF xG (e ▸ t2)
  have h12 : v₁ ≠ v₂ := fun e => h12 (e ▸ rfl)
  obtain ⟨r1, r2⟩ := T.rays xF (hK.sub _ _ (trimmed_sub t1)) (hK.sub _ _ (trimmed_sub t2)) hx1 hx2 h12
  have d := T.two F r2
  rw [r1, Finset.sum_insert (by simp [hx1, hx2]), Finset.sum_pair h12, T.delta_zero hK t1, T.delta_zero hK t2, add_zero, add_zero,
    (delta_eq hr.equiv T.agrees hK x).1] at d
  obtain ⟨C₁, C₂, c12, e⟩ := Finset.card_eq_two.1 d
  have c1 := Finset.mem_sdiff.1 (e ▸ Finset.mem_insert_self C₁ {C₂} : C₁ ∈ framesAt mem x \ framesAt K x)
  have c2 := Finset.mem_sdiff.1 (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self C₂) : C₂ ∈ framesAt mem x \ framesAt K x)
  simp only [mem_framesAt] at c1 c2
  -- all walks from `x` to full groups start with one frame `F₀`
  obtain ⟨G', g, r⟩ := meets hr hT (T.three K hK) hG (.inl x)
  have hG' : Full mem S G' := by unfold Full; rw [g]; exact hG
  obtain ⟨F₀, f1, q, hq⟩ := first_step r
  have mF := hK.sub _ _ f1
  have key : ∀ A B, A ≠ B → mem x A → mem x B → S A B → S F₀ A := fun A B ab hA hB sab => by
    by_cases k : K x A
    · rw [T.away hK k hB ab sab hG' f1 q hq]; exact hr.equiv.refl _
    · obtain ⟨B', b1, b2⟩ := hK.one x A hA
      have b3 := (T.agrees _ _ _ hA (hK.sub _ _ b1)).1 b2
      rw [T.away hK b1 hA (fun e => k (e ▸ b1)) (hr.equiv.symm b3) hG' f1 q hq]; exact hr.equiv.symm b3
  have left : ∀ C, mem x C → ¬K x C → S F₀ C := fun C hC k => by
    obtain ⟨B', b1, b2⟩ := hK.one x C hC
    exact key C B' (fun e => k (e ▸ b1)) hC (hK.sub _ _ b1) ((T.agrees _ _ _ hC (hK.sub _ _ b1)).1 b2)
  have gF := group_of_common hr.equiv (key F G₀ FG xF xG s) mF xF
  have g1 := group_of_common hr.equiv (left C₁ c1.1 c1.2) mF c1.1
  have g2 := group_of_common hr.equiv (left C₂ c2.1 c2.2) mF c2.1
  exact hF (full_of_three (T.size_le hK _) gF (g1.symm.trans gF) (g2.symm.trans gF) (fun e => c1.2 (e ▸ f1)) (fun e => c2.2 (e ▸ f1)) c12)

/-- The frame of a full group is in a trimmed tree, if there are two full groups. -/
theorem Tight.full_in {F G : Φ} (hF : Full mem S F) (hG : Full mem S G) (ne : groupOf mem S F ≠ groupOf mem S G) : ∃ v, Trimmed mem S K v F := by
  obtain ⟨G', g, ⟨p⟩⟩ := meets T.rigid (hK.thin T.agrees) (T.three K hK) hG (.inr F)
  have hG' : Full mem S G' := by unfold Full; rw [g]; exact hG
  have hne : F ≠ G' := fun e => ne (e ▸ g)
  have hp := p.bypass_isPath
  generalize p.bypass = p at hp
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ c _ e p =>
    rcases c with v | F'
    · exact ⟨v, F, G', hF, hG', hne, _, hp, by rw [Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self⟩
    · exact e.elim

/-- **The trimmed trees**: with `R` rays, `W` frames and `e` incidences, `e + 3 ≥ R + W`. -/
theorem Tight.trimmed_euler : Fintype.card {v // ∃ F, Trimmed mem S K v F} + Fintype.card {F // ∃ v, Trimmed mem S K v F} ≤
    ({q | Trimmed mem S K q.1 q.2} : Finset (V × Φ)).card + 3 := by
  have hr := T.rigid
  have hT := hK.thin T.agrees
  let V' := {v // ∃ F, Trimmed mem S K v F}
  let Φ' := {F // ∃ v, Trimmed mem S K v F}
  let J : V' → Φ' → Prop := fun v F => Trimmed mem S K v.1 F.1
  let f : keptGraph J →g keptGraph K := ⟨Sum.map Subtype.val Subtype.val, by
    rintro (v | F) (w | G) h
    · exact h.elim
    · exact (trimmed_sub (show Trimmed mem S K v.1 G.1 from h) : K v.1 G.1)
    · exact (trimmed_sub (show Trimmed mem S K w.1 F.1 from h) : K w.1 F.1)
    · exact h.elim⟩
  have hf : Function.Injective f := Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩
  have ac : (keptGraph J).IsAcyclic := (hT.acyclic hr).comap f hf
  have eu := euler ac
  -- a walk in the trimmed trees
  have lift : ∀ {a b : V ⊕ Φ} (p : (keptGraph K).Walk a b), (∀ v F, s(.inl v, .inr F) ∈ p.edges → Trimmed mem S K v F) →
      ∀ a' b' : V' ⊕ Φ', f a' = a → f b' = b → (keptGraph J).Reachable a' b' := by
    intro a b p
    induction p with
    | nil => intro _ a' b' h1 h2; rw [hf (h1.trans h2.symm)]
    | @cons a c b e p ih =>
      intro h a' b' h1 h2
      have h' : ∀ v F, s(.inl v, .inr F) ∈ p.edges → Trimmed mem S K v F := fun v F k => h v F (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ k)
      rcases a with v | F <;> rcases c with w | F'
      · exact e.elim
      · have t := h v F' (by simp)
        have := ih h' (.inr ⟨F', v, t⟩) b' rfl h2
        refine Reachable.trans (Adj.reachable ?_) this
        rcases a' with v' | G'
        · obtain rfl : v'.1 = v := Sum.inl.inj h1
          exact t
        · cases h1
      · have t := h w F (by rw [Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self)
        have := ih h' (.inl ⟨w, F, t⟩) b' rfl h2
        refine Reachable.trans (Adj.reachable ?_) this
        rcases a' with v' | G'
        · cases h1
        · obtain rfl : G'.1 = F := Sum.inr.inj h1
          exact t
      · exact e.elim
  -- each vertex is joined to a full frame
  have toFull : ∀ a : V' ⊕ Φ', ∃ G : Φ', Full mem S G.1 ∧ (keptGraph J).Reachable a (.inr G) := by
    intro a
    obtain ⟨v, F, t, ha⟩ : ∃ v F, Trimmed mem S K v F ∧ (f a = .inl v ∨ f a = .inr F) := by
      rcases a with ⟨v, F, t⟩ | ⟨F, v, t⟩
      exacts [⟨v, F, t, Or.inl rfl⟩, ⟨v, F, t, Or.inr rfl⟩]
    obtain ⟨G, H, hG, hH, hne, p, hp, he⟩ := t
    have tr : ∀ v F, s(.inl v, .inr F) ∈ p.edges → Trimmed mem S K v F := fun v F k => ⟨G, H, hG, hH, hne, p, hp, k⟩
    have hsup : f a ∈ p.support := by
      rcases ha with e | e <;> rw [e]
      exacts [p.fst_mem_support_of_mem_edges he, p.snd_mem_support_of_mem_edges he]
    have : ∃ v, Trimmed mem S K v G := by
      cases p with
      | nil => exact absurd rfl hne
      | @cons _ c _ e p =>
        rcases c with v | F'
        · exact ⟨v, tr v G (by rw [Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self)⟩
        · exact e.elim
    refine ⟨⟨G, this⟩, hG, ?_⟩
    exact (lift (p.takeUntil _ hsup) (fun v F k => tr v F (p.edges_takeUntil_subset_edges hsup k)) (.inr ⟨G, this⟩) a rfl rfl).symm
  have comps : trees J ≤ 3 := by
    rw [← T.three K hK, trees, trees]
    refine Nat.card_le_card_of_injective (ConnectedComponent.map f) ?_
    intro c d
    induction c using ConnectedComponent.ind with | _ a =>
    induction d using ConnectedComponent.ind with | _ b =>
    intro h
    rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk] at h
    have h := ConnectedComponent.eq.1 h
    refine ConnectedComponent.eq.2 ?_
    obtain ⟨G, g1, g2⟩ := toFull a
    obtain ⟨H, h1, h2⟩ := toFull b
    refine g2.trans (Reachable.trans ?_ h2.symm)
    by_cases e : G = H
    · rw [e]
    · have r : (keptGraph K).Reachable (.inr G.1) (.inr H.1) := ((g2.map f).symm.trans h).trans (h2.map f)
      obtain ⟨p⟩ := r
      exact lift p.bypass (fun v F k => ⟨G.1, H.1, g1, h1, fun k => e (Subtype.ext k), _, p.bypass_isPath, k⟩) _ _ rfl rfl
  have cnt : ∑ v, (framesAt J v).card = ({q | Trimmed mem S K q.1 q.2} : Finset (V × Φ)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun q _ => (q.1.1, q.2.1)) (fun q hq => ?_) (fun q _ q' _ e => ?_) fun q hq => ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_framesAt (mem := J)).1 (Finset.mem_sigma.1 hq).2⟩
    · obtain ⟨a, b⟩ := q
      obtain ⟨a', b'⟩ := q'
      have h1 : a = a' := Subtype.ext (congrArg Prod.fst e)
      have h2 : b = b' := Subtype.ext (congrArg Prod.snd e)
      rw [h1, h2]
    · have t := (Finset.mem_filter.1 hq).2
      exact ⟨⟨⟨q.1, q.2, t⟩, ⟨q.2, q.1, t⟩⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, (mem_framesAt (mem := J)).2 t⟩, rfl⟩
  rw [cnt] at eu
  change Fintype.card V' + Fintype.card Φ' ≤ _
  omega

omit hK in
/-- **Sections 1 to 3, any number of rays and frames.**  Three trees, at most `k` frames at each ray, and `2 D ≥ F + 2` (`D = ∑ δ`, `F` the number of
frames).  Then for some numbers `a` (full groups) and `s` (groups of one frame): `a + F ≥ s + 2 D`, `3 a + s ≤ F` and `3 a ≤ 3 k + (k - 2) s`. -/
theorem Tight.count (hex : ∃ K, Selection mem I K) {k : ℕ} (hk : ∀ v, (framesAt mem v).card ≤ k + 2) (hD : Fintype.card Φ + 2 ≤ 2 * ∑ v, delta mem I v) :
    ∃ a s : ℕ, s + 2 * ∑ v, delta mem I v ≤ a + Fintype.card Φ ∧ 3 * a + s ≤ Fintype.card Φ ∧ 3 * a ≤ 3 * (k + 2) + k * s := by
  obtain ⟨K, hK⟩ := hex
  obtain ⟨a, a1, a2, a3⟩ := count_groups T.rigid T.agrees hK T.tri (T.size_le hK)
  refine ⟨a, _, a2, a3, ?_⟩
  have eu := T.trimmed_euler hK
  set s := ({F | size mem S (groupOf mem S F) = 1} : Finset Φ).card
  set R := Fintype.card {v // ∃ F, Trimmed mem S K v F} with hR
  -- all full frames are in the trimmed trees
  have two : ∀ F, Full mem S F → ∃ v, Trimmed mem S K v F := by
    intro F hF
    by_contra hn
    have : ∀ G, Full mem S G → groupOf mem S G = groupOf mem S F := fun G hG => by
      by_contra e; exact hn (T.full_in hK hF hG fun k => e k.symm)
    have : ({F | Full mem S F} : Finset Φ).card ≤ 3 := by
      refine le_trans (Finset.card_le_card fun G hG => ?_) (T.size_le hK (groupOf mem S F))
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this G (Finset.mem_filter.1 hG).2⟩
    omega
  let A : Finset Φ := {F | Full mem S F}
  let B : Finset Φ := {F | ¬Full mem S F ∧ ∃ v, Trimmed mem S K v F}
  have hB : B.card ≤ s := Finset.card_le_card fun F hF => by
    obtain ⟨h1, v, h2⟩ := (Finset.mem_filter.1 hF).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, T.inner hK h1 h2⟩
  have dis : Disjoint A B := Finset.disjoint_left.2 fun F h h' => (Finset.mem_filter.1 h').2.1 (Finset.mem_filter.1 h).2
  have un : ({F | ∃ v, Trimmed mem S K v F} : Finset Φ) = A ∪ B := by
    ext F
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : Full mem S F <;> simp [h, two]
  have cW : Fintype.card {F // ∃ v, Trimmed mem S K v F} = 3 * a + B.card := by
    rw [Fintype.card_subtype, un, Finset.card_union_of_disjoint dis, a1]
  set e := ({q | Trimmed mem S K q.1 q.2} : Finset (V × Φ)).card
  have e1 : e ≤ 3 * a + 2 * B.card := by
    have : e = ∑ F ∈ A ∪ B, ({v | Trimmed mem S K v F} : Finset V).card := by
      rw [← un]
      refine (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) fun q hq => ?_).trans (Finset.sum_congr rfl fun F _ => ?_)
      · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, q.1, (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2⟩)
      · refine Finset.card_bij (fun q _ => q.1) (fun q hq => ?_) (fun q hq q' hq' h => ?_) fun v hv => ?_
        · obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hq
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h1).2⟩
        · exact Prod.ext h ((Finset.mem_filter.1 hq).2.trans (Finset.mem_filter.1 hq').2.symm)
        · exact ⟨(v, F), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩, rfl⟩, rfl⟩
    rw [this, Finset.sum_union dis, ← a1, mul_comm 2]
    refine Nat.add_le_add ?_ ?_
    · simpa using Finset.sum_le_card_nsmul A _ 1 fun F hF => T.leaf hK (Finset.mem_filter.1 hF).2
    · simpa using Finset.sum_le_card_nsmul B _ 2 fun F _ => T.degree_two hK F
  have e2 : e ≤ R * (k + 2) := by
    have : e = ∑ v ∈ ({v | ∃ F, Trimmed mem S K v F} : Finset V), ({F | Trimmed mem S K v F} : Finset Φ).card := by
      refine (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) fun q hq => ?_).trans (Finset.sum_congr rfl fun v _ => ?_)
      · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, q.2, (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2⟩)
      · refine Finset.card_bij (fun q _ => q.2) (fun q hq => ?_) (fun q hq q' hq' h => ?_) fun F hF => ?_
        · obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hq
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h1).2⟩
        · exact Prod.ext ((Finset.mem_filter.1 hq).2.trans (Finset.mem_filter.1 hq').2.symm) h
        · exact ⟨(v, F), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hF).2⟩, rfl⟩, rfl⟩
    rw [this, hR, Fintype.card_subtype, ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => (Finset.card_le_card fun F hF => ?_).trans (hk v)
    exact mem_framesAt.2 (hK.sub _ _ (trimmed_sub (Finset.mem_filter.1 hF).2))
  rw [cW] at eu
  -- the numbers: `R ≤ 3 + h` and `3 a + h ≤ (k + 1) R + 3`, with `h` the number of inner frames
  have r1 : R ≤ B.card + 3 := by omega
  have r2 : R * (k + 1) ≤ (B.card + 3) * (k + 1) := Nat.mul_le_mul_right _ r1
  have r3 : k * B.card ≤ k * s := Nat.mul_le_mul_left _ hB
  nlinarith

end FourTrees
