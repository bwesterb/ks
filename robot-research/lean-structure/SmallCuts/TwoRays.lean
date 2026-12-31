import SmallCuts.EqualAll
import SmallCuts.Implies

/-! # Cuts of two rays (054b) -/

open Classical
open scoped InnerProductSpace
open TriangleRules BowTies OneCut

namespace SmallCuts

variable {V : Type} {x : V → E} {p q : V} {A B : Set V}

/-! ### Two rays that are always equal -/

/-- **On at most fourteen rays two different rays that are always equal are always 0.**  The rays need not lie in bases. -/
theorem equal_zero [Fintype V] (hx : IsRays x) (hB : B.ncard ≤ 14) {a b : V} (ab : a ≠ b)
    (he : ∀ c, IsColouring x B c → (a ∈ c ↔ b ∈ c)) : ∀ c, IsColouring x B c → a ∉ c := by
  intro c hc ac
  have bc := (he c hc).1 ac
  -- the rays in bases
  let U : Set V := {v | ∃ T, IsBase x T ∧ (∀ i, T i ∈ B) ∧ ∃ i, T i = v}
  have UB : U ⊆ B := by rintro v ⟨T, -, h, i, rfl⟩; exact h i
  have drop : ∀ u, u ∉ U → IsColouring x B (c \ {u}) := fun u hu =>
    ⟨fun v hv => hc.subset hv.1, fun v hv w hw => hc.not_orth v hv.1 w hw.1, fun T hT hTB => by
      obtain ⟨i, hi⟩ := hc.meets T hT hTB
      exact ⟨i, hi, fun e => hu ⟨T, hT, hTB, i, e⟩⟩⟩
  have aU : a ∈ U := by
    by_contra h
    exact ((he _ (drop a h)).2 ⟨bc, ab.symm⟩).2 rfl
  have bU : b ∈ U := by
    by_contra h
    exact ((he _ (drop b h)).1 ⟨ac, ab⟩).2 rfl
  have hU : Fintype.card U ≤ 14 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard UB (Set.toFinite _)).trans hB
  let g : Fin (Fintype.card U) → V := fun i => ((Fintype.equivFin U).symm i).1
  have inj : Function.Injective g := fun i j e => (Fintype.equivFin U).symm.injective (Subtype.ext e)
  have sur : ∀ v ∈ U, ∃ i, g i = v := fun v hv => ⟨Fintype.equivFin U ⟨v, hv⟩, by simp [g]⟩
  let G : SimpleGraph (Fin (Fintype.card U)) := (orthGraph x).comap g
  have hsq : SevenApart.NoSquare G := fun a b c d ac bd h1 h2 h3 h4 => noSquare_orthGraph hx _ _ _ _ (inj.ne ac) (inj.ne bd) h1 h2 h3 h4
  have tri : ∀ T, IsBase x T → (∀ i, T i ∈ B) → ∃ t : Fin 3 → Fin (Fintype.card U), (∀ i, g (t i) = T i) ∧
      G.IsNClique 3 {t 0, t 1, t 2} := by
    intro T hT hTB
    choose t ht using fun i => sur (T i) ⟨T, hT, hTB, i, rfl⟩
    have adj : ∀ i j, i ≠ j → G.Adj (t i) (t j) := fun i j hij => by
      change (orthGraph x).Adj (g (t i)) (g (t j))
      rw [ht, ht]; exact (adj_iff hx).2 (hT i j hij)
    exact ⟨t, ht, SimpleGraph.is3Clique_iff.2 ⟨_, _, _, adj 0 1 (by decide), adj 0 2 (by decide), adj 1 2 (by decide), rfl⟩⟩
  have hcov : ThreeTerminals.Covered G := by
    intro i
    obtain ⟨T, hT, hTB, k, hk⟩ := ((Fintype.equivFin U).symm i).2
    obtain ⟨t, ht, hc⟩ := tri T hT hTB
    refine ⟨_, hc, ?_⟩
    have : i = t k := inj (hk.symm.trans (ht k).symm)
    rw [this]; fin_cases k <;> simp
  obtain ⟨i, hi⟩ := sur a aU
  obtain ⟨j, hj⟩ := sur b bU
  obtain ⟨S, h1, h2, h3⟩ := equal_search _ hU G hsq hcov i j fun e => ab (by rw [← hi, ← hj, e])
  have := he (g '' S) ⟨?_, ?_, ?_⟩
  · rw [← hi, ← hj, inj.mem_set_image, inj.mem_set_image] at this
    tauto
  · rintro _ ⟨k, -, rfl⟩; exact UB ((Fintype.equivFin U).symm k).2
  · rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩ - o
    exact h1 k hk l hl ((adj_iff hx).2 o)
  · intro T hT hTB
    obtain ⟨t, ht, hc⟩ := tri T hT hTB
    obtain ⟨v, hv, hvS⟩ := h2 _ hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [⟨0, _, hvS, ht 0⟩, ⟨1, _, hvS, ht 1⟩, ⟨2, _, hvS, ht 2⟩]

/-! ### Two sides -/

theorem Sides2.pA (S : Sides2 x p q A B) : p ∈ A := ((S.meet p).2 (Or.inl rfl)).1
theorem Sides2.pB (S : Sides2 x p q A B) : p ∈ B := ((S.meet p).2 (Or.inl rfl)).2
theorem Sides2.qA (S : Sides2 x p q A B) : q ∈ A := ((S.meet q).2 (Or.inr rfl)).1
theorem Sides2.qB (S : Sides2 x p q A B) : q ∈ B := ((S.meet q).2 (Or.inr rfl)).2

theorem Sides2.symm (S : Sides2 x p q A B) : Sides2 x p q B A :=
  ⟨S.ne, fun w => (S.cover w).symm, fun w => and_comm.trans (S.meet w), S.moreB, S.moreA, fun a ha b hb h1 h2 o => S.cross b hb a ha h2 h1 (sym0 o)⟩

theorem Sides2.swap (S : Sides2 x p q A B) : Sides2 x q p A B :=
  ⟨S.ne.symm, S.cover, fun w => (S.meet w).trans or_comm, S.moreA.imp fun _ h => ⟨h.1, h.2.symm⟩, S.moreB.imp fun _ h => ⟨h.1, h.2.symm⟩, S.cross⟩

theorem Sides2.no_glue (S : Sides2 x p q A B) (hx : IsKS x) {c d : Set V} (hc : IsColouring x A c) (hd : IsColouring x B d)
    (hp : p ∈ c ↔ p ∈ d) (hq : q ∈ c ↔ q ∈ d) : False := by
  refine glue hx hc hd (fun w h1 h2 => ?_) (fun a ha b hb => S.cross a (hc.subset ha) b (hd.subset hb)) fun T hT => ?_
  · rcases (S.meet w).1 ⟨h1, h2⟩ with rfl | rfl
    exacts [hp, hq]
  · by_contra h
    push Not at h
    obtain ⟨⟨i, hi⟩, j, hj⟩ := h
    exact S.cross (T j) ((S.cover _).resolve_right hj) (T i) ((S.cover _).resolve_left hi) hj hi (hT j i fun e => hj (e ▸ (S.cover _).resolve_left hi))

section finite
variable [Fintype V]

theorem Sides2.card (S : Sides2 x p q A B) : A.ncard + B.ncard = Fintype.card V + 2 := by
  have h1 : A ∪ B = Set.univ := Set.eq_univ_of_forall S.cover
  have h2 : A ∩ B = {p, q} := Set.ext fun w => S.meet w
  rw [← Set.ncard_union_add_ncard_inter A B, h1, h2, Set.ncard_univ, Set.ncard_pair S.ne, Nat.card_eq_fintype_card]

theorem Sides2.colA (S : Sides2 x p q A B) (hx : RayCritical x) : ∃ c, IsColouring x A c := by
  obtain ⟨b, hb, h1, h2⟩ := S.moreB
  exact col hx (q := b) fun h => ((S.meet b).1 ⟨h, hb⟩).elim h1 h2

/-- **The table of 054b** for the large side `A` and the small side `B`, with the marks in the order `p`, `q`. -/
def Table2 (x : V → E) (p q : V) (A B : Set V) : Prop :=
  (typ2 x A p q = {(true, true)} ∧ typ2 x B p q = {(false, false), (false, true), (true, false)} ∧ IsClifton x B p q ∧ B.ncard = 8 ∧ 29 ≤ Fintype.card V) ∨
    (typ2 x A p q = {(true, false)} ∧ typ2 x B p q = {(false, false), (false, true), (true, true)} ∧ IsImplies x B p q ∧ B.ncard = 10 ∧
      Fintype.card V = 31 ∧ A.ncard = 23)

/-- If the side `A` forces `p` to 1, the table holds. -/
theorem Sides2.table_of_one (S : Sides2 x p q A B) (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23)
    (hn : Fintype.card V ≤ 31) (h1 : AllOne x A p) : ¬Orth x p q ∧ Table2 x p q A B := by
  have hr := hx.ks.isRays
  have hA := h1.card hr h23 S.pA
  have hc := S.card
  obtain ⟨c0, hc0⟩ := S.colA hx
  obtain ⟨d0, hd0, pd0⟩ := one_one (A := B) hr h20 (by omega) S.pB
  have npq : ¬Orth x p q := fun o => by
    have e1 : q ∉ c0 := fun k => hc0.not_orth p (h1 _ hc0) q k S.ne o
    have e2 : q ∉ d0 := fun k => hd0.not_orth p pd0 q k S.ne o
    exact S.no_glue hx.ks hc0 hd0 (iff_of_true (h1 _ hc0) pd0) (iff_of_false e1 e2)
  refine ⟨npq, ?_⟩
  have single : ∀ {s : Bool}, (∀ c, IsColouring x A c → (s = true ↔ q ∈ c)) → typ2 x A p q = {(true, s)} := by
    intro s hs
    ext ⟨a, b⟩
    simp only [typ2, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨c, hc, e1, e2⟩
      have := hs c hc
      exact ⟨e1.2 (h1 c hc), Bool.eq_iff_iff.2 (e2.trans this.symm)⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨c0, hc0, iff_of_true rfl (h1 c0 hc0), hs c0 hc0⟩
  by_cases qd : q ∈ d0
  · -- `A` allows only 10
    have q0 : ∀ c, IsColouring x A c → q ∉ c := fun c hc k => S.no_glue hx.ks hc hd0 (iff_of_true (h1 c hc) pd0) (iff_of_true k qd)
    have h10 : No10 x B p q := fun d hd k => by
      by_contra k'
      exact S.no_glue hx.ks hc0 hd (iff_of_true (h1 _ hc0) k) (iff_of_false (q0 _ hc0) k')
    have h := implies_exact hr (by omega) S.pB S.qB S.ne npq h10
    have h' := h.card
    refine Or.inr ⟨single fun c hc => iff_of_false (by decide) (q0 c hc), ?_, h, h', by omega, by omega⟩
    rw [h.typ]; ext ⟨a, b⟩; cases a <;> cases b <;> simp
  · -- `A` allows only 11
    have q1 : ∀ c, IsColouring x A c → q ∈ c := fun c hc => by
      by_contra k
      exact S.no_glue hx.ks hc hd0 (iff_of_true (h1 c hc) pd0) (iff_of_false k qd)
    obtain ⟨T, hT, h⟩ := clifton_inside hr (B := B) (by omega) S.pB S.qB S.ne npq fun d hd k k' =>
      S.no_glue hx.ks hc0 hd (iff_of_true (h1 _ hc0) k) (iff_of_true (q1 _ hc0) k')
    have pT : p ∈ T := by obtain ⟨f, hf, rfl, -⟩ := h; rw [hf.2.1]; exact ⟨_, rfl⟩
    have qT : q ∈ T := by obtain ⟨f, hf, -, rfl⟩ := h; rw [hf.2.1]; exact ⟨_, rfl⟩
    have e : T = B := by
      refine Set.Subset.antisymm hT fun w hw => ?_
      have := full_of_uncol hx (A := A ∪ T) (fun c hc => ?_) w
      · rcases this with k | k
        · rcases (S.meet w).1 ⟨k, hw⟩ with rfl | rfl <;> assumption
        · exact k
      · have k1 := hc.restrict (C := A) Set.subset_union_left
        have k2 := hc.restrict (C := T) Set.subset_union_right
        have : (true, true) ∈ typ2 x T p q := ⟨_, k2, iff_of_true rfl ⟨(h1 _ k1).1, pT⟩, iff_of_true rfl ⟨(q1 _ k1).1, qT⟩⟩
        rw [h.typ] at this
        exact this rfl
    subst e
    have h' := h.card
    refine Or.inl ⟨single fun c hc => iff_of_true rfl (q1 c hc), ?_, h, h', by omega⟩
    rw [h.typ]; ext ⟨a, b⟩; cases a <;> cases b <;> simp

/-- **054b, the table**, for any two sides: up to exchanging the sides and the marks. -/
theorem Sides2.table (S : Sides2 x p q A B) (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23)
    (hn : Fintype.card V ≤ 31) : ¬Orth x p q ∧ (Table2 x p q A B ∨ Table2 x q p A B ∨ Table2 x p q B A ∨ Table2 x q p B A) := by
  have hr := hx.ks.isRays
  -- the side that forbids 00 forces one of the two rays to 1
  have key : ∀ {A B : Set V}, Sides2 x p q A B → No00 x A p q → AllOne x A p ∨ AllOne x A q := by
    intro A B S h00
    have hA := h00.card hr (zeroZeroNeeds_of (N := 19) h20) S.pA S.qA S.ne
    have hc := S.card
    by_contra hno
    unfold AllOne at hno
    push Not at hno
    obtain ⟨⟨c1, hc1, p1⟩, c2, hc2, q2⟩ := hno
    have q1 := (h00 c1 hc1).resolve_left p1
    have p2 := (h00 c2 hc2).resolve_right q2
    obtain ⟨d, hd, pd⟩ := one_one (A := B) hr h20 (by omega) S.pB
    refine equal_zero hr (B := B) (by omega) S.ne (fun d hd => ⟨fun k => ?_, fun k => ?_⟩) d hd pd
    · by_contra k'
      exact S.no_glue hx.ks hc2 hd (iff_of_true p2 k) (iff_of_false q2 k')
    · by_contra k'
      exact S.no_glue hx.ks hc1 hd (iff_of_false p1 k') (iff_of_true q1 k)
  by_cases h : No00 x A p q
  · rcases key S h with k | k
    · have := S.table_of_one hx h20 h23 hn k; exact ⟨this.1, Or.inl this.2⟩
    · have := S.swap.table_of_one hx h20 h23 hn k; exact ⟨fun o => this.1 (sym0 o), Or.inr (Or.inl this.2)⟩
  · unfold No00 at h
    push Not at h
    obtain ⟨c, hc, c1, c2⟩ := h
    have h' : No00 x B p q := fun d hd => by
      by_contra k
      push Not at k
      exact S.no_glue hx.ks hc hd (iff_of_false c1 k.1) (iff_of_false c2 k.2)
    rcases key S.symm h' with k | k
    · have := S.symm.table_of_one hx h20 h23 hn k; exact ⟨this.1, Or.inr (Or.inr (Or.inl this.2))⟩
    · have := S.symm.swap.table_of_one hx h20 h23 hn k; exact ⟨fun o => this.1 (sym0 o), Or.inr (Or.inr (Or.inr this.2))⟩

end finite

/-! ### Components -/

/-- Without the marks a small side is connected, at least for a picture in which every label is at most three steps from label 2. -/
theorem Picture.reach (hx : IsRays x) {S : Set V} {n : ℕ} {L : List (Finset (Fin n))} {f : Fin n → V} (hf : Picture x S L f) (o a b : Fin n)
    (hc : ∀ i, i ≠ a → i ≠ b → ∃ k l, (k ≠ a ∧ k ≠ b) ∧ (l ≠ a ∧ l ≠ b) ∧ (i = k ∨ joined L i k) ∧ (k = l ∨ joined L k l) ∧ (l = o ∨ joined L l o))
    (oa : f o ≠ f a ∧ f o ≠ f b) (v : {w // w ≠ f a ∧ w ≠ f b}) (hv : v.1 ∈ S) : (withoutTwo x (f a) (f b)).Reachable v ⟨f o, oa⟩ := by
  obtain ⟨v, v1, v2⟩ := v
  have hv : v ∈ S := hv
  rw [hf.2.1] at hv
  obtain ⟨i, rfl⟩ := hv
  obtain ⟨k, l, ⟨k1, k2⟩, ⟨l1, l2⟩, h1, h2, h3⟩ := hc i (fun e => v1 (by rw [e])) (fun e => v2 (by rw [e]))
  have st : ∀ {i j : Fin n} (hi : f i ≠ f a ∧ f i ≠ f b) (hj : f j ≠ f a ∧ f j ≠ f b), i = j ∨ joined L i j →
      (withoutTwo x (f a) (f b)).Reachable ⟨f i, hi⟩ ⟨f j, hj⟩ := by
    rintro i j hi hj (rfl | h)
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (G := withoutTwo x (f a) (f b)) ((adj_iff hx).2 ((hf.2.2 i j).2 h))
  exact ((st ⟨v1, v2⟩ ⟨hf.1.ne k1, hf.1.ne k2⟩ h1).trans (st _ ⟨hf.1.ne l1, hf.1.ne l2⟩ h2)).trans (st _ oa h3)

theorem IsClifton.reach (hx : IsRays x) {S : Set V} (h : IsClifton x S p q) {v w : {w // w ≠ p ∧ w ≠ q}} (hv : v.1 ∈ S) (hw : w.1 ∈ S) :
    (withoutTwo x p q).Reachable v w := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  have c := hf.reach hx 2 0 1 (by decide +kernel) ⟨hf.1.ne (by decide), hf.1.ne (by decide)⟩
  exact (c v hv).trans (c w hw).symm

theorem IsImplies.reach (hx : IsRays x) {S : Set V} (h : IsImplies x S p q) {v w : {w // w ≠ p ∧ w ≠ q}} (hv : v.1 ∈ S) (hw : w.1 ∈ S) :
    (withoutTwo x p q).Reachable v w := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  have c := hf.reach hx 2 1 0 (by decide +kernel) ⟨hf.1.ne (by decide), hf.1.ne (by decide)⟩
  exact (c v hv).trans (c w hw).symm

/-- The same graph with the marks exchanged. -/
theorem reach_swap {v w : V} {hv : v ≠ q ∧ v ≠ p} {hw : w ≠ q ∧ w ≠ p} (h : (withoutTwo x q p).Reachable ⟨v, hv⟩ ⟨w, hw⟩) :
    (withoutTwo x p q).Reachable ⟨v, hv.symm⟩ ⟨w, hw.symm⟩ :=
  h.map (⟨fun u => ⟨u.1, u.2.symm⟩, fun {_ _} e => e⟩ : withoutTwo x q p →g withoutTwo x p q)

/-- A set `S` of rays without `p`, `q` that has no right angle to the other rays: two sides. -/
theorem sides2_of (pq : p ≠ q) {S : Set V} (hp : p ∉ S) (hq : q ∉ S) (h1 : ∃ a, a ∈ S) (h2 : ∃ b, b ∉ S ∧ b ≠ p ∧ b ≠ q)
    (h : ∀ a ∈ S, ∀ b ∉ S, b ≠ p → b ≠ q → ¬Orth x a b) : Sides2 x p q (S ∪ {p, q}) Sᶜ := by
  refine ⟨pq, fun w => (_root_.em (w ∈ S)).imp Or.inl id, fun w => ⟨?_, ?_⟩, ?_, h2, ?_⟩
  · rintro ⟨h | h, h'⟩
    exacts [absurd h h', h]
  · rintro (rfl | rfl)
    exacts [⟨Or.inr (Or.inl rfl), hp⟩, ⟨Or.inr (Or.inr rfl), hq⟩]
  · obtain ⟨a, ha⟩ := h1
    exact ⟨a, Or.inl ha, fun e => hp (e ▸ ha), fun e => hq (e ▸ ha)⟩
  · rintro a - b - h3 h4
    have aS : a ∈ S := not_not.1 h3
    exact h a aS b (fun k => h4 (Or.inl k)) (fun e => h4 (Or.inr (Or.inl e))) fun e => h4 (Or.inr (Or.inr e))

variable [Fintype V]

/-- The small side is one of the two sides, has at most ten rays, and is connected without the marks. -/
theorem Sides2.small (S : Sides2 x p q A B) (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23)
    (hn : Fintype.card V ≤ 31) : 29 ≤ Fintype.card V ∧
      ((A.ncard ≤ 10 ∧ ∀ v w : {w // w ≠ p ∧ w ≠ q}, v.1 ∈ A → w.1 ∈ A → (withoutTwo x p q).Reachable v w) ∨
        (B.ncard ≤ 10 ∧ ∀ v w : {w // w ≠ p ∧ w ≠ q}, v.1 ∈ B → w.1 ∈ B → (withoutTwo x p q).Reachable v w)) := by
  have hr := hx.ks.isRays
  have key : ∀ {A B : Set V} {p q : V}, Table2 x p q A B → 29 ≤ Fintype.card V ∧ B.ncard ≤ 10 ∧
      ∀ v w : {w // w ≠ p ∧ w ≠ q}, v.1 ∈ B → w.1 ∈ B → (withoutTwo x p q).Reachable v w := by
    rintro A B p q (⟨-, -, h, h1, h2⟩ | ⟨-, -, h, h1, h2, -⟩)
    · exact ⟨h2, by omega, fun v w hv hw => h.reach hr hv hw⟩
    · exact ⟨by omega, by omega, fun v w hv hw => h.reach hr hv hw⟩
  rcases (S.table hx h20 h23 hn).2 with h | h | h | h
  · have := key h; exact ⟨this.1, Or.inr this.2⟩
  · have := key h
    exact ⟨this.1, Or.inr ⟨this.2.1, fun v w hv hw => reach_swap (this.2.2 ⟨v.1, v.2.symm⟩ ⟨w.1, w.2.symm⟩ hv hw)⟩⟩
  · have := key h; exact ⟨this.1, Or.inl this.2⟩
  · have := key h
    exact ⟨this.1, Or.inl ⟨this.2.1, fun v w hv hw => reach_swap (this.2.2 ⟨v.1, v.2.symm⟩ ⟨w.1, w.2.symm⟩ hv hw)⟩⟩

/-- The rays in the component of `a`. -/
def comp (x : V → E) (p q : V) (a : {w // w ≠ p ∧ w ≠ q}) : Set V := {w | ∃ h, (withoutTwo x p q).Reachable a ⟨w, h⟩}

/-- **A cut of two rays gives exactly two components.** -/
theorem two_components (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) (hn : Fintype.card V ≤ 31)
    (pq : p ≠ q) (h : ¬(withoutTwo x p q).Connected) : Nat.card (withoutTwo x p q).ConnectedComponent = 2 ∧ ∃ A B, Sides2 x p q A B := by
  have hr := hx.ks.isRays
  set H := withoutTwo x p q with hH
  have hne : Nonempty {w // w ≠ p ∧ w ≠ q} := by
    obtain ⟨u, v, w, uv, uw, vw, -⟩ := hx.ks.uncolourable ∅ (by simp)
    by_cases h1 : u ≠ p ∧ u ≠ q
    · exact ⟨⟨u, h1⟩⟩
    by_cases h2 : v ≠ p ∧ v ≠ q
    · exact ⟨⟨v, h2⟩⟩
    refine ⟨⟨w, ?_⟩⟩
    rw [not_and_or, not_not, not_not] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    exacts [absurd rfl uv, ⟨uw.symm, vw.symm⟩, ⟨vw.symm, uw.symm⟩, absurd rfl uv]
  have hp : ¬H.Preconnected := fun k => h ⟨k⟩
  unfold SimpleGraph.Preconnected at hp
  push Not at hp
  obtain ⟨a, b, hab⟩ := hp
  -- unions of components are sides
  have pc : ∀ c, p ∉ comp x p q c := fun c ⟨h, _⟩ => h.1 rfl
  have qc : ∀ c, q ∉ comp x p q c := fun c ⟨h, _⟩ => h.2 rfl
  have cc : ∀ c, c.1 ∈ comp x p q c := fun c => ⟨c.2, SimpleGraph.Reachable.refl _⟩
  have closed : ∀ c, ∀ v ∈ comp x p q c, ∀ w ∉ comp x p q c, w ≠ p → w ≠ q → ¬Orth x v w := by
    rintro c v ⟨h1, h2⟩ w hw w1 w2 o
    exact hw ⟨⟨w1, w2⟩, h2.trans (SimpleGraph.Adj.reachable (G := withoutTwo x p q) ((adj_iff hr).2 o))⟩
  have nc : ∀ {c d : {w // w ≠ p ∧ w ≠ q}}, ¬H.Reachable c d → d.1 ∉ comp x p q c := fun h ⟨_, h'⟩ => h h'
  have one : ∀ c d, ¬H.Reachable c d → Sides2 x p q (comp x p q c ∪ {p, q}) (comp x p q c)ᶜ := fun c d hcd =>
    sides2_of pq (pc c) (qc c) ⟨c.1, cc c⟩ ⟨d.1, nc hcd, d.2.1, d.2.2⟩ (closed c)
  refine ⟨?_, _, _, one a b hab⟩
  -- no third component
  have third : ∀ c, H.Reachable a c ∨ H.Reachable b c := by
    intro c
    by_contra k
    push Not at k
    obtain ⟨hac, hbc⟩ := k
    have card : ∀ c, (comp x p q c ∪ {p, q}).ncard = (comp x p q c).ncard + 2 := fun c => by
      rw [Set.ncard_union_eq (by
        rw [Set.disjoint_left]; rintro w hw (rfl | rfl); exacts [pc c hw, qc c hw]) (Set.toFinite _) (Set.toFinite _), Set.ncard_pair pq]
    -- the component of `a` is small, that of `b` too
    have sa : (comp x p q a).ncard ≤ 8 := by
      rcases ((one a b hab).small hx h20 h23 hn).2 with ⟨h1, -⟩ | ⟨-, h2⟩
      · rw [card] at h1; omega
      · exact (hbc (h2 b c (nc hab) (nc hac))).elim
    have sb : (comp x p q b).ncard ≤ 8 := by
      rcases ((one b a fun k => hab k.symm).small hx h20 h23 hn).2 with ⟨h1, -⟩ | ⟨-, h2⟩
      · rw [card] at h1; omega
      · exact (hac (h2 a c (nc fun k => hab k.symm) (nc hbc))).elim
    have T : Sides2 x p q (comp x p q a ∪ comp x p q b ∪ {p, q}) (comp x p q a ∪ comp x p q b)ᶜ := by
      refine sides2_of pq (fun k => k.elim (pc a) (pc b)) (fun k => k.elim (qc a) (qc b)) ⟨a.1, Or.inl (cc a)⟩
        ⟨c.1, fun k => k.elim (nc hac) (nc hbc), c.2.1, c.2.2⟩ ?_
      rintro v (hv | hv) w hw w1 w2
      exacts [closed a v hv w (fun k => hw (Or.inl k)) w1 w2, closed b v hv w (fun k => hw (Or.inr k)) w1 w2]
    obtain ⟨n29, ⟨-, h2⟩ | ⟨h1, -⟩⟩ := T.small hx h20 h23 hn
    · exact hab (h2 a b (Or.inl (Or.inl (cc a))) (Or.inl (Or.inr (cc b))))
    · have h3 := Set.ncard_union_le (comp x p q a) (comp x p q b)
      have h4 := Set.ncard_add_ncard_compl (comp x p q a ∪ comp x p q b)
      rw [Nat.card_eq_fintype_card] at h4
      omega
  rw [Nat.card_eq_two_iff]
  refine ⟨H.connectedComponentMk a, H.connectedComponentMk b, fun e => hab (SimpleGraph.ConnectedComponent.eq.1 e), ?_⟩
  refine Set.eq_univ_of_forall fun C => ?_
  induction C using SimpleGraph.ConnectedComponent.ind with | _ v => ?_
  rcases third v with k | k
  exacts [Or.inl (SimpleGraph.ConnectedComponent.sound k.symm), Or.inr (SimpleGraph.ConnectedComponent.sound k.symm)]

/-- Two sides are a cut: the graph without `p`, `q` is not connected. -/
theorem Sides2.not_connected (S : Sides2 x p q A B) : ¬(withoutTwo x p q).Connected := by
  intro h
  obtain ⟨a, aA, a1, a2⟩ := S.moreA
  obtain ⟨b, bB, b1, b2⟩ := S.moreB
  obtain ⟨w⟩ := h.preconnected ⟨a, a1, a2⟩ ⟨b, b1, b2⟩
  obtain ⟨d, -, h1, h2⟩ := w.exists_boundary_dart (Subtype.val ⁻¹' A) aA fun k => ((S.meet b).1 ⟨k, bB⟩).elim b1 b2
  have h3 : d.fst.1 ∉ B := fun k => ((S.meet _).1 ⟨h1, k⟩).elim d.fst.2.1 d.fst.2.2
  exact S.cross _ h1 _ ((S.cover _).resolve_left h2) h3 h2 d.adj.2

end SmallCuts
