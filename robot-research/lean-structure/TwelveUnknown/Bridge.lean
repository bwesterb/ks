import TwelveUnknown.Marked
import SmallCuts.Basics

/-! # From a component of unknown rays to a marked graph (072g, sections 1 and 2) -/

open scoped InnerProductSpace
open TriangleRules BowTies LinearRelations OneCut

namespace TwelveUnknown

variable {V : Type} {x y : V → E} {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {U : Set V}

/-- The marked graph of the set `U`. -/
def marked (x : V → E) (U : Set V) : Marked U where
  G := inner' x U
  mark := mark x U
  cross a c := (orthGraph x).Adj a c ∧ ∃ q ∉ U, (orthGraph x).Adj a q ∧ (orthGraph x).Adj c q

/-- **What sections 1 and 2 use of `U`**: every ray of `U` has at most one neighbour outside. -/
def OneOutside (x : V → E) (U : Set V) : Prop :=
  ∀ v ∈ U, ∀ q ∉ U, ∀ q' ∉ U, (orthGraph x).Adj v q → (orthGraph x).Adj v q' → q = q'

/-- **Uniqueness of 051f, as far as it is used**: on at most twenty rays 00 is not forbidden on two different pairs with a common ray. -/
def OnePair20 : Prop := ∀ (Y : Type) [Fintype Y] (y : Y → E) (a c d : Y), IsRays y → Fintype.card Y ≤ 20 → a ≠ c → a ≠ d → c ≠ d →
  ForbidsZeroZero y a c → ¬ForbidsZeroZero y a d

/-- **051s**: at most one forced zero on at most 21 rays. -/
def OneZero21 : Prop := ∀ (Y : Type) [Fintype Y] (y : Y → E) (a c : Y), IsRays y → Fintype.card Y ≤ 21 → a ≠ c →
  ∃ s, IsColouring y Set.univ s ∧ (a ∈ s ∨ c ∈ s)

/-- **The earlier computed results that are used** (only ever a hypothesis): 057zzg, 051e, 051c, 051s, 051f. -/
structure Thresholds : Prop where
  one : ForcedOne.OneNeeds 24
  zero : ThreeLoose.ZeroNeeds 20
  zeros : ZeroZeroNeeds 20
  oneZero : OneZero21
  onePair : OnePair20

/-! ### Colourings of a part, as colourings of its own rays -/

theorem rays_sub (hx : IsRays x) (A : Set V) : IsRays (fun a : A => x a) :=
  ⟨fun v => hx.ne_zero _, fun v w h => hx.not_parallel _ _ fun e => h (Subtype.ext e)⟩

theorem colour_up {A : Set V} {s : Set A} (h : IsColouring (fun a : A => x a) Set.univ s) : IsColouring x A (Subtype.val '' s) := by
  refine ⟨by rintro _ ⟨v, -, rfl⟩; exact v.2, ?_, fun T hT hA => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hvw; exact h.not_orth v hv w hw fun e => hvw (congrArg _ e)
  · obtain ⟨i, hi⟩ := h.meets (fun i => ⟨T i, hA i⟩) hT fun _ => trivial
    exact ⟨i, _, hi, rfl⟩

theorem mem_up {A : Set V} {s : Set A} {a : V} (ha : a ∈ A) : a ∈ Subtype.val '' s ↔ (⟨a, ha⟩ : A) ∈ s := by
  constructor
  · rintro ⟨v, hv, rfl⟩; exact hv
  · exact fun h => ⟨_, h, rfl⟩

section finite
variable [Fintype V]

theorem card_sub (A : Set V) [Fintype A] : Fintype.card A = A.ncard := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

variable (hx : IsRays x) (T : Thresholds) {A : Set V} {p q r : V}
include hx T

theorem T_zero (hA : A.ncard ≤ 23) (hp : p ∈ A) : ∃ c, IsColouring x A c ∧ p ∉ c := SmallCuts.one_zero hx T.one (by omega) hp
theorem T_one (hA : A.ncard ≤ 19) (hp : p ∈ A) : ∃ c, IsColouring x A c ∧ p ∈ c := SmallCuts.one_one hx T.zero (by omega) hp

theorem T_zeros (hA : A.ncard ≤ 19) (hp : p ∈ A) (hq : q ∈ A) : ∃ c, IsColouring x A c ∧ p ∉ c ∧ q ∉ c := by
  classical
  by_cases e : p = q
  · subst e; obtain ⟨c, h, h'⟩ := T_zero hx T (by omega) hp; exact ⟨c, h, h', h'⟩
  by_contra hc; push Not at hc
  have := T.zeros A (fun a : A => x a) ⟨p, hp⟩ ⟨q, hq⟩ (rays_sub hx A) (fun h => e (congrArg Subtype.val h)) fun s hs => by
    by_contra hn; push Not at hn
    exact hn.2 ((mem_up hq).1 (hc _ (colour_up hs) fun h => hn.1 ((mem_up hp).1 h)))
  rw [card_sub] at this; omega

theorem T_ones (hA : A.ncard ≤ 21) (hp : p ∈ A) (hq : q ∈ A) (pq : p ≠ q) : ∃ c, IsColouring x A c ∧ (p ∈ c ∨ q ∈ c) := by
  classical
  obtain ⟨s, hs, h⟩ := T.oneZero A (fun a : A => x a) ⟨p, hp⟩ ⟨q, hq⟩ (rays_sub hx A) (by rw [card_sub]; exact hA) fun h => pq (congrArg Subtype.val h)
  exact ⟨_, colour_up hs, h.imp (mem_up hp).2 (mem_up hq).2⟩

theorem T_pair (hA : A.ncard ≤ 20) (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A) (qr : q ≠ r) : ∃ c, IsColouring x A c ∧ p ∉ c ∧ (q ∉ c ∨ r ∉ c) := by
  classical
  by_cases pq : p = q
  · subst pq; obtain ⟨c, h, h'⟩ := T_zero hx T (by omega) hp; exact ⟨c, h, h', Or.inl h'⟩
  by_cases pr : p = r
  · subst pr; obtain ⟨c, h, h'⟩ := T_zero hx T (by omega) hp; exact ⟨c, h, h', Or.inr h'⟩
  by_contra hc; push Not at hc
  have key := T.onePair A (fun a : A => x a) ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩ (rays_sub hx A) (by rw [card_sub]; exact hA) (fun h => pq (congrArg Subtype.val h))
    (fun h => pr (congrArg Subtype.val h)) (fun h => qr (congrArg Subtype.val h))
  refine key (fun s hs => ?_) fun s hs => ?_ <;> by_contra hn <;> push Not at hn <;>
    have h := hc _ (colour_up hs) fun h => hn.1 ((mem_up hp).1 h)
  exacts [hn.2 ((mem_up hq).1 h.1), hn.2 ((mem_up hr).1 h.2)]

end finite

/-! ### Bad masks from colourings outside -/

/-- The marks blocked by the selection `c` outside. -/
def blocked (x : V → E) (U c : Set V) : Set U := {v | ∃ q ∉ U, (orthGraph x).Adj v q ∧ q ∈ c}

theorem bad_of_colouring (hx : IsKS x) (h1 : OneOutside x U) {c : Set V} (hc : IsColouring x Uᶜ c) : (marked x U).Bad (blocked x U c) := by
  refine ⟨fun v ⟨q, hq, a, _⟩ => ⟨q, hq, a⟩, ?_, ?_⟩
  · rintro a d ⟨-, q, hq, aq, dq⟩ ⟨q', hq', aq', hc'⟩
    exact ⟨q, hq, dq, h1 a a.2 q hq q' hq' aq aq' ▸ hc'⟩
  · rintro ⟨S, hS⟩
    have adj := fun {a b : V} => SmallCuts.adj_iff hx.isRays (a := a) (b := b)
    refine (isKS_iff.1 hx).2 ⟨c ∪ Subtype.val '' S, fun _ _ => trivial, ?_, fun T hT _ => ?_⟩
    · have key : ∀ a ∈ c, ∀ d ∈ S, ¬Orth x a d := fun a ha d hd o =>
        (hS.avoid d hd).1 ⟨a, hc.subset ha, adj.2 (sym0 o), ha⟩
      rintro a (ha | ⟨a, ha, rfl⟩) d (hd | ⟨d, hd, rfl⟩) had
      · exact hc.not_orth a ha d hd had
      · exact key a ha d hd
      · exact fun o => key d hd a ha (sym0 o)
      · exact fun o => hS.indep a ha d hd (adj.2 o)
    · -- how many slots of the base are inside
      have H : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → (∃ l, T l ∈ c ∪ Subtype.val '' S) ∨ (T i ∉ U → T j ∉ U) := by
        intro i j k ij ik jk
        by_cases hi : T i ∈ U
        · exact Or.inr fun h => absurd hi h
        by_cases hj : T j ∈ U
        · left
          by_cases hk : T k ∈ U
          · by_cases hb : T i ∈ c
            · exact ⟨i, Or.inl hb⟩
            have cr : (marked x U).cross ⟨T j, hj⟩ ⟨T k, hk⟩ := ⟨adj.2 (hT j k jk), T i, hi, adj.2 (hT j i ij.symm), adj.2 (hT k i ik.symm)⟩
            rcases hS.pairs _ _ cr (Set.notMem_empty _) (Set.notMem_empty _) (fun ⟨q, hq, a, hqc⟩ =>
              hb (h1 _ hj q hq (T i) hi a (adj.2 (hT j i ij.symm)) ▸ hqc)) with h | h
            exacts [⟨j, Or.inr ⟨_, h, rfl⟩⟩, ⟨k, Or.inr ⟨_, h, rfl⟩⟩]
          · have := h1 _ hj _ hi _ hk (adj.2 (hT j i ij.symm)) (adj.2 (hT j k jk))
            exact absurd this (hx.isRays.ne_of_orth (hT i k ik))
        · exact Or.inr fun _ => hj
      by_contra hn
      have H := fun i j k a c d => (H i j k a c d).resolve_left hn
      by_cases h0 : T 0 ∈ U
      · have h1' : T 1 ∈ U := by by_contra h; exact H 1 0 2 (by decide) (by decide) (by decide) h h0
        have h2' : T 2 ∈ U := by by_contra h; exact H 2 0 1 (by decide) (by decide) (by decide) h h0
        have t : (marked x U).Tri ⟨T 0, h0⟩ ⟨T 1, h1'⟩ ⟨T 2, h2'⟩ :=
          ⟨adj.2 (hT 0 1 (by decide)), adj.2 (hT 0 2 (by decide)), adj.2 (hT 1 2 (by decide))⟩
        rcases hS.bases _ _ _ t (Set.notMem_empty _) (Set.notMem_empty _) (Set.notMem_empty _) with h | h | h
        exacts [hn ⟨0, Or.inr ⟨_, h, rfl⟩⟩, hn ⟨1, Or.inr ⟨_, h, rfl⟩⟩, hn ⟨2, Or.inr ⟨_, h, rfl⟩⟩]
      · have h1' := H 0 1 2 (by decide) (by decide) (by decide) h0
        have h2' := H 0 2 1 (by decide) (by decide) (by decide) h0
        obtain ⟨i, hi⟩ := hc.meets T hT fun i => by fin_cases i <;> assumption
        exact hn ⟨i, Or.inl hi⟩

theorem not_blocked (h1 : OneOutside x U) {c : Set V} {v : U} {q : V} (hq : q ∉ U) (a : (orthGraph x).Adj v q) (h : q ∉ c) : v ∉ blocked x U c :=
  fun ⟨q', hq', a', h'⟩ => h (h1 v v.2 q hq q' hq' a a' ▸ h')

theorem base_of (hx : IsRays x) {a b c : V} (ab : (orthGraph x).Adj a b) (ac : (orthGraph x).Adj a c) (bc : (orthGraph x).Adj b c) : IsBase x ![a, b, c] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ab.2
  · exact ac.2
  · exact sym0 ab.2
  · exact absurd rfl hij
  · exact bc.2
  · exact sym0 ac.2
  · exact sym0 bc.2
  · exact absurd rfl hij

variable [Fintype V]

/-- **Section 2.** -/
theorem tests (hx : RayCritical x) (T : Thresholds) (hn : Fintype.card V ≤ 31) (h1 : OneOutside x U) : (marked x U).Tests U.ncard := by
  have hr := hx.ks.isRays
  have cU : U.ncard + Uᶜ.ncard = Fintype.card V := by rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  have adj := fun {a b : V} => SmallCuts.adj_iff hr (a := a) (b := b)
  have B := fun {c : Set V} => bad_of_colouring hx.ks h1 (c := c)
  constructor
  · intro v
    obtain ⟨c, hc⟩ := SmallCuts.col hx (A := {(v : V)}ᶜ) (q := v) (fun h => h rfl)
    have hc' : IsColouring x Uᶜ (c ∩ Uᶜ) := by
      refine ⟨Set.inter_subset_right, fun a ha d hd => hc.not_orth a ha.1 d hd.1, fun T hT hA => ?_⟩
      obtain ⟨i, hi⟩ := hc.meets T hT fun i e => hA i (by rw [Set.mem_singleton_iff.1 e]; exact v.2)
      exact ⟨i, hi, hA i⟩
    refine ⟨_, B hc', {w | (w : V) ∈ c}, fun w hw => ⟨?_, ?_⟩, fun a ha d hd o => ?_, fun p q r t hp hq hr' => ?_, fun p q cr hp hq hb => ?_⟩
    · rintro ⟨q, hq, a, hqc⟩; exact hc.not_orth _ hw q hqc.1 a.1 a.2
    · intro e; exact hc.subset hw (by rw [Set.mem_singleton_iff.1 e]; rfl)
    · exact hc.not_orth _ ha _ hd (fun e => o.1 e) o.2
    · obtain ⟨i, hi⟩ := hc.meets ![(p : V), q, r] (base_of hr t.1 t.2.1 t.2.2) fun i => by
        fin_cases i
        exacts [fun e => hp (Subtype.ext e), fun e => hq (Subtype.ext e), fun e => hr' (Subtype.ext e)]
      fin_cases i
      exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]
    · obtain ⟨apq, s, hs, ps, qs⟩ := cr
      obtain ⟨i, hi⟩ := hc.meets ![(p : V), q, s] (base_of hr apq ps qs) fun i => by
        fin_cases i
        exacts [fun e => hp (Subtype.ext e), fun e => hq (Subtype.ext e), fun e => hs (by
          have : s = v := e
          rw [this]; exact v.2)]
      fin_cases i
      exacts [Or.inl hi, Or.inr hi, absurd ⟨s, hs, ps, hi, hs⟩ hb]
  · rintro hm i ⟨q, hq, a⟩
    obtain ⟨c, hc, h⟩ := T_zero hr T (A := Uᶜ) (by omega) hq
    exact ⟨_, B hc, not_blocked h1 hq a h⟩
  · rintro hm i ⟨q, hq, a⟩
    obtain ⟨c, hc, h⟩ := T_one hr T (A := Uᶜ) (by omega) hq
    exact ⟨_, B hc, q, hq, a, h⟩
  · rintro hm i j ⟨q, hq, a⟩ ⟨q', hq', a'⟩
    obtain ⟨c, hc, h, h'⟩ := T_zeros hr T (A := Uᶜ) (by omega) hq hq'
    exact ⟨_, B hc, not_blocked h1 hq a h, not_blocked h1 hq' a' h'⟩
  all_goals
    have diff : ∀ {i j u : U} {q q' : V}, i ≠ j → (marked x U).G.Adj u i → (marked x U).G.Adj u j → q ∉ U → (orthGraph x).Adj i q → (orthGraph x).Adj j q' → q ≠ q' := by
      rintro i j u q q' ij ui uj hq a a' rfl
      exact no_ring_of_four hr (a := (u : V)) (b := i) (c := q) (d := j) (fun e => hq (e ▸ u.2)) (fun e => ij (Subtype.ext e)) ui.2 a.2 (sym0 a'.2) (sym0 uj.2)
  · rintro hm i j u ij ⟨q, hq, a⟩ ⟨q', hq', a'⟩ ui uj
    obtain ⟨c, hc, h⟩ := T_ones hr T (A := Uᶜ) (by omega) hq hq' (diff ij ui uj hq a a')
    exact ⟨_, B hc, h.imp (fun h => ⟨q, hq, a, h⟩) fun h => ⟨q', hq', a', h⟩⟩
  · rintro hm i j u p ij ⟨q, hq, a⟩ ⟨q', hq', a'⟩ ui uj ⟨r, hr', a''⟩ - -
    obtain ⟨c, hc, h, h'⟩ := T_pair hr T (A := Uᶜ) (by omega) hr' hq hq' (diff ij ui uj hq a a')
    exact ⟨_, B hc, not_blocked h1 hr' a'' h, h'.imp (not_blocked h1 hq a) (not_blocked h1 hq' a')⟩

/-- **Section 1.** -/
theorem shape (hx : RayCritical x) (h1 : OneOutside x U) (conn : (inner' x U).Connected)
    (base : ∀ a b c, (marked x U).Tri a b c → ¬(mark x U a ∧ mark x U b ∧ mark x U c)) (unmarked : ∃ a b : U, a ≠ b ∧ ¬mark x U a ∧ ¬mark x U b) :
    (marked x U).Shape := by
  have hr := hx.ks.isRays
  have hc : Critical (orthGraph x) := ⟨hx.ks.uncol, hx.needed⟩
  have sq : ∀ a b u v : V, a ≠ b → u ≠ v → (orthGraph x).Adj a u → (orthGraph x).Adj b u → (orthGraph x).Adj a v → ¬(orthGraph x).Adj b v :=
    fun a b u v ab uv h1 h2 h3 h4 => no_ring_of_four hr ab uv h1.2 (sym0 h2.2) h4.2 (sym0 h3.2)
  refine ⟨conn, fun a b u v ab uv => sq a b u v (fun e => ab (Subtype.ext e)) fun e => uv (Subtype.ext e), fun v => ?_, fun v hv => ?_, fun a c h => h.1,
    fun a c ⟨h, q, hq, aq, cq⟩ => ⟨h.symm, q, hq, cq, aq⟩, fun a c ⟨h, q, hq, aq, cq⟩ => ⟨q, hq, aq⟩, ?_, ?_, fun v => ?_, base, unmarked⟩
  · obtain ⟨p, q, r, vp, vq, vr, pq, qr, rp⟩ := RaySign.neighbours_of_third (third_of_critical hx v)
    by_cases hp : p ∈ U <;> by_cases hq : q ∈ U
    · exact ⟨⟨p, hp⟩, ⟨q, hq⟩, fun e => pq (congrArg Subtype.val e), vp, vq⟩
    · have hr' : r ∈ U := by by_contra h; exact qr (h1 v v.2 q hq r h vq vr)
      exact ⟨⟨p, hp⟩, ⟨r, hr'⟩, fun e => rp (congrArg Subtype.val e).symm, vp, vr⟩
    · have hr' : r ∈ U := by by_contra h; exact rp (h1 v v.2 r h p hp vr vp)
      exact ⟨⟨q, hq⟩, ⟨r, hr'⟩, fun e => qr (congrArg Subtype.val e), vq, vr⟩
    · exact absurd (h1 v v.2 p hp q hq vp vq) pq
  · obtain ⟨p, q, r, vp, vq, vr, pq, qr, rp⟩ := RaySign.neighbours_of_third (third_of_critical hx v)
    have i : ∀ {p}, (orthGraph x).Adj v p → p ∈ U := fun {p} a => by by_contra h; exact hv ⟨p, h, a⟩
    exact ⟨⟨p, i vp⟩, ⟨q, i vq⟩, ⟨r, i vr⟩, fun e => pq (congrArg Subtype.val e), fun e => rp (congrArg Subtype.val e).symm, fun e => qr (congrArg Subtype.val e), vp, vq, vr⟩
  · rintro a c d ⟨ac, q, hq, aq, cq⟩ ⟨ad, q', hq', aq', dq'⟩
    have := h1 a a.2 q hq q' hq' aq aq'; subst this
    by_contra cd
    exact sq a q c d (fun e => hq (e ▸ a.2)) (fun e => cd (Subtype.ext e)) ac cq.symm ad dq'.symm
  · rintro a c d ⟨ac, q, hq, aq, cq⟩ ad cd
    exact sq a c d q (fun e => ac.1 e) (fun e => hq (e ▸ d.2)) ad cd aq cq
  · obtain ⟨p, q, vp, vq, pq⟩ := hc.in_triangle v
    by_cases hp : p ∈ U <;> by_cases hq : q ∈ U
    · exact Or.inl ⟨⟨p, hp⟩, ⟨q, hq⟩, vp, vq, pq⟩
    · exact Or.inr ⟨⟨p, hp⟩, vp, q, hq, vq, pq⟩
    · exact Or.inr ⟨⟨q, hq⟩, vq, p, hp, vp, pq.symm⟩
    · exact absurd (h1 v v.2 p hp q hq vp vq) pq.1

end TwelveUnknown
