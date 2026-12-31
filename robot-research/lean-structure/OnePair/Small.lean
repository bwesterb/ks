import OnePair.Reduce
import OnePair.Statement

/-! # The small side: at most eight active rays, any number of horizontal rays -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut FifteenActive SeventeenActive OneSide

namespace OnePair

variable {V : Type} {x : V → E} {v : V}

/-- A labelling of the horizontal rays by numbers. -/
def Mm (x : V → E) (v : V) (η : V → ℕ) (i j : ℕ) : Prop := ∃ h k, Orth x v h ∧ Orth x v k ∧ Orth x h k ∧ η h = i ∧ η k = j

/-- **The small side.**  At most eight active rays `B`, any number of horizontal rays.  Then every choice of horizontal 1s
extends over `B`, or the bad choices have a common ray, or some pair of horizontal rays, different and not at a right angle,
meets all bad choices; and there are two such pairs, except perhaps for eight rays in `B` and at least six horizontal ones. -/
theorem small_side [Fintype V] (hx : IsRays x) {B : Set V} (hB : B ⊆ active x v) (hN : B.ncard ≤ 8) :
    (∀ S, ¬Bad x v B S) ∨ (∃ h, Orth x v h ∧ ∀ S, Bad x v B S → h ∈ S) ∨
    ∃ h k, Two x v h k ∧ (∀ S, Bad x v B S → h ∈ S ∨ k ∈ S) ∧
      ((∃ h' k', Two x v h' k' ∧ (∀ S, Bad x v B S → h' ∈ S ∨ k' ∈ S) ∧ s(h, k) ≠ s(h', k')) ∨
        (B.ncard = 8 ∧ 6 ≤ (horizontal x v).ncard)) := by
  classical
  -- the labels
  obtain ⟨η, η0, ηi⟩ : ∃ η : V → ℕ, (∀ h, η h ≠ 0) ∧ Function.Injective η :=
    ⟨fun h => Fintype.equivFin V h + 1, fun h => Nat.succ_ne_zero _, fun a b e => by
      have : (Fintype.equivFin V a : ℕ) = Fintype.equivFin V b := by simpa using e
      exact (Fintype.equivFin V).injective (Fin.ext this)⟩
  have : Fintype B := Fintype.ofFinite _
  let G : SimpleGraph B := (orthGraph x).comap Subtype.val
  have adj : ∀ {a b : B}, G.Adj a b ↔ Orth x a.1 b.1 := fun {a b} =>
    ⟨fun h => h.2, fun h => ⟨hx.ne_of_orth h, h⟩⟩
  let l : B → ℕ := fun b => if h : ∃ h, Orth x v h ∧ Orth x b.1 h then η h.choose else 0
  have uniq : ∀ (b : B) {h k}, Orth x v h → Orth x b.1 h → Orth x v k → Orth x b.1 k → h = k := fun b h k h1 h2 h3 h4 =>
    common_unique hx (hB b.2).1.symm (orth_symm h1) (orth_symm h2) (orth_symm h3) (orth_symm h4)
  have l1 : ∀ (b : B) {h}, Orth x v h → Orth x b.1 h → l b = η h := by
    intro b h h1 h2
    have hex : ∃ h, Orth x v h ∧ Orth x b.1 h := ⟨h, h1, h2⟩
    simp only [l, dite_eq_left hex]
    rw [uniq b hex.choose_spec.1 hex.choose_spec.2 h1 h2]
  have l2 : ∀ b : B, l b ≠ 0 → ∃ h, Orth x v h ∧ Orth x b.1 h ∧ l b = η h := by
    intro b hb
    by_cases hex : ∃ h, Orth x v h ∧ Orth x b.1 h
    · obtain ⟨h, h1, h2⟩ := hex; exact ⟨h, h1, h2, l1 b h1 h2⟩
    · exact absurd (by simp only [l, dite_eq_right hex]) hb
  have l3 : ∀ (b : B) {h}, l b = η h → Orth x v h ∧ Orth x b.1 h := by
    intro b h e
    obtain ⟨k, k1, k2, k3⟩ := l2 b (e ▸ η0 h)
    obtain rfl := ηi (k3.symm.trans e)
    exact ⟨k1, k2⟩
  let m := Mm x v η
  have m1 : ∀ {i j}, m i j → ∀ {a b : B}, l a = i → l b = j → ∃ h k, Orth x v h ∧ Orth x v k ∧ Orth x h k ∧ Orth x a.1 h ∧
      Orth x b.1 k := by
    rintro i j ⟨h, k, h1, h2, h3, rfl, rfl⟩ a b ea eb
    exact ⟨h, k, h1, h2, h3, (l3 a ea).2, (l3 b eb).2⟩
  have board : Brd G l m := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b d e h1 h2 h3 h4 h5 h6
      exact no_ring_of_four hx (fun k => h1 (Subtype.ext k)) (fun k => h2 (Subtype.ext k)) (adj.1 h3) (adj.1 h4)
        (adj.1 h5) (adj.1 h6)
    · intro a b d hab e h0 h1 h2
      obtain ⟨h, vh, ah, eh⟩ := l2 a h0
      have bh := (l3 b (e.symm.trans eh)).2
      have : h = d.1 := common_unique hx (fun k => hab (Subtype.ext k)) (orth_symm ah) (orth_symm bh)
        (orth_symm (adj.1 h1)) (orth_symm (adj.1 h2))
      exact (hB d.2).2 (this ▸ vh)
    · intro a b h1 h2
      obtain ⟨h, k, vh, vk, hk, ah, bk⟩ := m1 h2 rfl rfl
      have : h = b.1 := common_unique hx (a := a.1) (b := k) (by
        rintro e; exact (hB a.2).2 (e ▸ vk)) (orth_symm ah) hk (orth_symm (adj.1 h1)) bk
      exact (hB b.2).2 (this ▸ vh)
    · rintro _ _ _ _ k h0 ⟨h, h', vh, vh', hh, rfl, rfl⟩ ⟨g, g', vg, vg', gg, rfl, rfl⟩ ⟨a, b, c, e1, e2, e3, f1, f2, f3⟩
        ⟨a', b', c', e1', e2', e3', f1', f2', f3'⟩
      obtain ⟨w, vw, cw, ew⟩ := l2 c (f3 ▸ h0)
      have cw' := (l3 c' (f3'.trans (f3.symm.trans ew))).2
      exact sign_test_two hx vh vh' vg vg' vw hh gg
        (triangle_sign hx (hB a.2) (hB b.2) (hB c.2) (adj.1 e1) (adj.1 e2) (adj.1 e3) vh vg' vw (l3 a f1).2 (l3 b f2).2 cw)
        (triangle_sign hx (hB a'.2) (hB b'.2) (hB c'.2) (adj.1 e1') (adj.1 e2') (adj.1 e3') vh' vg vw (l3 a' f1').2
          (l3 b' f2').2 cw')
  -- a solution of the board
  have solved : ∀ S, S ⊆ horizontal x v → (∃ I, Solv G l (η '' S) I) → Extends x v B S := by
    rintro S hSH ⟨I, hI⟩
    have mS : ∀ {h}, η h ∈ η '' S ↔ h ∈ S := fun {h} => ηi.mem_set_image
    refine ⟨Subtype.val '' I, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨a, -, rfl⟩; exact a.2
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ o; exact hI.indep a ha b hb (adj.2 o)
    · rintro _ ⟨a, ha, rfl⟩ h hh o
      have e := l1 a (hSH hh) o
      exact hI.free a ha (e ▸ η0 h) (e ▸ mS.2 hh)
    · intro a ha b hb d hd h1 h2 h3
      rcases hI.tri ⟨a, ha⟩ ⟨b, hb⟩ ⟨d, hd⟩ (adj.2 h1) (adj.2 h2) (adj.2 h3) with h | h | h
      exacts [Or.inl ⟨_, h, rfl⟩, Or.inr (Or.inl ⟨_, h, rfl⟩), Or.inr (Or.inr ⟨_, h, rfl⟩)]
    · intro a ha b hb h vh ab ah bh hS
      have ea := l1 ⟨a, ha⟩ vh ah
      have eb := l1 ⟨b, hb⟩ vh bh
      rcases hI.pair ⟨a, ha⟩ ⟨b, hb⟩ ⟨adj.2 ab, by rw [ea, eb], ea ▸ η0 h⟩ (fun k => hS (mS.1 (ea ▸ k))) with k | k
      exacts [Or.inl ⟨_, k, rfl⟩, Or.inr ⟨_, k, rfl⟩]
  -- the full board in the list
  obtain ⟨W, _, f, fi, ff, fs⟩ := exists_full _ B G l rfl
  have bd := board.comap fi
  have cW : Fintype.card W ≤ B.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; exact Fintype.card_le_of_injective f fi
  by_cases W0 : Fintype.card W = 0
  · refine Or.inl fun S hS => hS.2 (solved S hS.1.sub (fs _ ∅ ?_))
    have := Fintype.card_eq_zero_iff.1 W0
    exact ⟨fun a => this.elim a, fun a => this.elim a, fun a => this.elim a, fun a => this.elim a⟩
  obtain ⟨sh, d, hd, hc⟩ := Machine.hasList (Fintype.card W) (by omega) (by omega)
  obtain ⟨k, hk, hl⟩ := hc W (G.comap f) rfl bd.sq fun y => by
    obtain ⟨⟨b, e, be, h1, h2⟩, -⟩ := ff.deg y
    have : ({b, e} : Set W) ⊆ {z | (G.comap f).Adj y z} := by rintro w (rfl | rfl) <;> assumption
    have := Set.ncard_le_ncard this (Set.toFinite _)
    rw [Set.ncard_pair be] at this
    omega
  have hA := Machine.okShape_spec (Machine.below_spec sh k hk)
  obtain ⟨t, t1, t2⟩ := hl
  set n := Fintype.card W with hn
  set A := Machine.entry (Machine.gD n) k with hAdef
  have tinj : ∀ i < n, ∀ j < n, t i = t j → i = j := by
    have hsur : Function.Surjective fun i : Fin n => t i := fun w => by
      obtain ⟨i, hi, e⟩ := t1 w; exact ⟨⟨i, hi⟩, e⟩
    have hb := (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsur, by rw [Fintype.card_fin]⟩
    intro i hi j hj e
    exact congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)
  have ad : ∀ {i j}, Machine.Ad A i j ↔ i < n ∧ j < n ∧ (G.comap f).Adj (t i) (t j) := by
    intro i j
    constructor
    · intro a
      obtain ⟨i', hi, j', hj, e⟩ := hA _ a.2.2
      have := a.2.1
      have e1 : i = i' := by omega
      have e2 : j = j' := by omega
      subst e1; subst e2
      exact ⟨hi, hj, (t2 i hi j hj).2 a.2.2⟩
    · rintro ⟨hi, hj, a⟩; exact ⟨by omega, by omega, (t2 i hi j hj).1 a⟩
  let q : ℕ → ℕ := fun i => l (f (t i))
  have mm : ∀ i j, m i j → ∃ h k, Orth x v h ∧ Orth x v k ∧ Orth x h k ∧ η h = i ∧ η k = j := fun _ _ h => h
  have L : Mach.Lab8 n A q m := by
    refine ⟨by omega, fun a b h => ⟨(ad.1 h).1, (ad.1 h).2.1⟩, fun a b h => ?_, fun a h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := ad.1 h; exact ad.2 ⟨this.2.1, this.1, this.2.2.symm⟩
    · exact (ad.1 h).2.2.ne rfl
    · intro a b d hab e e0 h1 h2
      have h1 := ad.1 h1; have h2 := ad.1 h2
      exact bd.same _ _ _ (fun k => hab (tinj a h1.1 b h2.1 k)) e e0 h1.2.2 h2.2.2
    · intro a b h; exact bd.mate _ _ (ad.1 h).2.2
    · intro a ha h0
      obtain ⟨b, d, e, n1, n2, n3, a1, a2, a3⟩ := (ff.deg (t a)).2 h0
      obtain ⟨b, hb', rfl⟩ := t1 b
      obtain ⟨d, hd', rfl⟩ := t1 d
      obtain ⟨e, he', rfl⟩ := t1 e
      exact ⟨b, d, e, fun k => n1 (by rw [k]), fun k => n2 (by rw [k]), fun k => n3 (by rw [k]), ad.2 ⟨ha, hb', a1⟩,
        ad.2 ⟨ha, hd', a2⟩, ad.2 ⟨ha, he', a3⟩⟩
    · intro a ha
      rcases ff.cov (t a) with ⟨b, d, a1, a2, a3⟩ | ⟨b, a1, e, h0⟩
      · obtain ⟨b, hb', rfl⟩ := t1 b
        obtain ⟨d, hd', rfl⟩ := t1 d
        exact Or.inl ⟨b, d, ad.2 ⟨ha, hb', a1⟩, ad.2 ⟨hb', hd', a2⟩, ad.2 ⟨ha, hd', a3⟩⟩
      · obtain ⟨b, hb', rfl⟩ := t1 b
        exact Or.inr ⟨b, ad.2 ⟨ha, hb', a1⟩, e, h0⟩
    · rintro i i' j j' c h0 h1 h2 ⟨a, b, d, a1, a2, a3, e⟩ ⟨a', b', d', b1, b2, b3, e'⟩
      exact bd.sign i i' j j' c h0 h1 h2 ⟨_, _, _, (ad.1 a1).2.2, (ad.1 a2).2.2, (ad.1 a3).2.2, e⟩
        ⟨_, _, _, (ad.1 b1).2.2, (ad.1 b2).2.2, (ad.1 b3).2.2, e'⟩
    · rintro _ _ ⟨h, k, h1, h2, h3, rfl, rfl⟩; exact ⟨k, h, h2, h1, orth_symm h3, rfl, rfl⟩
    · rintro _ _ ⟨h, k, h1, h2, h3, rfl, rfl⟩; exact ⟨η0 h, fun e => hx.ne_of_orth h3 (ηi e)⟩
    · rintro _ _ _ ⟨h, k, h1, h2, h3, rfl, rfl⟩ ⟨h', k', h1', h2', h3', e, rfl⟩
      obtain rfl := ηi e
      rw [mate_unique hx h1 h2 h2' h3 h3']
  let F : Set (Set ℕ) := {T | ∃ S, Bad x v B S ∧ T = η '' S}
  have hF : ∀ T ∈ F, Mach.Uns n A q m T := by
    rintro _ ⟨S, ⟨hS, hE⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ _ ⟨h, k, h1, h2, h3, rfl, rfl⟩
      rw [ηi.mem_set_image, ηi.mem_set_image]
      exact ⟨fun a b => hS.indep h a k b h3, fun a => (hS.meets h k h1 h2 h3).resolve_right a⟩
    · intro I i1 i2 i3 i4
      by_contra hno
      push Not at hno
      refine hE (solved S hS.sub (fs _ {w | ∃ i, I i ∧ t i = w} ⟨?_, ?_, ?_, ?_⟩))
      · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ a; exact i2 i j hi hj (ad.2 ⟨i1 i hi, i1 j hj, a⟩)
      · rintro _ ⟨i, hi, rfl⟩ h; exact i3 i hi h
      · intro a b d h1 h2 h3
        obtain ⟨a, ha, rfl⟩ := t1 a
        obtain ⟨b, hb', rfl⟩ := t1 b
        obtain ⟨d, hd', rfl⟩ := t1 d
        exact (i4 a b d (ad.2 ⟨ha, hb', h1⟩) (ad.2 ⟨hb', hd', h2⟩) (ad.2 ⟨ha, hd', h3⟩)).imp (fun h => ⟨_, h, rfl⟩)
          fun h => h.imp (fun h => ⟨_, h, rfl⟩) fun h => ⟨_, h, rfl⟩
      · rintro a b ⟨h1, h2, h3⟩ h4
        obtain ⟨a, ha, rfl⟩ := t1 a
        obtain ⟨b, hb', rfl⟩ := t1 b
        by_cases Ia : I a
        · exact Or.inl ⟨a, Ia, rfl⟩
        · exact Or.inr ⟨b, hno a b (ad.2 ⟨ha, hb', h1⟩) h2 h3 h4 Ia, rfl⟩
  have name : ∀ i, q i ≠ 0 → ∃ h, Orth x v h ∧ q i = η h := fun i h => by
    obtain ⟨h, h1, -, h2⟩ := l2 _ h; exact ⟨h, h1, h2⟩
  have cover : ∀ {i j}, Mach.Hits n q m F i j → ∃ h k, Two x v h k ∧ (∀ S, Bad x v B S → h ∈ S ∨ k ∈ S) ∧ q i = η h ∧ q j = η k := by
    rintro i j ⟨-, -, i0, j0, ne, nm, hS⟩
    obtain ⟨h, h1, h2⟩ := name i i0
    obtain ⟨k, k1, k2⟩ := name j j0
    refine ⟨h, k, ⟨h1, k1, fun e => ne (by rw [h2, k2, e]), fun o => nm ⟨h, k, h1, k1, o, h2.symm, k2.symm⟩⟩, fun S hb => ?_, h2, k2⟩
    have := hS _ ⟨S, hb, rfl⟩
    rwa [h2, k2, ηi.mem_set_image, ηi.mem_set_image] at this
  rcases Mach.pass_spec (Mach.all_pass n (by omega) (by omega) k hk) (hA.shape (by omega)) L (fun a ha => by
      obtain ⟨⟨b, e, be, h1, h2⟩, -⟩ := ff.deg (t a)
      obtain ⟨b, hb', rfl⟩ := t1 b
      obtain ⟨e, he', rfl⟩ := t1 e
      exact ⟨b, e, fun k => be (by rw [k]), ad.2 ⟨ha, hb', h1⟩, ad.2 ⟨ha, he', h2⟩⟩) hF with h | ⟨i, -, i0, h⟩ | ⟨i, j, h, h'⟩
  · refine Or.inl fun S hS => ?_
    have : η '' S ∈ F := ⟨S, hS, rfl⟩
    rw [h] at this; exact this
  · obtain ⟨g, g1, g2⟩ := name i i0
    refine Or.inr (Or.inl ⟨g, g1, fun S hS => ?_⟩)
    have := h _ ⟨S, hS, rfl⟩
    rwa [g2, ηi.mem_set_image] at this
  · obtain ⟨g, g', p1, p2, e1, e2⟩ := cover h
    refine Or.inr (Or.inr ⟨g, g', p1, p2, ?_⟩)
    rcases h' with ⟨z, w, h3, n1, n2⟩ | ⟨h8, s, s6, s1, s2⟩
    · obtain ⟨u, u', p1', p2', e1', e2'⟩ := cover h3
      refine Or.inl ⟨u, u', p1', p2', fun e => ?_⟩
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [n1 ⟨e1.trans e1'.symm, e2.trans e2'.symm⟩, n2 ⟨e1.trans e2'.symm, e2.trans e1'.symm⟩]
    · refine Or.inr ⟨by omega, ?_⟩
      have : (q '' (s : Set ℕ)).ncard = 6 := by rw [s2.ncard_image, Set.ncard_coe_finset, s6]
      rw [← this, ← Set.ncard_image_of_injective (horizontal x v) ηi]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨g, g1, g2⟩ := name i (s1 i hi).2
      exact ⟨g, g1, g2.symm⟩

end OnePair
