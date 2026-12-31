import NineContacts.Statement
import ExtremeEights.Main

/-!
# 056bp30 and the reductions of 056bp32

READ THIS.  `sharpNine`: the hypothesis `SharpNine` of `ExtremeEights` from `EighthFour`, `EightSearch`, `NoTriangle` (056bp23, 056bp29) and the search `NoFour`.  `atThirtyOne`: section 1 of 056bp32.
`nineThirty`, `all_bounds`: the results of `ExtremeEights` without `SharpNine`.
Steps: `order_four` brings four missing pairs without a common base in the order `four`; `contacts_order`: `E` does not depend on the order; `marks_without`: the missing pairs after a base is left out.
-/

open scoped InnerProductSpace
open TriangleRules Finset SevenAndThree StrongLinks ExtremeEights

namespace NineContacts

variable {V : Type} {x : V → E} {n : ℕ} {e : Fin n → Fin 3 → V}

/-! ### Another order -/

theorem contacts_order {g : Fin n → Fin n} (hg : Function.Injective g) : contacts x (fun i => e (g i)) = contacts x e := by
  ext s
  constructor
  · intro h
    obtain ⟨⟨i, j⟩, lt, ns, a, b, rfl, z⟩ := mem_contacts.1 h
    exact witness_of (e := e) (hg.ne lt.ne) ns z
  · intro h
    obtain ⟨⟨i, j⟩, lt, ns, a, b, rfl, z⟩ := mem_contacts.1 h
    obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hg i; obtain ⟨j, rfl⟩ := Finite.surjective_of_injective hg j
    exact witness_of (e := fun i => e (g i)) (fun q => lt.ne (by rw [q])) ns z

theorem pr_cases (i k : Fin n) : (i < k ∧ pr i k = (i, k)) ∨ (k ≤ i ∧ pr i k = (k, i)) := by
  unfold pr; split_ifs with h
  exacts [Or.inl ⟨h, rfl⟩, Or.inr ⟨not_lt.1 h, rfl⟩]

/-- **Four missing pairs without a common base are the pairs `four` in some order.** -/
theorem order_four {e : Fin 9 → Fin 3 → V} (c : (marks x e).card = 4) (d : ∀ p ∈ marks x e, ∀ q ∈ marks x e, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :
    ∃ g : Fin 9 → Fin 9, Function.Injective g ∧ marks x (fun i => e (g i)) = four := by
  classical
  let q : Fin 4 ≃ marks x e := ((marks x e).equivFinOfCardEq c).symm
  have qm : ∀ k, (q k).1 ∈ marks x e := fun k => (q k).2
  have ql : ∀ k, (q k).1.1 < (q k).1.2 := fun k => (mem_marks.1 (qm k)).1
  have qd : ∀ k l, k ≠ l → _ := fun k l kl => d _ (qm k) _ (qm l) fun h => kl (q.injective (Subtype.ext h))
  let h : Fin 8 → Fin 9 := fun i => if i.val % 2 = 0 then (q ⟨i.val / 2, by omega⟩).1.1 else (q ⟨i.val / 2, by omega⟩).1.2
  have hi : Function.Injective h := by
    intro i j k
    by_cases s : (⟨i.val / 2, by omega⟩ : Fin 4) = ⟨j.val / 2, by omega⟩
    · have s' : i.val / 2 = j.val / 2 := congrArg Fin.val s
      dsimp only [h] at k
      rw [s] at k
      have := (ql ⟨j.val / 2, by omega⟩).ne
      split_ifs at k with a b b
      · exact Fin.ext (by omega)
      · exact absurd k this
      · exact absurd k this.symm
      · exact Fin.ext (by omega)
    · obtain ⟨a1, a2, a3, a4⟩ := qd _ _ s
      dsimp only [h] at k
      split_ifs at k
      exacts [absurd k a1, absurd k a2, absurd k a3, absurd k a4]
  obtain ⟨z, hz⟩ : ∃ z, z ∉ univ.image h := by
    by_contra hn; push Not at hn
    have := card_le_card (fun z _ => hn z : (univ : Finset (Fin 9)) ⊆ univ.image h)
    rw [card_image_of_injective _ hi, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin] at this; omega
  let g : Fin 9 → Fin 9 := fun i => if h' : i.val < 8 then h ⟨i.val, h'⟩ else z
  have gi : Function.Injective g := by
    intro i j k
    dsimp only [g] at k
    split_ifs at k with a b b
    · exact Fin.ext (by have := hi k; simpa using this)
    · exact absurd (mem_image.2 ⟨_, mem_univ _, k⟩) hz
    · exact absurd (mem_image.2 ⟨_, mem_univ _, k.symm⟩) hz
    · exact Fin.ext (by omega)
  have g1 : ∀ k : Fin 4, g ⟨2 * k.val, by omega⟩ = (q k).1.1 := fun k => by
    dsimp only [g, h]; rw [dif_pos (by omega), if_pos (by omega)]; congr 3; exact Fin.ext (by dsimp only; omega)
  have g2 : ∀ k : Fin 4, g ⟨2 * k.val + 1, by omega⟩ = (q k).1.2 := fun k => by
    dsimp only [g, h]; rw [dif_pos (by omega), if_neg (by omega)]; congr 3; exact Fin.ext (by dsimp only; omega)
  have m4 : ∀ i j : Fin 9, (i, j) ∈ four ↔ ∃ k : Fin 4, i.val = 2 * k.val ∧ j.val = 2 * k.val + 1 := by decide +kernel
  refine ⟨g, gi, ?_⟩
  ext ⟨i, j⟩
  rw [mem_marks, m4]
  constructor
  · rintro ⟨lt, m⟩
    have m : Marked x e (g i) (g j) := m
    obtain ⟨k, hk⟩ := q.surjective ⟨_, pr_marks (gi.ne (ne_of_lt lt)) m⟩
    have hk : (q k).1 = pr (g i) (g j) := congrArg Subtype.val hk
    have lt : i.val < j.val := lt
    refine ⟨k, ?_⟩
    rcases pr_cases (g i) (g j) with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r] at hk
    · have a := gi ((g1 k).trans (congrArg Prod.fst hk)); have b := gi ((g2 k).trans (congrArg Prod.snd hk))
      exact ⟨(congrArg Fin.val a).symm, (congrArg Fin.val b).symm⟩
    · have a := congrArg Fin.val (gi ((g1 k).trans (congrArg Prod.fst hk))); have b := congrArg Fin.val (gi ((g2 k).trans (congrArg Prod.snd hk)))
      dsimp only at a b; omega
  · rintro ⟨k, a, b⟩
    have a : i = ⟨2 * k.val, by omega⟩ := Fin.ext a
    have b : j = ⟨2 * k.val + 1, by omega⟩ := Fin.ext b
    rw [a, b]
    refine ⟨Fin.mk_lt_mk.2 (by omega), ?_⟩
    change Marked x e (g _) (g _)
    rw [g1, g2]; exact (mem_marks.1 (qm k)).2

/-! ### 056bp30 -/

theorem FourMissing.noFour (H : FourMissing) : NoFour := fun V x e h m => (H V x e h m).trans (by norm_num)

/-- **056bp30**: `SharpNine` from four searches. -/
theorem sharpNine (H1 : EighthFour) (H2 : EightSearch) (H3 : NoTriangle) (H4 : NoFour) : SharpNine := fun V x e h => by
  have N := nineBases H1 H2 H3 V x e h
  by_contra lt
  obtain ⟨c, d, -⟩ := N.2.2 (by have := N.1.trans N.2.1; omega)
  obtain ⟨g, gi, m⟩ := order_four c d
  have := H4 V x _ (h.sub gi) m
  rw [contacts_order gi] at this; omega

theorem maxNine (H1 : EighthFour) (H2 : EightSearch) (H3 : NoTriangle) (H4 : NoFour) : MaxNine := fun V x e h => ⟨sharpNine H1 H2 H3 H4 V x e h, (nineBases H1 H2 H3 V x e h).2.1⟩

/-! ### Missing pairs at a base -/

theorem around_card {n : ℕ} {e : Fin n → Fin 3 → V} (k : Fin n) : (around x e k ∅).card = ((marks x e).filter fun p => p.1 = k ∨ p.2 = k).card := by
  classical
  refine card_bij (fun i _ => pr i k) (fun i hi => ?_) (fun i hi j hj q => pr_inj q (mem_around.1 hi).1 (mem_around.1 hj).1) fun p hp => ?_
  · obtain ⟨h1, -, h3⟩ := mem_around.1 hi
    refine mem_filter.2 ⟨pr_marks h1 h3, ?_⟩
    rcases pr_cases i k with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r]
    exacts [Or.inr rfl, Or.inl rfl]
  · obtain ⟨m, o⟩ := mem_filter.1 hp
    obtain ⟨lt, m⟩ := mem_marks.1 m
    obtain ⟨i, j⟩ := p
    dsimp only at lt m o
    rcases o with rfl | rfl
    · exact ⟨j, mem_around.2 ⟨lt.ne', notMem_empty _, m.symm⟩, by rw [pr, if_neg lt.not_gt]⟩
    · exact ⟨i, mem_around.2 ⟨lt.ne, notMem_empty _, m⟩, by rw [pr, if_pos lt]⟩

theorem missing_around {n : ℕ} {e : Fin n → Fin 3 → V} (k : Fin n) : missingAt x e k = (around x e k ∅).card := by
  rw [around_card]; unfold missingAt; congr

/-- The missing pairs after the base `k` is left out. -/
theorem marks_without {n : ℕ} {e : Fin (n + 1) → Fin 3 → V} (k : Fin (n + 1)) : (marks x fun i => e (k.succAbove i)).card + (around x e k ∅).card = (marks x e).card := by
  classical
  rw [around_card, add_comm, ← card_filter_add_card_filter_not (s := marks x e) fun p => p.1 = k ∨ p.2 = k]
  congr 1
  refine card_bij (fun p _ => (k.succAbove p.1, k.succAbove p.2)) (fun p hp => ?_) (fun p _ q _ h => ?_) fun p hp => ?_
  · obtain ⟨lt, m⟩ := mem_marks.1 hp
    refine mem_filter.2 ⟨mem_marks.2 ⟨Fin.strictMono_succAbove k lt, m⟩, ?_⟩
    push Not; exact ⟨Fin.succAbove_ne k _, Fin.succAbove_ne k _⟩
  · have a := Fin.succAbove_right_injective (Prod.ext_iff.1 h).1; have b := Fin.succAbove_right_injective (Prod.ext_iff.1 h).2
    exact Prod.ext a b
  · obtain ⟨m, o⟩ := mem_filter.1 hp
    push Not at o
    obtain ⟨lt, m⟩ := mem_marks.1 m
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq o.1; obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq o.2
    refine ⟨(i, j), mem_marks.2 ⟨(Fin.strictMono_succAbove k).lt_iff_lt.1 (by dsimp only; rw [hi, hj]; exact lt), ?_⟩, Prod.ext hi hj⟩
    change Marked x e (k.succAbove i) (k.succAbove j); rw [hi, hj]; exact m

/-- Each missing pair is at two bases. -/
theorem sum_around {n : ℕ} {e : Fin n → Fin 3 → V} : ∑ k, (around x e k ∅).card = 2 * (marks x e).card := by
  classical
  simp only [around_card]
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset (Fin n))) (t := marks x e) fun k p => p.1 = k ∨ p.2 = k
  unfold bipartiteAbove bipartiteBelow at this
  rw [this, mul_comm, ← smul_eq_mul]
  refine sum_eq_card_nsmul fun p hp => ?_
  have lt := (mem_marks.1 hp).1
  rw [← card_pair lt.ne]; congr 1; ext k; simp [eq_comm]

/-- **Disjoint bases without a common ray at all: each touching pair has its own contact.** -/
theorem contacts_eq (h : Bases x e) (s : ∀ i j, i ≠ j → ¬Share e i j) : (contacts x e).card = (touching x e).card := by
  classical
  obtain ⟨g, g1, g2⟩ := h.source
  have im : contacts x e = (touching x e).image g := by
    ext s; rw [mem_contacts, mem_image]
    exact ⟨fun ⟨p, w⟩ => ⟨p, g1 s p w⟩, fun ⟨p, hp, k⟩ => ⟨p, k ▸ g2 p hp⟩⟩
  rw [im]
  refine card_image_of_injOn fun p hp q hq k => ?_
  have k : g p = g q := k
  obtain ⟨lt, -, a, b, e1, -⟩ := g2 p (mem_coe.1 hp); obtain ⟨lt', -, c, d, e2, -⟩ := g2 q (mem_coe.1 hq)
  rw [e1, e2] at k
  have own : ∀ {i j a b}, e i a = e j b → i = j := fun {i j a b} q => by_contra fun ij => s i j ij ⟨a, b, q⟩
  rcases Sym2.eq_iff.1 k with ⟨u, v⟩ | ⟨u, v⟩
  · exact Prod.ext (own u) (own v)
  · rw [own u, own v] at lt; exact absurd lt lt'.not_gt

/-! ### 056bp32, section 1 -/

/-- **056bp32, section 1.** -/
theorem atThirtyOne (H1 : EighthFour) (H2 : EightSearch) (H3 : NoTriangle) (H4 : FourMissing) : AtThirtyOne := fun V x e h E31 le25 => by
  classical
  simp only [missing_around]
  have N := nineBases H1 H2 H3 V x e h
  have s := marks_touching (x := x) (e := e)
  have c36 : (univ.filter fun p : Fin 9 × Fin 9 => p.1 < p.2).card = 36 := by decide
  rw [c36] at s
  have deg2 : ∀ k, (around x e k ∅).card ≤ 2 := fun k => by have := without h k; have := le25 k; omega
  -- four missing pairs are impossible
  have m5 : (marks x e).card = 5 := by
    by_contra n5
    have m4 : (marks x e).card = 4 := by have := N.1; have := N.2.1; omega
    by_cases one : ∀ k, (around x e k ∅).card ≤ 1
    · obtain ⟨g, gi, m⟩ := order_four m4 fun p hp r hr pr' => by
        have at1 : ∀ k, (p.1 = k ∨ p.2 = k) → (r.1 = k ∨ r.2 = k) → False := fun k a b => by
          have := one k; rw [around_card] at this
          exact pr' (card_le_one.1 this p (mem_filter.2 ⟨hp, a⟩) r (mem_filter.2 ⟨hr, b⟩))
        exact ⟨fun q => at1 _ (Or.inl rfl) (Or.inl q.symm), fun q => at1 _ (Or.inl rfl) (Or.inr q.symm), fun q => at1 _ (Or.inr rfl) (Or.inl q.symm), fun q => at1 _ (Or.inr rfl) (Or.inr q.symm)⟩
      have := H4 V x _ (h.sub gi) m
      rw [contacts_order gi] at this; omega
    · push Not at one
      obtain ⟨k, hk⟩ := one
      have sb := h.sub (Fin.succAbove_right_injective (p := k))
      have mw := marks_without (x := x) (e := e) k
      have w := without h k
      have d := deg2 k
      rcases H2 V x _ sb ((marks_eight H1 sb).2 (by omega)) with q | ⟨m, σ, τ, ex⟩
      · omega
      · have ns : ∀ i j, i ≠ j → ¬Share (fun i => e (k.succAbove i)) i j := fun i j ij ⟨a, b, q⟩ => ij (σ.symm.injective
          (ex.disjoint (σ.symm i) (σ.symm j) ((τ (σ.symm i)).symm a) ((τ (σ.symm j)).symm b) (by simpa using q)).1)
        have c := contacts_eq sb ns
        have s8 := marks_touching (x := x) (e := fun i => e (k.succAbove i))
        have c28 : (univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2).card = 28 := by decide
        rw [c28] at s8
        have := le25 k; omega
  refine ⟨by omega, m5, h.one_witness (by omega), deg2, ?_⟩
  have m3 : ∀ k, (around x e k ∅).card = 2 → (marks x fun i => e (k.succAbove i)).card = 3 := fun k hk => by have := marks_without (x := x) (e := e) k; omega
  by_cases tri : ∃ i j l : Fin 9, i ≠ j ∧ j ≠ l ∧ i ≠ l ∧ Marked x e i j ∧ Marked x e j l ∧ Marked x e i l
  · obtain ⟨i, j, l, ij, jl, il, mij, mjl, mil⟩ := tri
    have di : (around x e i ∅).card = 2 := le_antisymm (deg2 i) (by
      rw [← card_pair jl]; refine card_le_card fun v hv => ?_
      rcases mem_insert.1 hv with rfl | hv
      · exact mem_around.2 ⟨ij.symm, notMem_empty _, mij.symm⟩
      · rw [mem_singleton.1 hv]; exact mem_around.2 ⟨il.symm, notMem_empty _, mil.symm⟩)
    refine ⟨i, di, m3 i di, fun a b c ab bc ac ⟨mab, mbc, mac⟩ => ?_⟩
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq ij.symm; obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq il.symm
    have jl' : j' ≠ l' := fun q => jl (by rw [q])
    let e' : Fin 8 → Fin 3 → V := fun v => e (i.succAbove v)
    -- a base in two triangles has three missing pairs
    have bad : ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c → Marked x e' a b → Marked x e' a c → a ≠ j' ∧ a ≠ l' := fun a b c ab ac bc m1 m2 => by
      have : ∀ v, v = j' ∨ v = l' → a ≠ v := fun v hv q => by
        subst q
        have m0 : Marked x e i (i.succAbove a) := by rcases hv with rfl | rfl; exacts [mij, mil]
        have : ({i, i.succAbove b, i.succAbove c} : Finset (Fin 9)) ⊆ around x e (i.succAbove a) ∅ := fun v hv => by
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact mem_around.2 ⟨(Fin.succAbove_ne _ _).symm, notMem_empty _, m0⟩
          · exact mem_around.2 ⟨Fin.succAbove_right_injective.ne ab.symm, notMem_empty _, m1.symm⟩
          · exact mem_around.2 ⟨Fin.succAbove_right_injective.ne ac.symm, notMem_empty _, m2.symm⟩
        have := (card_le_card this).trans (deg2 _)
        rw [card_eq_three.2 ⟨_, _, _, (Fin.succAbove_ne i b).symm, (Fin.succAbove_ne i c).symm, Fin.succAbove_right_injective.ne bc, rfl⟩] at this
        omega
      exact ⟨this _ (Or.inl rfl), this _ (Or.inr rfl)⟩
    obtain ⟨a1, a2⟩ := bad a b c ab ac bc mab mac
    obtain ⟨b1, b2⟩ := bad b a c ab.symm bc ac mab.symm mbc
    obtain ⟨c1, c2⟩ := bad c a b ac.symm bc.symm ab mac.symm mbc.symm
    -- four missing pairs among the eight
    have sub : ({pr a b, pr a c, pr b c, pr j' l'} : Finset (Fin 8 × Fin 8)) ⊆ marks x e' := fun p hp => by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [pr_marks ab mab, pr_marks ac mac, pr_marks bc mbc, pr_marks jl' mjl]
    have ne : ∀ {u v w z : Fin 8}, (u ≠ w ∨ v ≠ z) → (u ≠ z ∨ v ≠ w) → pr u v ≠ pr w z := fun {u v w z} h1 h2 q => by
      rcases pr_cases u v with ⟨-, r⟩ | ⟨-, r⟩ <;> rcases pr_cases w z with ⟨-, r'⟩ | ⟨-, r'⟩ <;> rw [r, r', Prod.mk.injEq] at q
      exacts [h1.elim (· q.1) (· q.2), h2.elim (· q.1) (· q.2), h2.elim (· q.2) (· q.1), h1.elim (· q.2) (· q.1)]
    have := card_le_card sub
    rw [show (marks x e').card = 3 from m3 i di, card_insert_of_notMem, card_insert_of_notMem, card_pair (ne (Or.inl b1) (Or.inl b2))] at this
    · omega
    · simp only [mem_insert, mem_singleton]; push Not
      exact ⟨ne (Or.inl ab) (Or.inl ac), ne (Or.inl a1) (Or.inl a2)⟩
    · simp only [mem_insert, mem_singleton]; push Not
      exact ⟨ne (Or.inr bc) (Or.inr ab.symm), ne (Or.inl ab) (Or.inl ac), ne (Or.inl a1) (Or.inl a2)⟩
  · push Not at tri
    obtain ⟨k, hk⟩ : ∃ k, 2 ≤ (around x e k ∅).card := by
      by_contra hn; push Not at hn
      have := sum_le_card_nsmul univ (fun k => (around x e k ∅).card) 1 fun k _ => by have := hn k; omega
      rw [sum_around, m5, card_univ, Fintype.card_fin] at this; norm_num at this
    have hk := le_antisymm (deg2 k) hk
    exact ⟨k, hk, m3 k hk, fun a b c ab bc ac ⟨h1, h2, h3⟩ => tri _ _ _ (Fin.succAbove_right_injective.ne ab) (Fin.succAbove_right_injective.ne bc) (Fin.succAbove_right_injective.ne ac) h1 h2 h3⟩

/-! ### For `ExtremeEights` -/

/-- The hypothesis `NineGraphs` from its reduced form. -/
theorem nineGraphs (H1 : EighthFour) (H2 : EightSearch) (H3 : NoTriangle) (H4 : FourMissing) (G : NineGraphsReduced) : NineGraphs := fun V x e h c le => by
  obtain ⟨-, m, w, d, -⟩ := atThirtyOne H1 H2 H3 H4 V x e h c le
  exact G V x e h c le m w d

/-- **056bp34, 056bp35, 056bp39 without `SharpNine`.** -/
theorem all_bounds (H1 : EighthFour) (H2 : EightSearch) (H3 : NoTriangle) (H4 : FourMissing) (L : LowEight) (X : EightExtensions) (G : NineGraphsReduced) (H : NineExtensions) :
    NoEight 31 ∧ NineThirty 31 ∧ Averages 31 :=
  ExtremeEights.all_bounds H1 H2 L X (sharpNine H1 H2 H3 H4.noFour) (nineGraphs H1 H2 H3 H4 G) H

end NineContacts
