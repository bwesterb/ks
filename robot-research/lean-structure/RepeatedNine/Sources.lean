import NineContacts.Main
import RepeatedNine.Statement

/-!
# 056bp41, section 1: the reductions

READ THIS.  `reductions`: five missing pairs, at most two at a base, 22 to 26 rays.  `twoSources`: the choice of the base that is restored last, and the two sources.  Nothing is assumed.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks NineContacts ExtremeEights Finset

namespace RepeatedNine

variable {V : Type} {x : V → E} {n : ℕ} {e : Fin n → Fin 3 → V}

/-! ### Another order of the bases -/

theorem marked_symm {i j : Fin n} : Marked x e i j ↔ Marked x e j i := ⟨fun h => h.symm, fun h => h.symm⟩

theorem old_order {g : Fin n → Fin n} (hg : Function.Injective g) : old (fun i => e (g i)) = old e := by
  ext v; rw [mem_old, mem_old]
  constructor
  · rintro ⟨i, a, h⟩; exact ⟨g i, a, h⟩
  · rintro ⟨i, a, h⟩; obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.1 hg) i; exact ⟨j, a, h⟩

theorem marks_order {g : Fin n → Fin n} (hg : Function.Injective g) : (marks x fun i => e (g i)).card = (marks x e).card := by
  have hs := Finite.injective_iff_surjective.1 hg
  refine card_bij (fun p _ => pr (g p.1) (g p.2)) (fun p hp => ?_) (fun p hp q hq h => ?_) fun p hp => ?_
  · obtain ⟨h1, h2⟩ := mem_marks.1 hp
    exact pr_marks (hg.ne h1.ne) h2
  · have h1 := (mem_marks.1 hp).1; have h2 := (mem_marks.1 hq).1
    rcases pr_cases (g p.1) (g p.2) with ⟨-, r⟩ | ⟨-, r⟩ <;> rcases pr_cases (g q.1) (g q.2) with ⟨-, r'⟩ | ⟨-, r'⟩ <;> rw [r, r', Prod.mk.injEq] at h
    · exact Prod.ext (hg h.1) (hg h.2)
    · have a := hg h.1; have b := hg h.2; omega
    · have a := hg h.1; have b := hg h.2; omega
    · exact Prod.ext (hg h.2) (hg h.1)
  · obtain ⟨h1, h2⟩ := mem_marks.1 hp
    obtain ⟨i, hi⟩ := hs p.1; obtain ⟨j, hj⟩ := hs p.2
    have ij : i ≠ j := fun q => by rw [← hi, ← hj, q] at h1; exact lt_irrefl _ h1
    have m : Marked x e (g i) (g j) := by rw [hi, hj]; exact h2
    refine ⟨pr i j, pr_marks (e := fun i => e (g i)) ij m, ?_⟩
    rcases pr_cases i j with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r]
    · rcases pr_cases (g i) (g j) with ⟨-, r'⟩ | ⟨k, r'⟩
      · rw [r', hi, hj]
      · rw [hi, hj] at k; omega
    · rcases pr_cases (g j) (g i) with ⟨k, r'⟩ | ⟨-, r'⟩
      · rw [hi, hj] at k; omega
      · rw [r', hi, hj]

theorem touching_card : (marks x e).card + (touching x e).card = n.choose 2 := by
  rw [marks_touching]
  have h := Sym2.card_subtype_not_diag (α := Fin n)
  rw [Fintype.card_fin] at h
  rw [← h, Fintype.card_subtype]
  refine card_bij (fun p _ => s(p.1, p.2)) (fun p hp => ?_) (fun p hp q hq k => ?_) fun s hs => ?_
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢; rw [Sym2.mk_isDiag_iff]; exact hp.ne
  · simp only [mem_filter, mem_univ, true_and] at hp hq
    rcases Sym2.eq_iff.1 k with ⟨a, b⟩ | ⟨a, b⟩
    · exact Prod.ext a b
    · omega
  · induction s with
    | _ i j =>
      simp only [mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff] at hs
      rcases lt_or_gt_of_ne hs with k | k
      · exact ⟨(i, j), by simpa using k, rfl⟩
      · exact ⟨(j, i), by simpa using k, Sym2.eq_swap⟩

theorem touching_order {g : Fin n → Fin n} (hg : Function.Injective g) : (touching x fun i => e (g i)).card = (touching x e).card := by
  have := touching_card (x := x) (e := e); have := touching_card (x := x) (e := fun i => e (g i)); have := marks_order (x := x) (e := e) hg; omega

/-! ### The missing pairs -/

section
variable {e : Fin 9 → Fin 3 → V}

/-- The bases with a missing pair at `k`. -/
theorem missing_card (k : Fin 9) : missingAt x e k = (univ.filter fun i => i ≠ k ∧ Marked x e i k).card := by
  rw [missing_around]; congr 1; ext i; rw [mem_around]; simp

theorem marks_eight_card (k : Fin 9) : (marks x fun i => e (k.succAbove i)).card + missingAt x e k = (marks x e).card := by
  rw [missing_around]; exact marks_without k

theorem Nine.five (h : Nine x e) : (marks x e).card = 5 := by
  have := touching_card (x := x) (e := e); rw [h.links, show Nat.choose 9 2 = 36 from rfl] at this; omega

/-- **At most two missing pairs at a base**: without a base with three the others would have `J ≥ 26`. -/
theorem Nine.two (h : Nine x e) (k : Fin 9) : missingAt x e k ≤ 2 := by
  have a := touching_card (x := x) (e := fun i => e (k.succAbove i)); rw [show Nat.choose 8 2 = 28 from rfl] at a
  have := h.eight k; have := marks_eight_card (x := x) (e := e) k; have := h.five; omega

theorem missing_order {g : Fin 9 → Fin 9} (hg : Function.Injective g) (k : Fin 9) : missingAt x (fun i => e (g i)) k = missingAt x e (g k) := by
  rw [missing_card, missing_card]
  refine card_bij (fun i _ => g i) (fun i hi => ?_) (fun i _ j _ q => hg q) fun j hj => ?_
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact ⟨hg.ne hi.1, hi.2⟩
  · obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 hg) j
    simp only [mem_filter, mem_univ, true_and] at hj
    exact ⟨i, by simp only [mem_filter, mem_univ, true_and]; exact ⟨fun q => hj.1 (by rw [q]), hj.2⟩, rfl⟩

theorem without_card (e : Fin 9 → Fin 3 → V) (k : Fin 9) : (touching x fun i => e (k.succAbove i)).card + (marks x e).card = 28 + missingAt x e k := by
  have a := touching_card (x := x) (e := fun i => e (k.succAbove i)); rw [show Nat.choose 8 2 = 28 from rfl] at a
  have b := marks_eight_card (x := x) (e := e) k
  omega

theorem Nine.order (h : Nine x e) {g : Fin 9 → Fin 9} (hg : Function.Injective g) : Nine x fun i => e (g i) := by
  refine ⟨h.bases.sub hg, (touching_order hg).trans h.links, fun k => ?_⟩
  have a := without_card (x := x) (fun i => e (g i)) k
  have b := without_card (x := x) e (g k)
  rw [marks_order hg, missing_order hg] at a
  have c := h.eight (g k)
  have t : ∀ A : ℕ, A + (marks x e).card = 28 + missingAt x e (g k) → A ≤ 25 := fun A z => by omega
  exact t _ a

/-! ### The number of rays -/

/-- The slot `(i, a)` is **first** if its ray is in no earlier base. -/
def First (e : Fin 9 → Fin 3 → V) (p : Fin 9 × Fin 3) : Prop := ∀ j < p.1, ∀ b, e j b ≠ e p.1 p.2

/-- **`r - 1` occurrences are identified**, and `r (r - 1) / 2 ≥ r - 1` pairs of bases share: at least `27 - 5` rays. -/
theorem rays_ge (h : Bases x e) : 27 ≤ (old e).card + (marks x e).card := by
  have a : (univ.filter (First e)).card ≤ (old e).card := by
    refine card_le_card_of_injOn (fun p => e p.1 p.2) (fun p _ => mem_coe.2 (mem_old.2 ⟨_, _, rfl⟩)) fun p hp q hq k => ?_
    have hp := (mem_filter.1 (mem_coe.1 hp)).2; have hq := (mem_filter.1 (mem_coe.1 hq)).2
    have k : e p.1 p.2 = e q.1 q.2 := k
    have e1 : p.1 = q.1 := by
      rcases lt_trichotomy p.1 q.1 with l | l | l
      · exact absurd k (hq _ l _)
      · exact l
      · exact absurd k.symm (hp _ l _)
    exact Prod.ext e1 (h.inj p.1 (by rw [k, e1]))
  have b : (univ.filter fun p => ¬First e p).card ≤ (marks x e).card := by
    have c : ∀ p : Fin 9 × Fin 3, ¬First e p → ∃ j < p.1, ∃ b, e j b = e p.1 p.2 := fun p hp => by unfold First at hp; push Not at hp; exact hp
    choose! f f1 f2 using c
    refine card_le_card_of_injOn (fun p => (f p, p.1)) (fun p hp => ?_) fun p hp q hq k => ?_
    · have hp := (mem_filter.1 (mem_coe.1 hp)).2
      obtain ⟨b, hb⟩ := f2 p hp
      exact mem_coe.2 (mem_marks.2 ⟨f1 p hp, Or.inl ⟨b, _, hb⟩⟩)
    · have hp := (mem_filter.1 (mem_coe.1 hp)).2; have hq := (mem_filter.1 (mem_coe.1 hq)).2
      obtain ⟨k1, k2⟩ := Prod.ext_iff.1 k; dsimp only at k1 k2
      obtain ⟨b, hb⟩ := f2 p hp; obtain ⟨c, hc⟩ := f2 q hq
      rw [← k1, ← k2] at hc
      by_contra ne
      have s : p.2 ≠ q.2 := fun r => ne (Prod.ext k2 r)
      -- two common rays: the same base
      have sq := noSquare h.rays.1 h.rays.2
      have i1 : ∀ i a, e i a ∈ setOf e i := fun i a => mem_setOf.2 ⟨a, rfl⟩
      have := same sq (h.clique p.1) (h.clique (f p)) (fun r => s (h.inj _ r)) (i1 _ p.2) (i1 _ q.2) (hb ▸ i1 _ b) (hc ▸ i1 _ c)
      exact (f1 p hp).ne' (h.different this)
  have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin 9 × Fin 3))) (First e)
  rw [card_univ, show Fintype.card (Fin 9 × Fin 3) = 27 from rfl] at c
  omega

theorem rays_le {i j : Fin 9} (ij : i ≠ j) (s : Share e i j) : (old e).card ≤ 26 := by
  obtain ⟨a, b, k⟩ := s
  have : old e = ((univ : Finset (Fin 9 × Fin 3)).erase (i, a)).image fun p => e p.1 p.2 := by
    ext v; rw [mem_old]; constructor
    · rintro ⟨l, c, rfl⟩
      by_cases q : (l, c) = (i, a)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 q
        exact mem_image.2 ⟨(j, b), mem_erase.2 ⟨fun q => ij (Prod.ext_iff.1 q).1.symm, mem_univ _⟩, k.symm⟩
      · exact mem_image.2 ⟨(l, c), mem_erase.2 ⟨q, mem_univ _⟩, rfl⟩
    · intro h; obtain ⟨p, -, h⟩ := mem_image.1 h; exact ⟨p.1, p.2, h⟩
  rw [this]
  exact card_image_le.trans (by rw [card_erase_of_mem (mem_univ _)]; rfl)

theorem reductions : Reductions := fun V x e h => by
  refine ⟨h.five, h.two, by have := rays_ge h.bases; have := h.five; omega, h.bases.contacts_le.trans h.links.le, fun lt => ?_⟩
  have : ∃ i j, i ≠ j ∧ Share e i j := by
    by_contra n; push Not at n
    have := contacts_eq h.bases n; have := h.links; omega
  obtain ⟨i, j, ij, s⟩ := this
  exact ⟨⟨i, j, ij, s⟩, rays_le ij s⟩

/-! ### The two sources -/

theorem Nine.pick (h : Nine x e) : ∃ k, missingAt x e k = 2 ∧ (marks x fun i => e (k.succAbove i)).card = 3 ∧
    ∀ a b c : Fin 9, a ≠ k → b ≠ k → c ≠ k → a ≠ b → b ≠ c → a ≠ c → Marked x e a b → Marked x e b c → ¬Marked x e a c := by
  have five := h.five
  have m3 : ∀ k, missingAt x e k = 2 → (marks x fun i => e (k.succAbove i)).card = 3 := fun k hk => by have := marks_eight_card (x := x) (e := e) k; omega
  have deg : ∀ (a b c d : Fin 9), b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d → c ≠ d → Marked x e a b → Marked x e a c → ¬Marked x e a d := fun a b c d ba ca da bc bd cd m1 m2 m3 => by
    have t := h.two a; rw [missing_card] at t
    have : ({b, c, d} : Finset (Fin 9)) ⊆ univ.filter fun i => i ≠ a ∧ Marked x e i a := fun v hv => by
      simp only [mem_insert, mem_singleton] at hv
      simp only [mem_filter, mem_univ, true_and]
      rcases hv with rfl | rfl | rfl; exacts [⟨ba, m1.symm⟩, ⟨ca, m2.symm⟩, ⟨da, m3.symm⟩]
    have := (card_le_card this).trans t
    rw [card_eq_three.2 ⟨_, _, _, bc, bd, cd, rfl⟩] at this; omega
  by_cases tri : ∃ i j l : Fin 9, i ≠ j ∧ j ≠ l ∧ i ≠ l ∧ Marked x e i j ∧ Marked x e j l ∧ Marked x e i l
  · obtain ⟨i, j, l, ij, jl, il, mij, mjl, mil⟩ := tri
    have di : missingAt x e i = 2 := le_antisymm (h.two i) (by
      rw [missing_card, ← card_pair jl]; refine card_le_card fun v hv => ?_
      simp only [mem_filter, mem_univ, true_and]
      rcases mem_insert.1 hv with rfl | hv
      · exact ⟨ij.symm, mij.symm⟩
      · rw [mem_singleton.1 hv]; exact ⟨il.symm, mil.symm⟩)
    refine ⟨i, di, m3 i di, fun a b c ai bi ci ab bc ac mab mbc mac => ?_⟩
    -- `a`, `b`, `c` are not `j` or `l`: these have two missing pairs in the first triangle
    have bad : ∀ u v w : Fin 9, u ≠ i → v ≠ i → w ≠ i → u ≠ v → u ≠ w → v ≠ w → Marked x e u v → Marked x e u w → u ≠ j ∧ u ≠ l := fun u v w ui vi wi uv uw vw m1 m2 =>
      ⟨fun q => deg u i v w ui.symm uv.symm uw.symm vi.symm wi.symm vw (q ▸ mij.symm) m1 m2, fun q => deg u i v w ui.symm uv.symm uw.symm vi.symm wi.symm vw (q ▸ mil.symm) m1 m2⟩
    obtain ⟨a1, a2⟩ := bad a b c ai bi ci ab ac bc mab mac
    obtain ⟨b1, b2⟩ := bad b a c bi ai ci ab.symm bc ac mab.symm mbc
    obtain ⟨c1, c2⟩ := bad c a b ci ai bi ac.symm bc.symm ab mac.symm mbc.symm
    -- six missing pairs
    have sub : ({pr i j, pr i l, pr j l, pr a b, pr a c, pr b c} : Finset (Fin 9 × Fin 9)) ⊆ marks x e := fun p hp => by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_marks ij mij, pr_marks il mil, pr_marks jl mjl, pr_marks ab mab, pr_marks ac mac, pr_marks bc mbc]
    have ne : ∀ {u v w z : Fin 9}, (u ≠ w ∨ v ≠ z) → (u ≠ z ∨ v ≠ w) → pr u v ≠ pr w z := fun {u v w z} h1 h2 q => by
      rcases pr_cases u v with ⟨-, r⟩ | ⟨-, r⟩ <;> rcases pr_cases w z with ⟨-, r'⟩ | ⟨-, r'⟩ <;> rw [r, r', Prod.mk.injEq] at q
      exacts [h1.elim (· q.1) (· q.2), h2.elim (· q.1) (· q.2), h2.elim (· q.2) (· q.1), h1.elim (· q.2) (· q.1)]
    have := card_le_card sub
    rw [five, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair (ne (Or.inl ab) (Or.inl ac))] at this
    · omega
    all_goals simp only [mem_insert, mem_singleton]; push Not
    · exact ⟨ne (Or.inr bc) (Or.inl ac), ne (Or.inl ab) (Or.inl ac)⟩
    · exact ⟨ne (Or.inl a1.symm) (Or.inl b1.symm), ne (Or.inl a1.symm) (Or.inl c1.symm), ne (Or.inl b1.symm) (Or.inl c1.symm)⟩
    · exact ⟨ne (Or.inl ij) (Or.inl il), ne (Or.inl ai.symm) (Or.inl bi.symm), ne (Or.inl ai.symm) (Or.inl ci.symm), ne (Or.inl bi.symm) (Or.inl ci.symm)⟩
    · exact ⟨ne (Or.inr jl) (Or.inl il), ne (Or.inl ij) (Or.inl il), ne (Or.inl ai.symm) (Or.inl bi.symm), ne (Or.inl ai.symm) (Or.inl ci.symm), ne (Or.inl bi.symm) (Or.inl ci.symm)⟩
  · push Not at tri
    obtain ⟨k, hk⟩ : ∃ k, 2 ≤ missingAt x e k := by
      by_contra hn; push Not at hn
      have s := sum_around (x := x) (e := e)
      have := sum_le_card_nsmul univ (fun k => (around x e k ∅).card) 1 fun k _ => by have := hn k; rw [missing_around] at this; omega
      rw [s, five, card_univ, Fintype.card_fin] at this; norm_num at this
    have hk := le_antisymm (h.two k) hk
    exact ⟨k, hk, m3 k hk, fun a b c _ _ _ ab bc ac h1 h2 => tri _ _ _ ab bc ac h1 h2⟩

/-- An injective map with given values. -/
theorem extend {m : ℕ} (s t : Fin m → Fin 9) (hs : Function.Injective s) (ht : Function.Injective t) : ∃ g : Fin 9 → Fin 9, Function.Injective g ∧ ∀ i, g (s i) = t i := by
  obtain ⟨g, hg⟩ := (Equiv.Perm.isMultiplyPretransitive (Fin 9) m).exists_smul_eq ⟨s, hs⟩ ⟨t, ht⟩
  exact ⟨g, g.injective, fun i => by have := DFunLike.congr_fun hg i; simpa using this⟩

theorem pr_comm' (i j : Fin 9) : pr i j = pr j i := by unfold pr; split_ifs <;> first | rfl | (exfalso; omega) | (have : i = j := by omega); rw [this]

theorem pr_eq {i j u v : Fin 9} (h : pr i j = pr u v) : i = u ∧ j = v ∨ i = v ∧ j = u := by
  rcases pr_cases i j with ⟨-, r⟩ | ⟨-, r⟩ <;> rcases pr_cases u v with ⟨-, r'⟩ | ⟨-, r'⟩ <;> rw [r, r', Prod.mk.injEq] at h
  exacts [Or.inl h, Or.inr h, Or.inr ⟨h.2, h.1⟩, Or.inl ⟨h.2, h.1⟩]

theorem twoSources : TwoSources := fun V x e h => by
  obtain ⟨k, k2, m3, tri⟩ := h.pick
  -- the three missing pairs without `k`
  obtain ⟨p, q, r, pq, prr, qr, all, mem⟩ : ∃ p q r : Fin 9 × Fin 9, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ (∀ i j, i ≠ j → i ≠ k → j ≠ k → Marked x e i j → pr i j = p ∨ pr i j = q ∨ pr i j = r) ∧
      ∀ s, s = p ∨ s = q ∨ s = r → s.1 < s.2 ∧ s.1 ≠ k ∧ s.2 ≠ k ∧ Marked x e s.1 s.2 := by
    have c : ((marks x e).filter fun p => ¬(p.1 = k ∨ p.2 = k)).card = 3 := by
      have a := card_filter_add_card_filter_not (s := marks x e) fun p => p.1 = k ∨ p.2 = k
      have b : ((marks x e).filter fun p => p.1 = k ∨ p.2 = k).card = 2 := k2
      have := h.five; omega
    obtain ⟨p, q, r, pq, prr, qr, hs⟩ := card_eq_three.1 c
    refine ⟨p, q, r, pq, prr, qr, fun i j ij ik jk m => ?_, fun s hs' => ?_⟩
    · have : pr i j ∈ (marks x e).filter fun p => ¬(p.1 = k ∨ p.2 = k) := mem_filter.2 ⟨pr_marks ij m, by
        rcases pr_cases i j with ⟨-, r⟩ | ⟨-, r⟩ <;> rw [r]; exacts [not_or.2 ⟨ik, jk⟩, not_or.2 ⟨jk, ik⟩]⟩
      rw [hs] at this; simpa using this
    · have : s ∈ (marks x e).filter fun p => ¬(p.1 = k ∨ p.2 = k) := by rw [hs]; simpa using hs'
      obtain ⟨a, b⟩ := mem_filter.1 this
      obtain ⟨a1, a2⟩ := mem_marks.1 a
      exact ⟨a1, (not_or.1 b).1, (not_or.1 b).2, a2⟩
  have self : ∀ s : Fin 9 × Fin 9, s.1 < s.2 → pr s.1 s.2 = s := fun s hs => by unfold pr; rw [ite_eq_left hs]
  by_cases two : ∃ u a c, u ≠ k ∧ a ≠ k ∧ c ≠ k ∧ u ≠ a ∧ u ≠ c ∧ a ≠ c ∧ Marked x e u a ∧ Marked x e u c
  · obtain ⟨u, a, c, uk, ak, ck, ua, uc, ac, ma, mc⟩ := two
    have ne : pr u a ≠ pr u c := fun s => by rcases pr_eq s with ⟨-, s⟩ | ⟨s, -⟩; exacts [ac s, uc s]
    -- the third pair
    obtain ⟨s, hs, s1, s2, all'⟩ : ∃ s, (s = p ∨ s = q ∨ s = r) ∧ s ≠ pr u a ∧ s ≠ pr u c ∧ ∀ i j, i ≠ j → i ≠ k → j ≠ k → Marked x e i j → pr i j = pr u a ∨ pr i j = pr u c ∨ pr i j = s := by
      rcases all u a ua uk ak ma with h1 | h1 | h1 <;> rcases all u c uc uk ck mc with h2 | h2 | h2 <;> try exact absurd (h1.trans h2.symm) ne
      · exact ⟨r, by tauto, by rw [h1]; exact prr.symm, by rw [h2]; exact qr.symm, fun i j a1 a2 a3 a4 => by rw [h1, h2]; exact all i j a1 a2 a3 a4⟩
      · exact ⟨q, by tauto, by rw [h1]; exact pq.symm, by rw [h2]; exact qr, fun i j a1 a2 a3 a4 => by rw [h1, h2]; have := all i j a1 a2 a3 a4; tauto⟩
      · exact ⟨r, by tauto, by rw [h1]; exact qr.symm, by rw [h2]; exact prr.symm, fun i j a1 a2 a3 a4 => by rw [h1, h2]; have := all i j a1 a2 a3 a4; tauto⟩
      · exact ⟨p, by tauto, by rw [h1]; exact pq, by rw [h2]; exact prr, fun i j a1 a2 a3 a4 => by rw [h1, h2]; have := all i j a1 a2 a3 a4; tauto⟩
      · exact ⟨q, by tauto, by rw [h1]; exact qr, by rw [h2]; exact pq.symm, fun i j a1 a2 a3 a4 => by rw [h1, h2]; have := all i j a1 a2 a3 a4; tauto⟩
      · exact ⟨p, by tauto, by rw [h1]; exact prr, by rw [h2]; exact pq, fun i j a1 a2 a3 a4 => by rw [h1, h2]; have := all i j a1 a2 a3 a4; tauto⟩
    obtain ⟨lt, k1, k3, ms⟩ := mem s hs
    have ps := self s lt
    -- `u` has no third neighbour
    have deg : ∀ d, d ≠ u → Marked x e u d → d = a ∨ d = c := fun d du m => by
      by_contra n; push Not at n
      have t := h.two u; rw [missing_card] at t
      have : ({a, c, d} : Finset (Fin 9)) ⊆ univ.filter fun i => i ≠ u ∧ Marked x e i u := fun v hv => by
        simp only [mem_insert, mem_singleton] at hv
        simp only [mem_filter, mem_univ, true_and]
        rcases hv with rfl | rfl | rfl; exacts [⟨ua.symm, ma.symm⟩, ⟨uc.symm, mc.symm⟩, ⟨du, m.symm⟩]
      have := (card_le_card this).trans t
      rw [card_eq_three.2 ⟨_, _, _, ac, n.1.symm, n.2.symm, rfl⟩] at this; omega
    obtain ⟨v, w, vw, vk, wk, vu, wu, va, vc, mv, sv⟩ : ∃ v w, v ≠ w ∧ v ≠ k ∧ w ≠ k ∧ v ≠ u ∧ w ≠ u ∧ v ≠ a ∧ v ≠ c ∧ Marked x e v w ∧ s = pr v w := by
      have u1 : s.1 ≠ u := fun z => by
        rcases deg s.2 (z ▸ lt.ne') (z ▸ ms) with y | y
        · exact s1 (by rw [← ps, z, y])
        · exact s2 (by rw [← ps, z, y])
      have u2 : s.2 ≠ u := fun z => by
        rcases deg s.1 (z ▸ lt.ne) (z ▸ ms.symm) with y | y
        · exact s1 (by rw [← ps, z, y]; exact pr_comm' _ _)
        · exact s2 (by rw [← ps, z, y]; exact pr_comm' _ _)
      by_cases z : s.1 ≠ a ∧ s.1 ≠ c
      · exact ⟨s.1, s.2, lt.ne, k1, k3, u1, u2, z.1, z.2, ms, ps.symm⟩
      · refine ⟨s.2, s.1, lt.ne', k3, k1, u2, u1, fun y => ?_, fun y => ?_, ms.symm, by rw [pr_comm', ps]⟩
        · have z : s.1 = c := by by_contra n; exact z ⟨fun q => lt.ne (q.trans y.symm), n⟩
          exact tri u a c uk ak ck ua ac uc ma (by rw [← y, ← z]; exact ms.symm) mc
        · have z : s.1 = a := by by_contra n; exact z ⟨n, fun q => lt.ne (q.trans y.symm)⟩
          exact tri u a c uk ak ck ua ac uc ma (by rw [← y, ← z]; exact ms) mc
    rw [sv] at all'
    obtain ⟨g, gi, hg⟩ := extend ![8, 7, 6] ![k, u, v] (by decide) (by
      intro i j; fin_cases i <;> fin_cases j <;> simp [uk, uk.symm, vk, vk.symm, vu, vu.symm])
    have g8 : g 8 = k := hg 0; have g7 : g 7 = u := hg 1; have g6 : g 6 = v := hg 2
    have low : ∀ y, y ≠ k → y ≠ u → y ≠ v → ∃ i : Fin 9, i.val < 6 ∧ g i = y := fun y yk yu yv => by
      obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 gi) y
      refine ⟨i, ?_, rfl⟩
      have a1 : i ≠ 8 := fun q => yk (by rw [q, g8]); have a2 : i ≠ 7 := fun q => yu (by rw [q, g7]); have a3 : i ≠ 6 := fun q => yv (by rw [q, g6])
      omega
    have hi : ∀ i : Fin 9, i.val < 6 → g i ≠ k ∧ g i ≠ u ∧ g i ≠ v := fun i i6 =>
      ⟨fun q => by have := gi (q.trans g8.symm); subst this; simp at i6, fun q => by have := gi (q.trans g7.symm); subst this; simp at i6, fun q => by have := gi (q.trans g6.symm); subst this; simp at i6⟩
    refine ⟨g, gi, Or.inr ⟨?_, fun i j ij i6 j6 m => ?_, ?_, ?_, fun m => ?_⟩⟩
    · rw [missing_order gi, g8]; exact k2
    · have a1 := hi i i6; have a2 := hi j j6
      rcases all' _ _ (gi.ne ij) a1.1 a2.1 m with z | z | z <;> rcases pr_eq z with ⟨z1, z2⟩ | ⟨z1, z2⟩
      exacts [a1.2.1 z1, a2.2.1 z2, a1.2.1 z1, a2.2.1 z2, a1.2.2 z1, a2.2.2 z2]
    · obtain ⟨i, i6, gw⟩ := low w wk wu vw.symm
      refine card_eq_one.2 ⟨i, ?_⟩
      ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]; change _ ∧ Marked x e (g j) (g 6) ↔ _; rw [g6]
      constructor
      · rintro ⟨j6, m⟩
        have a1 := hi j j6
        rcases all' _ _ a1.2.2 a1.1 vk m with z | z | z <;> rcases pr_eq z with ⟨z1, z2⟩ | ⟨z1, z2⟩
        exacts [absurd z1 a1.2.1, absurd z2 vu, absurd z1 a1.2.1, absurd z2 vu, absurd z1 a1.2.2, gi (z1.trans gw.symm)]
      · rintro rfl; exact ⟨i6, by rw [gw]; exact mv.symm⟩
    · obtain ⟨i, i6, ga⟩ := low a ak ua.symm va.symm
      obtain ⟨j, j6, gc⟩ := low c ck uc.symm vc.symm
      refine card_eq_two.2 ⟨i, j, fun q => ac (by rw [← ga, ← gc, q]), ?_⟩
      ext l; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; change _ ∧ Marked x e (g l) (g 7) ↔ _; rw [g7]
      constructor
      · rintro ⟨l6, m⟩
        rcases deg _ (hi l l6).2.1 m.symm with z | z
        exacts [Or.inl (gi (z.trans ga.symm)), Or.inr (gi (z.trans gc.symm))]
      · rintro (rfl | rfl)
        exacts [⟨i6, by rw [ga]; exact ma.symm⟩, ⟨j6, by rw [gc]; exact mc.symm⟩]
    · have m : Marked x e (g 6) (g 7) := m
      rw [g6, g7] at m
      rcases deg v vu m.symm with z | z; exacts [va z, vc z]
  · push Not at two
    obtain ⟨p0, p1, p2, mp⟩ := mem p (by tauto)
    obtain ⟨q0, q1, q2, mq⟩ := mem q (by tauto)
    obtain ⟨r0, r1, r2, mr⟩ := mem r (by tauto)
    -- different pairs have no common base
    have ap : ∀ s t : Fin 9 × Fin 9, s.1 < s.2 → t.1 < t.2 → s.1 ≠ k → s.2 ≠ k → t.1 ≠ k → t.2 ≠ k → Marked x e s.1 s.2 → Marked x e t.1 t.2 → s ≠ t → s.1 ≠ t.1 ∧ s.1 ≠ t.2 ∧ s.2 ≠ t.1 ∧ s.2 ≠ t.2 := by
      intro s t s0 t0 s1 s2 t1 t2 ms mt st
      refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
      · exact two s.1 s.2 t.2 s1 s2 t2 s0.ne (z ▸ t0.ne) (fun y => st (Prod.ext z y)) ms (z ▸ mt)
      · exact two s.1 s.2 t.1 s1 s2 t1 s0.ne (z ▸ t0.ne') (fun y => by rw [y, z] at s0; exact lt_asymm s0 t0) ms (z ▸ mt.symm)
      · exact two s.2 s.1 t.2 s2 s1 t2 s0.ne' (z ▸ t0.ne) (fun y => by rw [y, z] at s0; exact lt_asymm s0 t0) ms.symm (z ▸ mt)
      · exact two s.2 s.1 t.1 s2 s1 t1 s0.ne' (z ▸ t0.ne') (fun y => st (Prod.ext y z)) ms.symm (z ▸ mt.symm)
    obtain ⟨a1, a2, a3, a4⟩ := ap p q p0 q0 p1 p2 q1 q2 mp mq pq
    obtain ⟨b1, b2, b3, b4⟩ := ap p r p0 r0 p1 p2 r1 r2 mp mr prr
    obtain ⟨c1, c2, c3, c4⟩ := ap q r q0 r0 q1 q2 r1 r2 mq mr qr
    have inj : Function.Injective ![p.1, p.2, q.1, q.2, r.1, r.2, k] := by
      have l : ([p.1, p.2, q.1, q.2, r.1, r.2, k] : List (Fin 9)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨p0.ne, a1, a2, b1, b2, p1⟩, ⟨a3, a4, b3, b4, p2⟩, ⟨q0.ne, c1, c2, q1⟩, ⟨c3, c4, q2⟩, ⟨r0.ne, r1⟩, r2⟩
      intro i j z
      have := (List.nodup_iff_injective_get.1 l) (a₁ := i) (a₂ := j) (by fin_cases i <;> fin_cases j <;> first | rfl | exact z)
      exact this
    obtain ⟨g, gi, hg⟩ := extend ![0, 1, 2, 3, 4, 5, 8] _ (by decide) inj
    have g0 : g 0 = p.1 := hg 0; have g1 : g 1 = p.2 := hg 1; have g2 : g 2 = q.1 := hg 2; have g3 : g 3 = q.2 := hg 3
    have g4 : g 4 = r.1 := hg 4; have g5 : g 5 = r.2 := hg 5; have g8 : g 8 = k := hg 6
    refine ⟨g, gi, Or.inl ⟨?_, fun i j ij i8 j8 => ⟨fun m => ?_, fun m => ?_⟩⟩⟩
    · rw [missing_order gi, g8]; exact k2
    · have z := all _ _ (gi.ne ij) (g8 ▸ gi.ne i8) (g8 ▸ gi.ne j8) m
      rw [← self p p0, ← self q q0, ← self r r0, ← g0, ← g1, ← g2, ← g3, ← g4, ← g5] at z
      rcases z with z | z | z <;> rcases pr_eq z with ⟨z1, z2⟩ | ⟨z1, z2⟩ <;> rw [gi z1, gi z2] <;> exact ⟨rfl, by decide⟩
    · have m' : ∀ i j : Fin 9, i ≠ j → Partners i j → (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3 ∨ i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 5 ∨ i = 5 ∧ j = 4) := by unfold Partners; decide
      change Marked x e (g i) (g j)
      rcases m' i j ij m with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [g0, g1]; exact mp
      · rw [g0, g1]; exact mp.symm
      · rw [g2, g3]; exact mq
      · rw [g2, g3]; exact mq.symm
      · rw [g4, g5]; exact mr
      · rw [g4, g5]; exact mr.symm

/-- **The complete five** of the first source: one partner of each pair, and the two bases 6 and 7. -/
theorem ThreePairs.five (h : ThreePairs x e) (i j : Fin 9) (ij : i ≠ j) (hi : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 7) (hj : j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 7) : ¬Marked x e i j := by
  rw [h.pairs i j ij (by omega) (by omega)]; unfold Partners; omega

end

end RepeatedNine
