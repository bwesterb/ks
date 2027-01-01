import FourteenContacts.Basic
import FourteenContacts.TableUse

/-! Section 1: the charges.  `J - E` is at most the bound of the table. -/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace FourteenContacts

/-- Comparing sums along a relation. -/
theorem rel_sum {α β : Type} {S : Finset α} {T : Finset β} {f : α → ℕ} {g : β → ℕ} (R : α → β → Prop) (h : ∀ a ∈ S, f a ≠ 0 → ∃ b ∈ T, R a b ∧ f a ≤ g b)
    (inj : ∀ a ∈ S, ∀ a' ∈ S, ∀ b, R a b → R a' b → a = a') : ∑ a ∈ S, f a ≤ ∑ b ∈ T, g b := by
  have e : ∑ a ∈ S, f a = ∑ a ∈ S.filter (fun a => f a ≠ 0), f a := (sum_filter_ne_zero S).symm
  rw [e]
  have h' : ∀ a : {a // a ∈ S.filter fun a => f a ≠ 0}, ∃ b ∈ T, R a b ∧ f a ≤ g b := fun a => h a (mem_filter.1 a.2).1 (mem_filter.1 a.2).2
  choose φ h1 h2 h3 using h'
  rw [← sum_coe_sort]
  calc ∑ a : {a // a ∈ S.filter fun a => f a ≠ 0}, f a ≤ ∑ a : {a // a ∈ S.filter fun a => f a ≠ 0}, g (φ a) := sum_le_sum fun a _ => h3 a
    _ = ∑ b ∈ univ.image φ, g b := (sum_image fun a _ a' _ k => Subtype.ext (inj a (mem_filter.1 a.2).1 a' (mem_filter.1 a'.2).1 _ (h2 a) (k ▸ h2 a'))).symm
    _ ≤ ∑ b ∈ T, g b := sum_le_sum_of_subset fun b hb => by obtain ⟨a, -, rfl⟩ := mem_image.1 hb; exact h1 a

/-- The pairs `i < j` of indices. -/
def p5 : Finset (Fin 5 × Fin 5) := univ.filter fun p => p.1 < p.2

theorem sum_p5 (f : ℕ → ℕ → ℕ) : ∑ p ∈ p5, f p.1 p.2 = su (fun p => f p.1 p.2) pl := by
  have : p5 = {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by decide
  rw [this]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  rfl

theorem sum_f5 (f : ℕ → ℕ) : ∑ i : Fin 5, f i = su f five := by
  rw [Fin.sum_univ_five]; simp only [su, five]; simp [Nat.add_assoc]

variable {V : Type} {x : V → E} {e : Fin 9 → Fin 3 → V}

/-- The number of pairs of bases with the right angle `{u, v}`. -/
theorem fibre_le (g : Fin 9 × Fin 9 → Sym2 V) (hg : ∀ p ∈ touching x e, Witness x e (g p) p) {u v : V} :
    ((touching x e).filter fun p => g p = s(u, v)).card ≤ (thr e u \ thr e v).card * (thr e v \ thr e u).card := by
  rw [← card_product]
  have key : ∀ p ∈ (touching x e).filter (fun p => g p = s(u, v)), p.1 < p.2 ∧ ((p.1 ∈ thr e u \ thr e v ∧ p.2 ∈ thr e v \ thr e u) ∨ (p.2 ∈ thr e u \ thr e v ∧ p.1 ∈ thr e v \ thr e u)) := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨lt, ns, a, b, k, -⟩ := hg p h1
    rw [h2] at k
    have no : ∀ w, w ∈ StrongLinks.setOf e p.1 → w ∈ StrongLinks.setOf e p.2 → False := fun w a b => ns (share_iff.2 ⟨w, a, b⟩)
    have ha : e p.1 a ∈ StrongLinks.setOf e p.1 := mem_setOf.2 ⟨a, rfl⟩
    have hb : e p.2 b ∈ StrongLinks.setOf e p.2 := mem_setOf.2 ⟨b, rfl⟩
    refine ⟨lt, ?_⟩
    simp only [mem_sdiff, mem_thr]
    rcases Sym2.eq_iff.1 k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨⟨ha, fun k => no _ k hb⟩, hb, fun k => no _ ha k⟩
    · exact .inr ⟨⟨hb, fun k => no _ ha k⟩, ha, fun k => no _ k hb⟩
  refine card_le_card_of_injOn (fun p => if p.1 ∈ thr e u \ thr e v then (p.1, p.2) else (p.2, p.1)) (fun p hp => ?_) (fun p hp q hq k => ?_)
  · obtain ⟨-, h | h⟩ := key p hp
    · simp only [h.1, ↓reduceIte, coe_product]; exact ⟨h.1, h.2⟩
    · have : p.1 ∉ thr e u \ thr e v := fun k => (mem_sdiff.1 h.2).2 (mem_sdiff.1 k).1
      simp only [this, ↓reduceIte, coe_product]; exact ⟨h.1, h.2⟩
  · have lp := (key p hp).1; have lq := (key q hq).1
    simp only at k
    split_ifs at k with h1 h2 h2 <;> (rw [Prod.mk.injEq] at k; ext <;> omega)

section
variable (e) (c : Fin 5 → V)

/-- The multiplicities, with number indices. -/
noncomputable def rr (n : ℕ) : ℕ := if h : n < 5 then mu e (c ⟨n, h⟩) else 0

/-- The marked graph on the five rays. -/
noncomputable def M (x : V → E) (i j : Fin 5) : ℕ :=
  if (orthGraph x).Adj (c i) (c j) ∧ 2 ≤ mu e (c i) ∧ 2 ≤ mu e (c j) then if ∃ k, c i ∈ StrongLinks.setOf e k ∧ c j ∈ StrongLinks.setOf e k then 2 else 1 else 0
noncomputable def mm (x : V → E) : Mat := fun i j => if h : i < 5 ∧ j < 5 then M e c x ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The centre `c i` is used by a private ray of the base `k`, away from its own bases. -/
def Uses (x : V → E) (i : Fin 5) (k : Fin 9) : Prop := c i ∉ StrongLinks.setOf e k ∧ 2 ≤ mu e (c i) ∧ ∃ p ∈ StrongLinks.setOf e k, mu e p = 1 ∧ (orthGraph x).Adj (c i) p

/-- A base without centres. -/
def Loose (e : Fin 9 → Fin 3 → V) (k : Fin 9) : Prop := ∀ v ∈ StrongLinks.setOf e k, mu e v = 1

/-- The weight used at a base. -/
noncomputable def used (x : V → E) (k : Fin 9) : ℕ := ∑ i : Fin 5, if Uses e c x i k then mu e (c i) - 1 else 0
end

variable {c : Fin 5 → V}

theorem rr_val (i : Fin 5) : rr e c i = mu e (c i) := by simp [rr]
theorem mm_val (i j : Fin 5) : mm e c x i j = M e c x i j := by simp [mm]

theorem M_ne {i j : Fin 5} : M e c x i j ≠ 0 ↔ (orthGraph x).Adj (c i) (c j) ∧ 2 ≤ mu e (c i) ∧ 2 ≤ mu e (c j) := by
  unfold M; split_ifs <;> simp_all
theorem M_two {i j : Fin 5} : M e c x i j = 2 ↔ ((orthGraph x).Adj (c i) (c j) ∧ 2 ≤ mu e (c i) ∧ 2 ≤ mu e (c j)) ∧ ∃ k, c i ∈ StrongLinks.setOf e k ∧ c j ∈ StrongLinks.setOf e k := by
  unfold M; split_ifs with h1 h2 <;> simp [h1] <;> simpa using h2
theorem M_le (i j : Fin 5) : M e c x i j ≤ 2 := by unfold M; split_ifs <;> omega

theorem to_fin {P : ℕ → Prop} (h : ∀ i : Fin 5, P i) : ∀ i < 5, P i := fun i hi => h ⟨i, hi⟩

theorem valid (h : Extreme x e) (ci : Function.Injective c) : Valid (rr e c) (mm e c x) where
  square := to_fin fun i => to_fin fun j => fun ij => to_fin fun k => to_fin fun l => by
    simp only [mm_val]
    intro h1 h2 h3 h4
    have := sq h.bases (c i) (c j) (c k) (c l) (fun k => ij (congrArg _ (ci k))) (M_ne.1 h1).1 (M_ne.1 h2).1 (M_ne.1 h3).1 (M_ne.1 h4).1
    exact congrArg _ (ci this)
  tri := to_fin fun i => to_fin fun j => by
    simp only [mm_val]
    intro h1; refine to_fin fun k => ?_
    simp only [mm_val]
    intro h2; by_contra h3
    obtain ⟨⟨a, m1, m2⟩, b, b1, b2⟩ := M_two.1 h1
    obtain ⟨a2, -, m3⟩ := M_ne.1 h2; obtain ⟨a3, -, -⟩ := M_ne.1 h3
    exact no_three h b1 b2 (third' h.bases b1 b2 a.ne a2 a3) a.ne a2.ne a3.ne m1 m2 m3
  centre := to_fin fun i => to_fin fun j => by rw [mm_val, rr_val]; exact fun h => (M_ne.1 h).2.1
  two := to_fin fun i => to_fin fun j => by
    rw [mm_val, rr_val]; intro h1
    obtain ⟨⟨a, m1, m2⟩, b, b1, b2⟩ := M_two.1 h1
    have := mu_add h b1 b2 a.ne; omega
  small := to_fin fun i => to_fin fun j => by rw [mm_val]; exact M_le i j
  symm := to_fin fun i => to_fin fun j => by
    rw [mm_val, mm_val]; unfold M
    have e1 : ((orthGraph x).Adj (c i) (c j) ∧ 2 ≤ mu e (c i) ∧ 2 ≤ mu e (c j)) ↔ ((orthGraph x).Adj (c j) (c i) ∧ 2 ≤ mu e (c j) ∧ 2 ≤ mu e (c i)) := by rw [SimpleGraph.adj_comm]; tauto
    have e2 : (∃ k, c i ∈ StrongLinks.setOf e k ∧ c j ∈ StrongLinks.setOf e k) ↔ ∃ k, c j ∈ StrongLinks.setOf e k ∧ c i ∈ StrongLinks.setOf e k := exists_congr fun k => and_comm
    simp only [e1, e2]
  diag := to_fin fun i => by rw [mm_val]; by_contra h; exact (M_ne.1 h).1.ne rfl

/-- A private ray lies in one base. -/
theorem one_base {p : V} (hp : mu e p = 1) {k l : Fin 9} (h1 : p ∈ StrongLinks.setOf e k) (h2 : p ∈ StrongLinks.setOf e l) : k = l := by
  obtain ⟨a, ha⟩ := card_eq_one.1 hp
  have := (ha ▸ mem_thr.2 h1 : k ∈ ({a} : Finset (Fin 9))); have := (ha ▸ mem_thr.2 h2 : l ∈ ({a} : Finset (Fin 9)))
  simp_all

/-- Two rays at a right angle to one used private ray and to another one: the same ray. -/
theorem cn_mm {i j : Fin 5} (H : ∀ k : Fin 5, 2 ≤ mu e (c k) → (orthGraph x).Adj (c i) (c k) → (orthGraph x).Adj (c j) (c k) → False) : cn (mm e c x) i j = 0 :=
  cn_zero.2 (to_fin fun k => by
    rw [mm_val, mm_val]; intro h1; by_contra h2
    exact H k (M_ne.1 h1).2.2 (M_ne.1 h1).1 (M_ne.1 h2).1)

/-- **The first bound**: `J - E` by pairs of centres and uses of centres. -/
theorem first_bound (h : Extreme x e) (ci : Function.Injective c) (cc : ∀ v, 2 ≤ mu e v → ∃ i, c i = v) :
    31 ≤ (contacts x e).card + ∑ p ∈ p5, (if M e c x p.1 p.2 = 1 then mu e (c p.1) * mu e (c p.2) - 1 else 0) + ∑ k, used e c x k := by
  obtain ⟨g, g1, g2⟩ := h.bases.source
  let F : Sym2 V → ℕ := fun s => ((touching x e).filter fun p => g p = s).card
  have J : 31 = ∑ s ∈ contacts x e, F s := by
    rw [← h.pairs]; exact card_eq_sum_card_fiberwise fun p hp => mem_contacts.2 ⟨p, g2 p hp⟩
  have J2 : 31 ≤ (contacts x e).card + ∑ s ∈ contacts x e, (F s - 1) := by
    rw [J, card_eq_sum_ones, ← sum_add_distrib]; exact sum_le_sum fun s _ => by omega
  let P : Sym2 V → Prop := fun s => ∀ v ∈ s, 2 ≤ mu e v
  have wit : ∀ s ∈ contacts x e, ∃ u v a b, s = s(u, v) ∧ (orthGraph x).Adj u v ∧ u ∈ StrongLinks.setOf e a ∧ v ∈ StrongLinks.setOf e b ∧ ¬Share e a b := fun s hs => by
    obtain ⟨p, -, ns, a, b, rfl, k⟩ := mem_contacts.1 hs
    exact ⟨_, _, p.1, p.2, rfl, StrongLinks.adj_of h.bases.rays k, mem_setOf.2 ⟨a, rfl⟩, mem_setOf.2 ⟨b, rfl⟩, ns⟩
  have fib : ∀ u v, F s(u, v) ≤ (thr e u \ thr e v).card * (thr e v \ thr e u).card := fun u v => fibre_le g g2
  have fib' : ∀ u v, F s(u, v) ≤ mu e u * mu e v := fun u v => (fib u v).trans (Nat.mul_le_mul (card_le_card sdiff_subset) (card_le_card sdiff_subset))
  have A : ∑ s ∈ (contacts x e).filter (fun s => P s), (F s - 1) ≤ ∑ p ∈ p5, (if M e c x p.1 p.2 = 1 then mu e (c p.1) * mu e (c p.2) - 1 else 0) := by
    refine rel_sum (fun s p => s = s(c p.1, c p.2)) (fun s hs h0 => ?_) (fun a _ a' _ b h1 h2 => h1.trans h2.symm)
    obtain ⟨hs, hP⟩ := mem_filter.1 hs
    obtain ⟨u, v, -, -, rfl, adj, -⟩ := wit s hs
    have key : ∀ i j : Fin 5, i < j → 2 ≤ mu e (c i) → 2 ≤ mu e (c j) → (orthGraph x).Adj (c i) (c j) → F s(c i, c j) - 1 ≠ 0 → F s(c i, c j) - 1 ≤ (if M e c x i j = 1 then mu e (c i) * mu e (c j) - 1 else 0) := by
      intro i j ij m1 m2 ad h0
      have ne := M_ne.2 ⟨ad, m1, m2⟩
      have le := M_le (e := e) (c := c) (x := x) i j
      by_cases h2 : M e c x i j = 2
      · exfalso
        obtain ⟨-, k, k1, k2⟩ := M_two.1 h2
        have a4 := mu_add h k1 k2 ad.ne
        have q1 : (thr e (c i) \ thr e (c j)).card ≤ mu e (c i) - 1 := by
          rw [show mu e (c i) - 1 = ((thr e (c i)).erase k).card from (card_erase_of_mem (mem_thr.2 k1)).symm]; exact card_le_card fun z hz => mem_erase.2 ⟨fun k => (mem_sdiff.1 hz).2 (k ▸ mem_thr.2 k2), (mem_sdiff.1 hz).1⟩
        have q2 : (thr e (c j) \ thr e (c i)).card ≤ mu e (c j) - 1 := by
          rw [show mu e (c j) - 1 = ((thr e (c j)).erase k).card from (card_erase_of_mem (mem_thr.2 k2)).symm]; exact card_le_card fun z hz => mem_erase.2 ⟨fun k => (mem_sdiff.1 hz).2 (k ▸ mem_thr.2 k1), (mem_sdiff.1 hz).1⟩
        have := (fib (c i) (c j)).trans (Nat.mul_le_mul (q1.trans (show _ ≤ 1 by omega)) (q2.trans (show _ ≤ 1 by omega)))
        omega
      · rw [ite_eq_left (show M e c x i j = 1 by omega)]
        have := fib' (c i) (c j); omega
    obtain ⟨i, rfl⟩ := cc u (hP u (by simp)); obtain ⟨j, rfl⟩ := cc v (hP v (by simp))
    have ij : i ≠ j := fun k => adj.ne (by rw [k])
    rcases lt_or_gt_of_ne ij with l | l
    · exact ⟨(i, j), by simp [p5, l], rfl, key i j l (hP _ (by simp)) (hP _ (by simp)) adj h0⟩
    · rw [Sym2.eq_swap] at h0 ⊢
      exact ⟨(j, i), by simp [p5, l], rfl, key j i l (hP _ (by simp)) (hP _ (by simp)) adj.symm h0⟩
  have B : ∑ s ∈ (contacts x e).filter (fun s => ¬P s), (F s - 1) ≤ ∑ q : Fin 5 × Fin 9, (if Uses e c x q.1 q.2 then mu e (c q.1) - 1 else 0) := by
    refine rel_sum (fun s q => ∃ p, s = s(c q.1, p) ∧ p ∈ StrongLinks.setOf e q.2 ∧ c q.1 ∉ StrongLinks.setOf e q.2 ∧ (orthGraph x).Adj (c q.1) p) (fun s hs h0 => ?_) (fun s _ s' _ q h1 h2 => ?_)
    · obtain ⟨hs, hP⟩ := mem_filter.1 hs
      have key : ∀ u v a b, 2 ≤ mu e u → mu e v = 1 → s = s(u, v) → (orthGraph x).Adj u v → u ∈ StrongLinks.setOf e a → v ∈ StrongLinks.setOf e b → ¬Share e a b →
          ∃ q ∈ (univ : Finset (Fin 5 × Fin 9)), (∃ p, s = s(c q.1, p) ∧ p ∈ StrongLinks.setOf e q.2 ∧ c q.1 ∉ StrongLinks.setOf e q.2 ∧ (orthGraph x).Adj (c q.1) p) ∧ F s - 1 ≤ (if Uses e c x q.1 q.2 then mu e (c q.1) - 1 else 0) := by
        intro u v a b m1 m2 es ad ha hb ns
        obtain ⟨i, rfl⟩ := cc u m1
        have out : c i ∉ StrongLinks.setOf e b := fun k => ns (share_iff.2 ⟨_, ha, k⟩)
        refine ⟨(i, b), mem_univ _, ⟨v, es, hb, out, ad⟩, ?_⟩
        rw [ite_eq_left (show Uses e c x i b from ⟨out, m1, v, hb, m2, ad⟩)]
        have := fib' (c i) v; rw [m2, mul_one, ← es] at this; simp only; omega
      obtain ⟨u, v, a, b, es, ad, ha, hb, ns⟩ := wit s hs
      have pu := mu_pos ha; have pv := mu_pos hb
      by_cases mu2 : 2 ≤ mu e u
      · have : mu e v = 1 := by
          by_contra k; exact hP (by rw [es]; intro w hw; rcases Sym2.mem_iff.1 hw with rfl | rfl; exacts [mu2, by omega])
        exact key u v a b mu2 this es ad ha hb ns
      · by_cases mv2 : 2 ≤ mu e v
        · exact key v u b a mv2 (by omega) (es.trans Sym2.eq_swap) ad.symm hb ha fun k => ns k.symm
        · exfalso
          have := fib' u v; rw [← es, show mu e u = 1 by omega, show mu e v = 1 by omega] at this; omega
    · obtain ⟨p, rfl, p1, p2, p3⟩ := h1; obtain ⟨p', rfl, q1, -, q3⟩ := h2
      have : p = p' := by by_contra k; exact p2 (third' h.bases p1 q1 k p3.symm q3.symm)
      rw [this]
  have split := sum_filter_add_sum_filter_not (contacts x e) (fun s => P s) fun s => F s - 1
  have B' : ∑ q : Fin 5 × Fin 9, (if Uses e c x q.1 q.2 then mu e (c q.1) - 1 else 0) = ∑ k, used e c x k := by
    rw [Fintype.sum_prod_type_right]; rfl
  omega

/-- The uses at bases with a centre are paid by eligible pairs of centres. -/
theorem nonloose (h : Extreme x e) (ci : Function.Injective c) (cc : ∀ v, 2 ≤ mu e v → ∃ i, c i = v) :
    ∑ k ∈ univ.filter (fun k => ¬Loose e k), used e c x k ≤ ∑ p ∈ p5, (if M e c x p.1 p.2 = 1 then 0 else cost (rr e c) (mm e c x) p.1 p.2) := by
  have e1 : ∑ k ∈ univ.filter (fun k => ¬Loose e k), used e c x k = ∑ q ∈ (univ : Finset (Fin 5)) ×ˢ univ.filter (fun k => ¬Loose e k), (if Uses e c x q.1 q.2 then mu e (c q.1) - 1 else 0) := by
    rw [sum_product_right]; rfl
  rw [e1]
  refine rel_sum (fun q p => ∃ y, (p = (q.1, y) ∨ p = (y, q.1)) ∧ c y ∈ StrongLinks.setOf e q.2 ∧ Uses e c x q.1 q.2 ∧ 2 ≤ mu e (c y)) (fun q hq h0 => ?_) (fun q _ q' _ p h1 h2 => ?_)
  · obtain ⟨i, k⟩ := q
    have hk := (mem_filter.1 (mem_product.1 hq).2).2
    have us : Uses e c x i k := by by_contra n; simp [n] at h0
    simp only [us, ↓reduceIte] at h0
    unfold Loose at hk; push Not at hk
    obtain ⟨v, v1, v2⟩ := hk
    have v3 : 2 ≤ mu e v := by have := mu_pos v1; omega
    obtain ⟨y, rfl⟩ := cc v v3
    obtain ⟨out, m1, p, p1, p2, p3⟩ := id us
    have iy : i ≠ y := fun k => out (k ▸ v1)
    have cne : c i ≠ c y := fun k => iy (ci k)
    have yp : c y ≠ p := fun k => by rw [k] at v3; omega
    have ayp := inside h.bases v1 p1 yp
    have na : ¬(orthGraph x).Adj (c i) (c y) := fun k => out (third' h.bases v1 p1 yp k.symm p3.symm)
    have na' : ¬(orthGraph x).Adj (c y) (c i) := fun k => na k.symm
    have nc : ∀ z : Fin 5, 2 ≤ mu e (c z) → (orthGraph x).Adj (c i) (c z) → (orthGraph x).Adj (c y) (c z) → False := fun z m a b => by
      have := sq h.bases _ _ _ _ cne a b p3 ayp; rw [this] at m; omega
    have m0 : M e c x i y = 0 := by by_contra k; exact na (M_ne.1 k).1
    have m0' : M e c x y i = 0 := by by_contra k; exact na' (M_ne.1 k).1
    rcases lt_or_gt_of_ne iy with l | l
    · refine ⟨(i, y), by simp [p5, l], ⟨y, .inl rfl, v1, us, v3⟩, ?_⟩
      rw [ite_eq_left (show Uses e c x (i, k).1 (i, k).2 from us)]
      simp only [m0, cost, mm_val, rr_val, cn_mm nc]
      have a1 := Nat.ble_eq_true_of_le m1; have a2 := Nat.ble_eq_true_of_le v3
      rw [a1, a2]; simp; omega
    · refine ⟨(y, i), by simp [p5, l], ⟨y, .inr rfl, v1, us, v3⟩, ?_⟩
      rw [ite_eq_left (show Uses e c x (i, k).1 (i, k).2 from us)]
      simp only [m0', cost, mm_val, rr_val, cn_mm fun z m a b => nc z m b a]
      have a1 := Nat.ble_eq_true_of_le m1; have a2 := Nat.ble_eq_true_of_le v3
      rw [a1, a2]; simp; omega
  · obtain ⟨i, k⟩ := q; obtain ⟨i', k'⟩ := q'
    obtain ⟨y, h1, y1, ⟨o, -, p, p1, p2, p3⟩, my⟩ := h1; obtain ⟨y', h2, y1', ⟨o', -, p', p1', p2', p3'⟩, my'⟩ := h2
    simp only at *
    have yp : c y ≠ p := fun k => by rw [k] at my; omega
    have yp' : c y' ≠ p' := fun k => by rw [k] at my'; omega
    have a := inside h.bases y1 p1 yp; have a' := inside h.bases y1' p1' yp'
    have ne : c i ≠ c y := fun k => o (k ▸ y1)
    have same1 : i' = i → y' = y → (i, k) = (i', k') := fun h1 h2 => by
      subst h1 h2
      have := sq h.bases _ _ _ _ ne p3 a p3' a'; subst this
      rw [one_base p2 p1 p1']
    have cross : i' = y → y' = i → (i, k) = (i', k') := fun h1 h2 => by
      subst h1 h2
      have := sq h.bases _ _ _ _ ne p3 a a' p3'; subst this
      exact absurd (one_base p2 p1 p1' ▸ y1') o
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> rw [Prod.mk.injEq] at h2
    · exact same1 h2.1.symm h2.2.symm
    · exact cross h2.2.symm h2.1.symm
    · exact cross h2.1.symm h2.2.symm
    · exact same1 h2.2.symm h2.1.symm

/-- **Section 1, first half of (1)**. -/
theorem second_bound (h : Extreme x e) (ci : Function.Injective c) (cc : ∀ v, 2 ≤ mu e v → ∃ i, c i = v) :
    31 ≤ (contacts x e).card + su (fun p => cost (rr e c) (mm e c x) p.1 p.2) pl + ∑ k ∈ univ.filter (fun k => Loose e k), used e c x k := by
  have h1 := first_bound h ci cc
  have h2 := nonloose h ci cc
  have h3 := sum_filter_add_sum_filter_not univ (fun k => Loose e k) (used e c x)
  have h4 : ∑ p ∈ p5, (if M e c x p.1 p.2 = 1 then mu e (c p.1) * mu e (c p.2) - 1 else 0) + ∑ p ∈ p5, (if M e c x p.1 p.2 = 1 then 0 else cost (rr e c) (mm e c x) p.1 p.2) = su (fun p => cost (rr e c) (mm e c x) p.1 p.2) pl := by
    rw [← sum_p5 (cost (rr e c) (mm e c x)), ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with k
    · simp only [cost, mm_val, rr_val, k]; simp
    · simp
  omega

end FourteenContacts
