import TwoFullTriples.Private
import TwoFullTriples.Height
import OneFullTriple.Main
import SplitSlots.Uses
import Interval.Cos

/-!
# From rays to candidates

`F` is a finite list of bases of ℝ³ that miss the ray `v`: `k` full ones and `m` that leave a binary pair (any `k` and `m`).  The bases become
contexts, their rays that are not at a right angle to `v` become slots, and a minimal set of contacts that prevents every formal choice becomes a
`Candidate` with `Numbers`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting OneFullTriple Interval

namespace TwoFullTriples

open Slot

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)} {k m : ℕ}

/-- The slope of the ray `a`, seen from `v`. -/
noncomputable def sl (x : V → E) (v a : V) : E := OneFullTriple.slope (‖x v‖⁻¹ • x v) (x a)

/-- **The slots of the list `F`**: `r s` is the ray of the slot `s`, `B c` the base of the context `c`, `n i` the ray of the binary base `i` at a right
angle to `v`; the pairs are ordered by nonincreasing length of their longer option. -/
structure Setup (x : V → E) (v : V) (F : Finset (Finset V)) (k m : ℕ) (r : Slot (Fin k) (Fin 3) (Fin m) → V) (B : Fin k ⊕ Fin m → Finset V)
    (n : Fin m → V) : Prop where
  inj : Function.Injective B
  range : ∀ t, t ∈ F ↔ ∃ c, B c = t
  mem : ∀ s, r s ∈ B (ctx s)
  act : ∀ s, ⟪x v, x (r s)⟫_ℝ ≠ 0
  ne : ∀ s s', ctx s = ctx s' → r s = r s' → s = s'
  nmem : ∀ i, n i ∈ B (.inr i)
  north : ∀ i, ⟪x v, x (n i)⟫_ℝ = 0
  opp : ∀ i, sl x v (r (short i)) = opp (sl x v (r (long i)))
  one : ∀ i, 1 ≤ ‖sl x v (r (long i))‖
  anti : ∀ i j, i ≤ j → ‖sl x v (r (long j))‖ ≤ ‖sl x v (r (long i))‖

/-! ### Slopes of rays -/

section Slopes

variable (hx : IsRays x)
include hx

theorem unit_norm : ‖‖x v‖⁻¹ • x v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.2 (hx.ne_zero v)).ne']

theorem unit_inner {a : V} : ⟪‖x v‖⁻¹ • x v, x a⟫_ℝ ≠ 0 ↔ ⟪x v, x a⟫_ℝ ≠ 0 := by
  have := norm_pos_iff.2 (hx.ne_zero v)
  rw [real_inner_smul_left, mul_ne_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨by positivity, h⟩⟩

theorem sl_conflict {a b : V} (ha : ⟪x v, x a⟫_ℝ ≠ 0) (hb : ⟪x v, x b⟫_ℝ ≠ 0) : Conflict (sl x v a) (sl x v b) ↔ ⟪x a, x b⟫_ℝ = 0 :=
  slope_conflict (unit_norm hx) ((unit_inner hx).2 ha) ((unit_inner hx).2 hb)

theorem sl_inj {a b : V} (ha : ⟪x v, x a⟫_ℝ ≠ 0) (hb : ⟪x v, x b⟫_ℝ ≠ 0) (h : sl x v a = sl x v b) : a = b := by
  by_contra ne
  have a1 := (unit_inner hx).2 ha
  have b1 := (unit_inner hx).2 hb
  refine hx.not_parallel a b ne (⟪‖x v‖⁻¹ • x v, x b⟫_ℝ * (⟪‖x v‖⁻¹ • x v, x a⟫_ℝ)⁻¹) ?_
  have h : (⟪‖x v‖⁻¹ • x v, x a⟫_ℝ)⁻¹ • x a = (⟪‖x v‖⁻¹ • x v, x b⟫_ℝ)⁻¹ • x b :=
    sub_left_injective (b := ‖x v‖⁻¹ • x v) h
  rw [mul_smul, h, smul_smul, mul_inv_cancel₀ b1, one_smul]

theorem sl_overlap {a : V} (ha : ⟪x v, x a⟫_ℝ ≠ 0) : overlap (sl x v a) = csq (x a) (x v) := by
  have := norm_pos_iff.2 (hx.ne_zero v)
  rw [sl, overlap_slope (unit_norm hx) ((unit_inner hx).2 ha), csq, real_inner_smul_left, real_inner_comm]
  field_simp

end Slopes

/-! ### Facts about a setup -/

namespace Setup

variable {r : Slot (Fin k) (Fin 3) (Fin m) → V} {B : Fin k ⊕ Fin m → Finset V} {n : Fin m → V}
variable (S : Setup x v F k m r B n) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t)

/-- **The contacts** of the slots: right angles between rays of disjoint bases. -/
def contacts (S : Setup x v F k m r B n) : SimpleGraph (Slot (Fin k) (Fin 3) (Fin m)) where
  Adj a b := Disjoint (B (ctx a)) (B (ctx b)) ∧ ⟪x (r a), x (r b)⟫_ℝ = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩⟩
  loopless := ⟨fun a h => Finset.disjoint_left.1 h.1 (S.mem a) (S.mem a)⟩

include S hF in
theorem base (c : Fin k ⊕ Fin m) : IsBase x (B c) := (hF _ ((S.range _).2 ⟨c, rfl⟩)).1

include S hF in
theorem miss (c : Fin k ⊕ Fin m) : v ∉ B c := (hF _ ((S.range _).2 ⟨c, rfl⟩)).2

include S hF in
theorem orth {c : Fin k ⊕ Fin m} {a b : V} (ha : a ∈ B c) (hb : b ∈ B c) (ne : a ≠ b) : ⟪x a, x b⟫_ℝ = 0 :=
  ((S.base hF c).isClique ha hb ne).2

include S hF in
theorem ne_v (s : Slot (Fin k) (Fin 3) (Fin m)) : r s ≠ v := fun h => S.miss hF _ (h ▸ S.mem s)

include S in
theorem long_ne (i : Fin m) : sl x v (r (long i)) ≠ 0 := fun h => by have := S.one i; rw [h, norm_zero] at this; linarith

include S in
theorem short_le (i : Fin m) : ‖sl x v (r (short i))‖ ≤ 1 := by
  rw [S.opp, norm_opp]; exact inv_le_one_of_one_le₀ (S.one i)

include S hF in
/-- Different slots of one context are at a right angle; so are the ends of a contact. -/
theorem perp {G : SimpleGraph (Slot (Fin k) (Fin 3) (Fin m))} (hG : G ≤ S.contacts) {a b : Slot (Fin k) (Fin 3) (Fin m)} (h : Perp G a b) :
    (orthGraph x).Adj (r a) (r b) := by
  obtain ⟨ne, h⟩ := h
  rcases h with h | h
  · have e : r a ≠ r b := fun e => ne (S.ne a b h e)
    exact ⟨e, S.orth hF (S.mem a) (h ▸ S.mem b) e⟩
  · have h := hG h
    exact ⟨fun e => Finset.disjoint_left.1 h.1 (S.mem a) (e ▸ S.mem b), h.2⟩

include S hx hF in
/-- **Two binary pairs have no common ray.** -/
theorem pair_disjoint {a b : Slot (Fin k) (Fin 3) (Fin m)} {i j : Fin m} (ha : ctx a = .inr i) (hb : ctx b = .inr j) (e : r a = r b) : i = j := by
  classical
  have sq := SplitSlots.noSquare_rays hx
  -- the third ray of the base of a slot of a pair
  have third : ∀ s : Slot (Fin k) (Fin 3) (Fin m), ∀ i, ctx s = .inr i → ∃ c, c ≠ r s ∧ c ≠ n i ∧ n i ≠ r s ∧ c ∈ B (.inr i) := by
    intro s i hs
    have ns : n i ≠ r s := fun h => S.act s (h ▸ S.north i)
    have h1 : ({r s, n i} : Finset V).card < (B (.inr i)).card := by
      rw [(S.base hF _).card_eq]; exact Finset.card_le_two.trans_lt (by norm_num)
    obtain ⟨c, hc, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact ⟨c, hn.1, hn.2, ns, hc⟩
  obtain ⟨c, c1, c2, c3, c4⟩ := third a i ha
  obtain ⟨d, d1, d2, d3, d4⟩ := third b j hb
  have ma : r a ∈ B (.inr i) := ha ▸ S.mem a
  have mb : r a ∈ B (.inr j) := e ▸ hb ▸ S.mem b
  rw [← e] at d1 d3
  have adj : ∀ {t p q}, p ∈ B t → q ∈ B t → p ≠ q → (orthGraph x).Adj p q := fun hp hq ne => ⟨ne, S.orth hF hp hq ne⟩
  have nv : ∀ i, n i ≠ v := fun i h => S.miss hF _ (h ▸ S.nmem i)
  have nn : n i = n j := by
    refine (sq v (n i) (r a) (n j) ⟨(nv i).symm, S.north i⟩ (adj (S.nmem i) ma c3) (adj mb (S.nmem j) d3.symm)
      ⟨nv j, by rw [real_inner_comm]; exact S.north j⟩).resolve_left fun h => S.ne_v hF a h.symm
  have cd : c = d := by
    refine (sq (r a) c (n i) d (adj ma c4 c1.symm) (adj c4 (S.nmem i) c2) (nn ▸ adj (S.nmem j) d4 d2.symm) (adj d4 mb d1)).resolve_left c3.symm
  have full : ∀ i, r a ∈ B (.inr i) → c ∈ B (.inr i) → n i ∈ B (.inr i) → c ≠ n i → n i ≠ r a → B (.inr i) = {r a, n i, c} := by
    intro i h1 h2 h3 h4 h5
    symm
    refine Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, h1, h2, h3]) ?_
    rw [(S.base hF _).card_eq, Finset.card_eq_three.2 ⟨_, _, _, h5.symm, c1.symm, h4.symm, rfl⟩]
  have := (full i ma c4 (S.nmem i) c2 c3).trans (nn ▸ (full j mb (cd ▸ d4) (S.nmem j) (nn ▸ c2) d3).symm)
  exact Sum.inr_injective (S.inj this)

include S hx hF in
/-- **At most one contact between two contexts.** -/
theorem one_contact {a b a' b' : Slot (Fin k) (Fin 3) (Fin m)} (h : S.contacts.Adj a b) (h' : S.contacts.Adj a' b') (ea : ctx a = ctx a')
    (eb : ctx b = ctx b') : a = a' ∧ b = b' := by
  classical
  have sq := SplitSlots.noSquare_rays hx
  -- both contacts at the same slot
  have same : ∀ {p q q' : Slot (Fin k) (Fin 3) (Fin m)}, S.contacts.Adj p q → S.contacts.Adj p q' → ctx q = ctx q' → q = q' := by
    intro p q q' h h' e
    by_contra ne
    have rne : r q ≠ r q' := fun h => ne (S.ne _ _ e h)
    have h1 : ({r q, r q'} : Finset V).card < (B (ctx q)).card := by
      rw [(S.base hF _).card_eq]; exact Finset.card_le_two.trans_lt (by norm_num)
    obtain ⟨d, hd, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have mq' : r q' ∈ B (ctx q) := e ▸ S.mem q'
    rcases sq (r p) (r q) d (r q') (S.perp hF le_rfl ⟨h.ne, .inr h⟩) ⟨Ne.symm hn.1, S.orth hF (S.mem q) hd (Ne.symm hn.1)⟩
      ⟨hn.2, S.orth hF hd mq' hn.2⟩ (S.perp hF le_rfl ⟨h'.ne.symm, .inr h'.symm⟩) with e | e
    · exact Finset.disjoint_left.1 h.1 (S.mem p) (e ▸ hd)
    · exact rne e
  by_cases e1 : a = a'
  · subst e1; exact ⟨rfl, same h h' eb⟩
  by_cases e2 : b = b'
  · subst e2; exact ⟨same h.symm h'.symm ea, rfl⟩
  exfalso
  rcases sq (r a) (r b) (r b') (r a') (S.perp hF le_rfl ⟨h.ne, .inr h⟩) (S.perp hF le_rfl ⟨e2, .inl eb⟩)
    (S.perp hF le_rfl ⟨h'.ne.symm, .inr h'.symm⟩) (S.perp hF le_rfl ⟨Ne.symm e1, .inl ea.symm⟩) with e | e
  · exact Finset.disjoint_left.1 h.1 (S.mem a) (e ▸ eb ▸ S.mem b')
  · exact Finset.disjoint_left.1 h.1 (ea ▸ S.mem a') (e ▸ S.mem b)

include S hx in
/-- **Two shorter options are never in contact.** -/
theorem no_short (i j : Fin m) : ¬S.contacts.Adj (short i) (short j) := by
  intro h
  have c := (sl_conflict hx (S.act _) (S.act _)).2 h.2
  have e := c.eq_opp ((mul_le_mul (S.short_le i) (S.short_le j) (norm_nonneg _) zero_le_one).trans (by norm_num))
  rw [S.opp i, opp_opp] at e
  have := sl_inj hx (S.act _) (S.act _) e
  exact Finset.disjoint_left.1 h.1 (S.mem (long i)) (this ▸ S.mem (short j))

include S hx in
/-- **An arrow is a projection step.** -/
theorem step {w : Slot (Fin k) (Fin 3) (Fin m)} {i : Fin m} (h : S.contacts.Adj w (short i)) : Step (sl x v (r w)) (sl x v (r (long i))) := by
  have c := (sl_conflict hx (S.act _) (S.act _)).2 h.2
  rw [S.opp i] at c
  exact (step_iff (S.long_ne i)).2 c

include S hx in
/-- **Arrows go up**: the target is strictly shorter than the source. -/
theorem up {i j : Fin m} (h : S.contacts.Adj (long i) (short j)) : i < j := by
  have s := S.step hx h
  by_contra hh
  have le := S.anti j i (not_lt.1 hh)
  have e : sl x v (r (long i)) = sl x v (r (long j)) := by
    have : ‖sl x v (r (long i)) - sl x v (r (long j))‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, show ⟪_, _⟫_ℝ = _ from s]
      nlinarith [norm_nonneg (sl x v (r (long i)))]
    have := le_antisymm this (sq_nonneg _)
    rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this
  have := sl_inj hx (S.act _) (S.act _) e
  exact Finset.disjoint_left.1 h.1 (S.mem (long i)) (this ▸ S.mem (long j))

include S hx hF in
/-- **Squares.** -/
theorem square {G : SimpleGraph (Slot (Fin k) (Fin 3) (Fin m))} (hG : G ≤ S.contacts) (a b c d : Slot (Fin k) (Fin 3) (Fin m)) (ac : a ≠ c)
    (bd : b ≠ d) (h1 : Perp G a b) (h2 : Perp G b c) (h3 : Perp G c d) (h4 : Perp G d a) : MayEqual G a c ∨ MayEqual G b d := by
  have key : ∀ {a c : Slot (Fin k) (Fin 3) (Fin m)}, a ≠ c → r a = r c → MayEqual G a c := by
    intro a c ne e
    have cne : ctx a ≠ ctx c := fun h => ne (S.ne _ _ h e)
    refine ⟨?_, cne, ?_⟩
    · by_contra hh
      rw [not_or] at hh
      have isPair : ∀ s : Slot (Fin k) (Fin 3) (Fin m), ¬s.IsRoot → ∃ i, ctx s = .inr i := by
        intro s hs
        cases s with
        | root c k => exact absurd trivial hs
        | long i => exact ⟨i, rfl⟩
        | short i => exact ⟨i, rfl⟩
      obtain ⟨i, hi⟩ := isPair a hh.1
      obtain ⟨j, hj⟩ := isPair c hh.2
      exact cne (by rw [hi, hj, S.pair_disjoint hx hF hi hj e])
    · rintro ⟨a', c', h, ea, ec⟩
      have := (hG h).1
      rw [ea, ec] at this
      exact Finset.disjoint_left.1 this (S.mem a) (e ▸ S.mem c)
  exact (SplitSlots.noSquare_rays hx _ _ _ _ (S.perp hF hG h1) (S.perp hF hG h2) (S.perp hF hG h3) (S.perp hF hG h4)).imp
    (key ac) (key bd)

/-! ### The numbers -/

/-- The labelled rays. -/
def lab (x : V → E) (v : V) (r : Slot (Fin k) (Fin 3) (Fin m) → V) (n : Fin m → V) : Label (Fin k) (Fin 3) (Fin m) → E
  | .slot s => x (r s)
  | .normal i => x (n i)
  | .top => x v

include S hx in
theorem projects {G : SimpleGraph (Slot (Fin k) (Fin 3) (Fin m))} (hG : G ≤ S.contacts) {s w : Slot (Fin k) (Fin 3) (Fin m)} {t : ℕ}
    (h : Walk G s t w) : Projects (sl x v (r s)) t (sl x v (r w)) := by
  induction h with
  | nil => exact .nil
  | snoc _ a ih => exact ih.snoc (S.step hx (hG a)) (S.long_ne _)

theorem bound_le_cap {t : ℕ} (h2 : 2 ≤ t) (h7 : t ≤ 7) : bound t ≤ cap t := by
  interval_cases t
  · rw [bound_two]; norm_num [cap]
  · exact bound_three.le.trans (by norm_num [cap])
  · exact bound_four.le.trans (by norm_num [cap])
  · exact bound_five.le.trans (by norm_num [cap])
  · exact bound_six.le.trans (by norm_num [cap])
  · exact bound_seven.le.trans (by norm_num [cap])

include S hx hF in
/-- **The squared cosines of the rays satisfy all constraints of the interval test**, for every part `G` of the contacts. -/
theorem numbers {G : SimpleGraph (Slot (Fin k) (Fin 3) (Fin m))} (hG : G ≤ S.contacts) :
    Numbers G fun a b => csq (lab x v r n a) (lab x v r n b) := by
  have n0 : ∀ a, lab x v r n a ≠ 0 := by rintro (s | i | _) <;> exact hx.ne_zero _
  have kn : ∀ a b, Known G a b → ⟪lab x v r n a, lab x v r n b⟫_ℝ = 0 := by
    have hs : ∀ s i, ctx s = .inr i → ⟪x (r s), x (n i)⟫_ℝ = 0 := fun s i h =>
      S.orth hF (h ▸ S.mem s) (S.nmem i) fun e => S.act s (e ▸ S.north i)
    rintro (s | i | _) (s' | j | _) h
    · exact (S.perp hF hG h).2
    · exact hs s j h
    · exact h.elim
    · exact (real_inner_comm _ _).trans (hs s' i h)
    · exact h.elim
    · exact (real_inner_comm _ _).trans (S.north i)
    · exact h.elim
    · exact S.north j
    · exact h.elim
  exact {
    symm := fun a b => csq_comm _ _
    nonneg := fun a b => csq_nonneg _ _
    le_one := fun a b => csq_le_one _ _
    known := fun a b h => csq_orth (kn a b h)
    pos := fun s => (csq_nonneg _ _).lt_of_ne' fun h => S.act s ((real_inner_comm _ _).trans ((csq_eq_zero (n0 (.slot s)) (n0 .top)).1 h))
    pair := fun a b c h => edge2 (n0 a) (n0 b) (kn a b h)
    triple := fun a b c d h1 h2 h3 => row3 (n0 d) (n0 a) (n0 b) (n0 c) (kn a b h1) (kn a c h3) (kn b c h2)
    path := fun a b c d h1 h2 h3 => path _ _ _ _ (n0 a) (n0 b) (n0 c) (n0 d) (kn a b h1) (kn b c h2) (kn c d h3)
    long := fun i => by
      show csq (x (r (long i))) (x v) ≤ 1 / 2
      rw [← sl_overlap hx (S.act _), overlap, one_div]
      exact inv_anti₀ (by norm_num) (by nlinarith [S.one i])
    height := fun s a b p q ha hb h na nb h2 h7 => by
      show csq (x (r s)) (x v) ≤ _
      rw [← sl_overlap hx (S.act _)]
      have s0 : sl x v (r s) ≠ 0 := by
        cases ha with
        | nil =>
          intro h0
          have c := (sl_conflict hx (S.act _) (S.act _)).2 (hG h).2
          unfold Conflict at c
          rw [h0, inner_zero_left] at c
          norm_num at c
        | snoc g1 g2 =>
          have pr := S.projects hx hG (.snoc g1 g2)
          intro h0
          have : ∀ {t w}, Projects (sl x v (r s)) t w → w = 0 := by
            intro t w h
            induction h with
            | nil => exact h0
            | snoc _ st _ ih =>
              rw [ih, Step, inner_zero_left] at st
              have := st.symm
              rwa [sq_eq_zero_iff, norm_eq_zero] at this
          exact S.long_ne _ (this pr)
      exact (height_le s0 (S.projects hx hG ha) (S.projects hx hG hb) ((sl_conflict hx (S.act _) (S.act _)).2 (hG h).2)).2.trans
        (bound_le_cap h2 h7) }

end Setup

end TwoFullTriples
