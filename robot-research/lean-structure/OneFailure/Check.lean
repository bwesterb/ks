import OneFailure.Statement
import PathsGenerate.Checker

/-! # A checker: all selections with one failure of a finite graph, sets as whole numbers (bit patterns)

`run` chooses one ray in each base of a list and excludes its neighbours; `complete` says that nothing is forgotten; `count` counts. -/

open TriangleRules PathsGenerate.Checker

namespace OneFailure.Check

abbrev Tri (n : ℕ) := Fin n × Fin n × Fin n

def mask {n : ℕ} (t : Tri n) : ℕ := 2 ^ t.1.1 ||| (2 ^ t.2.1.1 ||| 2 ^ t.2.2.1)
def tset {n : ℕ} (t : Tri n) : Finset (Fin n) := {t.1, t.2.1, t.2.2}

/-- Choose one ray in each base: `ch` the chosen rays, `ex` the excluded ones. -/
def run {n : ℕ} (nb : ℕ → ℕ) (good : ℕ → ℕ → Bool) : List (Tri n) → ℕ → ℕ → Bool
  | [], ch, ex => good ch ex
  | t :: T, ch, ex => bif Nat.beq (Nat.land ch (mask t)) 0 then
      ((ex.testBit t.1 || force (ex ||| nb t.1) (run nb good T (ch ||| 2 ^ t.1.1))) &&
      ((ex.testBit t.2.1 || force (ex ||| nb t.2.1) (run nb good T (ch ||| 2 ^ t.2.1.1))) &&
        (ex.testBit t.2.2 || force (ex ||| nb t.2.2) (run nb good T (ch ||| 2 ^ t.2.2.1)))))
    else run nb good T ch ex

/-- `s` has no two joined members, misses `t₀` and meets every base of the list with another pattern. -/
def valid {n : ℕ} (nb : ℕ → ℕ) (tris : List (Tri n)) (s : ℕ) (t₀ : Tri n) : Bool :=
  (List.finRange n).all (fun i => !s.testBit i || Nat.beq (Nat.land s (nb i)) 0) && (Nat.beq (Nat.land s (mask t₀)) 0 &&
    tris.all fun t => Nat.beq (mask t) (mask t₀) || !Nat.beq (Nat.land s (mask t)) 0)

/-- Every axis of `t` has exactly one neighbour in `s`. -/
def singles {n : ℕ} (nb : ℕ → ℕ) (s : ℕ) (t : Tri n) : Bool :=
  !two (Nat.land s (nb t.1)) && (!two (Nat.land s (nb t.2.1)) && !two (Nat.land s (nb t.2.2)))

variable {n : ℕ}

theorem mask_iff (t : Tri n) (i : ℕ) : (mask t).testBit i = true ↔ i = t.1.1 ∨ i = t.2.1.1 ∨ i = t.2.2.1 := by
  simp only [mask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  tauto

theorem mem_tset {t : Tri n} {v : Fin n} : v ∈ tset t ↔ (mask t).testBit v = true := by
  rw [mask_iff]; simp [tset, Fin.ext_iff]

theorem mask_le {t t' : Tri n} (h : tset t = tset t') {i : ℕ} (hi : (mask t).testBit i = true) : (mask t').testBit i = true := by
  have hi' : i < n := by rcases (mask_iff t i).1 hi with e | e | e <;> rw [e] <;> exact Fin.is_lt _
  have : (⟨i, hi'⟩ : Fin n) ∈ tset t := mem_tset.2 hi
  rw [h] at this; exact mem_tset.1 this

theorem mask_eq {t t' : Tri n} (h : tset t = tset t') : mask t = mask t' := Nat.eq_of_testBit_eq fun i => by
  rw [Bool.eq_iff_iff]; exact ⟨mask_le h, mask_le h.symm⟩

theorem land_zero {a b : ℕ} : Nat.beq (Nat.land a b) 0 = true ↔ ∀ i, a.testBit i = true → b.testBit i = true → False := by
  rw [Nat.beq_eq]
  constructor
  · intro h i h1 h2
    have := congrArg (fun m => m.testBit i) (show a &&& b = 0 from h)
    simp only [Nat.testBit_and, h1, h2, Nat.zero_testBit] at this
    exact absurd this (by decide)
  · intro h
    exact Nat.eq_of_testBit_eq fun i => by
      show (a &&& b).testBit i = _
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_contra hn
      rw [Bool.not_eq_false, Bool.and_eq_true] at hn
      exact h i hn.1 hn.2

/-- The graph is given by its neighbours as bit patterns and the list of all its bases. -/
structure Model (G : SimpleGraph (Fin n)) (nb : ℕ → ℕ) (tris : List (Tri n)) : Prop where
  adj : ∀ i j : Fin n, G.Adj i j ↔ (nb i).testBit j = true
  small : ∀ i : Fin n, nb i < 2 ^ n
  base : ∀ t ∈ tris, Base G t.1 t.2.1 t.2.2
  all : ∀ a b, G.Adj a b → ∀ c, G.Adj a c → G.Adj b c → ∃ t ∈ tris, ({a, b, c} : Finset (Fin n)) = tset t

section
variable {G : SimpleGraph (Fin n)} {nb : ℕ → ℕ} {tris : List (Tri n)} (M : Model G nb tris)
include M

theorem run_sound {good : ℕ → ℕ → Bool} {S : Set (Fin n)} (hS : ∀ v ∈ S, ∀ w ∈ S, ¬G.Adj v w) : ∀ (T : List (Tri n)) (ch ex : ℕ),
    (∀ t ∈ T, ∃ v ∈ S, v ∈ tset t) → bits n ch ⊆ S → (∀ v ∈ S, ex.testBit v = false) → run nb good T ch ex = true →
    ∃ ch' ex', good ch' ex' = true ∧ bits n ch' ⊆ S ∧ ∀ v ∈ S, ex'.testBit v = false := by
  intro T
  induction T with
  | nil => exact fun ch ex _ h1 h2 h => ⟨ch, ex, h, h1, h2⟩
  | cons t T ih =>
    intro ch ex hT h1 h2 h
    have hT' : ∀ t ∈ T, ∃ v ∈ S, v ∈ tset t := fun t ht => hT t (List.mem_cons_of_mem _ ht)
    have key : ∀ v ∈ S, (ex.testBit v || force (ex ||| nb v) (run nb good T (ch ||| 2 ^ v.1))) = true →
        ∃ ch' ex', good ch' ex' = true ∧ bits n ch' ⊆ S ∧ ∀ v ∈ S, ex'.testBit v = false := fun v hv h => by
      rw [h2 v hv, Bool.false_or, force_eq] at h
      refine ih _ _ hT' (fun w hw => ?_) (fun w hw => ?_) h
      · rw [bits, Set.mem_ofPred_eq, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hw
        rcases hw with hw | hw
        exacts [h1 hw, Fin.ext hw ▸ hv]
      · rw [Nat.testBit_or, h2 w hw, Bool.false_or, ← Bool.not_eq_true, ← M.adj]; exact hS v hv w hw
    rw [run] at h
    cases c : Nat.beq (Nat.land ch (mask t)) 0 with
    | false => rw [c] at h; exact ih _ _ hT' h1 h2 h
    | true =>
      rw [c, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨v, hv, hvt⟩ := hT t List.mem_cons_self
      simp only [tset, Finset.mem_insert, Finset.mem_singleton] at hvt
      rcases hvt with rfl | rfl | rfl
      exacts [key _ hv h.1, key _ hv h.2.1, key _ hv h.2.2]

/-- The missed base in the list. -/
theorem missed_base {S : Set (Fin n)} {F : Fin 3 → Fin n} (h : IsOneFailure G S F) : ∃ t₀ ∈ tris, tset t₀ = Finset.univ.image F ∧
    ∀ t ∈ tris, mask t ≠ mask t₀ → ∃ v ∈ S, v ∈ tset t := by
  obtain ⟨t₀, h0, e⟩ := M.all _ _ (h.base 0 1 (by decide)) _ (h.base 0 2 (by decide)) (h.base 1 2 (by decide))
  have e' : tset t₀ = Finset.univ.image F := by
    rw [← e]; ext w; simp [Fin.exists_fin_succ, eq_comm]
  refine ⟨t₀, h0, e', fun t ht ne => ?_⟩
  by_contra hn
  push Not at hn
  refine ne (mask_eq (Finset.eq_of_subset_of_card_le ?_ ?_).symm)
  · rw [e']
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    rcases h.met _ _ _ (M.base t ht) with m | m | m | m
    · exact absurd (by simp [tset]) (hn _ m)
    · exact absurd (by simp [tset]) (hn _ m)
    · exact absurd (by simp [tset]) (hn _ m)
    · rcases m i with e | e | e <;> simp [tset, e]
  · rw [e', Finset.card_image_of_injective _ fun i j e => by by_contra hij; exact (h.base i j hij).ne e]
    exact Finset.card_le_three

/-- **The list is complete**: if all runs end in the list, every selection with one failure is in the list. -/
theorem complete {sets : List ℕ} (hr : (tris.all fun t₀ => run nb (fun ch ex => Nat.beq (Nat.lor ch ex) (2 ^ n - 1) && sets.elem ch)
    (tris.filter fun t => !Nat.beq (mask t) (mask t₀)) 0 (mask t₀)) = true) {S : Set (Fin n)} {F : Fin 3 → Fin n} (h : IsOneFailure G S F) :
    ∃ s ∈ sets, S = bits n s := by
  obtain ⟨t₀, h0, e0, h1⟩ := missed_base M h
  have := List.all_eq_true.1 hr t₀ h0
  obtain ⟨ch, ex, h2, h3, h4⟩ := run_sound M h.indep _ _ _ (fun t ht => by
      obtain ⟨h5, h6⟩ := List.mem_filter.1 ht
      exact h1 t h5 fun e => by rw [e, beq_true rfl] at h6; exact absurd h6 (by decide))
    (fun v hv => by simp [bits] at hv) (fun v hv => by
      rw [← Bool.not_eq_true, ← mem_tset, e0]
      intro hm
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
      exact h.out i hv) this
  rw [Bool.and_eq_true] at h2
  refine ⟨ch, List.elem_iff.1 h2.2, Set.Subset.antisymm (fun v hv => ?_) h3⟩
  have := congrArg (fun m => m.testBit v.1) (Nat.eq_of_beq_eq_true h2.1)
  simp only [show Nat.lor ch ex = ch ||| ex from rfl, Nat.testBit_or, h4 v hv, Bool.or_false, Nat.testBit_two_pow_sub_one, v.2, decide_true] at this
  exact this

omit M in
theorem image_vec (t : Tri n) : Finset.univ.image ![t.1, t.2.1, t.2.2] = tset t := by
  ext w; simp [tset, Fin.exists_fin_succ, eq_comm]

/-- A valid pattern is a selection with one failure. -/
theorem valid_sound {s : ℕ} {t₀ : Tri n} (h0 : t₀ ∈ tris) (h : valid nb tris s t₀ = true) : IsOneFailure G (bits n s) ![t₀.1, t₀.2.1, t₀.2.2] := by
  rw [valid, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hb := M.base t₀ h0
  refine ⟨fun i j hij => ?_, fun v hv w hw a => ?_, fun i hi => ?_, fun a b c hab => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hb.1 | exact hb.2.1 | exact hb.2.2 | exact hb.1.symm | exact hb.2.1.symm | exact hb.2.2.symm
  · have := List.all_eq_true.1 h1 v (List.mem_finRange v)
    rw [show s.testBit v.1 = true from hv, Bool.not_true, Bool.false_or] at this
    exact land_zero.1 this w hw ((M.adj v w).1 a)
  · refine land_zero.1 h2 _ hi (mem_tset.1 ?_)
    rw [← image_vec]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · obtain ⟨t, ht, e⟩ := M.all a b hab.1 c hab.2.1 hab.2.2
    have := List.all_eq_true.1 h3 t ht
    rw [Bool.or_eq_true] at this
    rcases this with this | this
    · right; right; right
      intro i
      have m : ![t₀.1, t₀.2.1, t₀.2.2] i ∈ tset t₀ := by rw [← image_vec]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [mem_tset, ← Nat.eq_of_beq_eq_true this, ← mem_tset, ← e] at m
      simpa using m
    · have hn : ¬∀ i, s.testBit i = true → (mask t).testBit i = true → False := fun hn => by
        rw [land_zero.2 hn] at this; exact absurd this (by decide)
      push Not at hn
      obtain ⟨i, h4, h5, -⟩ := hn
      have hi : i < n := by rcases (mask_iff t i).1 h5 with e | e | e <;> rw [e] <;> exact Fin.is_lt _
      have : (⟨i, hi⟩ : Fin n) ∈ ({a, b, c} : Finset (Fin n)) := by rw [e, mem_tset]; exact h5
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      exacts [Or.inl h4, Or.inr (Or.inl h4), Or.inr (Or.inr (Or.inl h4))]

/-- The missed base of a valid pattern. -/
theorem valid_base {s : ℕ} {t : Tri n} (h0 : t ∈ tris) (hv : valid nb tris s t = true) {F : Fin 3 → Fin n} (h : IsOneFailure G (bits n s) F) :
    tset t = Finset.univ.image F := by
  have k := valid_sound M h0 hv
  have k0 := k.out 0; have k1 := k.out 1; have k2 := k.out 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at k0 k1 k2
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    rcases h.met _ _ _ (M.base t h0) with m | m | m | m
    · exact absurd m k0
    · exact absurd m k1
    · exact absurd m k2
    · rcases m i with e | e | e <;> simp [tset, e]
  · rw [Finset.card_image_of_injective _ fun i j e => by by_contra hij; exact (h.base i j hij).ne e]
    exact Finset.card_le_three

omit M in
theorem bits_inj {s s' : ℕ} (h : s < 2 ^ n) (h' : s' < 2 ^ n) (e : bits n s = bits n s') : s = s' := Nat.eq_of_testBit_eq fun i => by
  by_cases hi : i < n
  · rw [Bool.eq_iff_iff]; exact Set.ext_iff.1 e ⟨i, hi⟩
  · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_lt_two_pow (h.trans_le this), Nat.testBit_lt_two_pow (h'.trans_le this)]

/-- **Counting** the selections with one failure that have a property `P`, tested on patterns by `p`. -/
theorem count {sets : List ℕ} (hc : ∀ S F, IsOneFailure G S F → ∃ s ∈ sets, S = bits n s)
    (hv : (sets.all fun s => Nat.blt s (2 ^ n) && tris.any (valid nb tris s)) = true) (nd : sets.Nodup) (P : Set (Fin n) → Prop) (p : ℕ → Bool)
    (hp : ∀ s ∈ sets, P (bits n s) ↔ p s = true) : {S | (∃ F, IsOneFailure G S F) ∧ P S}.ncard = (sets.filter p).length := by
  have e : {S | (∃ F, IsOneFailure G S F) ∧ P S} = bits n '' ((sets.filter p).toFinset : Set ℕ) := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨⟨F, h⟩, hP⟩
      obtain ⟨s, hs, rfl⟩ := hc S F h
      exact ⟨s, ⟨hs, (hp s hs).1 hP⟩, rfl⟩
    · rintro ⟨s, ⟨hs, h⟩, rfl⟩
      have := List.all_eq_true.1 hv s hs
      rw [Bool.and_eq_true] at this
      obtain ⟨t, ht, h'⟩ := List.any_eq_true.1 this.2
      exact ⟨⟨_, valid_sound M ht h'⟩, (hp s hs).2 h⟩
  have lt : ∀ s ∈ sets, s < 2 ^ n := fun s hs => by
    have := List.all_eq_true.1 hv s hs
    rw [Bool.and_eq_true] at this; exact Nat.le_of_ble_eq_true this.1
  rw [e, Set.InjOn.ncard_image (fun a ha b hb e => ?_), Set.ncard_coe_finset, List.toFinset_card_of_nodup (nd.filter _)]
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at ha hb
  exact bits_inj (lt a ha.1) (lt b hb.1) e

omit M in
theorem ncard_bits (s : ℕ) : (bits n s).ncard = (Finset.univ.filter fun v : Fin n => s.testBit v = true).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [bits]

omit M in
theorem not_two_iff {m : ℕ} : two m = false ↔ ∀ i j, m.testBit i = true → m.testBit j = true → i = j := by
  constructor
  · intro h i j hi hj
    by_contra ne
    -- a number with at most one digit 1 is 0 or a power of 2
    rw [← Bool.not_eq_true, two_iff, not_not] at h
    by_cases h0 : m = 0
    · subst h0; simp at hi
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 ^ k := by
      have := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo h0).1 h
      exact this
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi hj
    exact ne (hi.symm.trans hj)
  · intro h
    by_contra hn
    obtain ⟨i, j, ne, hi, hj⟩ := two_sound (Bool.eq_true_of_not_eq_false hn)
    exact ne (h i j hi hj)

/-- The test for three single blockers. -/
theorem singles_iff {s : ℕ} {F : Fin 3 → Fin n} {t : Tri n} (e : tset t = Finset.univ.image F) :
    singles nb s t = true ↔ ∀ i, ∀ a ∈ blockers G (bits n s) (F i), ∀ b ∈ blockers G (bits n s) (F i), a = b := by
  have key : ∀ v : Fin n, (!two (Nat.land s (nb v))) = true ↔ ∀ a ∈ blockers G (bits n s) v, ∀ b ∈ blockers G (bits n s) v, a = b := fun v => by
    rw [Bool.not_eq_true', not_two_iff]
    have q : ∀ i, (Nat.land s (nb v)).testBit i = true ↔ s.testBit i = true ∧ (nb v).testBit i = true := fun i => by
      show (s &&& nb v).testBit i = true ↔ _
      rw [Nat.testBit_and, Bool.and_eq_true]
    constructor
    · intro h a ha b hb
      exact Fin.ext (h a b ((q a).2 ⟨ha.1, (M.adj v a).1 ha.2⟩) ((q b).2 ⟨hb.1, (M.adj v b).1 hb.2⟩))
    · intro h i j hi hj
      have lt : ∀ i, (nb v).testBit i = true → i < n := fun i hi => by
        by_contra c
        rw [Nat.testBit_lt_two_pow ((M.small v).trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))] at hi
        exact absurd hi (by decide)
      have hi := (q i).1 hi; have hj := (q j).1 hj
      exact congrArg Fin.val (h ⟨i, lt i hi.2⟩ ⟨hi.1, (M.adj v _).2 hi.2⟩ ⟨j, lt j hj.2⟩ ⟨hj.1, (M.adj v _).2 hj.2⟩)
  rw [singles, Bool.and_eq_true, Bool.and_eq_true, key, key, key]
  have m : ∀ v, v ∈ tset t ↔ ∃ i, F i = v := fun v => by rw [e]; simp
  constructor
  · rintro ⟨h1, h2, h3⟩ i
    have := (m (F i)).2 ⟨i, rfl⟩
    simp only [tset, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e | e <;> rw [e] <;> assumption
  · intro h
    obtain ⟨i, hi⟩ := (m t.1).1 (by simp [tset])
    obtain ⟨j, hj⟩ := (m t.2.1).1 (by simp [tset])
    obtain ⟨k, hk⟩ := (m t.2.2).1 (by simp [tset])
    rw [← hi, ← hj, ← hk]
    exact ⟨h i, h j, h k⟩

end

/-- Reaching everything, from the patterns. -/
theorem reached_of_close {x : Fin n → E} {adj : List (ℕ × ℕ)} (hG : Lists (orthGraph x) adj) {s : ℕ} (h : Nat.beq (close adj 40 s) (2 ^ n - 1) = true) :
    SevenPairs.reached x (bits n s) = Set.univ := by
  have hC : PathsGenerate.Closed (orthGraph x) (SevenPairs.reached x (bits n s)) := fun v a b ha hb hab h1 h2 => .perp v a b ha hb hab h1 h2
  have := close_sub hG hC 40 s fun v hv => .start v hv
  rw [Nat.eq_of_beq_eq_true h] at this
  exact Set.eq_univ_of_forall fun v => this (by simp [bits, Nat.testBit_two_pow_sub_one])

end OneFailure.Check
