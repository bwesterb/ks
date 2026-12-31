import SplitSlots.Statement

/-!
# Odd rings of contexts (math-model 056al, section 2)

Everything here holds for every graph without a cycle of four vertices, in particular for the right angles between different rays of a real or
complex 3-space.
-/

namespace SplitSlots

open NoFourfold (NoSquare)

section
variable {ι V : Type*} {G : SimpleGraph V} {T : ι → Finset V}

/-- Joined members of two bases with a common member: one of the two lies in both bases. -/
theorem Separate.near (hs : Separate G T) (hc : ∀ i, G.IsClique (T i)) {i j : ι} {a b : V} (ha : a ∈ T i) (hb : b ∈ T j)
    (hab : G.Adj a b) (hd : ¬Disjoint (T i) (T j)) : a ∈ T j ∨ b ∈ T i := by
  obtain ⟨z, zi, zj⟩ := Finset.not_disjoint_iff.1 hd
  by_contra h
  push Not at h
  have bz : b ≠ z := fun e => h.2 (e ▸ zi)
  exact h.1 (hs i b h.2 a ha z zi hab.symm (hc j hb zj bz) ▸ zj)

/-- Two bases that share two members are equal. -/
theorem Separate.same (hs : Separate G T) (hc : ∀ i, G.IsClique (T i)) {i j : ι} {u v : V} (uv : u ≠ v) (ui : u ∈ T i) (vi : v ∈ T i)
    (uj : u ∈ T j) (vj : v ∈ T j) : T i = T j := by
  have key : ∀ {i j}, u ∈ T i → v ∈ T i → u ∈ T j → v ∈ T j → T i ⊆ T j := fun {i j} ui vi uj vj w hw => by
    by_contra n
    exact uv (hs j w n u uj v vj (hc i hw ui fun h => n (h ▸ uj)) (hc i hw vi fun h => n (h ▸ vj)))
  exact (key ui vi uj vj).antisymm (key uj vj ui vi)

end

variable {ι : Type*} {V : Type} {G : SimpleGraph V} {T : ι → Finset V} {x : V}

/-- Without a cycle of four vertices, triangles are separate. -/
theorem separate_of_noSquare (hG : NoSquare G) (hT : ∀ i, G.IsNClique 3 (T i)) : Separate G T := by
  intro i y hy a ha b hb hya hyb
  by_contra hab
  classical
  obtain ⟨w, hw, hwn⟩ : ∃ w ∈ T i, w ∉ ({a, b} : Finset V) := by
    by_contra h
    push Not at h
    have := (Finset.card_le_card h).trans Finset.card_le_two
    rw [(hT i).card_eq] at this; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
  rcases hG y a w b hya ((hT i).isClique ha hw (Ne.symm hwn.1)) ((hT i).isClique hw hb hwn.2) hyb.symm with h | h
  · exact hy (h ▸ hw)
  · exact hab h

theorem ctx_eq {i j : {i // x ∉ T i}} (h : T i.1 = T j.1) : ctx G T x i = ctx G T x j := by simp only [ctx, elig, miss, h]

section
variable (hG : NoSquare G) (hT : ∀ i, G.IsNClique 3 (T i))
include hG hT

/-- **Two binary contexts with a common eligible vertex are the same context.** -/
theorem binary_eq {i j : {i // x ∉ T i}} {p : V} (hi : ¬Full G x (T i)) (hj : ¬Full G x (T j)) (pi : p ∈ ctx G T x i)
    (pj : p ∈ ctx G T x j) : T i = T j := by
  unfold Full at hi hj
  push Not at hi hj
  obtain ⟨r, ri, xr⟩ := hi
  obtain ⟨s, sj, xs⟩ := hj
  have px : p ≠ x := fun h => i.2 (h ▸ pi.1)
  have pr : p ≠ r := fun h => pi.2 (h ▸ xr)
  have ps : p ≠ s := fun h => pj.2 (h ▸ xs)
  rcases hG p r x s ((hT i).isClique pi.1 ri pr) xr.symm xs ((hT j).isClique sj pj.1 ps.symm) with h | rfl
  · exact absurd h px
  · exact (separate_of_noSquare hG hT).same (fun i => (hT i).isClique) pr pi.1 ri pj.1 sj

variable {k : ℕ} {c : ZMod k → {i // x ∉ T i}} {r : ZMod k → V} (h : Ring (ctx G T x) k c r) (k1 : 1 < k)
include h k1

omit hG hT h in
theorem next_ne (i : ZMod k) : i + 1 ≠ i := fun e => by
  have := congrArg ZMod.val (show (1 : ZMod k) = 0 by simpa using e)
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega

omit hG hT in
theorem Ring.bases_ne (i : ZMod k) : T (c i) ≠ T (c (i + 1)) := fun e => next_ne k1 i (h.contexts (ctx_eq e)).symm

/-- **On a ring, no two consecutive contexts are binary.** -/
theorem Ring.full_or (i : ZMod k) : Full G x (T (c i)) ∨ Full G x (T (c (i + 1))) := by
  by_contra hn
  push Not at hn
  exact h.bases_ne k1 i (binary_eq hG hT hn.1 hn.2 (h.mem i).2 (h.mem (i + 1)).1)

omit k1 in
/-- **No ring has exactly three contexts**: the three vertices would be joined two by two. -/
theorem Ring.ne_three : k ≠ 3 := by
  rintro rfl
  have hs := separate_of_noSquare hG hT
  have hc := fun i => (hT i).isClique
  have m0 := h.mem 0; have m1 := h.mem 1; have m2 := h.mem 2
  rw [show (0 : ZMod 3) + 1 = 1 by decide] at m0
  rw [show (1 : ZMod 3) + 1 = 2 by decide] at m1
  rw [show (2 : ZMod 3) + 1 = 0 by decide] at m2
  have n01 : r 0 ≠ r 1 := h.rays.ne (by decide)
  have n12 : r 1 ≠ r 2 := h.rays.ne (by decide)
  have n02 : r 0 ≠ r 2 := h.rays.ne (by decide)
  have : r 2 ∈ T (c 0) := by
    by_contra n
    exact n01 (hs _ _ n _ m0.1.1 _ m0.2.1 (hc _ m2.1.1 m2.2.1 n02.symm) (hc _ m1.2.1 m1.1.1 n12.symm))
  exact absurd (h.contexts (ctx_eq (hs.same hc n12 m0.2.1 this m1.1.1 m1.2.1))) (by decide)

/-- **An odd ring has at least five contexts.** -/
theorem Ring.five_le (ho : Odd k) : 5 ≤ k := by
  have := h.ne_three hG hT
  obtain ⟨m, rfl⟩ := ho; omega

/-- **On an odd ring, two consecutive contexts are full.** -/
theorem Ring.two_consecutive (ho : Odd k) : ∃ i, Full G x (T (c i)) ∧ Full G x (T (c (i + 1))) := by
  by_contra hn
  push Not at hn
  have alt : ∀ i, Full G x (T (c (i + 1))) ↔ ¬Full G x (T (c i)) := fun i =>
    ⟨fun a b => hn i b a, fun a => (h.full_or hG hT k1 i).resolve_left a⟩
  have step : ∀ m : ℕ, Full G x (T (c (m : ZMod k))) ↔ (Even m ↔ Full G x (T (c 0))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, alt, ih, Nat.even_add_one]; tauto
  have := step k
  rw [ZMod.natCast_self] at this
  have := Nat.not_even_iff_odd.2 ho
  tauto

open Classical in
/-- **An odd ring with `k` contexts has at least `(k+1)/2` full ones**, so at least three. -/
theorem Ring.half [NeZero k] (ho : Odd k) : k + 1 ≤ 2 * (Finset.univ.filter fun i => Full G x (T (c i))).card := by
  obtain ⟨j, hj⟩ := h.two_consecutive hG hT k1 ho
  let u : ZMod k → ℕ := fun i => if Full G x (T (c i)) then 1 else 0
  have e : ∑ i, u (i + 1) = ∑ i, u i := Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) u
  have e' : (Finset.univ.filter fun i => Full G x (T (c i))).card = ∑ i, u i := Finset.card_filter _ _
  have lt : ∑ _i : ZMod k, 1 < ∑ i, (u i + u (i + 1)) := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · rcases h.full_or hG hT k1 i with a | a <;> simp [u, a]
    · simp [u, hj.1, hj.2]
  rw [Finset.sum_add_distrib, e, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one] at lt
  omega

omit hG hT k1 in
theorem Ring.fulls_inj : Set.InjOn (fun i => T (c i)) {i | Full G x (T (c i))} := fun _ _ _ _ e => h.contexts (ctx_eq e)

omit hG hT h k1 in
theorem fulls_maps (c : ZMod k → {i // x ∉ T i}) : Set.MapsTo (fun i => T (c i)) {i | Full G x (T (c i))} (fulls G T x) :=
  fun i hi => ⟨(c i).2, hi, _, rfl⟩

/-- The number of different full contexts of the whole list, if there is an odd ring. -/
theorem Ring.count (ho : Odd k) : ((k : ℕ∞) + 1) ≤ 2 * (fulls G T x).encard := by
  classical
  have : NeZero k := ⟨by omega⟩
  have a := h.half hG hT k1 ho
  have b := Set.encard_le_encard (fulls_maps (G := G) (T := T) (x := x) c).image_subset
  rw [h.fulls_inj.encard_image] at b
  have e : {i | Full G x (T (c i))}.encard = ((Finset.univ.filter fun i => Full G x (T (c i))).card : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard]; congr 1; ext i; simp
  rw [e] at b
  calc ((k : ℕ∞) + 1) = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((2 * (Finset.univ.filter fun i => Full G x (T (c i))).card : ℕ) : ℕ∞) := by exact_mod_cast a
    _ = 2 * ((Finset.univ.filter fun i => Full G x (T (c i))).card : ℕ∞) := by push_cast; rfl
    _ ≤ _ := by gcongr

end

/-! ### When there is no odd ring -/

section
variable (hG : NoSquare G) (hT : ∀ i, G.IsNClique 3 (T i))
include hG hT

/-- **At most two different full contexts, any number of binary ones: no odd ring.** -/
theorem noOddRing_of_two (h2 : (fulls G T x).encard ≤ 2) : NoOddRing (ctx G T x) := by
  intro k k1 ho c r h
  have a := h.count hG hT k1 ho
  have k5 := h.five_le hG hT k1 ho
  have : ((k : ℕ∞) + 1) ≤ 2 * 2 := a.trans (by gcongr)
  have : k + 1 ≤ 4 := by exact_mod_cast this
  omega

/-- **Any number of full contexts, no two of them with a common member, and any number of binary ones: no odd ring.**  (Not in the text.) -/
theorem noOddRing_of_disjoint (hd : (fulls G T x).PairwiseDisjoint id) : NoOddRing (ctx G T x) := by
  intro k k1 ho c r h
  obtain ⟨i, a, b⟩ := h.two_consecutive hG hT k1 ho
  exact Finset.disjoint_left.1 (hd (fulls_maps c a) (fulls_maps c b) (h.bases_ne k1 i)) (h.mem i).2.1 (h.mem (i + 1)).1.1

/-- **Exactly three full contexts**: every odd ring has exactly five contexts and contains the three full ones. -/
theorem Ring.of_three (h3 : (fulls G T x).encard = 3) {k : ℕ} {c : ZMod k → {i // x ∉ T i}} {r : ZMod k → V}
    (h : Ring (ctx G T x) k c r) (k1 : 1 < k) (ho : Odd k) : k = 5 ∧ ∀ t ∈ fulls G T x, ∃ i, T (c i) = t := by
  classical
  have a := h.count hG hT k1 ho
  have k5 := h.five_le hG hT k1 ho
  have : NeZero k := ⟨by omega⟩
  rw [h3] at a
  have a' : k + 1 ≤ 6 := by exact_mod_cast a
  refine ⟨by omega, fun t ht => ?_⟩
  have hf := h.half hG hT k1 ho
  have e : {i | Full G x (T (c i))}.encard = ((Finset.univ.filter fun i => Full G x (T (c i))).card : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard]; congr 1; ext i; simp
  have im : (fun i => T (c i)) '' {i | Full G x (T (c i))} = fulls G T x := by
    refine Set.Finite.eq_of_subset_of_encard_le ((Set.finite_of_encard_eq_coe (k := 3) h3).subset (fulls_maps c).image_subset) (fulls_maps c).image_subset ?_
    rw [h.fulls_inj.encard_image, h3, e]
    exact_mod_cast (show 3 ≤ (Finset.univ.filter fun i => Full G x (T (c i))).card by omega)
  rw [← im] at ht
  obtain ⟨i, -, hi⟩ := ht
  exact ⟨i, hi⟩

/-- **With exactly three full contexts the only obstruction is a ring of five contexts with all three of them.** -/
theorem noOddRing_iff_of_three (h3 : (fulls G T x).encard = 3) :
    NoOddRing (ctx G T x) ↔ ¬∃ c r, Ring (ctx G T x) 5 c r ∧ ∀ t ∈ fulls G T x, ∃ i, T (c i) = t := by
  constructor
  · rintro h ⟨c, r, h', -⟩
    exact h 5 (by norm_num) (by decide) c r h'
  · intro hn k k1 ho c r h
    obtain ⟨rfl, h'⟩ := h.of_three hG hT h3 k1 ho
    exact hn ⟨c, r, h, h'⟩

end

end SplitSlots
