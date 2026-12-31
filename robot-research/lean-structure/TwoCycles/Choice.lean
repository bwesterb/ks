import TwoCycles.Statement
import TwoCycles.Partition
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The choice lemma (060l, section 2), for any finite field of values

`K` has `q` elements, every variable `h v` takes a value in `K`, every edge forbids one pair of values that violates its equation.
If there are no `m` disjoint unbalanced sets of edges, `m < q`, then all variables can be chosen, even with `q - m` more forbidden pairs.
In the text `q = 3`, `m = 2`.  There is a list `D` of equations that must hold; it takes the place of the contraction.
-/

open Submodule Set Module

namespace TwoCycles

variable {V E K : Type*} [Field K]

/-! ### Counting independent columns -/

section count
variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The column of an edge from `u` to `v` with gain `c`. -/
def column (u v : C) (c : K) : (C → K) × K := (Pi.single v 1 - Pi.single u 1, c)

/-- The columns of edges inside `W`: zero outside `W`, sum zero. -/
def inside (W : Finset C) : Submodule K ((C → K) × K) where
  carrier := {x | (∀ c ∉ W, x.1 c = 0) ∧ ∑ c, x.1 c = 0}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => ⟨fun c hc => by simp [hx.1 c hc, hy.1 c hc], by simp [Finset.sum_add_distrib, hx.2, hy.2]⟩
  smul_mem' := fun r x hx => ⟨fun c hc => by simp [hx.1 c hc], by simp [← Finset.mul_sum, hx.2]⟩

/-- The columns on which the potential `k` is right. -/
def agree (k : C → K) : Submodule K ((C → K) × K) where
  carrier := {x | ∑ c, x.1 c * k c = x.2}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by simp only [mem_ofPred_eq] at *; simp [add_mul, Finset.sum_add_distrib, hx, hy]
  smul_mem' := fun r x hx => by simp only [mem_ofPred_eq] at *; simp [mul_assoc, ← Finset.mul_sum, hx]

theorem column_inside {W : Finset C} {u v : C} (hu : u ∈ W) (hv : v ∈ W) (c : K) : column u v c ∈ inside (K := K) W := by
  refine ⟨fun d hd => ?_, by simp [column, Finset.sum_sub_distrib]⟩
  have h1 : d ≠ u := by rintro rfl; exact hd hu
  have h2 : d ≠ v := by rintro rfl; exact hd hv
  simp [column, h1, h2]

theorem column_agree {k : C → K} {u v : C} {c : K} : column u v c ∈ agree k ↔ k v - k u = c := by
  change ∑ d, (Pi.single v (1 : K) - Pi.single u 1 : C → K) d * k d = c ↔ _
  simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul]

theorem ext_inside {W : Finset C} {w : C} {x : (C → K) × K} (hx : x ∈ inside (K := K) W) (h : ∀ c ∈ W.erase w, x.1 c = 0) : x.1 = 0 := by
  have h1 : ∀ c, c ≠ w → x.1 c = 0 := fun c hc => by
    by_cases hW : c ∈ W
    · exact h c (Finset.mem_erase.2 ⟨hc, hW⟩)
    · exact hx.1 c hW
  funext c
  by_cases hc : c = w
  · subst hc
    have := hx.2
    rwa [Finset.sum_eq_single c (fun d _ hd => h1 d hd) (by simp)] at this
  · exact h1 c hc

/-- Independent columns inside a nonempty set of `n` points: at most `n`. -/
theorem card_le {I : Finset E} {w : E → (C → K) × K} (hI : LinearIndepOn K w (I : Set E)) {W : Finset C} (hW : W.Nonempty)
    (h : ∀ e ∈ I, w e ∈ inside (K := K) W) : I.card ≤ W.card := by
  obtain ⟨w₀, hw⟩ := hW
  let L : ((C → K) × K) →ₗ[K] (↥(W.erase w₀) → K) × K := (LinearMap.funLeft K K Subtype.val).prodMap LinearMap.id
  have h1 : LinearIndependent K (L ∘ fun e : (I : Set E) => w e) := by
    refine LinearIndependent.map hI (Submodule.disjoint_def.2 fun x hx hL => ?_)
    have h2 : x ∈ inside (K := K) W := (span_le.2 (by rintro _ ⟨e, rfl⟩; exact h e e.2)) hx
    have h3 : (fun c : ↥(W.erase w₀) => x.1 c) = 0 ∧ x.2 = 0 := ⟨congrArg Prod.fst hL, congrArg Prod.snd hL⟩
    exact Prod.ext (ext_inside h2 fun c hc => congrFun h3.1 ⟨c, hc⟩) h3.2
  have h4 := h1.fintype_card_le_finrank
  have := Finset.card_pos.2 ⟨w₀, hw⟩
  have h5 : Fintype.card ↥(W.erase w₀) = W.card - 1 := by rw [Fintype.card_coe, Finset.card_erase_of_mem hw]
  have h6 : Fintype.card ↥(I : Set E) = I.card := Fintype.card_coe I
  simp only [finrank_prod, finrank_self, finrank_fintype_fun_eq_card] at h4
  rw [h5, h6] at h4
  omega

/-- Independent columns inside a nonempty set of `n` points with a potential: at most `n - 1`. -/
theorem card_lt {I : Finset E} {w : E → (C → K) × K} (hI : LinearIndepOn K w (I : Set E)) {W : Finset C} (hW : W.Nonempty)
    (h : ∀ e ∈ I, w e ∈ inside (K := K) W) {k : C → K} (hk : ∀ e ∈ I, w e ∈ agree k) : I.card < W.card := by
  obtain ⟨w₀, hw⟩ := hW
  let L : ((C → K) × K) →ₗ[K] (↥(W.erase w₀) → K) := (LinearMap.funLeft K K Subtype.val).comp (LinearMap.fst K _ _)
  have h1 : LinearIndependent K (L ∘ fun e : (I : Set E) => w e) := by
    refine LinearIndependent.map hI (Submodule.disjoint_def.2 fun x hx hL => ?_)
    have h2 : x ∈ inside (K := K) W ⊓ agree k := (span_le.2 (by rintro _ ⟨e, rfl⟩; exact ⟨h e e.2, hk e e.2⟩)) hx
    have h3 : (fun c : ↥(W.erase w₀) => x.1 c) = 0 := hL
    have h4 := ext_inside h2.1 fun c hc => congrFun h3 ⟨c, hc⟩
    refine Prod.ext h4 ?_
    have h5 : ∑ c, x.1 c * k c = x.2 := h2.2
    rw [← h5, h4]; simp
  have h4 := h1.fintype_card_le_finrank
  have := Finset.card_pos.2 ⟨w₀, hw⟩
  have h5 : Fintype.card ↥(W.erase w₀) = W.card - 1 := by rw [Fintype.card_coe, Finset.card_erase_of_mem hw]
  have h6 : Fintype.card ↥(I : Set E) = I.card := Fintype.card_coe I
  simp only [finrank_fintype_fun_eq_card] at h4
  rw [h5, h6] at h4
  omega

end count

/-! ### Points tied together by the equations -/

/-- Two points are tied if the equations fix the difference of their values. -/
def tied (D : Set (V × V × K)) : Setoid V where
  r u v := ∀ f : V → K, (∀ a b g, (a, b, g) ∈ D → f a = f b) → f u = f v
  iseqv := ⟨fun _ _ _ => rfl, fun h f hf => (h f hf).symm, fun h h' f hf => (h f hf).trans (h' f hf)⟩

/-- All solutions of `D`, from one of them: add a constant on every tied part. -/
theorem sat_iff {D : Set (V × V × K)} {h₀ h : V → K} (h0 : Sat D h₀) :
    Sat D h ↔ ∃ k : Quotient (tied D) → K, ∀ v, h v = h₀ v + k (Quotient.mk _ v) := by
  constructor
  · intro hh
    refine ⟨Quotient.lift (s := tied D) (fun v => h v - h₀ v) fun u v huv => huv (fun v => h v - h₀ v) fun a b g hg => ?_, fun v => ?_⟩
    · have h1 := hh _ _ _ hg
      have h2 := h0 _ _ _ hg
      linear_combination h2 - h1
    · simp
  · rintro ⟨k, hk⟩ u v g hg
    have : Quotient.mk (tied D) u = Quotient.mk (tied D) v := Quotient.sound (s := tied D) fun f hf => hf _ _ _ hg
    rw [hk, hk, this]
    linear_combination h0 _ _ _ hg

theorem Sat.mono {D D' : Set (V × V × K)} {h : V → K} (hh : Sat D' h) (hD : D ⊆ D') : Sat D h := fun u v g hg => hh u v g (hD hg)

theorem sat_union {D D' : Set (V × V × K)} {h : V → K} : Sat (D ∪ D') h ↔ Sat D h ∧ Sat D' h :=
  ⟨fun hh => ⟨hh.mono subset_union_left, hh.mono subset_union_right⟩, fun hh u v g hg => hg.elim (hh.1 u v g) (hh.2 u v g)⟩

theorem sat_eqs {s t : E → V} {g : E → K} {S : Set E} {h : V → K} : Sat (eqs s t g S) h ↔ ∀ e ∈ S, h (t e) - h (s e) = g e := by
  constructor
  · intro hh e he; exact hh _ _ _ ⟨e, he, rfl⟩
  · rintro hh u v c ⟨e, he, h1⟩
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    exact hh e he

/-- The columns after contraction of the tied parts, with the gains corrected by the solution `h₀`. -/
noncomputable def col (D : Set (V × V × K)) [DecidableEq (Quotient (tied D))] (h₀ : V → K) (s t : E → V) (g : E → K) (e : E) :
    (Quotient (tied D) → K) × K :=
  column (Quotient.mk _ (s e)) (Quotient.mk _ (t e)) (g e - (h₀ (t e) - h₀ (s e)))

theorem col_agree {D : Set (V × V × K)} [Fintype (Quotient (tied D))] [DecidableEq (Quotient (tied D))] {h₀ h : V → K} {s t : E → V} {g : E → K} {e : E}
    {k : Quotient (tied D) → K} (hk : ∀ v, h v = h₀ v + k (Quotient.mk _ v)) : col D h₀ s t g e ∈ agree k ↔ h (t e) - h (s e) = g e := by
  rw [col, column_agree, hk, hk]
  constructor <;> intro h1 <;> linear_combination h1

/-- Edges whose columns are combinations of those of `T`: every solution of `D` and `T` satisfies them. -/
theorem sat_of_span {D : Set (V × V × K)} [Fintype (Quotient (tied D))] [DecidableEq (Quotient (tied D))] {h₀ h : V → K} (h0 : Sat D h₀) {s t : E → V} {g : E → K} {R T : Set E}
    (hR : ∀ e ∈ R, col D h₀ s t g e ∈ span K (col D h₀ s t g '' T)) (hh : Sat (D ∪ eqs s t g T) h) : Sat (D ∪ eqs s t g R) h := by
  rw [sat_union, sat_eqs] at hh ⊢
  refine ⟨hh.1, fun e he => ?_⟩
  obtain ⟨k, hk⟩ := (sat_iff h0).1 hh.1
  refine (col_agree hk).1 ((span_le.2 ?_) (hR e he))
  rintro _ ⟨e', he', rfl⟩
  exact (col_agree hk).2 (hh.2 e' he')

/-! ### The lemma -/

/-- `m` disjoint sets of edges in `F`, each unbalanced together with `D`. -/
def Packs (D : Set (V × V × K)) (s t : E → V) (g : E → K) (F : Set E) (m : ℕ) : Prop :=
  ∃ S : Fin m → Set E, (∀ i, S i ⊆ F) ∧ Pairwise (Function.onFun Disjoint S) ∧ ∀ i, ¬Balanced (D ∪ eqs s t g (S i))

omit [Field K] in
theorem eqs_union (s t : E → V) (g : E → K) (S T : Set E) : eqs s t g (S ∪ T) = eqs s t g S ∪ eqs s t g T := image_union _ _ _

/-- **The choice lemma.**  `K` is a finite field with `q` elements, `m < q`.  The equations `D` can be solved.  The edges `F` do not contain `m`
disjoint sets each of which is unbalanced together with `D`.  Every edge `e` forbids one pair of values `(a e, b e)` that violates its equation; there
are at most `q - m` further forbidden pairs `(a' x, b' x)` at `(p x, r x)`, without any condition (`p x = r x` and `a' x = b' x` forbids a value).
Then the equations `D` have a solution that avoids all forbidden pairs. -/
theorem choice [Finite V] [Fintype K] {s t : E → V} {g a b : E → K} (hab : ∀ e, b e - a e ≠ g e) {X : Type*} [Fintype X] {p r : X → V} {a' b' : X → K}
    {m : ℕ} (hm : m < Fintype.card K) (hX : Fintype.card X + m ≤ Fintype.card K) (F : Finset E) (D : Set (V × V × K)) (hD : Balanced D)
    (hF : ¬Packs D s t g F m) :
    ∃ h, Sat D h ∧ (∀ e ∈ F, ¬(h (s e) = a e ∧ h (t e) = b e)) ∧ ∀ x, ¬(h (p x) = a' x ∧ h (r x) = b' x) := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F D with | _ n ih =>
  subst hn
  obtain ⟨h₀, h0⟩ := hD
  have := Fintype.ofFinite V
  have := Fintype.ofFinite (Quotient (tied D))
  let ι := Fin (Fintype.card K - 1)
  let w := col D h₀ s t g
  rcases Partition.partition (ι := ι) K w F with ⟨f, h1, h2⟩ | ⟨R, T, ⟨e₀, he₀⟩, h2, h3, h4, h5⟩
  swap
  · -- the part `R` is satisfied and joins the equations
    have hb : ∃ i, Balanced (D ∪ eqs s t g (T i)) := by
      by_contra hc
      push Not at hc
      let j : Fin m → ι := fun i => ⟨i, by omega⟩
      exact hF ⟨fun i => T (j i), fun i => (h3 _).trans h2, fun i i' hi => h4 fun e => hi (Fin.ext (congrArg Fin.val e : _)), fun i => hc _⟩
    obtain ⟨i, h, hh⟩ := hb
    have hR := sat_of_span h0 (fun e he => h5 e he i) hh
    let F' := F.filter fun e => e ∉ R
    have hlt : F'.card < F.card := Finset.card_lt_card (Finset.filter_ssubset.2 ⟨e₀, h2 he₀, by simpa using he₀⟩)
    have hF' : ¬Packs (D ∪ eqs s t g R) s t g F' m := by
      rintro ⟨S, k1, k2, k3⟩
      let j : Fin m → ι := fun i => ⟨i, by omega⟩
      have hSR : ∀ i, Disjoint (S i) R := fun i => Set.disjoint_left.2 fun e he => (Finset.mem_filter.1 (k1 i he)).2
      refine hF ⟨fun i => T (j i) ∪ S i, fun i => union_subset ((h3 _).trans h2) fun e he => (Finset.mem_filter.1 (k1 i he)).1, fun i i' hi => ?_, fun i => ?_⟩
      · refine Set.disjoint_union_left.2 ⟨Set.disjoint_union_right.2 ⟨h4 fun e => hi (Fin.ext (congrArg Fin.val e : _)), ?_⟩, Set.disjoint_union_right.2 ⟨?_, k2 hi⟩⟩
        · exact ((hSR i').mono_right (h3 _)).symm
        · exact (hSR i).mono_right (h3 _)
      · rintro ⟨h', hh'⟩
        rw [eqs_union, ← union_assoc, sat_union] at hh'
        exact k3 i ⟨h', sat_union.2 ⟨sat_of_span h0 (fun e he => h5 e he _) hh'.1, hh'.2⟩⟩
    obtain ⟨h', s1, s2, s3⟩ := ih _ hlt F' (D ∪ eqs s t g R) ⟨h, hR⟩ hF' rfl
    rw [sat_union, sat_eqs] at s1
    refine ⟨h', s1.1, fun e he => ?_, s3⟩
    by_cases heR : e ∈ R
    · rintro ⟨e1, e2⟩; exact hab e (by rw [← e1, ← e2]; exact s1.2 e heR)
    · exact s2 e (Finset.mem_filter.2 ⟨he, heR⟩)
  · -- all edges on independent lists: charge every forbidden pair to one of its ends
    let I : ι → Finset E := fun i => F.filter fun e => f e = some i
    have hI : ∀ i, LinearIndepOn K w (I i : Set E) := fun i => by simpa [I] using h2 i
    let bal : Finset ι := Finset.univ.filter fun i => Balanced (D ∪ eqs s t g (I i : Set E))
    have hbal : Fintype.card X ≤ bal.card := by
      by_contra hc
      have h6 : m ≤ (Finset.univ.filter fun i : ι => ¬Balanced (D ∪ eqs s t g (I i : Set E))).card := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun i => Balanced (D ∪ eqs s t g (I i : Set E)))
        rw [Finset.card_univ, Fintype.card_fin] at this
        change bal.card + _ = _ at this
        omega
      obtain ⟨B, hB, hBm⟩ := Finset.exists_subset_card_eq h6
      let j := B.equivFinOfCardEq hBm
      refine hF ⟨fun i => I (j.symm i), fun i e he => (Finset.mem_filter.1 (Finset.mem_coe.1 he)).1, fun i i' hi => ?_, fun i => (Finset.mem_filter.1 (hB (j.symm i).2)).2⟩
      refine Set.disjoint_left.2 fun e k1 k2 => hi ?_
      have k3 := (Finset.mem_filter.1 (Finset.mem_coe.1 k1)).2.symm.trans (Finset.mem_filter.1 (Finset.mem_coe.1 k2)).2
      exact j.symm.injective (Subtype.ext (Option.some_injective _ k3))
    let c := Quotient.mk (tied D)
    let ends : F ⊕ X → Finset (Quotient (tied D)) := Sum.elim (fun e => {c (s e), c (t e)}) fun x => {c (p x), c (r x)}
    have hall : ∀ A : Finset (F ⊕ X), A.card ≤ (A.biUnion fun y => ends y ×ˢ (Finset.univ : Finset ι)).card := by
      intro A
      rcases A.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
      · simp
      let W := A.biUnion ends
      have hne : ∀ y, (ends y).Nonempty := by rintro (e | x) <;> simp [ends]
      have hW : W.Nonempty := Finset.Nonempty.biUnion ⟨y₀, hy₀⟩ fun y _ => hne y
      have e1 : (A.biUnion fun y => ends y ×ˢ (Finset.univ : Finset ι)) = W ×ˢ Finset.univ := by
        ext z; simp [W]
      rw [e1, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      let J : ι → Finset E := fun i => (I i).filter fun e => ∃ h : e ∈ F, Sum.inl ⟨e, h⟩ ∈ A
      have hJ : ∀ i, J i ⊆ I i := fun i => Finset.filter_subset _ _
      have hin : ∀ i, ∀ e ∈ J i, w e ∈ inside (K := K) W := fun i e he => by
        obtain ⟨h, hA⟩ := (Finset.mem_filter.1 he).2
        exact column_inside (Finset.mem_biUnion.2 ⟨_, hA, by simp [ends, c]⟩) (Finset.mem_biUnion.2 ⟨_, hA, by simp [ends, c]⟩) _
      have hJc : ∀ i, (J i).card + (if i ∈ bal then 1 else 0) ≤ W.card := fun i => by
        have k1 : LinearIndepOn K w (J i : Set E) := (hI i).mono (Finset.coe_subset.2 (hJ i))
        by_cases hi : i ∈ bal
        · obtain ⟨h, hh⟩ := (Finset.mem_filter.1 hi).2
          rw [sat_union, sat_eqs] at hh
          obtain ⟨k, hk⟩ := (sat_iff h0).1 hh.1
          have := card_lt k1 hW (hin i) (k := k) fun e he => (col_agree hk).2 (hh.2 e (hJ i he))
          simp only [hi, ite_true]; omega
        · simpa [hi] using card_le k1 hW (hin i)
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hJc i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      have hb : ∑ i, (if i ∈ bal then 1 else 0) = bal.card := by simp
      rw [hb] at hsum
      have hA : A.card ≤ ∑ i, (J i).card + Fintype.card X := by
        rw [← Finset.card_toLeft_add_card_toRight]
        refine Nat.add_le_add ?_ (Finset.card_le_univ _)
        rw [← Finset.card_map (Function.Embedding.subtype _)]
        refine (Finset.card_le_card (t := Finset.univ.biUnion J) fun e he => ?_).trans Finset.card_biUnion_le
        obtain ⟨⟨e, h⟩, h7, rfl⟩ := Finset.mem_map.1 he
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (h1 e h)
        exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h, hi⟩, h, Finset.mem_toLeft.1 h7⟩⟩
      calc A.card ≤ _ := hA
        _ ≤ (Fintype.card K - 1) * W.card := by omega
        _ = _ := mul_comm _ _
    obtain ⟨φ, hφ, hφe⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
    -- the value forbidden by `y` at the end to which it is charged
    let val : F ⊕ X → K := Sum.elim (fun e => if (φ (.inl e)).1 = c (s e) then a e - h₀ (s e) else b e - h₀ (t e))
      fun x => if (φ (.inr x)).1 = c (p x) then a' x - h₀ (p x) else b' x - h₀ (r x)
    have hk : ∀ d, ∃ k : K, ∀ y, (φ y).1 = d → k ≠ val y := by
      intro d
      let Y := Finset.univ.filter fun y => (φ y).1 = d
      have h6 : Y.card ≤ Fintype.card K - 1 := by
        have : Y.card ≤ (Finset.univ : Finset ι).card := by
          refine Finset.card_le_card_of_injOn (fun y => (φ y).2) (by simp) fun y hy z hz hyz => hφ (Prod.ext ?_ hyz)
          exact (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2.trans (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2.symm
        rwa [Finset.card_univ, Fintype.card_fin] at this
      obtain ⟨k, hk⟩ : ∃ k, k ∉ Y.image val := by
        by_contra hc
        push Not at hc
        have := (Finset.card_le_card (fun k _ => hc k : (Finset.univ : Finset K) ⊆ _)).trans Finset.card_image_le
        rw [Finset.card_univ] at this
        have := Fintype.card_pos (α := K)
        omega
      exact ⟨k, fun y hy e => hk (Finset.mem_image.2 ⟨y, by simp [Y, hy], e.symm⟩)⟩
    choose k hk using hk
    refine ⟨fun v => h₀ v + k (c v), (sat_iff h0).2 ⟨k, fun v => rfl⟩, fun e he => ?_, fun x => ?_⟩
    · rintro ⟨e1, e2⟩
      have k1 := hk _ (.inl ⟨e, he⟩) rfl
      have k2 := (Finset.mem_product.1 (hφe (.inl ⟨e, he⟩))).1
      simp only [ends, Sum.elim_inl, Finset.mem_insert, Finset.mem_singleton] at k2
      by_cases h7 : (φ (.inl ⟨e, he⟩)).1 = c (s e)
      · apply k1; simp only [val, Sum.elim_inl, h7, ite_true]; linear_combination e1
      · have h8 := k2.resolve_left h7
        apply k1; simp only [val, Sum.elim_inl, h7, ite_false]; rw [h8]; linear_combination e2
    · rintro ⟨e1, e2⟩
      have k1 := hk _ (.inr x) rfl
      have k2 := (Finset.mem_product.1 (hφe (.inr x))).1
      simp only [ends, Sum.elim_inr, Finset.mem_insert, Finset.mem_singleton] at k2
      by_cases h7 : (φ (.inr x)).1 = c (p x)
      · apply k1; simp only [val, Sum.elim_inr, h7, ite_true]; linear_combination e1
      · have h8 := k2.resolve_left h7
        apply k1; simp only [val, Sum.elim_inr, h7, ite_false]; rw [h8]; linear_combination e2

end TwoCycles
