import ThreeExtraEnds.Lists
import ThreeExtraEnds.Narrow

/-!
# Main theorems

`oneRay` (`Lists.lean`): math-model 041g, no hypothesis.  `twoRays_of`, `threeEnds_of`, `textForm_of`: math-model 041f and both together, from
three hypotheses on the parts of a minimal list: `SameNines`, `SameSingles`, `SoleBoundary`.  In all three `h` and `g` lie in the SAME part;
two different parts (`Loose.apart`, `Loose.split_fives`) and a base outside all parts (`Min.S_empty`) are excluded without hypothesis.
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree TwoExtraEnds
open scoped InnerProductSpace

namespace ThreeExtraEnds
variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-! ### What is left open of math-model 041f

A minimal list with the two extra pairs splits into parts `P` (`Min.loose`); `h` is inside the part `F`, `g` inside the part `J`.  Each
definition says that lists of one kind do not exist; `singles` = the number of parts beside the named ones, all of them single bases. -/

/-- No minimal list whose parts satisfy `R`. -/
def No (R : ∀ {V : Type}, Finset (Finset (Finset V)) → Finset (Finset V) → Finset (Finset V) → V → V → Prop) : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (h g p q : V) (P : Finset (Finset (Finset V))) (F J : Finset (Finset V)), IsRays x →
    (∀ t ∈ T, IsBase x t) → Loose (orthGraph x) T h g p q P F J → R P F J p q → False

/-- `h`, `g` in the same part `F` of nine bases, which also has `p` and `q` as boundary rays; another part of nine bases, nothing else. -/
def SameNines : Prop := No fun P F J p q => F = J ∧ ∃ K ∈ P.erase F, F.card = 9 ∧ K.card = 9 ∧ ((P.erase F).erase K).card = 0 ∧ p ∈ bd F ∧ q ∈ bd F

/-- `h`, `g` in the same part, of at least seven bases and with at least two boundary rays; four or five single bases, nothing else; `p` and `q`
are rays of single bases. -/
def SameSingles : Prop := No fun P F J p q => F = J ∧ (∀ D ∈ P.erase F, D.card = 1) ∧ 4 ≤ (P.erase F).card ∧ (P.erase F).card ≤ 5 ∧ 7 ≤ F.card ∧
  2 ≤ (bd F).card ∧ (∃ D ∈ P.erase F, p ∈ bd D) ∧ ∃ D ∈ P.erase F, q ∈ bd D

/-- `h`, `g` in the same part, which has only one boundary ray; at least three single bases and nothing else, or `p = q` is this ray. -/
def SoleBoundary : Prop := No fun P F J p q => F = J ∧ (bd F).card = 1 ∧ (((∀ D ∈ P.erase F, D.card = 1) ∧ 3 ≤ (P.erase F).card) ∨ (p = q ∧ p ∈ bd F))

/-- **What math-model 037b says of a list of bases**: a ray that is 1 in every colouring needs at least 23 rays.  (`ForcedOne.OneNeeds 23` is the
statement for all bases of the rays; that library proves it from three program results.) -/
def ForcedNeeds23 : Prop := ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), IsRays x → (∀ t ∈ T, IsBase x t) →
  ∀ u : V, (∀ c : Set V, Ind (orthGraph x) c → (∀ A ∈ T, ∃ v ∈ A, v ∈ c) → u ∈ c) → 23 ≤ (Partial.raysOf T).card

/-- `h`, `g` in the same part, which has at least 23 rays and only one boundary ray, `p = q` is this ray; at most two other parts. -/
def SoleRay : Prop := No fun P F J p q => F = J ∧ (bd F).card = 1 ∧ p = q ∧ p ∈ bd F ∧ 23 ≤ rho F ∧ (P.erase F).card ≤ 2

/-- **`SoleBoundary`** from 037b and the case `p = q`. -/
theorem soleBoundary_of (H : ForcedNeeds23) (H' : SoleRay) : SoleBoundary := fun {V} x T h g p q P F J hx hT L ⟨e, hb, hc⟩ => by
  subst e
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hb
  have h23 : 23 ≤ rho F := H x F hx (fun t ht => hT t (Two.subD L.strict L.hF ht)) u fun c hc hm => by
    obtain ⟨v, v1, v2⟩ := L.two.bd_of L.strict L.hF hc hm
    have := mem_bd.2 v1
    rw [hu, Finset.mem_singleton] at this
    exact this ▸ v2
  have r := L.rays
  have e1 := Finset.add_sum_erase _ rho L.hF
  have e6 := Finset.card_nsmul_le_sum (P.erase F) rho 3 fun D hD => by have := L.table (Finset.mem_of_mem_erase hD); omega
  rw [smul_eq_mul] at e6
  change _ ≤ ∑ x ∈ P.erase F, rho x at e6
  rcases hc with ⟨-, h3⟩ | ⟨a, b⟩
  · omega
  · exact H' x T h g p q P F F hx hT L ⟨rfl, hb, a, b, h23, by omega⟩

/-- **No minimal list**, from the three open kinds. -/
theorem no_min (H3 : SameNines) (H4 : SameSingles) (H5 : SoleBoundary) {V : Type} (x : V → E)
    (T : Finset (Finset V)) (h g p q : V) (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (E : Min (orthGraph x) T h g p q) : False := by
  obtain ⟨P, F, J, L⟩ := E.loose
  by_cases n : F = J
  · subst n
    by_cases hs : ∀ D ∈ P.erase F, D.card = 1
    · rcases L.same_single hs with ⟨a, b⟩ | ⟨a, b⟩
      · obtain ⟨c, d, e, f⟩ := L.same_more hs a b
        exact H4 x T h g p q P F F hx hT L ⟨rfl, hs, a, d, c, b, e, f⟩
      · exact H5 x T h g p q P F F hx hT L ⟨rfl, a, b.imp (fun b => ⟨hs, b⟩) id⟩
    · push Not at hs
      obtain ⟨K, hK, hK1⟩ := hs
      obtain ⟨hs, ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c, -⟩⟩ := L.same_other hK hK1
      · exact L.same_fives hK ⟨a, L.bd5 L.hF a⟩ ⟨b, L.bd5 (Finset.mem_of_mem_erase hK) b⟩ hs c
      · obtain ⟨d, e⟩ := L.same_two hK b hs (Or.inl ⟨a, c⟩)
        exact H5 x T h g p q P F F hx hT L ⟨rfl, d, Or.inr e⟩
      · obtain ⟨d, e⟩ := L.same_two hK b hs (Or.inr ⟨a, c⟩)
        exact H5 x T h g p q P F F hx hT L ⟨rfl, d, Or.inr e⟩
      · exact H3 x T h g p q P F F hx hT L ⟨rfl, K, hK, a, b, c, L.same_nines hK a b c⟩
      · exact H5 x T h g p q P F F hx hT L ⟨rfl, a, Or.inr ⟨b, c⟩⟩
  · obtain ⟨a, b, c, d⟩ := L.apart n
    exact L.split_fives n ⟨a, L.bd5 L.hF a⟩ ⟨b, L.bd5 L.hJ b⟩ d c

/-- **Math-model 041f**, from the three open kinds of lists. -/
theorem twoRays_of (H3 : SameNines) (H4 : SameSingles) (H5 : SoleBoundary) : TwoRays := fun {V} x T hx hT hn hu h g p q hhg hp hq => by
  by_contra! hcon
  have hends : ∀ v w, IsEnd x T v w → (v, w) = (h, p) ∨ (v, w) = (g, q) := fun v w e => by
    by_cases a : (v, w) = (h, p)
    · exact Or.inl a
    · exact Or.inr (hcon v w e a)
  obtain ⟨v, w, v', w', n, e, e'⟩ := twoEnds x T hx hT hn hu
  obtain ⟨e1, e2⟩ : IsEnd x T h p ∧ IsEnd x T g q := by
    rcases hends _ _ e with a | a <;> rcases hends _ _ e' with b | b
    · exact absurd (a.trans b.symm) n
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj a
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj b
      exact ⟨e, e'⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj a
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj b
      exact ⟨e', e⟩
    · exact absurd (a.trans b.symm) n
  have E := two_of hx hT hn hends e1 e2 hp hq
  -- minimal lists inside `T` are again lists of bases
  have key : ∀ n, ∀ T' : Finset (Finset V), T' ⊆ T → T'.card = n → Colourable (orthGraph x) T' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T' hs hc
      by_contra hbad
      exact no_min H3 H4 H5 x T' h g p q hx (fun t ht => hT t (hs ht)) ⟨E.mono hs, hbad, fun T₀ h0 =>
        ih _ (hc ▸ Finset.card_lt_card h0) T₀ (h0.1.trans hs) rfl⟩
  exact not_colourable hu (key _ T subset_rfl rfl)

/-- **041f and 041g together.** -/
theorem threeEnds_of (H : TwoRays) : ThreeEnds := fun {V} x T hx hT hn hu => by
  by_contra! hcon
  obtain ⟨h3, hpair⟩ := hcon
  obtain ⟨v, w, v', w', n, e, e'⟩ := twoEnds x T hx hT hn hu
  have hends : ∀ a b, IsEnd x T a b → (a, b) = (v, w) ∨ (a, b) = (v', w') := fun a b i => by
    by_contra! hc
    exact h3 (v, w) (v', w') (a, b) n hc.1.symm hc.2.symm e e' i
  have two := flat_of hx hT hends
  by_cases hv : v = v'
  · subst hv
    obtain ⟨a, b, i, k1, k2⟩ := oneRay x T hx hT hn hu v w w'
    rcases hends a b i with k | k
    · exact k1 k
    · exact k2 k
  -- a shared far ray makes the pair
  have pair : ∀ {v w v' w' : V}, v ≠ v' → IsEnd x T v w → IsEnd x T v' w' → (∀ a b, IsEnd x T a b → (a, b) = (v, w) ∨ (a, b) = (v', w')) →
      ¬Shared T w := fun {v w v' w'} hv e e' hends hs => by
    have i := end_symm two e hs
    have j : (w, v) = (v', w') := (hends _ _ i).resolve_left fun k => (end_adj e).1 (Prod.mk.inj k).1.symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj j
    have sv : Shared T v := by obtain ⟨A, hA, B, hB, m, a, b, -⟩ := e; exact ⟨A, hA, B, hB, m, a, b⟩
    obtain ⟨a, b, hab⟩ := hpair v w hv sv hs
    rcases hab with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · rcases hends a b k1 with k | k
      · exact k2.1 (Prod.mk.inj k).1 (Prod.mk.inj k).2
      · exact k2.2 (Prod.mk.inj k).1 (Prod.mk.inj k).2
    · rcases k2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact k1 e
      · exact k1 e'
  obtain ⟨a, b, i, k1, k2⟩ := H x T hx hT hn hu v v' w w' hv (pair hv e e' hends)
    (pair (Ne.symm hv) e' e fun a b i => (hends a b i).symm)
  rcases hends a b i with k | k
  · exact k1 k
  · exact k2 k

/-- **In the words of the text.** -/
theorem textForm_of (H : ThreeEnds) : TextForm := fun {V} _ x T hx hT hn hf hu => by
  refine (H x T hx hT ((Finset.card_le_univ _).trans hn) hu).imp_left ?_
  rintro ⟨e₁, e₂, e₃, n1, n2, n3, i1, i2, i3⟩
  unfold extra
  rw [← Finset.card_sigma]
  have key : ∀ e : V × V, IsEnd x T e.1 e.2 → (⟨e.1, e.2⟩ : Σ _ : V, V) ∈ (Finset.univ.filter fun v => 2 ≤ (OneException.marked T v).card).sigma
      fun v => Finset.univ.filter fun w => w ≠ v ∧ ⟪x v, x w⟫_ℝ = 0 ∧ ∀ A ∈ T, v ∈ A → w ∉ A := by
    rintro ⟨v, w⟩ ⟨A, hA, B, hB, n, h1, h2, -, h3, h4, h5⟩
    have hAB : ({A, B} : Finset (Finset V)) ⊆ OneException.marked T v := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact OneException.mem_marked.2 ⟨hA, h1⟩
      · exact OneException.mem_marked.2 ⟨hB, h2⟩
    have hc : ({A, B} : Finset (Finset V)).card = 2 := Finset.card_pair n
    have eq := Finset.eq_of_subset_of_card_le hAB (by rw [hc]; exact hf v)
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rw [← eq, hc], fun e => h4 (e ▸ h1), h3, fun X hX hvX => ?_⟩
    have : X ∈ OneException.marked T v := OneException.mem_marked.2 ⟨hX, hvX⟩
    rw [← eq] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  have inj : ∀ {e e' : V × V}, (⟨e.1, e.2⟩ : Σ _ : V, V) = ⟨e'.1, e'.2⟩ → e = e' := fun {e e'} h => by
    obtain ⟨a, b⟩ := e; obtain ⟨a', b'⟩ := e'; cases h; rfl
  exact Finset.two_lt_card_iff.2 ⟨_, _, _, key e₁ i1, key e₂ i2, key e₃ i3, fun h => n1 (inj h), fun h => n2 (inj h), fun h => n3 (inj h)⟩

end ThreeExtraEnds
