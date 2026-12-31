import OrdinaryInteriors.Statement
import FlatTwelve.Main

/-!
# Which ordinary rays avoid an entirely ordinary basis (math-model 056av): the theorems

* `reduce`: passing to a ray-critical subset (section 1, first paragraph): every base stays;
* `form_of`: the hand part of sections 1 and 2: a base of three ordinary rays in a ray-critical system gives a form;
* `Rules.numbers`: the counts of section 1;
* `one`, `three`: **the theorem**.
Hypotheses that are not proved in Lean: `Searches` (the thirteen rows of the table) and `Earlier` (056x, 047f, 057zh).
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult FourteenInterior
open TwelveInterior hiding pos
open SevenApart30
open TwoThreefold
open CommonMate hiding excess
open TwoHighStars (Interiors)
open ThreeWings (axes_bound sides_add_free sum_mul)
open SixUntouched (sub lift lift_bases mem_lift forall_lift exists_lift part_rays)

namespace OrdinaryInteriors

open Place

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-! ### 1. The ray-critical subset -/

/-- **Section 1, first paragraph.**  A ray-critical subset `S` of a flat system: it has exactly twelve bases, and every ray of `P` is in as many bases as before; every base of the
system lies in `P`. -/
theorem reduce (T : TwelveThroughThirty.TwelveBases) (h : FlatSystem x) : ∃ P : V → Prop, Twelve (fun v : {v // P v} => x v) ∧
    (∀ v : {v // P v}, mul (orthGraph fun v : {v // P v} => x v) v = mul 𝔾 v) ∧ ∀ t ∈ bases 𝔾, ∀ v ∈ t, P v := by
  obtain ⟨S, hS⟩ := TwoRings.exists_critical_sub h.ks
  obtain ⟨P, hS⟩ : ∃ P : V → Prop, OneCut.RayCritical fun v : {v // P v} => x v := ⟨fun v => v ∈ S, by convert hS⟩
  have e := (part_rays (x := x) ⟨h.ks.ne_zero, h.ks.not_parallel⟩ P).2
  have c : Fintype.card {v // P v} ≤ 30 := (Fintype.card_subtype_le _).trans h.order
  have h12 := T _ hS.ks c
  have im : (bases (orthGraph fun v : {v // P v} => x v)).map (Finset.mapEmbedding (Function.Embedding.subtype _)).toEmbedding = bases 𝔾 := by
    refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
      rw [e] at hs
      exact lift_bases.1 hs
    · rw [Finset.card_map, h.twelve]; exact h12
  refine ⟨P, ⟨hS.ks, hS.needed, c, ?_⟩, fun v => ?_, fun t ht v hv => ?_⟩
  · rw [← h.twelve, ← im, Finset.card_map]
  · unfold mul SixResidual.times
    rw [← im, Finset.filter_map, Finset.card_map]
    congr 1; ext t
    simp only [Finset.mem_filter, Function.comp]
    refine and_congr_right fun _ => ?_
    exact ⟨fun k => mem_lift.2 ⟨v.2, k⟩, fun k => (mem_lift.1 k).2⟩
  · rw [← im] at ht
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 ht
    exact (mem_lift.1 hv).1

/-! ### 2. From a base to a form -/

/-- A base as an orthonormal frame. -/
theorem frame_of (h : IsKS x) {t : Finset V} (ht : t ∈ bases 𝔾) : ∃ (p : Fin 3 → V) (e : Fin 3 → E), Orthonormal ℝ e ∧ (∀ i, OnLine x (e i) (p i)) ∧
    t = Finset.univ.image p := by
  obtain ⟨a, b, c, ab, ac, bc, te⟩ := Finset.card_eq_three.1 (mem_bases.1 ht).2
  have adj := (mem_bases.1 ht).1
  have oab := adj a (by simp [te]) b (by simp [te]) ab
  have oac := adj a (by simp [te]) c (by simp [te]) ac
  have obc := adj b (by simp [te]) c (by simp [te]) bc
  let p : Fin 3 → V := ![a, b, c]
  have h0 : ∀ i, x (p i) ≠ 0 := fun i => h.ne_zero _
  have ho : ∀ i j, i ≠ j → ⟪x (p i), x (p j)⟫_ℝ = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact oab.2
      | exact oac.2
      | exact obc.2
      | exact oab.symm.2
      | exact oac.symm.2
      | exact obc.symm.2
  refine ⟨p, _, unit_orthonormal h0 ho, fun i => (unit_onLine h0).2 ⟨1, (one_smul _ _).symm⟩, ?_⟩
  rw [te]; ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Finset.mem_insert, Finset.mem_singleton, p]
  simp [eq_comm]

theorem mem_outside {G : SimpleGraph V} {t : Finset V} {v : V} : v ∈ outside G t ↔ mul G v = 2 ∧ ∀ u ∈ t, ¬G.Adj u v := by simp [outside]

/-- The ordinary interiors of a frame are the ordinary rays nonorthogonal to its three rays; any graph. -/
theorem repeated_eq {G : SimpleGraph V} {place : V → Place} {p : Fin 3 → V} {l : Fin 3 → V → ℝ} (P : Placed G place p l) :
    (Finset.univ.filter fun v => mul G v = 2 ∧ ∃ q, place v = inner q) = outside G (Finset.univ.image p) := by
  ext v
  simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, forall_exists_index, forall_apply_eq_imp_iff]
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨q, hq⟩ i a
    rcases (P.axis_adj i v).1 a with ⟨j, -, rfl⟩ | ⟨s, hs⟩
    · rw [(P.axis_iff j _).2 rfl] at hq; cases hq
    · rw [hs] at hq; cases hq
  · rcases e : place v with j | ⟨j, s⟩ | q
    · have := (P.axis_iff j v).1 e
      subst this
      exact absurd (P.axes_adj ((by decide : ∀ j : Fin 3, j + 1 ≠ j) j)) (h (j + 1))
    · exact absurd ((P.axis_adj j v).2 (Or.inr ⟨s, e⟩)) (h j)
    · exact ⟨q, rfl⟩

/-- **The hand part of sections 1 and 2**: a base of three ordinary rays in a ray-critical system in which every ray is in at most two bases gives a form; `k` is
the number of ordinary rays nonorthogonal to the base. -/
theorem form_of (I : Interiors 15) (L : SixUntouched.LoadBound) (S : Twelve x) (flat : ∀ v, mul 𝔾 v ≤ 2) {t : Finset V} (ht : t ∈ bases 𝔾)
    (two : ∀ v ∈ t, mul 𝔾 v = 2) :
    ∃ (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), Form 𝔾 place p l (Fintype.card V) (outside 𝔾 t).card := by
  obtain ⟨p, e, he, hp, rfl⟩ := frame_of S.ks ht
  have hx := ks_rays S.ks
  have P := placed_of hx he hp
  have T := S.twelve
  have L := fun v => L x S.ks S.order v
  rw [T] at L
  have f6 : ∀ v, 6 ≤ (free 𝔾 v).card := fun v => by
    have := SixUntouched.free_card_eq ⟨S.ks.ne_zero, S.ks.not_parallel⟩ v
    have := L v
    omega
  refine ⟨placeOf x e, p, logOf x e, ⟨P, rfl, T, fun i => two _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), fun v => ⟨S.one_le v, flat v⟩, by rw [repeated_eq P],
    fun t ht => ?_, f6, fun i => groups_of hx he hp S.ks i ((Nat.le_succ 5).trans (f6 _)),
    fun i a b s s' ha hb hab q q' => ThreeWings.spread S.ks he hp i ha hb hab q q', axes_bound S.ks he hp,
    fun v hv => ?_, fun v hv hz => TwoHighStars.ordinary_extra S.ks S.critical (S.one_le v) hz,
    fun v => by have := L v; omega, fun v w a => ?_, fun t ht => ?_⟩, unc S.ks⟩
  · have := TwoHighStars.degree_bound I S.ks S.order ht; omega
  · obtain ⟨w, h1, h2⟩ := private_extra S.critical S.ks hv
    exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩
  · have := pair_load_bound S.ks a.1 a.2
    rw [T] at this; omega
  · have := TwoHighStars.rule_B S.ks ht
    rw [T] at this; omega

/-! ### 3. The counts of section 1 -/

section
variable {G : SimpleGraph V} {place : V → Place} {p : Fin 3 → V} {l : Fin 3 → V → ℝ} {N k : ℕ}

/-- **The numbers of the text**: `k(pᵢ) = 2 + sᵢ`, `0 ≤ sᵢ ≤ 2`, eight bases remain: `g = 8 - s` interior triples and `s = ∑ sᵢ` sides; `36 - N` rays are ordinary;
`n = 24 - s - k`, `N = 9 + a + n`, `k = 33 - N - (s - a)`, `k ≥ 27 - N`.  Here `sᵢ` is the number of sides of label `i`, `g` = `triples`, `a` = `numUnpaired`,
`n` = `numInner`, and `k` is the `p` of the text. -/
theorem Rules.numbers (F : Rules G place p l N k) :
    (∀ i, load G (p i) = 2 + (sides G place p i).card) ∧ (∀ i, (sides G place p i).card ≤ 2) ∧
    (triples G place).card + ∑ i, (sides G place p i).card = 8 ∧ (Finset.univ.filter fun v => mul G v = 2).card + N = 36 ∧
    numInner place + ∑ i, (sides G place p i).card + k = 24 ∧ N = 9 + numUnpaired G place + numInner place ∧
    k + N + ∑ i, (sides G place p i).card = 33 + numUnpaired G place ∧ 27 ≤ N + k := by
  have P := F.placed
  rw [← F.order]
  have c1 := P.card_rays
  have c2 := P.rest_card
  have c3 := P.rest_split
  have c4 := P.occurrences
  simp only [F.frame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at c1 c2
  rw [F.twelve] at c2
  have K : ∀ i, load G (p i) = 2 + (sides G place p i).card := fun i => by
    have a := touched_card P.sq (p i)
    have b := free_add_touched (G := G) (p i)
    have c := sides_add_free P i
    rw [F.twelve] at b; rw [F.frame i] at a; omega
  have s2 : ∀ i, (sides G place p i).card ≤ 2 := fun i => by
    have a := F.load_one (p i)
    rw [F.frame i, K i] at a; omega
  have ex : excess G place = k := by
    rw [← F.repeated]
    unfold excess
    rw [Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have := F.others v
    by_cases h : ∃ q, place v = inner q
    · simp only [h, and_true, ite_true]
      split_ifs <;> omega
    · simp [h]
  have c5 : ∑ v with ∃ q, place v = inner q, mul G v = excess G place + numInner place := by
    unfold excess numInner
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => (Nat.sub_add_cancel (F.others v).1).symm
  have ord : (Finset.univ.filter fun v => mul G v = 2).card + Fintype.card V = 36 := by
    have a := sum_mul G
    have b : ∑ v, mul G v = Fintype.card V + (Finset.univ.filter fun v => mul G v = 2).card := by
      rw [Finset.card_filter, ← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have := F.others v
      split_ifs <;> omega
    rw [F.twelve] at a; omega
  have a0 := s2 0; have a1 := s2 1; have a2 := s2 2
  rw [Fin.sum_univ_three] at *
  exact ⟨K, s2, by omega, ord, by omega, by omega, by omega, by omega⟩

end

/-! ### 4. The theorem -/

/-- A base of three ordinary rays, in the ray-critical subset: a form with at most as many ordinary interiors and at most as many rays. -/
theorem form_sub (A : Earlier) (h : FlatSystem x) {t : Finset V} (ht : t ∈ bases 𝔾) (two : ∀ v ∈ t, mul 𝔾 v = 2) :
    ∃ N k, N ≤ Fintype.card V ∧ k ≤ (outside 𝔾 t).card ∧ ¬NoForm N k ∧ 27 ≤ N + k := by
  obtain ⟨P, h1, h2, h3⟩ := reduce A.twelve h
  have e := (part_rays (x := x) ⟨h.ks.ne_zero, h.ks.not_parallel⟩ P).2
  obtain ⟨s, rfl⟩ := exists_lift (h3 t ht)
  have hs : s ∈ bases (orthGraph fun v : {v // P v} => x v) := by rw [e]; exact lift_bases.2 ht
  obtain ⟨place, p, l, F⟩ := form_of A.interiors A.six h1 (fun v => (h2 v).trans_le (h.flat v)) hs fun v hv => (h2 v).trans (two v (mem_lift.2 ⟨v.2, hv⟩))
  refine ⟨_, _, Fintype.card_subtype_le _, ?_, fun n => n _ _ _ _ F, F.rules.numbers.2.2.2.2.2.2.2⟩
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  refine Finset.card_le_card fun v hv => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
  obtain ⟨m2, n⟩ := mem_outside.1 hw
  refine mem_outside.2 ⟨(h2 w).symm.trans m2, forall_lift.2 fun u hu a => n u hu ?_⟩
  rw [e]; exact a

/-- **The theorem of 056av, first part.** -/
theorem one (Q : Searches) (A : Earlier) : One := by
  intro V _ x h t ht two
  obtain ⟨N, k, h1, h2, h3, h4⟩ := form_sub A h ht two
  have := h.order
  by_contra n
  obtain rfl : k = 0 := by omega
  have : N = 27 ∨ N = 28 ∨ N = 29 ∨ N = 30 := by omega
  rcases this with rfl | rfl | rfl | rfl
  exacts [h3 Q.s27, h3 Q.s28, h3 Q.s29, h3 Q.s30]

/-- **The theorem of 056av, second part.** -/
theorem three (Q : Searches) (A : Earlier) : Three := by
  intro V _ x h h29 t ht two
  have := one Q A x h t ht two
  obtain ⟨N, k, h1, h2, h3, h4⟩ := form_sub A h ht two
  by_contra n
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · have : N = 27 ∨ N = 28 ∨ N = 29 := by omega
    rcases this with rfl | rfl | rfl
    exacts [h3 Q.s27, h3 Q.s28, h3 Q.s29]
  · have : N = 26 ∨ N = 27 ∨ N = 28 ∨ N = 29 := by omega
    rcases this with rfl | rfl | rfl | rfl
    exacts [h3 Q.t26, h3 Q.t27, h3 Q.t28, h3 Q.t29]
  · have : N = 25 ∨ N = 26 ∨ N = 27 ∨ N = 28 ∨ N = 29 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    exacts [h3 Q.u25, h3 Q.u26, h3 Q.u27, h3 Q.u28, h3 Q.u29]

/-- **At 29 rays with 056ag**: in a ray-critical uncolourable family of 29 rays with exactly twelve bases (it is flat by 056ag) every base of three ordinary rays has at least three
ordinary rays nonorthogonal to all three. -/
theorem three_29 (Q : Searches) (A : Earlier) (F : FlatTwelve.Flat) (h : Twelve x) (h29 : Fintype.card V = 29) {t : Finset V} (ht : t ∈ bases 𝔾)
    (h2 : ∀ v ∈ t, mul 𝔾 v = 2) : 3 ≤ (outside 𝔾 t).card :=
  three Q A x ⟨h.ks, h.order, h.twelve, fun v => by rcases (F x h h29).1 v with k | k <;> omega⟩ h29.le t ht h2

end OrdinaryInteriors
