import LooseFull.Family

/-!
# The choice of a base on the cycles (094 §2)
-/

open Classical Finset TriangleRules
open TwoThreefold (bases mul Together)
open CommonMate (Extra extraDeg)
open OneCut (RayCritical)
namespace LooseFull

variable {V : Type} [Fintype V]

section
variable {G : SimpleGraph V}

/-- **Two disjoint bases have at most one right angle between them.** -/
theorem one_pair (hG : Thin G) {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) (hd : Disjoint s t)
    {a b p q : V} (ha : a ∈ s) (hb : b ∈ s) (hp : p ∈ t) (hq : q ∈ t) (ap : G.Adj a p) (bq : G.Adj b q) :
    a = b ∧ p = q := by
  have no : ∀ {u : V}, u ∈ s → u ∈ t → False := fun h1 h2 => disjoint_left.1 hd h1 h2
  by_cases hab : a = b
  · subst hab
    refine ⟨rfl, ?_⟩
    by_contra hpq
    exact no ha (mem_of_two hG ht hp hq hpq ap.symm bq.symm)
  · exfalso
    by_cases hpq : p = q
    · subst hpq; exact no (mem_of_two hG hs ha hb hab ap bq) hp
    · have hbp : b ≠ p := fun h => no hb (h ▸ hp)
      have := hG b p a q hbp (base_adj hs hb ha (Ne.symm hab)) bq ap.symm (base_adj ht hp hq hpq)
      exact no ha (this ▸ hq)

/-- A base through an outside ray at a right angle to `q ∈ F` avoids `F`, if it does not contain `q`. -/
theorem avoid_of (hG : Thin G) {F t : Finset V} (hF : F ∈ bases G) (ht : t ∈ bases G) {q p : V} (hq : q ∈ F)
    (hp : p ∈ t) (hpF : p ∉ F) (qp : G.Adj q p) (hqt : q ∉ t) : Disjoint t F := by
  rw [disjoint_left]
  intro r rt rF
  have hqr : q ≠ r := fun h => hqt (h ▸ rt)
  have hrp : r ≠ p := fun h => hpF (h ▸ rF)
  exact hpF (mem_of_two hG hF hq rF hqr qp (base_adj ht rt hp hrp))

/-- **The sides of `F`** (094 §2): every extra neighbour of a ray of `F` gives one, and every ray of `F`
whose other base has a second ray in two bases gives one more. -/
theorem sides_ge (hG : Thin G) (h12 : ∀ v, mul G v = 1 ∨ mul G v = 2) {F : Finset V} (hF : F ∈ bases G)
    (h2 : ∀ t ∈ bases G, ∀ v ∈ t, mul G v = 2 → ∃ u ∈ t, u ≠ v ∧ mul G u = 2) :
    ∑ q ∈ F, (extraDeg G q + if mul G q = 2 then 1 else 0) ≤ (sides G F).card := by
  let P : Finset (V × V) := (F ×ˢ univ).filter fun z => z.2 ∉ F ∧ G.Adj z.1 z.2 ∧
    ∃ t ∈ bases G, z.2 ∈ t ∧ Disjoint t F
  have h1 : P.card ≤ (sides G F).card := by
    have ex : ∀ z ∈ P, ∃ t ∈ bases G, z.2 ∈ t ∧ Disjoint t F := fun z hz => (mem_filter.1 hz).2.2.2
    choose! f f1 f2 f3 using ex
    refine card_le_card_of_injOn f ?_ ?_
    · intro z hz
      rw [mem_coe] at hz
      have hz' := mem_filter.1 hz
      exact mem_coe.2 (mem_filter.2 ⟨f1 z hz, f3 z hz, z.1, (mem_product.1 hz'.1).1, z.2, f2 z hz, hz'.2.2.1⟩)
    · intro z hz w hw e
      rw [mem_coe] at hz hw
      have hz' := mem_filter.1 hz
      have hw' := mem_filter.1 hw
      have b2 := f2 w hw
      rw [← e] at b2
      have := one_pair hG hF (f1 z hz) (f3 z hz).symm (mem_product.1 hz'.1).1 (mem_product.1 hw'.1).1 (f2 z hz) b2
        hz'.2.2.1 hw'.2.2.1
      exact Prod.ext this.1 this.2
  refine le_trans ?_ h1
  have h3 : P.card = ∑ q ∈ F, (P.filter fun z => z.1 = q).card :=
    card_eq_sum_card_fiberwise fun z hz => (mem_product.1 (mem_filter.1 hz).1).1
  rw [h3]
  refine sum_le_sum fun q hq => ?_
  have cov : ∀ p, ∃ t ∈ bases G, p ∈ t := fun p => by
    have : 0 < mul G p := by have := h12 p; omega
    rw [mul_eq] at this
    obtain ⟨t, ht⟩ := card_pos.1 this
    exact ⟨t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
  have hE : ∀ p, Extra G q p → (q, p) ∈ P := by
    intro p hp
    obtain ⟨t, ht, pt⟩ := cov p
    have hpF : p ∉ F := fun h => hp.2 ⟨F, hF, hq, h⟩
    exact mem_filter.2 ⟨mem_product.2 ⟨hq, mem_univ _⟩, hpF, hp.1, t, ht, pt,
      avoid_of hG hF ht hq pt hpF hp.1 fun h => hp.2 ⟨t, ht, h, pt⟩⟩
  let N : Finset V := univ.filter fun y => Extra G q y
  have sub : ∀ M : Finset V, (∀ p ∈ M, (q, p) ∈ P) → M.card ≤ (P.filter fun z => z.1 = q).card := by
    intro M hM
    refine card_le_card_of_injOn (fun p => (q, p)) ?_ fun a _ b _ e => congrArg Prod.snd e
    intro p hp
    exact mem_coe.2 (mem_filter.2 ⟨hM p hp, rfl⟩)
  by_cases hm : mul G q = 2
  · rw [ite_eq_left hm]
    obtain ⟨s, hs, qs, sF, -⟩ := other hm hF hq
    obtain ⟨u, us, uq, hu⟩ := h2 s hs q qs hm
    obtain ⟨t, ht, ut, ts, -⟩ := other hu hs us
    have huF : u ∉ F := fun h => sF (base_eq hG hs hF uq us qs h hq)
    have qu : G.Adj q u := base_adj hs qs us uq.symm
    have hqt : q ∉ t := fun h => ts (base_eq hG ht hs uq ut h us qs)
    have hnu : u ∉ N := fun h => (mem_filter.1 h).2.2 ⟨s, hs, qs, us⟩
    have := sub (insert u N) fun p hp => by
      rcases mem_insert.1 hp with rfl | hp
      · exact mem_filter.2 ⟨mem_product.2 ⟨hq, mem_univ _⟩, huF, qu, t, ht, ut, avoid_of hG hF ht hq ut huF qu hqt⟩
      · exact hE p (mem_filter.1 hp).2
    rw [card_insert_of_notMem hnu] at this
    exact this
  · rw [ite_eq_right hm]
    exact sub N fun p hp => hE p (mem_filter.1 hp).2

/-- **`Σ k = 4 + s`** (094 §2), for a base with just two rays in two bases. -/
theorem sum_kk (hG : Thin G) (h12 : ∀ v, mul G v = 1 ∨ mul G v = 2) {B : Finset V} (hB : B ∈ bases G)
    (hd : (B.filter fun v => mul G v = 2).card = 2) : ∑ v ∈ B, kk G v = 4 + (sides G B).card := by
  let c : Finset V → ℕ := fun t => (B.filter fun v => v ∉ t ∧ ∃ h ∈ t, G.Adj v h).card
  have e1 : ∑ v ∈ B, kk G v = ∑ t ∈ bases G, c t := by
    simp only [kk, c, card_filter]; exact sum_comm
  let M := (bases G).filter fun t => t ≠ B ∧ ¬Disjoint t B
  have cB : c B = 0 := by
    simp only [c, card_eq_zero, filter_eq_empty_iff]; exact fun v hv h => h.1 hv
  have cM : ∀ t ∈ M, c t = 2 := by
    intro t ht
    obtain ⟨ht, hne, hnd⟩ := mem_filter.1 ht
    obtain ⟨y, yt, yB⟩ := not_disjoint_iff.1 hnd
    have : (B.filter fun v => v ∉ t ∧ ∃ h ∈ t, G.Adj v h) = B.erase y := by
      ext v; rw [mem_filter, mem_erase]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨fun e => h2 (e ▸ yt), h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun h => hne (base_eq hG ht hB h1 h yt h2 yB), y, yt, base_adj hB h2 yB h1⟩
    simp only [c]; rw [this, card_erase_of_mem yB, base_card hB]
  have cS : ∀ t ∈ sides G B, c t = 1 := by
    intro t ht
    obtain ⟨ht, hdis, q, hq, p, hp, qp⟩ := mem_filter.1 ht
    refine card_eq_one.2 ⟨q, ?_⟩
    ext v; rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨h1, -, h, hh, vh⟩; exact (one_pair hG hB ht hdis.symm h1 hq hh hp vh qp).1
    · rintro rfl; exact ⟨hq, fun h => disjoint_left.1 hdis h hq, p, hp, qp⟩
  have cR : ∀ t ∈ bases G, t ∉ M → t ∉ sides G B → c t = 0 := by
    intro t ht h1 h2
    by_cases e : t = B
    · rw [e]; exact cB
    have hdis : Disjoint t B := by
      by_contra h; exact h1 (mem_filter.2 ⟨ht, e, h⟩)
    simp only [c, card_eq_zero, filter_eq_empty_iff]
    rintro v hv ⟨-, h, hh, vh⟩
    exact h2 (mem_filter.2 ⟨ht, hdis, v, hv, h, hh, vh⟩)
  have hMS : Disjoint M (sides G B) := by
    rw [disjoint_left]; intro t h1 h2; exact (mem_filter.1 h1).2.2 (mem_filter.1 h2).2.1
  have e2 : ∑ t ∈ bases G, c t = ∑ t ∈ M ∪ sides G B, c t := by
    symm; refine sum_subset (union_subset (filter_subset _ _) (filter_subset _ _)) fun t ht h => ?_
    rw [mem_union, not_or] at h; exact cR t ht h.1 h.2
  have e3 : M.card = 2 := by
    have : (bg G).degree ⟨B, hB⟩ = 2 := (degree_eq hG h12 ⟨B, hB⟩).trans hd
    rw [← this, ← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine card_bij (fun t _ => t.1) ?_ (fun _ _ _ _ => Subtype.ext) ?_
    · intro t ht
      obtain ⟨h1, v, h2, h3⟩ := (SimpleGraph.mem_neighborFinset _ _ _).1 ht
      exact mem_filter.2 ⟨t.2, fun e => h1 (Subtype.ext e.symm), not_disjoint_iff.2 ⟨v, h3, h2⟩⟩
    · intro t ht
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
      obtain ⟨v, h4, h5⟩ := not_disjoint_iff.1 h3
      exact ⟨⟨t, h1⟩, (SimpleGraph.mem_neighborFinset _ _ _).2 ⟨fun e => h2 (congrArg Subtype.val e).symm, v, h5, h4⟩, rfl⟩
  rw [e1, e2, sum_union hMS, sum_congr rfl cM, sum_congr rfl cS, sum_const, sum_const, e3]
  simp

end

/-! ### The cost -/

/-- The arithmetic at the end of 094 §2. -/
theorem final_bound {M L J S : ℤ} (hM : 0 ≤ M) (h1 : 2 * M + L ≤ 20) (h2 : J ≤ M + L + 6)
    (hS : S ≤ 20 * 155524 + (535000 - 2 * 155524) * M + 155524 * L + (18 * 155524 + 26240 * (J - 18))) :
    S ≤ 9230312 := by nlinarith

variable {x : V → E}

/-- **There is a choice with at least five sides** (094 §2). -/
theorem five_sides (h : Flat x) (hc : RayCritical x) (C : Cost046f)
    (h02 : ∀ B, (bg (orthGraph x)).degree B = 0 ∨ (bg (orthGraph x)).degree B = 2)
    (h3 : numLoose (bg (orthGraph x)) = 3) :
    ∃ F, (bg (orthGraph x)).degree F = 2 ∧ 5 ≤ (sides (orthGraph x) F.1).card := by
  by_contra hno
  push Not at hno
  set G := orthGraph x with hGdef
  have hG : Thin G := h.thin
  have h12 := h.once_or_twice
  have two : ∀ t ∈ bases G, ∀ v ∈ t, mul G v = 2 → (t.filter fun v => mul G v = 2).card = 2 := by
    intro t ht v hv h2
    have a : (bg G).degree ⟨t, ht⟩ = (t.filter fun v => mul G v = 2).card := h.degree ⟨t, ht⟩
    have b := h02 ⟨t, ht⟩
    rw [a] at b
    have c : 0 < (t.filter fun v => mul G v = 2).card := card_pos.2 ⟨v, mem_filter.2 ⟨hv, h2⟩⟩
    omega
  have h2' : ∀ t ∈ bases G, ∀ v ∈ t, mul G v = 2 → ∃ u ∈ t, u ≠ v ∧ mul G u = 2 := by
    intro t ht v hv h2
    obtain ⟨u, hu, hne⟩ := exists_mem_ne (by rw [two t ht v hv h2]; norm_num) v
    exact ⟨u, (mem_filter.1 hu).1, hne, (mem_filter.1 hu).2⟩
  have priv : ∀ v, mul G v = 1 → 1 ≤ extraDeg G v := fun v hv => private_extra hc hv
  -- the bases of degree two, and the sum of their sides
  let D : Finset (Finset V) := (bases G).filter fun t => (t.filter fun v => mul G v = 2).card = 2
  let Z : Finset (Finset V) := (bases G).filter fun t => Loose G t
  have hZ : Z.card = 3 := by rw [← h3]; exact h.numLoose.symm
  have hDZ : ∀ t ∈ bases G, t ∈ Z ∨ t ∈ D := by
    intro t ht
    by_cases hl : Loose G t
    · exact Or.inl (mem_filter.2 ⟨ht, hl⟩)
    · right
      unfold Loose at hl; push Not at hl
      obtain ⟨v, hv, hne⟩ := hl
      exact mem_filter.2 ⟨ht, two t ht v hv ((h12 v).resolve_left hne)⟩
  have hdis : Disjoint Z D := by
    rw [disjoint_left]; intro t h1 h2
    have a := (mem_filter.1 h1).2
    have b := (mem_filter.1 h2).2
    obtain ⟨v, hv⟩ := card_pos.1 (by rw [b]; norm_num : 0 < (t.filter fun v => mul G v = 2).card)
    have := a v (mem_filter.1 hv).1
    have := (mem_filter.1 hv).2
    omega
  have hZD : Z ∪ D = bases G := by
    refine Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _)) fun t ht => mem_union.2 (hDZ t ht)
  have hD : D.card = 10 := by
    have := card_union_of_disjoint hdis
    rw [hZD, h.thirteen, hZ] at this; omega
  have sD : ∀ t ∈ D, ∑ q ∈ t, (extraDeg G q + if mul G q = 2 then 1 else 0) ≤ 4 := by
    intro t ht
    obtain ⟨ht, h2⟩ := mem_filter.1 ht
    have a := sides_ge hG h12 ht h2'
    have b := hno ⟨t, ht⟩ ((h.degree ⟨t, ht⟩).trans h2)
    simp only at b; omega
  have sD' : ∀ t ∈ D, ∑ q ∈ t, extraDeg G q ≤ 2 := by
    intro t ht
    have a := sD t ht
    rw [sum_add_distrib, ← card_filter, (mem_filter.1 ht).2] at a; omega
  -- at most one extra neighbour at a shared ray
  have le1 : ∀ v, mul G v = 2 → extraDeg G v ≤ 1 := by
    intro v hv
    obtain ⟨t, ht, hvt⟩ : ∃ t ∈ bases G, v ∈ t := by
      have : 0 < mul G v := by omega
      rw [mul_eq] at this
      obtain ⟨t, ht⟩ := card_pos.1 this
      exact ⟨t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
    have h2 := two t ht v hvt hv
    have hD := sD' t (mem_filter.2 ⟨ht, h2⟩)
    obtain ⟨z, hz, hz1⟩ : ∃ z ∈ t, mul G z ≠ 2 := by
      by_contra hall; push Not at hall
      rw [filter_true_of_mem hall, base_card ht] at h2; omega
    have hzv : z ≠ v := fun e => hz1 (e ▸ hv)
    have h5 : ∑ q ∈ ({z, v} : Finset V), extraDeg G q ≤ ∑ q ∈ t, extraDeg G q :=
      sum_le_sum_of_subset fun q hq => by
        rcases mem_insert.1 hq with rfl | hq
        · exact hz
        · rw [mem_singleton.1 hq]; exact hvt
    rw [sum_pair hzv] at h5
    have := priv z ((h12 z).resolve_right hz1)
    omega
  have cost := C x hc h12 fun v hv => ⟨le1 v hv, fun t ht hvt => by
    have := two t ht v hvt hv
    have e : (t.filter fun w => w ≠ v ∧ mul G w = 2) = (t.filter fun v => mul G v = 2).erase v := by
      ext w; simp only [mem_filter, mem_erase]; tauto
    rw [e, card_erase_of_mem (mem_filter.2 ⟨hvt, hv⟩), this]⟩
  -- the three classes of rays
  let O : Finset V := univ.filter fun v => mul G v = 2
  let R : Finset V := Z.biUnion id
  let P : Finset V := univ.filter fun v => mul G v = 1 ∧ v ∉ R
  have mR : ∀ v, v ∈ R ↔ ∃ t ∈ Z, v ∈ t := fun v => by simp [R]
  have R1 : ∀ v ∈ R, mul G v = 1 := fun v hv => by
    obtain ⟨t, ht, hv⟩ := (mR v).1 hv; exact (mem_filter.1 ht).2 v hv
  have hR : R.card = 9 := by
    rw [card_biUnion]
    · have : ∀ t ∈ Z, (id t).card = 3 := fun t ht => base_card (mem_filter.1 ht).1
      rw [sum_congr rfl this, sum_const, hZ]; rfl
    · intro s hs t ht hst
      change Disjoint s t
      rw [disjoint_left]; intro v h1 h2
      have h3 := (mem_filter.1 hs).2 v h1
      rw [mul_eq] at h3
      exact hst (card_le_one.1 h3.le s (mem_filter.2 ⟨(mem_filter.1 hs).1, h1⟩) t
        (mem_filter.2 ⟨(mem_filter.1 ht).1, h2⟩))
  have split : ∀ f : V → ℤ, ∑ v, f v = ∑ v ∈ O, f v + ∑ v ∈ P, f v + ∑ v ∈ R, f v := by
    intro f
    rw [← sum_union, ← sum_union]
    · refine (sum_congr ?_ fun _ _ => rfl)
      ext v; simp only [mem_univ, true_iff, mem_union, O, P, mem_filter, true_and]
      have := h12 v; tauto
    · rw [disjoint_left]; intro v h1 h2
      rcases mem_union.1 h1 with h1 | h1
      · have := (mem_filter.1 h1).2; have := R1 v h2; omega
      · exact (mem_filter.1 h1).2.2 h2
    · rw [disjoint_left]; intro v h1 h2
      have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2.1; omega
  let M := ∑ v ∈ O, extraDeg G v
  let L := ∑ v ∈ P, extraDeg G v
  let J := ∑ v ∈ R, extraDeg G v
  -- 2M + L ≤ 20
  have b1 : 2 * M + L ≤ 20 := by
    have e1 : ∑ t ∈ D, ∑ q ∈ t, extraDeg G q ≤ 20 := by
      refine (sum_le_sum sD').trans ?_; rw [sum_const, hD]; rfl
    have e2 := sum_mul (G := G) fun v => if v ∈ R then 0 else extraDeg G v
    have e3 : ∑ v, mul G v * (if v ∈ R then 0 else extraDeg G v) = 2 * M + L := by
      have e := split fun v => ((mul G v * (if v ∈ R then 0 else extraDeg G v) : ℕ) : ℤ)
      have a1 : ∑ v ∈ O, mul G v * (if v ∈ R then 0 else extraDeg G v) = 2 * M := by
        rw [mul_sum]; refine sum_congr rfl fun v hv => ?_
        have h2 := (mem_filter.1 hv).2
        rw [ite_eq_right (fun h => by have := R1 v h; omega), h2]
      have a2 : ∑ v ∈ P, mul G v * (if v ∈ R then 0 else extraDeg G v) = L := by
        refine sum_congr rfl fun v hv => ?_
        have h2 := (mem_filter.1 hv).2
        rw [ite_eq_right h2.2, h2.1, one_mul]
      have a3 : ∑ v ∈ R, mul G v * (if v ∈ R then 0 else extraDeg G v) = 0 :=
        sum_eq_zero fun v hv => by rw [ite_eq_left hv, mul_zero]
      have : ((∑ v, mul G v * (if v ∈ R then 0 else extraDeg G v) : ℕ) : ℤ) = ((2 * M + L : ℕ) : ℤ) := by
        push_cast at e ⊢
        rw [e]
        have a1' : ((∑ v ∈ O, mul G v * (if v ∈ R then 0 else extraDeg G v) : ℕ) : ℤ) = ((2 * M : ℕ) : ℤ) := by rw [a1]
        have a2' : ((∑ v ∈ P, mul G v * (if v ∈ R then 0 else extraDeg G v) : ℕ) : ℤ) = (L : ℤ) := by rw [a2]
        have a3' : ((∑ v ∈ R, mul G v * (if v ∈ R then 0 else extraDeg G v) : ℕ) : ℤ) = 0 := by rw [a3]; rfl
        push_cast at a1' a2' a3'
        rw [a1', a2', a3']; ring
      exact_mod_cast this
    rw [← e3, e2, ← hZD, sum_union hdis]
    have z : ∑ t ∈ Z, ∑ v ∈ t, (if v ∈ R then 0 else extraDeg G v) = 0 :=
      sum_eq_zero fun t ht => sum_eq_zero fun v hv => ite_eq_left ((mR v).2 ⟨t, ht, hv⟩)
    rw [z, zero_add]
    refine le_trans (sum_le_sum fun t _ => sum_le_sum fun v _ => ?_) e1
    split_ifs
    · exact Nat.zero_le _
    · exact le_rfl
  -- J ≤ M + L + 6
  have b2 : J ≤ M + L + 6 := by
    have symE : ∀ {a b}, Extra G a b → Extra G b a := fun h => ⟨h.1.symm, fun ⟨t, a, b, c⟩ => h.2 ⟨t, a, c, b⟩⟩
    have e1 : ∀ v, extraDeg G v = ((O ∪ P).filter fun w => Extra G v w).card + (R.filter fun w => Extra G v w).card := by
      intro v
      rw [← card_union_of_disjoint]
      · unfold extraDeg; congr 1; ext w
        simp only [mem_filter, mem_univ, true_and, mem_union, O, P]
        have := h12 w; tauto
      · rw [disjoint_left]; intro w h1 h2
        rcases mem_union.1 (mem_filter.1 h1).1 with h | h
        · have := (mem_filter.1 h).2; have := R1 w (mem_filter.1 h2).1; omega
        · exact (mem_filter.1 h).2.2 (mem_filter.1 h2).1
    have e2 : ∑ v ∈ R, ((O ∪ P).filter fun w => Extra G v w).card ≤ M + L := by
      have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := R) (t := O ∪ P) fun v w => Extra G v w
      unfold bipartiteAbove bipartiteBelow at this
      rw [this, sum_union]
      · refine add_le_add (sum_le_sum fun w _ => ?_) (sum_le_sum fun w _ => ?_) <;>
          exact card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, symE (mem_filter.1 hv).2⟩
      · rw [disjoint_left]; intro v h1 h2
        have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2.1; omega
    have e3 : ∑ v ∈ R, (R.filter fun w => Extra G v w).card ≤ 6 := by
      have c1 : Z.offDiag.card = 6 := by rw [offDiag_card, hZ]
      rw [← c1, ← card_sigma]
      have ex : ∀ v ∈ R, ∃ t ∈ Z, v ∈ t := fun v hv => (mR v).1 hv
      choose! f f1 f2 using ex
      refine card_le_card_of_injOn (fun z : (_ : V) × V => (f z.1, f z.2)) ?_ ?_
      · rintro ⟨v, w⟩ hz
        rw [mem_coe, mem_sigma] at hz
        have hw := mem_filter.1 hz.2
        refine mem_coe.2 (mem_offDiag.2 ⟨f1 v hz.1, f1 w hw.1, fun e => hw.2.2 ?_⟩)
        have e : f v = f w := e
        exact ⟨f v, (mem_filter.1 (f1 v hz.1)).1, f2 v hz.1, e ▸ f2 w hw.1⟩
      · rintro ⟨v, w⟩ hz ⟨v', w'⟩ hz' e
        rw [mem_coe, mem_sigma] at hz hz'
        have hw := mem_filter.1 hz.2
        have hw' := mem_filter.1 hz'.2
        have e1 : f v = f v' := congrArg Prod.fst e
        have e2 : f w = f w' := congrArg Prod.snd e
        have a1 := (mem_filter.1 (f1 v hz.1)).1
        have a2 := (mem_filter.1 (f1 w hw.1)).1
        have hdisj : Disjoint (f v) (f w) := by
          rw [disjoint_left]; intro u h1 h2
          have h3 := (mem_filter.1 (f1 v hz.1)).2 u h1
          rw [mul_eq] at h3
          have := card_le_one.1 h3.le _ (mem_filter.2 ⟨a1, h1⟩) _ (mem_filter.2 ⟨a2, h2⟩)
          exact hw.2.2 ⟨f v, a1, f2 v hz.1, this ▸ f2 w hw.1⟩
        have := one_pair hG a1 a2 hdisj (f2 v hz.1) (e1 ▸ f2 v' hz'.1) (f2 w hw.1) (e2 ▸ f2 w' hw'.1) hw.2.1 hw'.2.1
        obtain ⟨rfl, rfl⟩ := this; rfl
    have : J = ∑ v ∈ R, ((O ∪ P).filter fun w => Extra G v w).card + ∑ v ∈ R, (R.filter fun w => Extra G v w).card := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => e1 v
    omega
  -- the cost
  rw [split] at cost
  have c1 : ∑ v ∈ O, price G v ≤ 20 * 155524 + (535000 - 2 * 155524) * (M : ℤ) := by
    have hO : (O.card : ℤ) = 10 := by exact_mod_cast h.ten
    have : ∀ v ∈ O, price G v = 2 * 155524 + (535000 - 2 * 155524) * (extraDeg G v : ℤ) := by
      intro v hv
      have h2 := (mem_filter.1 hv).2
      have := le1 v h2
      unfold price
      rw [ite_eq_right (by omega : ¬mul G v = 1)]
      rcases (by omega : extraDeg G v = 0 ∨ extraDeg G v = 1) with h | h <;> rw [h] <;> norm_num
    have e := mul_sum O (fun v => (extraDeg G v : ℤ)) (535000 - 2 * 155524)
    rw [sum_congr rfl this, sum_add_distrib, ← e, sum_const, nsmul_eq_mul, hO]
    push_cast [M]; linarith
  have c2 : ∑ v ∈ P, price G v ≤ 155524 * (L : ℤ) := by
    push_cast [L]
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    unfold price
    rw [ite_eq_left (mem_filter.1 hv).2.1]
    have : (0 : ℤ) ≤ ((extraDeg G v - 2 : ℕ) : ℤ) := by positivity
    linarith
  have c3 : ∑ v ∈ R, price G v ≤ 18 * 155524 + 26240 * ((J : ℤ) - 18) := by
    have hR' : (R.card : ℤ) = 9 := by exact_mod_cast hR
    have : ∀ v ∈ R, price G v ≤ 2 * 129284 + 26240 * (extraDeg G v : ℤ) := by
      intro v hv
      unfold price
      rw [ite_eq_left (R1 v hv)]
      have : (extraDeg G v : ℤ) - 2 ≤ ((extraDeg G v - 2 : ℕ) : ℤ) := by omega
      linarith
    refine (sum_le_sum this).trans ?_
    have e := mul_sum R (fun v => (extraDeg G v : ℤ)) 26240
    rw [sum_add_distrib, ← e, sum_const, nsmul_eq_mul, hR']
    push_cast [J]; linarith
  have := final_bound (S := ∑ v ∈ O, price G v + ∑ v ∈ P, price G v + ∑ v ∈ R, price G v) (M := M) (L := L) (J := J)
    (by positivity) (by exact_mod_cast b1) (by exact_mod_cast b2) (by linarith)
  linarith

end LooseFull
