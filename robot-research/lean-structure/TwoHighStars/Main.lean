import TwoHighStars.Cases
import OrdinaryStars.Main

/-!
# Two nonorthogonal rays of multiplicity three at twelve bases (math-model 056v): the theorems

`exists_form`: the hand part, sections 1 to 6: every family of the theorem gives a form, in a suitable order of the two high rays.
Hypotheses that are not proved in Lean:
* `Interiors 15` (047f): at least fifteen interior rays in every frame, at most thirty rays;
* `DoubleSearch`: the search of `double_pole.py`, `double_pole.cpp`;
* for "at most one ray in three bases" also those of 056n, 056q, 056s: `SevenSearch`, `HighSearch`, `CentreTable`.
`NoForm m` with `Interiors m` can be used for any `m`.
-/

set_option linter.unusedSectionVars false

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SevenApart30
open TwoThreefold CommonMate

namespace TwoHighStars

open Place

variable {V : Type} [Fintype V] {x : V → E} {a b : V} {e : Fin 3 → E}

local notation "𝔾" => orthGraph x

/-- **Sections 1, 4, 5, 6**: once the case is known, all conditions of a form hold. -/
theorem Fr.form (F : Fr x a b e) {m : ℕ} (H : Interiors m)
    (C : CaseA 𝔾 (placeOf x e) a b ∨ CaseB 𝔾 (placeOf x e) a b ∨ CaseC 𝔾 (placeOf x e) a b ∨ CaseD 𝔾 (placeOf x e) a b) :
    Form 𝔾 (placeOf x e) (logOf x e) a b m := by
  have S := F.pair
  have P := F.P
  -- the untouched bases: at an axis that is a ray by 024d, otherwise by the counts of the case
  have f5 : ∀ i, 5 ≤ (untouched 𝔾 (placeOf x e) i).card := by
    intro i
    by_cases hi : ∃ v, placeOf x e v = axis i
    · obtain ⟨v, hv⟩ := hi
      rw [← P.free_eq hv]; exact five_free S.ks S.twelve.order v
    push Not at hi
    have s1 := P.split
    have s2 := Geo.free_split (G := 𝔾) (place := placeOf x e) i
    have i3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases C with C | C | C | C
    · obtain ⟨c0, c1, c2, c3⟩ := C.counts
      rcases i3 with rfl | rfl | rfl <;> omega
    · obtain ⟨c0, c1, c2, c3⟩ := C.counts
      rcases i3 with rfl | rfl | rfl <;> omega
    · obtain ⟨h, ph, -, -, -, c⟩ := C.normal
      rcases i3 with rfl | rfl | rfl
      · exact absurd F.pa (hi a)
      · omega
      · exact absurd ph (hi h)
    · obtain ⟨c, h, pc, ph, -⟩ := C.normal
      rcases i3 with rfl | rfl | rfl
      exacts [absurd F.pa (hi a), absurd pc (hi c), absurd ph (hi h)]
  refine ⟨⟨P, F.pa, F.pb, ⟨S.order, S.twelve.order⟩, S.twelve.twelve, ⟨S.ma, S.mb⟩, S.others, C, fun hm => words S.ks F.he hm,
    interiors_ge H S.ks S.twelve.order F.he, fun t ht => degree_bound H S.ks S.twelve.order ht, fun i => (Nat.le_succ 4).trans (f5 i), fun i _ _ => f5 i,
    fun i => groups S.ks F.he i (f5 i), fun v hv => ?_, fun v hv hz => ordinary_extra S.ks S.twelve.critical (S.one_le v) hz,
    ⟨S.high S.ma, S.high S.mb⟩, fun v w h1 h2 h3 => ⟨S.no_target h1 h2 h3 S.ma, S.no_target h1 h2 h3 S.mb⟩, S.load1, fun v w => S.load2, fun t ht => ?_⟩, unc S.ks⟩
  · obtain ⟨w, h1, h2⟩ := private_extra S.twelve.critical S.ks hv
    exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩
  · have := rule_B S.ks ht
    rw [S.twelve.twelve] at this; omega

/-- **The hand part of 056v**: every family of the theorem gives a form for one of the two orders of the high rays. -/
theorem exists_form (S : Pair x a b) {m : ℕ} (H : Interiors m) :
    ∃ e, Form 𝔾 (placeOf x e) (logOf x e) a b m ∨ Form 𝔾 (placeOf x e) (logOf x e) b a m := by
  obtain ⟨e, F⟩ := exists_fr S
  obtain ⟨e', F'⟩ := exists_fr S.symm
  by_cases hn : ∃ h, placeOf x e h = axis 2
  · obtain ⟨h, ph⟩ := hn
    have ph' : placeOf x e' h = axis 2 := (F'.common h).1 ((F.common h).2 ph).symm
    by_cases ha : Together 𝔾 h a <;> by_cases hb : Together 𝔾 h b
    · -- case D
      obtain ⟨c, pc⟩ := (F.together_iff ph).1 ha
      obtain ⟨d, pd⟩ := (F'.together_iff ph').1 hb
      have hc : (𝔾).Adj h c ∧ (𝔾).Adj a c := ⟨(F.P.axis_axis ph pc).2 (by decide), (F.P.axis_axis F.pa pc).2 (by decide)⟩
      have hd : (𝔾).Adj h d ∧ (𝔾).Adj b d := ⟨(F'.P.axis_axis ph' pd).2 (by decide), (F'.P.axis_axis F'.pa pd).2 (by decide)⟩
      rcases F.private_third ph ha hb hc hd with q | q
      · exact ⟨e, Or.inl (F.form H (Or.inr (Or.inr (Or.inr (F.caseD ph ha hb pc q)))))⟩
      · exact ⟨e', Or.inr (F'.form H (Or.inr (Or.inr (Or.inr (F'.caseD ph' hb ha pd q)))))⟩
    · exact ⟨e', Or.inr (F'.form H (Or.inr (Or.inr (Or.inl (F'.caseC ph' hb ha)))))⟩
    · exact ⟨e, Or.inl (F.form H (Or.inr (Or.inr (Or.inl (F.caseC ph ha hb)))))⟩
    · rcases le_total (sharedMates 𝔾 b) (sharedMates 𝔾 a) with q | q
      · exact ⟨e, Or.inl (F.form H (Or.inr (Or.inl (F.caseB ph ha hb q))))⟩
      · exact ⟨e', Or.inr (F'.form H (Or.inr (Or.inl (F'.caseB ph' hb ha q))))⟩
  · push Not at hn
    have hn' : ∀ v, placeOf x e' v ≠ axis 2 := fun v h => hn v ((F.common v).1 ((F'.common v).2 h).symm)
    rcases le_total (sharedMates 𝔾 b) (sharedMates 𝔾 a) with q | q
    · exact ⟨e, Or.inl (F.form H (Or.inl (F.caseA hn F' q)))⟩
    · exact ⟨e', Or.inr (F'.form H (Or.inl (F'.caseA hn' F q)))⟩

/-- **056v**, for any number `m` of interior rays. -/
theorem notTwoApart_of {m : ℕ} (H : Interiors m) (N : NoForm m) : NotTwoApart := by
  intro V _ x h h29 v w hvw hv hw only hn
  obtain ⟨e, F | F⟩ := exists_form ⟨h, h29, hv, hw, hvw, hn, only⟩ H
  exacts [N _ _ _ _ _ F, N _ _ _ _ _ F]

/-- **The theorem of 056v.** -/
theorem notTwoApart (H : Interiors 15) (N : DoubleSearch) : NotTwoApart := notTwoApart_of H N

/-- More interior rays give fewer: 047f gives 047c. -/
theorem fourteen {m : ℕ} (h : 14 ≤ m) (H : Interiors m) : FourteenInterior := fun x hx h30 e he => h.trans (H x hx h30 e he)

/-- **At most one ray in three bases**, from "at most two" and 056n and the search. -/
theorem atMostOne_of {m : ℕ} (H : Interiors m) (N : NoForm m) (T : OrdinaryStars.AtMostTwoBoth)
    (A : ∀ {V : Type} [Fintype V] (x : V → E), Twelve x → ∀ v w, mul (orthGraph x) v = 3 → mul (orthGraph x) w = 3 → ¬(orthGraph x).Adj v w) :
    AtMostOne := by
  intro V _ x h h29
  by_contra hlt
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.1 (not_le.1 hlt)
  have hv := (Finset.mem_filter.1 hv).2
  have hw := (Finset.mem_filter.1 hw).2
  refine notTwoApart_of H N x h h29 v w hvw hv hw (fun u hu => ?_) (A x h v w hv hw)
  by_contra hno
  push Not at hno
  have two : (Finset.univ.filter fun v => mul (orthGraph x) v = 3).card ≤ 2 := T x h h29
  have : ({u, v, w} : Finset V) ⊆ Finset.univ.filter fun v => mul (orthGraph x) v = 3 := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by assumption⟩
  have := Finset.card_le_card this
  rw [Finset.card_eq_three.2 ⟨u, v, w, hno.1, hno.2, hvw, rfl⟩] at this
  omega

/-- **056n, 056q, 056s and 056v together**: a ray-critical uncolourable family of 29 or 30 rays with exactly twelve bases has at most one
ray in three bases.  All hypotheses are results of computer searches or numerical tables. -/
theorem atMostOne (H : Interiors 15) (S₇ : SevenSearch) (S : TwoThreefold.HighSearch) (T : ThreeStars.CentreTable) (N : DoubleSearch) :
    AtMostOne :=
  atMostOne_of H N (OrdinaryStars.atMostTwoBoth (fourteen (by norm_num) H) S₇ S T)
    fun _ h _ _ hv hw o => h.threefold_apart (fourteen (by norm_num) H) S₇ S hv hw o.2

end TwoHighStars
