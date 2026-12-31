import ThirteenThreefold.Local
import TwoHighStars.Main

/-!
# Four occurrences require more than thirteen bases (math-model 057zi): the theorems

* **`at_most_three`**: the theorem of 057zi, from the search without the local tests of section 4.  `at_most_three_local`: from the search with them.
* `exists_form`: the hand part.  A ray-critical uncolourable family of at most thirty rays with thirteen bases, one ray in four of them, gives a form with all local tests.
* `at_most_four`: at most four bases, for every uncolourable family with thirteen bases (027c); no hypothesis.
* `caseC_order`: case C needs at least 29 rays, as the text says in section 7.

Hypotheses that are not proved in Lean: `EveryPlane` (057zh), `AtLeastThree` (056as), `ExternalNine` (056bm), `NineTransfer.Searches` (056ar), `SevenSearch` (056e), `Interiors 15` (047f),
and the search `StarSearch` (057zi).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Classical
open TriangleRules hiding sg sg_sq sg_ne
open TwoThreefold hiding sides triples
open CommonMate
open NineTransfer (ExternalNine)
open ThreeCuts (Thirteen EveryPlane AtLeastThree bow cuts mem_cuts untouched_dir exists_frame)
open SevenApart30 (SevenSearch)
open TwoHighStars (Interiors)

namespace ThirteenThreefold

open Place

variable {V : Type} [Fintype V] {x : V → E} {a : V} {e : Fin 3 → E}

local notation "𝔾" => orthGraph x

/-- **The rules of sections 5 and 6 hold in every orthonormal frame**; `Interiors m` is 047f for `m = 15`. -/
theorem Four.rules (S : Four x a) (he : Orthonormal ℝ e) {m : ℕ} (H : Interiors m) : Rules 𝔾 (placeOf x e) m := by
  have T := S.sys.thirteen
  have six : ∀ i, 6 ≤ (TwoHighStars.untouched 𝔾 (placeOf x e) i).card := fun i => by rw [untouched_dir S.ks he]; exact S.six (e i) (he.ne_zero i)
  refine ⟨TwoHighStars.interiors_ge H S.ks S.sys.order he, fun t ht => TwoHighStars.degree_bound H S.ks S.sys.order ht, S.load_one, fun v w h => ?_, fun t ht => ?_,
    fun v hv => TwoHighStars.ordinary_extra S.ks S.sys.critical (S.sys.one_le v) hv, six, fun i => TwoHighStars.groups S.ks he i ((by norm_num : 5 ≤ 6).trans (six i))⟩
  · have := pair_load_bound S.ks h.1 h.2; omega
  · have := TwoHighStars.rule_B S.ks ht; omega

/-- **The hand part of 057zi**, sections 1 to 4 and the rules of sections 5, 6. -/
theorem exists_form {m : ℕ} (hm : 14 ≤ m) (H : EveryPlane) (H₃ : AtLeastThree) (H₉ : ExternalNine) (H' : NineTransfer.Searches) (H₇ : SevenSearch) (H₁₅ : Interiors m)
    (h : Thirteen x) (h4 : mul 𝔾 a = 4) : ∃ e, Orthonormal ℝ e ∧ Form 𝔾 (placeOf x e) (logOf x e) a m ∧ LocalTests 𝔾 a := by
  have S : Four x a := Four.mk' H₃ H h h4
  have prof : (∀ v, Act 𝔾 a v → mul 𝔾 v ≤ 2) → (Finset.univ.filter fun v => Act 𝔾 a v ∧ mul 𝔾 v = 2).card = 3 := fun low =>
    (NineTransfer.equality_profile (⟨S.ks, S.nine, low⟩ : NineTransfer.Nine x a) H' H₉ (by rw [← ThreeCuts.cuts_eq, S.cuts3]) S.four.ge S.sys.order).2.2.2.2
  have o3 : ∀ v, v ≠ a → 1 ≤ mul 𝔾 v ∧ mul 𝔾 v ≤ 3 := fun v n => ⟨h.one_le v, S.le_three H.low n⟩
  have hi : ∀ v, Act 𝔾 a v → mul 𝔾 v = 3 → ∃ t ∈ cuts 𝔾 a, v ∈ t := fun v av h3 => by
    obtain ⟨e, F⟩ := exists_fr S av h3.ge; exact F.in_cut
  have shape : ∀ {e : Fin 3 → E}, Orthonormal ℝ e → placeOf x e a = axis 0 → ((∃ W, CaseC 𝔾 (placeOf x e) W ∨ CaseD 𝔾 (placeOf x e) a W) ∨
      ∃ Y Z, CaseE 𝔾 (placeOf x e) a Y Z ∨ CaseF 𝔾 (placeOf x e) a Y Z ∨ CaseG 𝔾 (placeOf x e) a Y Z) → Form 𝔾 (placeOf x e) (logOf x e) a m := fun he pa C =>
    ⟨⟨TwoHighStars.geo S.ks he, pa, h.thirteen, h4, o3, S.cuts3, h.order, S.shared H₉, S.horizontals H₉, hi, C⟩, S.rules he H₁₅, unc S.ks⟩
  by_cases k : ∃ W, Act 𝔾 a W ∧ 3 ≤ mul 𝔾 W
  · obtain ⟨W, aW, h3⟩ := k
    obtain ⟨e, F⟩ := exists_fr S aW h3
    exact ⟨e, F.he, shape F.he F.pa (Or.inl ⟨W, F.cases⟩), S.localTests prof⟩
  · push Not at k
    obtain ⟨y, z, e, F, C⟩ := S.exists_flat H₉ H' H₇ (TwoHighStars.fourteen hm H₁₅) fun v hv => by have := k v hv; omega
    exact ⟨e, F.he, shape F.he F.pa (Or.inr ⟨y, z, C⟩), S.localTests prof⟩

/-- **"By 027c a ray can occur at most four times here."**  Any number of rays, no criticality. -/
theorem at_most_four (hK : IsKS x) (h13 : (bases 𝔾).card = 13) (X : V) : mul 𝔾 X ≤ 4 := by
  have k := NineRequired.members_le ⟨hK.ne_zero, hK.not_parallel⟩ (F := bases 𝔾) (fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht) (fun c hc => by
    obtain ⟨t, ht, k⟩ := unc hK c fun v hv w hw o => hc v hv w hw o.1 o.2
    exact ⟨t, ht, k⟩) X
  have : ((bases 𝔾).filter fun t => X ∈ t).card = mul 𝔾 X := rfl
  omega

/-- The theorem from a search with any number `m ≥ 14` of interior rays. -/
theorem at_most_three_of {m : ℕ} (hm : 14 ≤ m) (H : EveryPlane) (H₃ : AtLeastThree) (H₉ : ExternalNine) (H' : NineTransfer.Searches) (H₇ : SevenSearch) (H₁₅ : Interiors m)
    (N : NoForm m) : AtMostThree := by
  intro V _ x h X
  by_contra hlt
  have := at_most_four h.ks h.thirteen X
  obtain ⟨e, -, F, -⟩ := exists_form hm H H₃ H₉ H' H₇ H₁₅ h (a := X) (by omega)
  exact N _ _ _ _ F

/-- **The theorem of 057zi.**  A ray-critical uncolourable family of at most thirty rays with exactly thirteen bases has no ray in four bases. -/
theorem at_most_three (H : EveryPlane) (H₃ : AtLeastThree) (H₉ : ExternalNine) (H' : NineTransfer.Searches) (H₇ : SevenSearch) (H₁₅ : Interiors 15) (N : StarSearch) :
    AtMostThree := at_most_three_of (by norm_num) H H₃ H₉ H' H₇ H₁₅ N

/-- **The same from the search with the local tests of section 4.** -/
theorem at_most_three_local (H : EveryPlane) (H₃ : AtLeastThree) (H₉ : ExternalNine) (H' : NineTransfer.Searches) (H₇ : SevenSearch) (H₁₅ : Interiors 15)
    (N : StarSearchLocal) : AtMostThree := by
  intro V _ x h X
  by_contra hlt
  have := at_most_four h.ks h.thirteen X
  obtain ⟨e, -, F, L⟩ := exists_form (by norm_num) H H₃ H₉ H' H₇ H₁₅ h (a := X) (by omega)
  exact N _ _ _ _ F L

/-- `StarSearch` assumes more. -/
theorem StarSearch.toLocal (N : StarSearch) : StarSearchLocal := fun G place l X F _ => N G place l X F

/-- 056as put in from its own search. -/
theorem at_most_three_cuts (H : EveryPlane) (C : ThreeCuts.CutSearch) (H₉ : ExternalNine) (H' : NineTransfer.Searches) (H₇ : SevenSearch) (H₁₅ : Interiors 15) (N : StarSearch) :
    AtMostThree := at_most_three H (ThreeCuts.at_least_three H.low H₉ H' C) H₉ H' H₇ H₁₅ N

/-- **"Case C at `N = 28` has no frames"**: `h` is an extra neighbour of `X`, so `H ≤ 2`. -/
theorem caseC_order {W' : Type} [Fintype W'] {G : SimpleGraph W'} {place : W' → Place} {l : Fin 3 → W' → ℝ} {X W : W'} (S : Shape G place l X) (C : CaseC G place W) :
    29 ≤ Fintype.card W' := by
  obtain ⟨h, d, ph, hB, h1, -⟩ := C.base
  obtain ⟨s, pW⟩ := C.second
  have o : G.Adj X h := (S.geo.axis_axis S.pole ph).2 (by decide)
  have e1 : 1 ≤ extraDeg G X := by
    refine Finset.card_pos.2 ⟨h, Finset.mem_filter.2 ⟨Finset.mem_univ _, o, fun ⟨t, ht, hX, hh⟩ => ?_⟩⟩
    have e := TwoHighStars.base_private h1 ht hB hh (by simp)
    have n : X ≠ W := by rintro rfl; rw [S.pole] at pW; cases pW
    have oW : G.Adj X W := (mem_bases.1 ht).1 X hX W (by rw [e]; simp) n
    exact absurd ((S.geo.axis_plane S.pole pW).1 oW) (by decide)
  have := S.shared; have := S.horizontals; omega

end ThirteenThreefold
