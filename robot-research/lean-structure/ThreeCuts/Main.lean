import ThreeCuts.Local

/-!
# Two cuts at a fourfold ray with thirteen bases (math-model 056as): the theorems

* **`at_least_three`**: the theorem of 056as.  `at_least_three_local`: the same from the search exactly as in the text.
* `exists_form`: the hand part, sections 1 to 3; `exists_form_local`: with all rules of section 4.
* `six_avoid`: "at most six bases avoid `X` and every neighbour of `X`"; `exactly_three`: with 057zh there are exactly three cuts.
* `all_nine`: with at most thirty rays, a ray in all bases but nine has at least three cuts, for every number `T ≥ 13` of bases.

Hypotheses that are not proved in Lean: `SixLow` (057zg), `ExternalNine` (056bm), `NineTransfer.Searches` (056ar: four searches), `CutSearch` (056as); for the variant `CutSearchLocal 15`
and `Interiors 15` (047f).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Classical
open TriangleRules hiding sg sg_sq sg_ne
open TwoThreefold hiding sides triples
open CommonMate
open NineTransfer (ExternalNine)

namespace ThreeCuts

variable {V : Type} [Fintype V] {x : V → E} {a b : V} {e : Fin 3 → E}

local notation "𝔾" => orthGraph x

/-- **All rays other than `X` are in at most three bases.** -/
theorem Few.le_three (S : Few x a) (H : SixLow) {v : V} (h : v ≠ a) : mul 𝔾 v ≤ 3 := by
  by_cases o : (𝔾).Adj a v
  · have := S.nbr_le o; omega
  · by_contra n
    obtain ⟨e, F⟩ := exists_fr S H ⟨h, o⟩ (by omega)
    have := F.seven.1; omega

/-- The conditions of a form hold in the frame of `X` and `W`. -/
theorem Fr.form (F : Fr x a b e) (H : SixLow) (H' : ExternalNine) : Form 𝔾 (placeOf x e) (logOf x e) a b :=
  ⟨⟨F.P, F.pa, F.pb, F.few.order_cases H', F.few.sys.thirteen, F.few.four, F.seven.1, fun v h => ⟨F.few.sys.one_le v, F.few.le_three H h⟩, fun _ o => F.few.once o,
    F.cases⟩, unc F.few.ks⟩

/-- **The hand part of 056as**: at most two cuts give a form and all local rules, for a suitable `W` and its frame. -/
theorem exists_form_local (S : Few x a) (H : SixLow) (H' : ExternalNine) (H'' : NineTransfer.Searches) :
    ∃ e b, Form 𝔾 (placeOf x e) (logOf x e) a b ∧ ∀ m, TwoHighStars.Interiors m → LocalRules 𝔾 (placeOf x e) a m := by
  obtain ⟨b, hb, h3⟩ := S.exists_high H' H''
  obtain ⟨e, F⟩ := exists_fr S H hb h3
  exact ⟨e, b, F.form H H', fun m Hm => F.localRules H Hm⟩

/-- "Fix any such `W`": every active ray in three bases can be used. -/
theorem exists_form (S : Few x a) (H : SixLow) (H' : ExternalNine) (hb : Act 𝔾 a b) (h3 : 3 ≤ mul 𝔾 b) :
    ∃ e, Form 𝔾 (placeOf x e) (logOf x e) a b := by
  obtain ⟨e, F⟩ := exists_fr S H hb h3; exact ⟨e, F.form H H'⟩

/-- **The theorem of 056as.**  A ray-critical uncolourable family of at most thirty rays with exactly thirteen bases; a ray in four of them has at least three cuts. -/
theorem at_least_three (H : SixLow) (H' : ExternalNine) (H'' : NineTransfer.Searches) (N : CutSearch) : AtLeastThree := by
  intro V _ x h X h4
  by_contra hlt
  obtain ⟨e, b, F, -⟩ := exists_form_local ⟨h, h4, by omega⟩ H H' H''
  exact N _ _ _ _ _ F

/-- **The same from the search exactly as in the text**, with 047f for one of its rules; for every number `m` of interior rays. -/
theorem at_least_three_local {m : ℕ} (Hm : TwoHighStars.Interiors m) (H : SixLow) (H' : ExternalNine) (H'' : NineTransfer.Searches) (N : CutSearchLocal m) :
    AtLeastThree := by
  intro V _ x h X h4
  by_contra hlt
  obtain ⟨e, b, F, L⟩ := exists_form_local ⟨h, h4, by omega⟩ H H' H''
  exact N _ _ _ _ _ F (L m Hm)

/-- `CutSearch` assumes more. -/
theorem CutSearch.toLocal (N : CutSearch) (m : ℕ) : CutSearchLocal m := fun G place l X W F _ => N G place l X W F

/-- 057zh gives the local result of 057zg. -/
theorem EveryPlane.low (H : EveryPlane) : SixLow := fun x h h30 p hp _ => H x h h30 p hp

/-- The bases that avoid `X` and its neighbours, and the cuts. -/
theorem avoid_cuts (hK : IsKS x) (a : V) : (free 𝔾 a).card + (cuts 𝔾 a).card + mul 𝔾 a = (bases 𝔾).card := by
  have := untouched_count (bow hK) a
  rw [load_cuts hK] at this; omega

/-- **"Thus at most six bases avoid `X` and every neighbour of `X`."** -/
theorem six_avoid (T : AtLeastThree) (h : Thirteen x) (h4 : mul 𝔾 a = 4) : (free 𝔾 a).card ≤ 6 := by
  have := T x h a h4; have := avoid_cuts h.ks a; have := h.thirteen; omega

/-- **With 057zh: exactly three cuts**, and exactly six bases avoid `X` and its neighbours. -/
theorem exactly_three (T : AtLeastThree) (H : EveryPlane) (h : Thirteen x) (h4 : mul 𝔾 a = 4) : (cuts 𝔾 a).card = 3 ∧ (free 𝔾 a).card = 6 := by
  have k := H x h.ks h.order (x a) (h.ks.ne_zero a)
  rw [← free_eq (bow h.ks)] at k
  have := T x h a h4; have := avoid_cuts h.ks a; have := h.thirteen; omega

/-- **A ray in all bases but nine, any number of bases from thirteen on**: at least three cuts.  For `T ≥ 14` only 056bm is used. -/
theorem all_nine (T : AtLeastThree) (H' : ExternalNine) (hK : IsKS x) (hc : ∀ v, Needed 𝔾 v) (h30 : Fintype.card V ≤ 30) (h9 : (bases 𝔾).card = mul 𝔾 a + 9)
    (h13 : 13 ≤ (bases 𝔾).card) : 3 ≤ (cuts 𝔾 a).card := by
  by_cases e : (bases 𝔾).card = 13
  · exact T x ⟨hK, hc, h30, e⟩ a (by omega)
  · refine fourteen_or_more H' hK (fun v => ?_) h30 h9 (by omega)
    have C : Critical (orthGraph x) := ⟨bases_clique (G := orthGraph x) ▸ unc hK, hc⟩
    obtain ⟨p, q, h1, h2, h3⟩ := C.in_triangle v
    exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨triangle h1 h2 h3, by simp⟩⟩

end ThreeCuts
