import ThreeWings.Projection
import ThreeWings.Sources
import OneLowPair.Main

/-!
# From a system to a form (math-model 056ad, section 1 and the facts used in sections 2 and 3)

* `Star.choose`: a base `{X, Y, Z}` with `Y` in two bases and `k(Y) + k(Z)` as large as possible, as an orthonormal frame;
* `Star.form`: every condition of a form holds for it.
-/

set_option linter.unusedSectionVars false

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult FourteenInterior
open TwelveInterior hiding pos
open SevenApart30
open TwoThreefold CommonMate
open TwoHighStars (sharedMates sideRays Interiors)

namespace ThreeWings

open Place

variable {V : Type} [Fintype V] {x : V → E} {o : V} {H : ℕ}

local notation "𝔾" => orthGraph x

namespace Star
variable (S : Star x o H)
include S

lemma ks : IsKS x := S.twelve.ks
lemma one_le (v : V) : 1 ≤ mul 𝔾 v := S.twelve.one_le v

lemma system : ThreeStars.System x := ⟨S.twelve, fun v w hv hw a => by
  have key : ∀ v, mul 𝔾 v = 3 → v = o := fun v hv => by
    by_contra n
    have := S.others v n; omega
  exact a.ne ((key v hv).trans (key w hw).symm)⟩

lemma extra_eq (v : V) : EndPrices.mm 𝔾 v = extraDeg 𝔾 v := by
  unfold EndPrices.mm EndPrices.partners extraDeg
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact EndPrices.partner_iff

lemma high : 2 ≤ extraDeg 𝔾 o + sharedMates 𝔾 o := by
  have := S.system.two_le (c := o) S.three
  rw [extra_eq S] at this
  refine this.trans (Nat.add_le_add_left (Finset.card_le_card fun w hw => ?_) _)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
  obtain ⟨h3, s, hs, vs, ws⟩ := TurnsHarmonic.mate_base h1
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_bases.1 hs).1 o vs w ws h3.symm, ⟨s, hs, vs, ws⟩, ?_⟩
  have h2 : mul 𝔾 w ≠ 1 := h2
  have := S.one_le w
  omega

lemma no_target {v w : V} (h1 : mul 𝔾 v = 1) (h2 : extraDeg 𝔾 v = 1) (h3 : Extra 𝔾 v w) : ¬(𝔾).Adj w o :=
  S.system.no_target (a := v) (w := w) (y := o) h1 ((extra_eq S v).trans h2) (EndPrices.partner_iff.2 h3) S.three

/-- The situation of 056ab. -/
lemma setting : OneLowPair.Setting x o :=
  ⟨⟨S.ks, S.one_le, S.others⟩, fun y _ _ => S.twelve.critical y, S.twelve.order, S.twelve.twelve, S.three, S.mates, S.single⟩

/-- **056ab** in terms of the frame. -/
lemma low_pair (B : LastPattern.EightBound) {p : Fin 3 → V} (p0 : p 0 = o) {t t' : Finset V} (ht : PairContext 𝔾 p t) (ht' : PairContext 𝔾 p t') (n : t ≠ t')
    {u v : V} (hu : u ∈ t) (hv : v ∈ t') (au : Act 𝔾 (p 0) u) (av : Act 𝔾 (p 0) v) : 2 ≤ sideRays 𝔾 t u ∨ 2 ≤ sideRays 𝔾 t' v := by
  subst p0
  have pc : ∀ {t}, PairContext 𝔾 p t → t ∈ ActivePairs.pairs x (p 0) (ActivePairs.off x (p 0)) := fun {t} ⟨h1, h2, h3⟩ =>
    (OneLowPair.mem_pairs S.setting.hx).2 ⟨ActivePairs.mem_off.2 ⟨h1, h2⟩, h3⟩
  have e : ∀ t u, (OneLowPair.outer x t u).card = sideRays 𝔾 t u := fun t u => by
    unfold OneLowPair.outer sideRays
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right' (and_congr_right' ?_)
    have := S.one_le w
    by_cases q : Together 𝔾 u w
    · simp only [q, true_and, not_true, false_or]; omega
    · simp [q]
  rw [← e, ← e]
  exact S.setting.two_side_rays B (pc ht) (pc ht') n hu hv au av

/-- **Section 1**: a winged base with the largest sum, with its rays in the order `X`, `Y` (in two bases), `Z` (in one). -/
theorem choose (h1 : 1 ≤ H) : ∃ (p : Fin 3 → V) (e : Fin 3 → E), p 0 = o ∧ Orthonormal ℝ e ∧ (∀ i, OnLine x (e i) (p i)) ∧
    mul 𝔾 (p 1) = 2 ∧ mul 𝔾 (p 2) = 1 ∧ ∀ t, Winged 𝔾 o t → ∑ v ∈ t, load 𝔾 v ≤ ∑ i, load 𝔾 (p i) := by
  have ne : ((bases 𝔾).filter fun t => Winged 𝔾 o t).Nonempty := by
    have := S.count
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < sharedMates 𝔾 o by omega)
    obtain ⟨-, a, ⟨t, ht, ot, yt⟩, m⟩ := Finset.mem_filter.1 hy
    have := S.others y a.ne'
    exact ⟨t, Finset.mem_filter.2 ⟨ht, ht, ot, y, yt, by omega⟩⟩
  obtain ⟨t, ht, max⟩ := Finset.exists_max_image _ (fun t => ∑ v ∈ t, load 𝔾 v) ne
  obtain ⟨tb, -, ot, y, yt, my⟩ := Finset.mem_filter.1 ht
  have yo : y ≠ o := by rintro rfl; have := S.three; omega
  obtain ⟨z, zt, zo, zy⟩ := third tb o y
  have adj := (mem_bases.1 tb).1
  have oy := adj o ot y yt yo.symm
  have oz := adj o ot z zt zo.symm
  have yz := adj y yt z zt zy.symm
  have mz : mul 𝔾 z = 1 := by
    have := S.others z zo
    have := S.one_le z
    have : mul 𝔾 z ≠ 2 := fun m => zy (S.single t tb ot z zt y yt m my)
    omega
  let p : Fin 3 → V := ![o, y, z]
  have h0 : ∀ i, x (p i) ≠ 0 := fun i => S.ks.ne_zero _
  have ho : ∀ i j, i ≠ j → ⟪x (p i), x (p j)⟫_ℝ = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact oy.2
      | exact oz.2
      | exact yz.2
      | exact oy.symm.2
      | exact oz.symm.2
      | exact yz.symm.2
  have te : t = {o, y, z} := (Finset.eq_of_subset_of_card_le (fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption)
    (by rw [(mem_bases.1 tb).2, Finset.card_eq_three.2 ⟨o, y, z, yo.symm, zo.symm, zy.symm, rfl⟩])).symm
  refine ⟨p, _, rfl, unit_orthonormal h0 ho, fun i => (unit_onLine h0).2 ⟨1, (one_smul _ _).symm⟩, my, mz, fun s hs => ?_⟩
  refine (max s (Finset.mem_filter.2 ⟨hs.1, hs⟩)).trans (le_of_eq ?_)
  rw [te, Finset.sum_insert (by simp [yo.symm, zo.symm]), Finset.sum_insert (by simp [zy.symm]), Finset.sum_singleton, Fin.sum_univ_three, add_assoc]
  rfl

/-- **The hand part of 056ad**: every system of the situation gives a form, for any number `H ≥ 1` of ordinary mates of `X`. -/
theorem form (h1 : 1 ≤ H) {m : ℕ} (I : Interiors m) (B : LastPattern.EightBound) :
    ∃ (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), Form 𝔾 place p l H m := by
  obtain ⟨p, e, p0, he, hp, m1, m2, best⟩ := S.choose h1
  have hx := ks_rays S.ks
  have P := placed_of hx he hp
  have m3 : mul 𝔾 (p 0) = 3 := by rw [p0]; exact S.three
  have f5 := fun v => five_free S.ks S.twelve.order v
  have T := S.twelve.twelve
  have o1 : (𝔾).Adj (p 0) (p 1) := P.axes_adj (by decide)
  have extra_ne : ∀ a, Extra 𝔾 (p 0) a → a ≠ p 1 := fun a ha q => ha.2 ⟨_, P.frame_base, Finset.mem_image_of_mem _ (Finset.mem_univ _),
    q ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  refine ⟨placeOf x e, p, logOf x e, ⟨P, ⟨S.order, S.twelve.order⟩, T, ⟨m3, m1, m2⟩, fun v hv => ⟨S.one_le v, S.others v (p0 ▸ hv)⟩,
    by rw [p0]; exact S.mates, by rw [p0]; exact S.single, by rw [p0]; exact S.count, by rw [p0]; exact best,
    TwoHighStars.interiors_ge I S.ks S.twelve.order he, fun t ht => TwoHighStars.degree_bound I S.ks S.twelve.order ht, f5,
    fun i => groups_of hx he hp S.ks i (f5 _), fun i a b s s' ha hb hab q q' => spread S.ks he hp i ha hb hab q q', axes_bound S.ks he hp, five_twice S.ks,
    fun v hv => ?_, fun v hv hz => TwoHighStars.ordinary_extra S.ks S.twelve.critical (S.one_le v) hz, by rw [p0]; exact S.high,
    by rw [p0]; exact fun v w => S.no_target, fun a b ha hb ab ma mb => one_source S.ks o1 (by rw [T, m1]) ha hb ab ma mb (extra_ne a ha) (extra_ne b hb),
    fun v av hv => private_active S.ks (by rw [T, m3]) av hv, fun v av hv t ht vt hq => ordinary_active S.ks (by rw [T, m3]) av hv ht vt hq,
    S.system.load1, fun v w a => ?_, fun v z a => ?_, fun t ht => ?_, fun t t' ht ht' n u hu v hv au av => S.low_pair B p0 ht ht' n hu hv au av⟩, unc S.ks⟩
  · obtain ⟨w, h1, h2⟩ := private_extra S.twelve.critical S.ks hv
    exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩
  · have := pair_load_bound S.ks a.1 a.2
    rw [T] at this; omega
  · have := second_inequality S.ks a
    rw [T] at this; omega
  · have := TwoHighStars.rule_B S.ks ht
    rw [T] at this; omega

end Star
end ThreeWings
