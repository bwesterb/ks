import FlatTwelve.Statement
import ThreeWings.Frame
import SixUntouched.Main

/-!
# From a system to a form (math-model 056af, section 1)

* `choose_wide`: a base `{X, Y, Z}` with `Y` in two bases, `d` as large as possible, and then `k(Y) + k(Z)` as large as possible, as an orthonormal frame;
* `form_of`: every condition of a form holds for it.
The facts themselves are those of `ThreeWings` (056ad); new are the choice and the bounds from 057zh.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult FourteenInterior
open TwelveInterior hiding pos
open SevenApart30
open TwoThreefold CommonMate
open TwoHighStars (sharedMates sideRays Interiors)
open ThreeWings (Star Winged axes_bound one_source private_active ordinary_active)

namespace FlatTwelve

open Place

variable {V : Type} [Fintype V] {x : V → E} {o : V} {H : ℕ}

local notation "𝔾" => orthGraph x

/-- **The choice of the wing**, with its rays in the order `X`, `Y` (in two bases), `Z` (in one). -/
theorem choose_wide (S : Star x o H) (h1 : 1 ≤ H) : ∃ (p : Fin 3 → V) (e : Fin 3 → E), p 0 = o ∧ Orthonormal ℝ e ∧ (∀ i, OnLine x (e i) (p i)) ∧
    mul 𝔾 (p 1) = 2 ∧ mul 𝔾 (p 2) = 1 ∧ (∀ t, Winged 𝔾 o t → support 𝔾 o t ≤ support 𝔾 o (Finset.univ.image p)) ∧
    ∀ t, Winged 𝔾 o t → support 𝔾 o t = support 𝔾 o (Finset.univ.image p) → ∑ v ∈ t, load 𝔾 v ≤ ∑ i, load 𝔾 (p i) := by
  have ne : ((bases 𝔾).filter fun t => Winged 𝔾 o t).Nonempty := by
    have := S.count
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < sharedMates 𝔾 o by omega)
    obtain ⟨-, a, ⟨t, ht, ot, yt⟩, m⟩ := Finset.mem_filter.1 hy
    have := S.others y a.ne'
    exact ⟨t, Finset.mem_filter.2 ⟨ht, ht, ot, y, yt, by omega⟩⟩
  obtain ⟨t₀, ht₀, max₀⟩ := Finset.exists_max_image _ (fun t => support 𝔾 o t) ne
  obtain ⟨t, ht, max⟩ := Finset.exists_max_image (((bases 𝔾).filter fun t => Winged 𝔾 o t).filter fun t => support 𝔾 o t = support 𝔾 o t₀)
    (fun t => ∑ v ∈ t, load 𝔾 v) ⟨t₀, Finset.mem_filter.2 ⟨ht₀, rfl⟩⟩
  obtain ⟨ht, dt⟩ := Finset.mem_filter.1 ht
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
  have tp : Finset.univ.image p = t := by
    rw [te]; ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Finset.mem_insert, Finset.mem_singleton, p]
    simp [eq_comm]
  refine ⟨p, _, rfl, unit_orthonormal h0 ho, fun i => (unit_onLine h0).2 ⟨1, (one_smul _ _).symm⟩, my, mz, fun s hs => ?_, fun s hs e => ?_⟩
  · rw [tp, dt]; exact max₀ s (Finset.mem_filter.2 ⟨hs.1, hs⟩)
  · rw [tp, dt] at e
    refine (max s (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hs.1, hs⟩, e⟩)).trans (le_of_eq ?_)
    rw [te, Finset.sum_insert (by simp [yo.symm, zo.symm]), Finset.sum_insert (by simp [zy.symm]), Finset.sum_singleton, Fin.sum_univ_three, add_assoc]
    rfl

/-- **The hand part of 056af and 056ag**: every system of the situation gives a form with `b = k(X)`; 29 or 30 rays, any number `H ≥ 1` of ordinary mates,
any `b`. -/
theorem form_of (S : Star x o H) (h1 : 1 ≤ H) {m : ℕ} (I : Interiors m) (B : LastPattern.EightBound) (L : SixUntouched.LoadBound) :
    ∃ (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), Form 𝔾 place p l (Fintype.card V) H (load 𝔾 o) m := by
  obtain ⟨p, e, p0, he, hp, m1, m2, wide, best⟩ := choose_wide S h1
  have hx := ks_rays S.ks
  have P := placed_of hx he hp
  have m3 : mul 𝔾 (p 0) = 3 := by rw [p0]; exact S.three
  have T := S.twelve.twelve
  have L := fun v => L x S.ks S.twelve.order v
  rw [T] at L
  have f6 : ∀ v, 6 ≤ (free 𝔾 v).card := fun v => by
    have := SixUntouched.free_card_eq ⟨S.ks.ne_zero, S.ks.not_parallel⟩ v
    have := L v
    omega
  have f5 : ∀ v, 5 ≤ (free 𝔾 v).card := fun v => (Nat.le_succ 5).trans (f6 v)
  have o1 : (𝔾).Adj (p 0) (p 1) := P.axes_adj (by decide)
  have extra_ne : ∀ a, Extra 𝔾 (p 0) a → a ≠ p 1 := fun a ha q => ha.2 ⟨_, P.frame_base, Finset.mem_image_of_mem _ (Finset.mem_univ _),
    q ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  refine ⟨placeOf x e, p, logOf x e, ⟨P, rfl, T, ⟨m3, m1, m2⟩, fun v hv => ⟨S.one_le v, S.others v (p0 ▸ hv)⟩,
    by rw [p0]; exact S.mates, by rw [p0]; exact S.single, by rw [p0]; exact S.count, by rw [p0], by rw [p0]; exact wide, by rw [p0]; exact best,
    TwoHighStars.interiors_ge I S.ks S.twelve.order he, fun t ht => TwoHighStars.degree_bound I S.ks S.twelve.order ht, f6,
    fun i => groups_of hx he hp S.ks i (f5 _), fun i a b s s' ha hb hab q q' => ThreeWings.spread S.ks he hp i ha hb hab q q', axes_bound S.ks he hp,
    fun v hv => ?_, fun v hv hz => TwoHighStars.ordinary_extra S.ks S.twelve.critical (S.one_le v) hz, by rw [p0]; exact S.high,
    by rw [p0]; exact fun v w => S.no_target, fun a b ha hb ab ma mb => one_source S.ks o1 (by rw [T, m1]) ha hb ab ma mb (extra_ne a ha) (extra_ne b hb),
    fun v av hv => private_active S.ks (by rw [T, m3]) av hv, fun v av hv t ht vt hq => ordinary_active S.ks (by rw [T, m3]) av hv ht vt hq,
    fun v => by have := L v; omega, fun v w a => ?_, fun v z a => ?_, fun t ht => ?_,
    fun t t' ht ht' n u hu v hv au av => S.low_pair B p0 ht ht' n hu hv au av⟩, unc S.ks⟩
  · obtain ⟨w, h1, h2⟩ := private_extra S.twelve.critical S.ks hv
    exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩
  · have := pair_load_bound S.ks a.1 a.2
    rw [T] at this; omega
  · have := second_inequality S.ks a
    rw [T] at this; omega
  · have := TwoHighStars.rule_B S.ks ht
    rw [T] at this; omega

end FlatTwelve
