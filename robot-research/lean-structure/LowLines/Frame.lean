import OrdinaryInteriors.Main

/-! # `OrdinaryInteriors.form_of` with the base of the frame

The proof is that of `OrdinaryInteriors.form_of` (M274); the statement there does not say that `t` is the base of the frame `p`. -/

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

namespace LowLines

open OrdinaryInteriors
open Place
variable {V : Type} [Fintype V] {x : V → E}
local notation "𝔾" => orthGraph x

theorem form_image (I : Interiors 15) (L : SixUntouched.LoadBound) (S : Twelve x) (flat : ∀ v, mul 𝔾 v ≤ 2) {t : Finset V} (ht : t ∈ bases 𝔾)
    (two : ∀ v ∈ t, mul 𝔾 v = 2) :
    ∃ (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), Form 𝔾 place p l (Fintype.card V) (outside 𝔾 t).card ∧ t = Finset.univ.image p := by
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
  refine ⟨placeOf x e, p, logOf x e, ⟨⟨P, rfl, T, fun i => two _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), fun v => ⟨S.one_le v, flat v⟩, by rw [repeated_eq P],
    fun t ht => ?_, f6, fun i => groups_of hx he hp S.ks i ((Nat.le_succ 5).trans (f6 _)),
    fun i a b s s' ha hb hab q q' => ThreeWings.spread S.ks he hp i ha hb hab q q', axes_bound S.ks he hp,
    fun v hv => ?_, fun v hv hz => TwoHighStars.ordinary_extra S.ks S.critical (S.one_le v) hz,
    fun v => by have := L v; omega, fun v w a => ?_, fun t ht => ?_⟩, unc S.ks⟩, rfl⟩
  · have := TwoHighStars.degree_bound I S.ks S.order ht; omega
  · obtain ⟨w, h1, h2⟩ := private_extra S.critical S.ks hv
    exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩
  · have := pair_load_bound S.ks a.1 a.2
    rw [T] at this; omega
  · have := TwoHighStars.rule_B S.ks ht
    rw [T] at this; omega

end LowLines
