import IntegralRank.Smith
import Dodecahedral.Examples

/-!
# The dodecahedron has one factor 2 (057zzax, section 4)

READ THIS.  `dodecahedralFactor`: exactly one factor is 2, the others are 1.  Instead of a minor with absolute value two: `twice`: if a multiple of an integer vector `w` is in the row lattice then `2 w` is.  (Modulo
the multiple the coefficients of the two bases at a ray are opposite, and the dual has an odd cycle.)  So every factor divides 2, and the rank over two elements is one less.
`no_more`: on at most 31 real rays there is no base besides the 20.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays same noSquare)
open EvenBases (mult used)
open EvenBases.Dodecahedron (face twenty faces)
open ModularRank

namespace IntegralRank

variable {V : Type} [DecidableEq V] {f : Fin 30 → V}

/-- The bases of the copy. -/
def img (f : Fin 30 → V) (k : Fin 20) : Finset V := (univ.image (face k)).image f

theorem mem_copy {t : Finset V} : t ∈ twenty.image (Finset.image f) ↔ ∃ k, img f k = t := by
  rw [mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩; obtain ⟨k, rfl⟩ := Dodecahedral.mem_twenty'.1 hs; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨_, Dodecahedral.mem_twenty'.2 ⟨k, rfl⟩, rfl⟩

theorem copy_range {R : Type*} [Zero R] [One R] : row R '' ((twenty.image (Finset.image f) : Finset (Finset V)) : Set (Finset V)) = Set.range fun k => row R (img f k) := by
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩; obtain ⟨k, rfl⟩ := mem_copy.1 (mem_coe.1 ht); exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨_, mem_coe.2 (mem_copy.2 ⟨k, rfl⟩), rfl⟩

section
variable (inj : Function.Injective f)
include inj

theorem mem_img (v : Fin 30) (k : Fin 20) : f v ∈ img f k ↔ v ∈ univ.image (face k) := by
  rw [img, mem_image]; exact ⟨fun ⟨w, h, e⟩ => inj e ▸ h, fun h => ⟨v, h, rfl⟩⟩

/-- Entry of a combination of the 20 rows at a ray. -/
theorem combo {R : Type*} [CommRing R] (c : Fin 20 → R) (v : Fin 30) : (∑ k, c k • row R (img f k)) (f v) = c (Dodecahedral.two v 0) + c (Dodecahedral.two v 1) := by
  rw [Finset.sum_apply]
  have e : ∀ k, (c k • row R (img f k)) (f v) = (if k = Dodecahedral.two v 0 then c k else 0) + if k = Dodecahedral.two v 1 then c k else 0 := fun k => by
    rw [Pi.smul_apply, smul_eq_mul, row]
    simp only [mem_img inj, Dodecahedral.two_ok]
    by_cases h0 : k = Dodecahedral.two v 0
    · have h1 : k ≠ Dodecahedral.two v 1 := fun h => Dodecahedral.two_ne v (h0.symm.trans h)
      rw [ite_eq_left (Or.inl h0), ite_eq_left h0, ite_eq_right h1]; ring
    · by_cases h1 : k = Dodecahedral.two v 1
      · rw [ite_eq_left (Or.inr h1), ite_eq_right h0, ite_eq_left h1]; ring
      · rw [ite_eq_right fun h => h.elim h0 h1, ite_eq_right h0, ite_eq_right h1]; ring
  rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_ite_eq' univ, sum_ite_eq' univ]; simp

omit inj in
/-- A dependence over any commutative ring is determined by one coefficient (`Dodecahedral.dependence` for fields). -/
theorem dependence {R : Type*} [CommRing R] {c : Fin 20 → R} (h : ∀ v, c (Dodecahedral.two v 0) + c (Dodecahedral.two v 1) = 0) : ∀ k, c k = (-1) ^ Dodecahedral.depth k * c 0 := by
  have : ∀ n k, Dodecahedral.depth k = n → c k = (-1) ^ Dodecahedral.depth k * c 0 := fun n => by
    induction n with
    | zero => intro k e; rcases Dodecahedral.tree k with rfl | ⟨t, -⟩
              · rw [Dodecahedral.depth_zero]; simp
              · omega
    | succ n ih =>
      intro k e; rcases Dodecahedral.tree k with rfl | ⟨t, u⟩
      · rw [Dodecahedral.depth_zero] at e; omega
      · have p := ih (Dodecahedral.parent k) (by omega)
        have z := h (Dodecahedral.via k)
        rw [t, pow_succ]
        rcases u with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rw [u1, u2, p] at z <;> linear_combination z
  exact fun k => this _ k rfl

omit inj in
theorem two_zero {R : Type*} [CommRing R] {c : Fin 20 → R} (h : ∀ v, c (Dodecahedral.two v 0) + c (Dodecahedral.two v 1) = 0) (k : Fin 20) : 2 * c k = 0 := by
  have d := dependence h
  have z := h 4
  have q : ((-1 : R) ^ Dodecahedral.depth (Dodecahedral.two 4 0)) * (-1) ^ Dodecahedral.depth (Dodecahedral.two 4 1) = 1 := by
    rw [← pow_add]; exact (Nat.even_iff.2 Dodecahedral.odd_edge).neg_one_pow
  have q' : ((-1 : R) ^ Dodecahedral.depth (Dodecahedral.two 4 0)) * (-1) ^ Dodecahedral.depth (Dodecahedral.two 4 0) = 1 := by rw [← pow_add]; exact (Even.add_self _).neg_one_pow
  rw [d (Dodecahedral.two 4 0), d (Dodecahedral.two 4 1)] at z
  have c0 : 2 * c 0 = 0 := by linear_combination ((-1 : R) ^ Dodecahedral.depth (Dodecahedral.two 4 0)) * z - c 0 * q - c 0 * q'
  rw [d k]; linear_combination (-1) ^ Dodecahedral.depth k * c0

/-- **Twice the saturation is in the lattice.** -/
theorem twice {m : ℤ} (m0 : m ≠ 0) {w : V → ℤ} (h : m • w ∈ lattice (twenty.image (Finset.image f))) : (2 : ℤ) • w ∈ lattice (twenty.image (Finset.image f)) := by
  rw [lattice, copy_range, Submodule.mem_span_range_iff_exists_fun] at h ⊢
  obtain ⟨c, hc⟩ := h
  have key : ∀ k, m ∣ 2 * c k := fun k => by
    have := two_zero (R := ZMod m.natAbs) (c := fun k => (c k : ZMod m.natAbs)) (fun v => ?_) k
    · have e : ((2 * c k : ℤ) : ZMod m.natAbs) = 0 := by push_cast; exact this
      exact Int.natAbs_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    · have := congrFun hc (f v)
      rw [combo inj] at this
      have e : ((c (Dodecahedral.two v 0) + c (Dodecahedral.two v 1) : ℤ) : ZMod m.natAbs) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natAbs_dvd.2 ⟨w (f v), by rw [this]; rfl⟩)
      push_cast at e; exact e
  choose d hd using key
  refine ⟨d, ?_⟩
  ext v
  have := congrFun hc v
  rw [Finset.sum_apply] at this ⊢
  simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
  refine mul_left_cancel₀ m0 ?_
  rw [mul_sum, sum_congr rfl fun k _ => (by rw [← mul_assoc, ← hd, mul_assoc] : m * (d k * row ℤ (img f k) v) = 2 * (c k * row ℤ (img f k) v)), ← mul_sum, this]; ring

/-- The rank of the copy. -/
theorem copy_rank (K : Type) [Field K] : rowRank K (twenty.image (Finset.image f)) = Module.finrank K (Submodule.span K (Set.range fun k => Dodecahedral.row K (univ.image (face k)))) := by
  let L : (Fin 30 → K) →ₗ[K] V → K := Function.ExtendByZero.linearMap K f
  have hL : Function.Injective L := fun a b h => funext fun v => by
    have := congrFun h (f v)
    simpa [L, inj.extend_apply] using this
  have e : ∀ k, L (Dodecahedral.row K (univ.image (face k))) = row K (img f k) := fun k => by
    ext v
    change Function.extend f _ 0 v = _
    by_cases h : ∃ w, f w = v
    · obtain ⟨w, rfl⟩ := h
      rw [inj.extend_apply]; simp only [Dodecahedral.row, row, mem_img inj]
    · rw [Function.extend_apply' _ _ _ h, row, ite_eq_right]; rfl
      intro m; obtain ⟨w, -, e⟩ := mem_image.1 m; exact h ⟨w, e⟩
  have k := (Submodule.equivMapOfInjective L hL (Submodule.span K (Set.range fun k => Dodecahedral.row K (univ.image (face k))))).finrank_eq
  rw [Submodule.map_span, ← Set.range_comp, show (⇑L ∘ fun k => Dodecahedral.row K (univ.image (face k))) = fun k => row K (img f k) from funext e] at k
  rw [rowRank, copy_range]; exact k.symm

theorem copy_two : rowRank (ZMod 2) (twenty.image (Finset.image f)) = 19 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [copy_rank inj]; exact (Dodecahedral.ranks (ZMod 2)).1 CharTwo.two_eq_zero
theorem copy_real : rowRank ℝ (twenty.image (Finset.image f)) = 20 := by rw [copy_rank inj]; exact (Dodecahedral.ranks ℝ).2 two_ne_zero

theorem card_copy : (twenty.image (Finset.image f)).card = 20 := by rw [card_image_of_injective _ (image_injective inj), EvenBases.Dodecahedron.card_twenty]

/-- **No further base** among at most 31 real rays. -/
theorem no_more [Fintype V] {x : V → E} (hx : RealRays x) (n : Fintype.card V ≤ 31) (h : ∀ t ∈ twenty.image (Finset.image f), (orthGraph x).IsNClique 3 t) {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) :
    t ∈ twenty.image (Finset.image f) := by
  have pl : Dodecahedral.Placement (x ∘ f) := ⟨⟨fun v => hx.1 _, fun v w vw => hx.2 _ _ fun e => vw (inj e)⟩, fun k i j ij => by
    refine ((h _ (mem_copy.2 ⟨k, rfl⟩)).isClique (mem_coe.2 ((mem_img inj _ _).2 (mem_image_of_mem _ (mem_univ i)))) (mem_coe.2 ((mem_img inj _ _).2 (mem_image_of_mem _ (mem_univ j)))) fun e => ?_).2
    exact (faces k i j ij).1 (inj e)⟩
  have two : 1 < (t ∩ univ.image f).card := by
    have a := card_sdiff_add_card_inter t (univ.image f)
    have b : (t \ univ.image f).card ≤ (univ \ univ.image f).card := card_le_card (sdiff_subset_sdiff (subset_univ _) subset_rfl)
    rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ inj, card_univ, card_univ, Fintype.card_fin] at b
    rw [ht.card_eq] at a; omega
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 two
  rw [mem_inter] at ha hb
  obtain ⟨ha, ha'⟩ := ha; obtain ⟨hb, hb'⟩ := hb
  obtain ⟨i, -, rfl⟩ := mem_image.1 ha'; obtain ⟨j, -, rfl⟩ := mem_image.1 hb'
  obtain ⟨-, k, p, q, -, rfl, rfl⟩ := (Dodecahedral.no_extra pl i j).1 ⟨fun e => ab (congrArg f e), (ht.isClique ha hb ab).2⟩
  have m : img f k ∈ twenty.image (Finset.image f) := mem_copy.2 ⟨k, rfl⟩
  exact same (noSquare hx.1 hx.2) ht (h _ m) ab ha hb ((mem_img inj _ _).2 (mem_image_of_mem _ (mem_univ p))) ((mem_img inj _ _).2 (mem_image_of_mem _ (mem_univ q))) ▸ m
end

/-- **One factor 2.** -/
theorem dodecahedralFactor : DodecahedralFactor := by
  rintro V _ _ T ⟨f, inj, rfl⟩ n S
  classical
  have n20 : n = 20 := by rw [← rank_real S, copy_real inj]
  have dv : ∀ i, S.a i ∣ 2 := fun i => by
    have m : (2 : ℤ) • S.bM (S.f i) ∈ lattice (twenty.image (Finset.image f)) := twice inj (factor_ne S i) (by rw [← S.snf]; exact (S.bN i).2)
    have := S.repr_apply_embedding_eq_repr_smul (m := ⟨_, m⟩) (i := i)
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at this
    exact ⟨_, this⟩
  have ab : ∀ i, |S.a i| = 1 ∨ |S.a i| = 2 := fun i => by
    have h1 := Int.le_of_dvd (by norm_num) ((abs_dvd _ _).2 (dv i))
    have h2 := abs_pos.2 (factor_ne S i); omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have c := rank_count (K := ZMod 2) S
  rw [copy_two inj] at c
  have one : (univ.filter fun i => ¬(S.a i : ZMod 2) ≠ 0).card = 1 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => (S.a i : ZMod 2) ≠ 0
    rw [card_univ, Fintype.card_fin] at this
    have c' : (univ.filter fun i => (S.a i : ZMod 2) ≠ 0).card = 19 := by convert c.symm
    omega
  have ev : ∀ i, (S.a i : ZMod 2) = 0 ↔ |S.a i| = 2 := fun i => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro d; have := (dvd_abs _ _).2 d; rcases ab i with e | e <;> [(rw [e] at this; norm_num at this); exact e]
    · intro e; exact (dvd_abs _ _).1 (by rw [e]; norm_num)
  obtain ⟨i, hi⟩ := card_eq_one.1 one
  have mem : ∀ j, (S.a j : ZMod 2) = 0 ↔ j = i := fun j => by
    rw [← mem_singleton (a := i), ← hi, mem_filter]; simp
  exact ⟨n20, i, (ev i).1 ((mem i).2 rfl), fun j ji => (ab j).resolve_right fun k => ji ((mem j).1 ((ev j).2 k))⟩

end IntegralRank
