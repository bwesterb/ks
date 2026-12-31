import FiveMoreRays.Bits
import FiveMoreRays.Reduce

/-!
# Residues of exact coordinates

A ring `R` (in the applications `ℤ[√q]`) lies in the real numbers by `φ`, and `ρ` reduces it modulo `2^61 - 1`.  A
right angle of the real rays is an equation in `R`, so the residues satisfy it, too.
-/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace FiveMoreRays.Machine

/-- The exact coordinates behind a starting system `S` whose rays are `l 0, ..., l (n-1)`. -/
structure Geo (S : Sy) {Y : Type} (y : Y → E) (l : ℕ → Y) where
  R : Type
  inst : CommRing R
  φ : R →+* ℝ
  ρ : R →+* ZMod M61
  D : Fin 3 → R
  A : (Fin 3 → ℝ) →ₗ[ℝ] E
  hy : IsRays y
  inj : Function.Injective φ
  D0 : ∀ k, D k ≠ 0
  surj : Function.Surjective A
  inner : ∀ u v, ⟪A u, A v⟫_ℝ = ∑ k, φ (D k) * u k * v k
  Sa : (S.a : ZMod M61) = ρ (D 0)
  Sb : (S.b : ZMod M61) = ρ (D 1)
  Sc : (S.c : ZMod M61) = ρ (D 2)
  co : ℕ → Fin 3 → R
  rep : ∀ i < S.n, ∃ c : ℝ, c ≠ 0 ∧ y (l i) = c • A fun k => φ (co i k)
  cX : ∀ i < S.n, (get S.X i : ZMod M61) = ρ (D 0 * co i 0)
  cY : ∀ i < S.n, (get S.Y i : ZMod M61) = ρ (D 1 * co i 1)
  cZ : ∀ i < S.n, (get S.Z i : ZMod M61) = ρ (D 2 * co i 2)
  X26 : S.X = pack 128 26 (get S.X)
  Y26 : S.Y = pack 128 26 (get S.Y)
  Z26 : S.Z = pack 128 26 (get S.Z)
  n26 : S.n ≤ 26

attribute [instance] Geo.inst

variable {S : Sy} {Y : Type} {y : Y → E} {l : ℕ → Y} (H : Geo S y l)
namespace Geo

/-- The ray `r` has the exact coordinates `v`. -/
def Rep (r : Y) (v : Fin 3 → H.R) : Prop := ∃ c : ℝ, c ≠ 0 ∧ y r = c • H.A fun k => H.φ (v k)

/-- The number `a` is a residue of `x`. -/
def Cong (a : ℕ) (x : H.R) : Prop := a ≤ M61 ∧ (a : ZMod M61) = H.ρ x

/-- Scaled coordinates of the ray `r`. -/
def CdOK (d : Cd) (r : Y) : Prop :=
  ∃ v, H.Rep r v ∧ H.Cong d.x (H.D 0 * v 0) ∧ H.Cong d.y (H.D 1 * v 1) ∧ H.Cong d.z (H.D 2 * v 2)

/-- Coordinates of the ray `r`. -/
def EnC (e : En) (r : Y) : Prop := ∃ v, H.Rep r v ∧ H.Cong e.u (v 0) ∧ H.Cong e.v (v 1) ∧ H.Cong e.w (v 2)

variable {H}

lemma orth_iff {r s : Y} {v w : Fin 3 → H.R} (hv : H.Rep r v) (hw : H.Rep s w) :
    Orth y r s ↔ H.D 0 * v 0 * w 0 + H.D 1 * v 1 * w 1 + H.D 2 * v 2 * w 2 = 0 := by
  obtain ⟨c, hc, e⟩ := hv
  obtain ⟨d, hd, e'⟩ := hw
  unfold Orth
  rw [e, e', real_inner_smul_left, real_inner_smul_right, H.inner, Fin.sum_univ_three]
  simp only [mul_eq_zero, hc, hd, false_or]
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add]
  exact map_eq_zero_iff H.φ H.inj

lemma mod_zero {a : ℕ} (h : (a : ZMod M61) = 0) : a % M61 = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a M61).1 h)

lemma perp_true {e : En} {d : Cd} {r s : Y} (he : H.EnC e r) (hd : H.CdOK d s) (o : Orth y r s) : perp e d = true := by
  obtain ⟨v, rv, ⟨-, h1⟩, ⟨-, h2⟩, ⟨-, h3⟩⟩ := he
  obtain ⟨w, rw', ⟨-, k1⟩, ⟨-, k2⟩, ⟨-, k3⟩⟩ := hd
  have h := (orth_iff rv rw').1 o
  unfold perp
  rw [Nat.beq_eq]
  apply mod_zero
  change ((e.u * d.x + e.v * d.y + e.w * d.z : ℕ) : ZMod M61) = 0
  push_cast
  rw [h1, h2, h3, k1, k2, k3, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_zero H.ρ, ← h]
  congr 1; ring

lemma get_le (X i : ℕ) : get X i ≤ M61 := Nat.and_le_right

lemma mask_true {u v w : ℕ} {r : Y} {x : Fin 3 → H.R} (hr : H.Rep r x) (h1 : H.Cong u (x 0)) (h2 : H.Cong v (x 1))
    (h3 : H.Cong w (x 2)) {i : ℕ} (hi : i < S.n) (o : Orth y r (l i)) : (mask S u v w).testBit i = true := by
  have h := (orth_iff hr (H.rep i hi)).1 o
  unfold mask
  rw [tb_land, tb_low, decide_eq_true hi, Bool.and_true]
  have e : Nat.add (Nat.add (Nat.mul u S.X) (Nat.mul v S.Y)) (Nat.mul w S.Z) =
      pack 128 26 fun i => u * get S.X i + v * get S.Y i + w * get S.Z i := by
    change u * S.X + v * S.Y + w * S.Z = _
    conv_lhs => rw [H.X26, H.Y26, H.Z26]
    rw [mul_pack, mul_pack, mul_pack, pack_add, pack_add]
  rw [e]
  refine zero_pack ?_ (hi.trans_le H.n26) ?_
  · intro i _
    have hM : M61 = 2305843009213693951 := rfl
    have a1 := Nat.mul_le_mul h1.1 (get_le S.X i)
    have a2 := Nat.mul_le_mul h2.1 (get_le S.Y i)
    have a3 := Nat.mul_le_mul h3.1 (get_le S.Z i)
    have : M61 * M61 + M61 * M61 + M61 * M61 < 2 ^ 127 := by rw [hM]; norm_num
    omega
  · apply mod_zero
    push_cast
    rw [h1.2, h2.2, h3.2, H.cX i hi, H.cY i hi, H.cZ i hi, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add,
      ← map_zero H.ρ, ← h]
    congr 1; ring

lemma mask_lt {u v w t : ℕ} (h : (mask S u v w).testBit t = true) : t < S.n := by
  unfold mask at h
  rw [tb_land, tb_low] at h
  simp at h; exact h.2

lemma cong_det {a b c d : ℕ} {x z x' z' : H.R} (h1 : H.Cong a x) (h2 : H.Cong b z) (h3 : H.Cong c x') (h4 : H.Cong d z') :
    H.Cong (det a b c d) (x * z - x' * z') := by
  refine ⟨(Nat.mod_lt _ (by decide)).le, ?_⟩
  change (((a * b + (M61 - c) * d) % M61 : ℕ) : ZMod M61) = _
  rw [ZMod.natCast_mod]
  push_cast [Nat.cast_sub h3.1]
  rw [ZMod.natCast_self, h1.2, h2.2, h3.2, h4.2, map_sub, map_mul, map_mul]; ring

/-- The common perpendicular of two rays has the cross product as coordinates. -/
lemma rep_cross {r a b : Y} {v w : Fin 3 → H.R} (ha : H.Rep a v) (hb : H.Rep b w) (hab : a ≠ b) (oa : Orth y r a)
    (ob : Orth y r b) : H.Rep r ![H.D 1 * v 1 * (H.D 2 * w 2) - H.D 2 * v 2 * (H.D 1 * w 1),
      H.D 2 * v 2 * (H.D 0 * w 0) - H.D 0 * v 0 * (H.D 2 * w 2), H.D 0 * v 0 * (H.D 1 * w 1) - H.D 1 * v 1 * (H.D 0 * w 0)] := by
  obtain ⟨c, hc, ea⟩ := ha
  obtain ⟨d, hd, eb⟩ := hb
  obtain ⟨u, hu⟩ := H.surj (y r)
  have Dk : ∀ k, H.φ (H.D k) ≠ 0 := fun k h => H.D0 k ((map_eq_zero_iff H.φ H.inj).1 h)
  have o1 : ∑ k, H.φ (H.D k) * u k * H.φ (v k) = 0 := by
    have : ⟪H.A u, c • H.A fun k => H.φ (v k)⟫_ℝ = 0 := by rw [hu, ← ea]; exact oa
    rw [real_inner_smul_right, H.inner] at this
    exact (mul_eq_zero.1 this).resolve_left hc
  have o2 : ∑ k, H.φ (H.D k) * u k * H.φ (w k) = 0 := by
    have : ⟪H.A u, d • H.A fun k => H.φ (w k)⟫_ℝ = 0 := by rw [hu, ← eb]; exact ob
    rw [real_inner_smul_right, H.inner] at this
    exact (mul_eq_zero.1 this).resolve_left hd
  rw [Fin.sum_univ_three] at o1 o2
  set p : Fin 3 → ℝ := fun k => H.φ (H.D k) * H.φ (v k) with hp
  set q : Fin 3 → ℝ := fun k => H.φ (H.D k) * H.φ (w k) with hq
  set n : Fin 3 → ℝ := ![p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0] with hn
  have o1' : u 0 * p 0 + u 1 * p 1 + u 2 * p 2 = 0 := by rw [← o1]; simp only [hp]; ring
  have o2' : u 0 * q 0 + u 1 * q 1 + u 2 * q 2 = 0 := by rw [← o2]; simp only [hq]; ring
  have n0 : n 0 = p 1 * q 2 - p 2 * q 1 := rfl
  have n1 : n 1 = p 2 * q 0 - p 0 * q 2 := rfl
  have n2 : n 2 = p 0 * q 1 - p 1 * q 0 := rfl
  have c01 : n 0 * u 1 = n 1 * u 0 := by rw [n0, n1]; linear_combination q 2 * o1' - p 2 * o2'
  have c02 : n 0 * u 2 = n 2 * u 0 := by rw [n0, n2]; linear_combination p 1 * o2' - q 1 * o1'
  have c12 : n 1 * u 2 = n 2 * u 1 := by rw [n1, n2]; linear_combination q 0 * o1' - p 0 * o2'
  have hne : ∃ k, n k ≠ 0 := by
    by_contra hall
    push Not at hall
    have e0 := hall 0; have e1 := hall 1; have e2 := hall 2
    rw [n0] at e0; rw [n1] at e1; rw [n2] at e2
    have hpne : ∃ k, p k ≠ 0 := by
      by_contra h
      push Not at h
      apply H.hy.ne_zero a
      rw [ea, show (fun k => H.φ (v k)) = 0 from funext fun k => (mul_eq_zero.1 (h k)).resolve_left (Dk k), map_zero, smul_zero]
    obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ k, q k = t * p k := by
      obtain ⟨k, hk⟩ := hpne
      refine ⟨q k / p k, fun j => ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff hk]
      fin_cases k <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    have hw : (fun k => H.φ (w k)) = t • fun k => H.φ (v k) := by
      funext k
      have := ht k
      simp only [hp, hq] at this
      have : H.φ (H.D k) * (H.φ (w k) - t * H.φ (v k)) = 0 := by linear_combination this
      have := (mul_eq_zero.1 this).resolve_left (Dk k)
      simp only [Pi.smul_apply, smul_eq_mul]; linarith
    refine H.hy.not_parallel a b hab (d * t / c) ?_
    rw [eb, ea, hw, map_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hc]
  obtain ⟨k, hk⟩ := hne
  have hu' : u = (u k / n k) • n := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hk]
    fin_cases k <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have hnv : (fun k => H.φ ((![H.D 1 * v 1 * (H.D 2 * w 2) - H.D 2 * v 2 * (H.D 1 * w 1),
      H.D 2 * v 2 * (H.D 0 * w 0) - H.D 0 * v 0 * (H.D 2 * w 2), H.D 0 * v 0 * (H.D 1 * w 1) - H.D 1 * v 1 * (H.D 0 * w 0)] :
        Fin 3 → H.R) k)) = n := by
    funext k
    fin_cases k <;> simp [n0, n1, n2, hp, hq]
  refine ⟨u k / n k, ?_, ?_⟩
  · intro h0
    apply H.hy.ne_zero r
    rw [← hu, hu', h0, zero_smul, map_zero]
  · rw [hnv, ← map_smul, ← hu', hu]

lemma enC_cr {i j : ℕ} {p q : Cd} {r a b : Y} (hp : H.CdOK p a) (hq : H.CdOK q b) (hab : a ≠ b) (oa : Orth y r a)
    (ob : Orth y r b) : H.EnC (cr S i j p q) r ∧ (∀ k < S.n, Orth y r (l k) → (cr S i j p q).m.testBit k = true) ∧
      ∀ t, (cr S i j p q).m.testBit t = true → t < S.n := by
  obtain ⟨v, rv, p0, p1, p2⟩ := hp
  obtain ⟨w, rw', q0, q1, q2⟩ := hq
  have hr := rep_cross rv rw' hab oa ob
  have c0 := cong_det p1 q2 p2 q1
  have c1 := cong_det p2 q0 p0 q2
  have c2 := cong_det p0 q1 p1 q0
  exact ⟨⟨_, hr, c0, c1, c2⟩, fun k hk o => mask_true hr c0 c1 c2 hk o, fun t ht => mask_lt ht⟩

lemma cdOK_cdE {e : En} {r : Y} (h : H.EnC e r) : H.CdOK (cdE S e) r := by
  obtain ⟨v, rv, h1, h2, h3⟩ := h
  have key : ∀ {a b : ℕ} {x z : H.R}, (a : ZMod M61) = H.ρ x → H.Cong b z → H.Cong (Nat.mod (Nat.mul a b) M61) (x * z) := by
    intro a b x z ha hb
    refine ⟨(Nat.mod_lt _ (by decide)).le, ?_⟩
    change ((a * b % M61 : ℕ) : ZMod M61) = _
    rw [ZMod.natCast_mod, Nat.cast_mul, ha, hb.2, map_mul]
  exact ⟨v, rv, key H.Sa h1, key H.Sb h2, key H.Sc h3⟩

lemma cdOK_cdS {i : ℕ} (hi : i < S.n) : H.CdOK (cdS S i) (l i) :=
  ⟨H.co i, H.rep i hi, ⟨get_le _ _, H.cX i hi⟩, ⟨get_le _ _, H.cY i hi⟩, ⟨get_le _ _, H.cZ i hi⟩⟩

end Geo

end FiveMoreRays.Machine
