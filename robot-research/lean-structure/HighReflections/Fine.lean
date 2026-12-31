import HighReflections.Rings
import HighReflections.Paths

/-!
# Certificates for a fixed sum `M` of the extra neighbours of the shared rays

Both inequalities together.  The remaining cases of `Rows.lean` are excluded with these, for each `M`, except two values that `Lone.lean` treats and
two cases that `Eight.lean` excludes by counting.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace HighReflections

open TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget TakeOver PatternRule HighMultiplicity
open ReflectedRepairs (mass cm ex priv pOne surplus)

/-- The multipliers: `q` for the counts, `a0`, `a1` for (1) without and with savings, `g` for (2), `nu` for a ray in `ρ` bases, `e2` for the number of rays
with `c ≥ 2`, `v2` for the sum of `b` over the rays with `c = 1`, `mu` for `M`. -/
structure Fin3 where
  q : Mult
  a0 : ℤ
  a1 : ℤ
  g : ℤ
  nu : ℤ
  e2 : ℤ
  v2 : ℤ
  mu : ℤ

/-- The additional lines at a type. -/
def Fin3.y (f : Fin3) (ρ r b c : ℕ) : ℤ := -(if ρ ≤ r then f.nu else 0) + f.e2 * (if 2 ≤ c then 1 else 0) + f.v2 * (if c = 1 then b else 0)

/-- The combination of the costs. -/
def Fin3.cost (f : Fin3) (L r b c m : ℕ) : ℤ :=
  let p := C2 true L r b c m
  f.a0 * C2 false L r b c m + f.a1 * p + f.g * (17 * p + 8 * cand2 r (b + 2 * c) m)

/-- The types and numbers `m` that can occur with `b₀`, `c₀` bases and `m ≤ M`. -/
def AllTypes (L b₀ c₀ M : ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ r < L + 3, ∀ b < min r b₀ + 1, ∀ c < min r c₀ + 1, ∀ m < M + 1,
    (2 ≤ r ∧ b + c ≤ r ∧ (r = 2 → b + 2 * c = 1 → 1 ≤ m)) → P r b c m

instance (L b₀ c₀ M : ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop) [i : ∀ r b c m, Decidable (P r b c m)] : Decidable (AllTypes L b₀ c₀ M P) :=
  @Nat.decidableBallLT _ _ fun r _ => @Nat.decidableBallLT _ _ fun b _ => @Nat.decidableBallLT _ _ fun c _ => @Nat.decidableBallLT _ _ fun m _ =>
    have := i r b c m; inferInstance

def Fin3.Ok (f : Fin3) (L ρ b₀ c₀ M : ℕ) : Prop := (0 ≤ f.q.k ∧ 0 ≤ f.q.l2 ∧ 0 ≤ f.q.l3) ∧ (0 ≤ f.a0 ∧ 0 ≤ f.a1 ∧ 0 ≤ f.g ∧ 0 ≤ f.nu ∧ 0 ≤ f.v2) ∧
  AllTypes L b₀ c₀ M fun r b c m => f.cost L r b c m ≤ f.q.val r b c + f.mu * m + f.y ρ r b c

instance (f : Fin3) (L ρ b₀ c₀ M : ℕ) : Decidable (f.Ok L ρ b₀ c₀ M) := by unfold Fin3.Ok; infer_instance

/-- The certificate excludes this `M`, with at most `o` odd rings, `t` rays with `c ≥ 2`; `p` private rays;
`X` a further saving in (1) without the savings of the private rays. -/
def Fin3.Wins (f : Fin3) (n N E L b c o t M : ℕ) (X : ℤ) : Prop :=
  let p := n - (3 * N - n - L)
  let d := 2 * E - M
  let k : ℕ := 2 * p - d
  let H : ℕ := d - 2 * p
  f.q.total (3 * N - n) (3 * N - n - L) b c + f.mu * M - f.nu + f.e2 * t + 3 * f.v2 + f.a0 * (2 * 155524 * d - 258568 * H - 2 * 10 ^ 7 - X) +
    f.a1 * (2 * 155524 * d - 142000 * k - 258568 * H - 2 * 10 ^ 7) + f.g * (50 * 145450 * d - 127000 * H - 34 * 71000 * k - 50 * 10 ^ 7 + 50 * 46429 * o) < 0

instance (f : Fin3) (n N E L b c o t M : ℕ) (X : ℤ) : Decidable (f.Wins n N E L b c o t M X) := by unfold Fin3.Wins; infer_instance

/-- For every `M` one certificate wins, up to the values in `skip`. -/
def FineRow (n N L E ρ b c o t : ℕ) (skip : List ℕ) (l : List Fin3) : Prop :=
  (∀ f ∈ l, f.Ok L ρ b c (2 * E - (n - (3 * N - n - L)))) ∧ ∀ M < 2 * E - (n - (3 * N - n - L)) + 1, M ∈ skip ∨ ∃ f ∈ l, f.Wins n N E L b c o t M 0

instance (n N L E ρ b c o t : ℕ) (skip : List ℕ) (l : List Fin3) : Decidable (FineRow n N L E ρ b c o t skip l) := by unfold FineRow; infer_instance

section
open Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {n N L Em : ℕ}

omit [Fintype V] in
lemma occ_le (k : ℕ) (v : V) : occ T k v ≤ bases T k := Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))

/-- From all types to all shared rays. -/
lemma all_types (h : Sys x G T n N L Em) {M : ℕ} {P : ℕ → ℕ → ℕ → ℕ → Prop} (hP : AllTypes L (bases T 2) (bases T 3) M P)
    (hM : ∑ v with Shared T v, ex G T v ≤ M) {v : V} (hv : Shared T v) : P (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) := by
  have a := (zz_eq h.base hv).2
  have b := mult_le hv
  rw [h.hL] at b
  have m := (Finset.single_le_sum (f := fun v => ex G T v) (fun _ _ => Nat.zero_le _) (show v ∈ Finset.univ.filter (Shared T) by simpa using hv)).trans hM
  have o2 := occ_le (T := T) 2 v
  have o3 := occ_le (T := T) 3 v
  exact hP (mult T v) (by omega) (occ T 2 v) (by omega) (occ T 3 v) (by omega) (ex G T v) (by omega) ⟨shared_iff.1 hv, a, fun h2 h1 =>
    h.act.2 v h2 (by rw [(type_of h.base hv).1]; exact h1)⟩

/-- The numbers of extra pairs at the private and at the shared rays. -/
lemma Sys.ends (h : Sys x G T n N L Em) : ∑ v ∈ priv T, ex G T v + ∑ v with Shared T v, ex G T v ≤ 2 * Em ∧
    (priv T).card ≤ ∑ v ∈ priv T, ex G T v ∧ ∑ v ∈ priv T, ex G T v + pOne G T = 2 * (priv T).card + surplus G T := by
  have e : ∑ v ∈ priv T, ex G T v + ∑ v with Shared T v, ex G T v = 2 * numExtra G T := by
    have := ReflectedRepairs.sum_ex (G := G) (T := T); exact_mod_cast this
  have := h.hE
  refine ⟨by omega, ?_, sum_priv_ex h.act⟩
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun v hv => h.act.1 v hv

/-- One certificate, at the value of `M` of the system. -/
theorem fine_core {ρ o t : ℕ} {f : Fin3} {X : ℤ} (h : Sys x G T n N L Em) (hq : 0 ≤ f.q.k ∧ 0 ≤ f.q.l2 ∧ 0 ≤ f.q.l3)
    (ha : 0 ≤ f.a0 ∧ 0 ≤ f.a1 ∧ 0 ≤ f.g ∧ 0 ≤ f.nu ∧ 0 ≤ f.v2)
    (hF : ∀ v, Shared T v → f.cost L (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) ≤
      f.q.val (mult T v) (occ T 2 v) (occ T 3 v) + f.mu * ex G T v + f.y ρ (mult T v) (occ T 2 v) (occ T 3 v))
    (hw : f.Wins n N Em L (bases T 2) (bases T 3) o t (∑ v with Shared T v, ex G T v) X)
    (hρ : ∃ v, Shared T v ∧ ρ ≤ mult T v) (ho : (ordRings T).card ≤ o)
    (ht : f.e2 = 0 ∨ ∑ v with Shared T v, (if 2 ≤ occ T 3 v then 1 else 0) = t)
    (hs : f.v2 = 0 ∨ ∑ v with Shared T v, (if occ T 3 v = 1 then occ T 2 v else 0) ≤ 3)
    (r0 : -∑ v with Shared T v, C2 false L (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) ≤
      2 * 155524 * ((2 * Em - ∑ v with Shared T v, ex G T v : ℕ) : ℤ) -
        258568 * ((2 * Em - ∑ v with Shared T v, ex G T v - 2 * (priv T).card : ℕ) : ℤ) - 2 * 10 ^ 7 - X) : False := by
  obtain ⟨e1, e2, e3⟩ := h.ends
  have sh := h.sh
  have pr := h.pr
  have cn := h.counts
  obtain ⟨hk, hl2, hl3⟩ := hq
  obtain ⟨ha0, ha1, hg, hnu, hv2⟩ := ha
  have q1 := offer_raw h.pos h.base h.lin h.unc h.act true
  have qj := offer_joint h.emb h.base h.unc h.act
  have v := val_sum h.emb h.base hk hl2 hl3
  have s := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter (Shared T)) => hF v (Finset.mem_filter.1 hv).2
  have ec : ∑ v with Shared T v, f.cost L (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) =
      f.a0 * ∑ v with Shared T v, C2 false L (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) +
      f.a1 * ∑ v with Shared T v, C2 true L (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) +
      f.g * ∑ v with Shared T v, (17 * C2 true L (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) + 8 * cand2 (mult T v) (zz T v) (ex G T v)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    unfold Fin3.cost; dsimp only; rw [(type_of h.base (Finset.mem_filter.1 hv).2).1]
  have ey : ∑ v with Shared T v, f.y ρ (mult T v) (occ T 2 v) (occ T 3 v) = -∑ v with Shared T v, (if ρ ≤ mult T v then f.nu else 0) +
      f.e2 * ((∑ v with Shared T v, (if 2 ≤ occ T 3 v then 1 else 0) : ℕ) : ℤ) +
      f.v2 * ((∑ v with Shared T v, (if occ T 3 v = 1 then occ T 2 v else 0) : ℕ) : ℤ) := by
    unfold Fin3.y; push_cast
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ec, ey] at s
  obtain ⟨u, hu, hu'⟩ := hρ
  have o1 := Finset.single_le_sum (f := fun v => if ρ ≤ mult T v then f.nu else 0) (fun v _ => by split_ifs <;> omega)
    (show u ∈ Finset.univ.filter (Shared T) by simpa using hu)
  rw [ite_eq_left hu'] at o1
  have o2 : f.e2 * ((∑ v with Shared T v, (if 2 ≤ occ T 3 v then 1 else 0) : ℕ) : ℤ) = f.e2 * t := by
    rcases ht with g | g
    · rw [g, zero_mul, zero_mul]
    · rw [g]
  have o3 : f.v2 * ((∑ v with Shared T v, (if occ T 3 v = 1 then occ T 2 v else 0) : ℕ) : ℤ) ≤ 3 * f.v2 := by
    rcases hs with g | g
    · rw [g, zero_mul, mul_zero]
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast g) hv2
  rw [o2] at s
  rw [h.hn, h.hN] at v
  rw [h.hL] at q1 qj
  unfold Fin3.Wins at hw
  dsimp only at hw
  have ep : n - (3 * N - n - L) = (priv T).card := by omega
  have eh : (numSh T : ℤ) = 3 * N - n - L := by omega
  rw [ep] at hw; rw [eh] at v
  have ro : ((ordRings T).card : ℤ) ≤ o := by exact_mod_cast ho
  push_cast at s o3
  simp only [← Nat.cast_sum] at s q1 qj
  generalize ∑ v ∈ priv T, ex G T v = d at *
  generalize hM : ∑ v with Shared T v, ex G T v = M at *
  generalize pOne G T = p1 at *
  generalize surplus G T = H at *
  generalize (priv T).card = p at *
  generalize ∑ v with Shared T v, C2 false L (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) = S0 at *
  generalize ∑ v with Shared T v, C2 true L (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) = S1 at *
  generalize ∑ v with Shared T v, (17 * C2 true L (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) + 8 * cand2 (mult T v) (zz T v) (ex G T v)) = SJ at *
  have sv1 : ((sv true : ℕ) : ℤ) = 71000 := rfl
  rw [sv1] at q1
  have r1 : -S1 ≤ 2 * 155524 * ((2 * Em - M : ℕ) : ℤ) - 142000 * ((2 * p - (2 * Em - M) : ℕ) : ℤ) - 258568 * ((2 * Em - M - 2 * p : ℕ) : ℤ) - 2 * 10 ^ 7 := by omega
  have rj : -SJ ≤ 50 * 145450 * ((2 * Em - M : ℕ) : ℤ) - 127000 * ((2 * Em - M - 2 * p : ℕ) : ℤ) - 34 * 71000 * ((2 * p - (2 * Em - M) : ℕ) : ℤ) -
      50 * 10 ^ 7 + 50 * 46429 * o := by omega
  have t0 := mul_le_mul_of_nonneg_left r0 ha0
  have t1 := mul_le_mul_of_nonneg_left r1 ha1
  have tj := mul_le_mul_of_nonneg_left rj hg
  linarith

/-- **Certificates for fixed `M` are sound.** -/
theorem fine_sound {ρ o t : ℕ} {skip : List ℕ} {l : List Fin3} (h : Sys x G T n N L Em)
    (hr : FineRow n N L Em ρ (bases T 2) (bases T 3) o t skip l)
    (hρ : ∃ v, Shared T v ∧ ρ ≤ mult T v) (ho : (ordRings T).card ≤ o)
    (ht : (∀ f ∈ l, f.e2 = 0) ∨ ∑ v with Shared T v, (if 2 ≤ occ T 3 v then 1 else 0) = t)
    (hs : (∀ f ∈ l, f.v2 = 0) ∨ ∑ v with Shared T v, (if occ T 3 v = 1 then occ T 2 v else 0) ≤ 3) :
    ∑ v with Shared T v, ex G T v ∈ skip := by
  obtain ⟨e1, e2, e3⟩ := h.ends
  have sh := h.sh
  have pr := h.pr
  have cn := h.counts
  obtain ⟨g1, g2⟩ := hr
  rcases g2 (∑ v with Shared T v, ex G T v) (by omega) with g | ⟨f, hf, hw⟩
  · exact g
  exfalso
  obtain ⟨hq, ha, hF⟩ := g1 f hf
  have q0 := offer_raw h.pos h.base h.lin h.unc h.act false
  have sv0 : ((sv false : ℕ) : ℤ) = 0 := rfl
  rw [h.hL, sv0] at q0
  simp only [← Nat.cast_sum] at q0
  exact fine_core h hq ha (fun v hv => all_types h hF (by omega) hv) hw hρ ho (ht.imp_left fun g => g f hf) (hs.imp_left fun g => g f hf) (by omega)

end

end HighReflections
