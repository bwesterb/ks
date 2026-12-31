import HighReflections.Price

/-!
# Certificates with the new prices

As `HighMultiplicity.Branch`, with the prices `pO` and one more line: a ray in at least `ρ` bases exists (`nu` its multiplier).  For one value of `L` and an
upper limit `E` of the number of extra pairs.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace HighReflections

open TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget TakeOver PatternRule HighMultiplicity
open ReflectedRepairs (mass cm ex priv)

/-- A certificate: the multipliers of `HighMultiplicity.Mult`, and `nu`. -/
structure Cer where
  q : Mult
  nu : ℤ

/-- The certificate bounds the price of every type with at most `L + 2` bases. -/
def Cer.Ok (q : Cer) (L ρ : ℕ) : Prop := 0 ≤ q.q.k ∧ 0 ≤ q.q.l2 ∧ 0 ≤ q.q.l3 ∧ 0 ≤ q.nu ∧
  ∀ r < L + 3, ∀ b < r + 1, ∀ c < r + 1, 2 ≤ r → b + c ≤ r → pO q.q.s L r b c + (if ρ ≤ r then q.nu else 0) ≤ q.q.val r b c

instance (q : Cer) (L ρ : ℕ) : Decidable (q.Ok L ρ) := by unfold Cer.Ok; infer_instance

/-- The certificate excludes at most `E` extra pairs for these `b`, `c`. -/
def Cer.Wins (q : Cer) (n N E L b c : ℕ) : Prop :=
  q.q.total (3 * N - n) (3 * N - n - L) b c + 4 * sl q.q.s * E < 2 * 10 ^ 7 + 4 * (sv q.q.s : ℤ) * (n - (3 * N - n - L)) + q.nu

instance (q : Cer) (n N E L b c : ℕ) : Decidable (q.Wins n N E L b c) := by unfold Cer.Wins; infer_instance

/-- For all numbers `b`, `c` of bases with two and three shared rays that are possible, a certificate wins, up to the cases in `skip`. -/
def Row (n N L E ρ : ℕ) (skip : List (ℕ × ℕ)) (l : List Cer) : Prop := (∀ q ∈ l, q.Ok L ρ) ∧ ∀ b < N + 1, ∀ c < N + 1,
  2 * (3 * N - n) < 2 * b + 3 * c + L ∨ N + b + 2 * c + L < 2 * (3 * N - n) ∨ (b, c) ∈ skip ∨ ∃ q ∈ l, q.Wins n N E L b c

instance (n N L E ρ : ℕ) (skip : List (ℕ × ℕ)) (l : List Cer) : Decidable (Row n N L E ρ skip l) := by unfold Row; infer_instance

section
open Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- What is known about a system: `n` rays, `N` bases, `L = ∑ (r - 2)`, and at most `E` extra pairs. -/
structure Sys (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)) (n N L E : ℕ) : Prop where
  emb : IsEmbedding G x
  base : ∀ t ∈ T, G.IsNClique 3 t
  unc : GraphUncolourable G T
  act : Active G T
  hn : (T.biUnion id).card = n
  hN : T.card = N
  hL : excess T = L
  hE : numExtra G T ≤ E

variable {n N L Em : ℕ}

lemma Sys.lin (h : Sys x G T n N L Em) : Linear T := linear_of_embedding h.emb h.base
lemma Sys.pos (h : Sys x G T n N L Em) : TakeOver.Position G x := pos_of h.emb

/-- The number of shared rays. -/
lemma Sys.sh (h : Sys x G T n N L Em) : numSh T + L + n = 3 * N := by
  have w := sum_mult h.base
  have w' := sum_excess (T := T)
  rw [h.hn, h.hN] at w; rw [h.hL] at w'; omega

lemma Sys.pr (h : Sys x G T n N L Em) : (priv T).card + numSh T = n := by have := card_rays (T := T); rw [h.hn] at this; omega

lemma mult_le {v : V} (hv : Shared T v) : mult T v ≤ excess T + 2 := by
  have := Finset.single_le_sum (f := fun v => mult T v - 2) (fun _ _ => Nat.zero_le _) (show v ∈ Finset.univ.filter (Shared T) by simpa using hv)
  change mult T v - 2 ≤ excess T at this; omega

/-- The counts of the bases by the number of shared rays. -/
lemma Sys.counts (h : Sys x G T n N L Em) : bases T 1 + 2 * bases T 2 + 3 * bases T 3 + L = 2 * (3 * N - n) ∧
    bases T 1 + bases T 2 + bases T 3 ≤ N := by
  obtain ⟨o1, o2⟩ := count_one h.base
  have o3 : ∑ v with Shared T v, mult T v = ∑ v with Shared T v, (mult T v - 1) + numSh T := by
    unfold numSh
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := shared_iff.1 (Finset.mem_filter.1 hv).2
    unfold mult; omega
  have w := sum_mult h.base
  have w' := sum_excess (T := T)
  have := h.sh
  rw [h.hn, h.hN] at w; rw [h.hL] at w'; rw [h.hN] at o2
  omega

/-- **Certificates are sound.** -/
theorem row_sound {ρ : ℕ} {skip : List (ℕ × ℕ)} {l : List Cer} (hr : Row n N L Em ρ skip l) (h : Sys x G T n N L Em)
    (hρ : ∃ v, Shared T v ∧ ρ ≤ mult T v) : (bases T 2, bases T 3) ∈ skip := by
  obtain ⟨c1, c2⟩ := h.counts
  have sh := h.sh
  have pr := h.pr
  obtain ⟨g1, g2⟩ := hr
  rcases g2 (bases T 2) (by omega) (bases T 3) (by omega) with g | g | g | ⟨q, hq, hw⟩
  · omega
  · omega
  · exact g
  exfalso
  obtain ⟨hk, hl2, hl3, hnu, hF⟩ := g1 q hq
  have b := offer_budget h.pos h.base h.lin h.unc h.act q.q.s
  have v := val_sum h.emb h.base hk hl2 hl3
  obtain ⟨u, hu, hu'⟩ := hρ
  have s : ∑ v with Shared T v, (pO q.q.s (excess T) (mult T v) (occ T 2 v) (occ T 3 v) + if ρ ≤ mult T v then q.nu else 0) ≤
      ∑ v with Shared T v, q.q.val (mult T v) (occ T 2 v) (occ T 3 v) := Finset.sum_le_sum fun v hv => by
    have hv' := (Finset.mem_filter.1 hv).2
    have a := (zz_eq h.base hv').2
    have b := mult_le hv'
    rw [h.hL] at b ⊢
    exact hF _ (by omega) _ (by omega) _ (by omega) (shared_iff.1 hv') a
  rw [Finset.sum_add_distrib] at s
  have o := Finset.single_le_sum (f := fun v => if ρ ≤ mult T v then q.nu else 0) (fun v _ => by split_ifs <;> omega)
    (show u ∈ Finset.univ.filter (Shared T) by simpa using hu)
  rw [ite_eq_left hu'] at o
  rw [h.hn, h.hN] at v
  unfold Cer.Wins at hw
  have e1 : (numSh T : ℤ) = 3 * N - n - L := by omega
  have e2 : ((priv T).card : ℤ) = n - (3 * N - n - L) := by omega
  rw [e1] at v; rw [e2] at b
  have e3 : (numExtra G T : ℤ) ≤ Em := by exact_mod_cast h.hE
  have e4 : 4 * (sl q.q.s : ℤ) * numExtra G T ≤ 4 * sl q.q.s * Em := mul_le_mul_of_nonneg_left e3 (by positivity)
  linarith

end

end HighReflections
