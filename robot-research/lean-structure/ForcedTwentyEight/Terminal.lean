import ForcedTwentyEight.Charge
import LowOverlap.Total

/-!
# The charge of a terminal in two bases, for the rays
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules

namespace ForcedTwentyEight

open TurnsHarmonic hiding cost cost_private cost_centre CentreBound PrivateBound capC capP LocalEstimates total_raw bound
open Turns hiding mates
open EndPrices LowOverlap
open StarBases (un norm_un)
open ReflectedRepairs (mass)
open VirtualContact (Fr Rest)

variable {V : Type} [Fintype V] {x : V → E} {a b : V}

local notation "𝔾" => orthGraph x

theorem terminal_shared (hx : BowTies.IsRays x) (hf : Flat 𝔾) (hs : IsShared 𝔾 a) (hn : ∀ u, (𝔾).Adj a u → ¬IsShared 𝔾 u)
    (h : TwoTerminals.absCos (x a) (x b) ≤ 1 / 3) :
    mass (FlatBudget.Lo 𝔾 (bases 𝔾) x a) + mass (Fr 𝔾 (bases 𝔾) x a b) ≤ 613180 + 78720 * ReflectedRepairs.ex 𝔾 (bases 𝔾) a ∧
      (3 ≤ ReflectedRepairs.ex 𝔾 (bases 𝔾) a →
        mass (FlatBudget.Lo 𝔾 (bases 𝔾) x a) + mass (Fr 𝔾 (bases 𝔾) x a b) ≤ 589010 + 78720 * ReflectedRepairs.ex 𝔾 (bases 𝔾) a) := by
  have hT : ∀ t ∈ bases 𝔾, (𝔾).IsNClique 3 t := fun t ht => mem_bases.1 ht
  have cv : ∀ u, NoFourfold.Covered (bases 𝔾) u := fun u => by obtain ⟨t, h1, h2⟩ := covered hf u; exact ⟨t, h1, h2⟩
  have cov : ∀ v, 1 ≤ numBases 𝔾 v := fun v => by have := numBases_eq hf v; split_ifs at this <;> omega
  have ex : ReflectedRepairs.ex 𝔾 (bases 𝔾) a = mm 𝔾 a := by
    show (FlatBudget.ext 𝔾 (bases 𝔾) a).card = _
    unfold mm; congr 1; ext u
    rw [mem_par, partner_iff, FlatBudget.mem_ext]
    exact ⟨fun ⟨h, _⟩ => ⟨h.1, fun ⟨t, h1, h2, h3⟩ => h.2 t h1 h2 h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun t h3 h4 h5 => h2 ⟨t, h3, h4, h5⟩⟩, cv _, cv _⟩⟩
  obtain ⟨g⟩ := listing (x := x) a
  obtain ⟨b', c, ang, α, fr, hW, hB, -⟩ := centre_facts hx hf hs hn g
  have beq := beat_lo (x := x) cov hn (ω := fun _ _ => 1) fun _ => ⟨rfl, rfl⟩
  have H := VirtualContact.ev (posn hx) hT a
  have hL := hB (fun _ _ => 1) fun _ _ => one_pos
  rw [beq] at hL
  simp only [div_one] at hL
  rw [ex]
  unfold Fr
  rw [hW] at H ⊢
  exact charge_shared fr (frame_at fr α) H (fun i => ang (g i).1) (fun p hp => wl_blocker (hL hp))
    (fun h4 => by have := lo_centre hx hf hs hn (by omega); rwa [ite_eq_right (by omega)] at this) (norm_un (hx.ne_zero b)) (VirtualContact.cos_un (posn hx) h)

end ForcedTwentyEight
