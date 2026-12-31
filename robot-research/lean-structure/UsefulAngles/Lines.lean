import UsefulAngles.Frame
import UsefulAngles.Data

/-!
# Section 3: the lines of the table

READ THIS.  `line_numbers`: `T = 12`, `O = 7`, `ℓ`, `δ`, `c` of a system with the bases of a listed line; `corr_le`: `C ≤ c` by 066i; `half`, `full`: from the signed sum to the number of pairs; `table_says`.
-/

open Classical TriangleRules
open EndPrices hiding PairTheorem
open SharedWinner (basesAt Shared)
open ThreeLoose (numExtra extraGraph)
open OrdinaryInteriors (Arranged line)

namespace UsefulAngles

section
variable {V : Type} [Fintype V] {x : V → E} {L : Lst} {e : Fin 29 ↪ V} (he : bases (orthGraph x) = L.toFinset.map (Finset.mapEmbedding e).toEmbedding)
include he

local notation "𝔾" => orthGraph x

theorem mem_line {t : Finset V} : t ∈ bases 𝔾 ↔ ∃ s ∈ L, s.map e = t := by
  rw [he, Finset.mem_map]; simp [Finset.mapEmbedding_apply]

theorem number_eq (hn : L.Nodup) (i : Fin 29) : numBases 𝔾 (e i) = number L i := by
  have : basesAt (bases 𝔾) (e i) = ((L.filter fun t => decide (i ∈ t)).toFinset).map (Finset.mapEmbedding e).toEmbedding := by
    ext t; rw [mem_basesAt, mem_line he]; simp only [Finset.mem_map, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, k⟩; exact ⟨s, ⟨hs, (Finset.mem_map' e).1 k⟩, rfl⟩
    · rintro ⟨s, ⟨hs, k⟩, rfl⟩; exact ⟨⟨s, hs, rfl⟩, (Finset.mem_map' e).2 k⟩
  unfold numBases number; rw [this, Finset.card_map, List.toFinset_card_of_nodup (hn.filter _)]

theorem shared_eq (hn : L.Nodup) (i : Fin 29) : IsShared 𝔾 (e i) ↔ ordinary L i = true := by
  unfold ordinary; rw [Nat.ble_eq, ← number_eq he hn]; exact Iff.rfl

theorem mate_eq (hn : L.Nodup) (hs : Function.Surjective e) (i : Fin 29) : zz 𝔾 (e i) = mate L i := by
  have : (mates 𝔾 (e i)).filter (IsShared 𝔾) = (Finset.univ.filter fun u => (!decide (u = i) && ordinary L u && L.any fun t => decide (i ∈ t) && decide (u ∈ t)) = true).map e := by
    ext w; obtain ⟨u, rfl⟩ := hs w
    rw [Finset.mem_map' e, Finset.mem_filter, shared_eq he hn]
    simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, n⟩, o⟩
      refine ⟨⟨fun k => a.ne (by rw [k]), o⟩, ?_⟩
      rw [partner_iff] at n; push Not at n
      obtain ⟨t, ht, p, q⟩ := n a
      obtain ⟨s, hs, rfl⟩ := (mem_line he).1 ht
      exact ⟨s, hs, (Finset.mem_map' e).1 p, (Finset.mem_map' e).1 q⟩
    · rintro ⟨⟨k, o⟩, s, hs, p, q⟩
      have ht : s.map e ∈ bases 𝔾 := (mem_line he).2 ⟨s, hs, rfl⟩
      have p' := (Finset.mem_map' e).2 p; have q' := (Finset.mem_map' e).2 q
      exact ⟨⟨adj_of ht p' q' fun h => k (e.injective h).symm, fun h => (partner_iff.1 h).2 ⟨_, ht, p', q'⟩⟩, o⟩
  unfold zz mate; rw [this, Finset.card_map]

/-- **The numbers of a line.** -/
theorem line_numbers {l d c : ℕ} (D : Data L l d c) (h29 : Fintype.card V = 29) : Flat 𝔾 ∧ (bases 𝔾).card = 12 ∧ loose 𝔾 = l ∧ delta 𝔾 = d ∧ oneMate 𝔾 = c := by
  have hb : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).2 ⟨e.injective, by simp [h29]⟩
  have hn := D.nodup
  refine ⟨fun v => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := hb.2 v; rw [number_eq he hn]; exact D.flat i
  · rw [he, Finset.card_map, List.toFinset_card_of_nodup hn, D.length]
  · rw [← D.loose, ← List.toFinset_card_of_nodup (hn.filter _), ← Finset.card_map (Finset.mapEmbedding e).toEmbedding]
    unfold loose; congr 1; ext t
    rw [Finset.mem_filter, mem_line he]
    simp only [Finset.mem_map, List.mem_toFinset, List.mem_filter, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, k⟩
      refine ⟨s, ⟨hs, fun i => ?_⟩, rfl⟩
      by_cases m : i ∈ s
      · exact Or.inr (by have := k (e i) ((Finset.mem_map' e).2 m); rw [shared_eq he hn] at this; simpa using this)
      · exact Or.inl m
    · rintro ⟨s, ⟨hs, k⟩, rfl⟩
      refine ⟨⟨s, hs, rfl⟩, fun v hv => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hv
      rw [shared_eq he hn]; have := (k i).resolve_left (not_not.2 hi); simp [this]
  · rw [← D.delta]; unfold delta; rw [Finset.sum_filter]
    refine (Fintype.sum_bijective e hb _ _ fun i => ?_).symm
    rw [mate_eq he hn hb.2]; exact if_congr (shared_eq he hn i).symm rfl rfl
  · rw [← D.one, ← Finset.card_map e]; unfold oneMate; congr 1; ext v
    obtain ⟨i, rfl⟩ := hb.2 v
    rw [Finset.mem_map' e, Finset.mem_filter, Finset.mem_filter, shared_eq he hn, mate_eq he hn hb.2]
    simp

end

/-! ### From the signed sum to pairs -/

variable {V : Type} [Fintype V] {x : V → E}

/-- `O = 7`. -/
theorem seven (S : Twelve29 x) : numShared (orthGraph x) = 7 := by
  obtain ⟨h1, h2⟩ := counts S.flat12.flat
  have := S.flat12.twelve; have := S.order; omega

/-- **`C ≤ c`**, by 066i. -/
theorem corr_le (O : OrdinaryPairs) (S : Twelve29 x) : corr (orthGraph x) ≤ oneMate (orthGraph x) := by
  refine Finset.card_le_card fun v hv => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  obtain ⟨s, m, q⟩ := hv
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (by rw [show ((partners (orthGraph x) v).filter fun u => IsShared (orthGraph x) u).card = 1 from q]; norm_num : 0 < ((partners (orthGraph x) v).filter fun u => IsShared (orthGraph x) u).card)
  rw [Finset.mem_filter, mem_partners] at hu
  rcases (O x S).2 v u s hu.2 hu.1 with h | h
  · exact ⟨s, h.1⟩
  · omega

/-- Without an extra pair of ordinary rays `C = 0`. -/
theorem corr_zero (h : ∀ v u, Partner (orthGraph x) v u → IsShared (orthGraph x) v → ¬IsShared (orthGraph x) u) : corr (orthGraph x) = 0 := by
  refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun v hv => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨s, m, q⟩ := hv
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (by rw [show ((partners (orthGraph x) v).filter fun u => IsShared (orthGraph x) u).card = 1 from q]; norm_num : 0 < ((partners (orthGraph x) v).filter fun u => IsShared (orthGraph x) u).card)
  rw [Finset.mem_filter, mem_partners] at hu
  exact h v u hu.1 s hu.2

theorem mem_typed {G : SimpleGraph V} {v u : V} (p : Partner G v u) : s(v, u) ∈ typed G ↔ SevenTypes G v u := by
  unfold typed; rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, a, b, e, t⟩
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact t
    · unfold SevenTypes at *; tauto
  · exact fun t => ⟨SimpleGraph.mem_edgeFinset.2 p, v, u, rfl, t⟩

/-- If every pair of the seven types has total charge at most `b`, there are at least `totalCharge / b` of them. -/
theorem total_typed (H : Types) (S : Twelve29 x) {b : ℤ} (hb : ∀ v u, Partner (orthGraph x) v u → give (orthGraph x) v u + give (orthGraph x) u v ≤ b) (b0 : 0 ≤ b) : totalCharge (orthGraph x) ≤ b * (typed (orthGraph x)).card := by
  have : totalCharge (orthGraph x) ≤ ∑ e ∈ (extraGraph (orthGraph x)).edgeFinset, if e ∈ typed (orthGraph x) then b else 0 := by
    refine Finset.sum_le_sum fun e he => ?_
    induction e with | _ v u =>
    have p : Partner (orthGraph x) v u := SimpleGraph.mem_edgeFinset.1 he
    obtain ⟨t1, t2, t3⟩ := H x S v u p
    change give (orthGraph x) v u + give (orthGraph x) u v ≤ _
    split_ifs with t
    · exact hb v u p
    · rw [mem_typed p] at t; unfold SevenTypes at t
      have n1 : give (orthGraph x) v u + give (orthGraph x) u v ≠ 1 := fun h => t (by rcases t1.1 h with k | k <;> tauto)
      have n2 : give (orthGraph x) v u + give (orthGraph x) u v ≠ 2 := fun h => t (by rcases t2.1 h with k | k <;> tauto)
      omega
  refine this.trans_eq ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 3; ext e; rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.1 h).1, h⟩⟩

/-- **The seven types are useful.** -/
theorem typed_useful (H : Types) (S : Twelve29 x) : typed (orthGraph x) ⊆ useful x := fun e he => by
  obtain ⟨h, v, u, rfl, t⟩ := Finset.mem_filter.1 he
  have p : Partner (orthGraph x) v u := SimpleGraph.mem_edgeFinset.1 h
  obtain ⟨t1, t2, -⟩ := H x S v u p
  have pos : 0 < give (orthGraph x) v u + give (orthGraph x) u v := by
    rcases t with t | t | t | t
    · rw [t1.2 (Or.inl t)]; norm_num
    · rw [t1.2 (Or.inr t)]; norm_num
    · rw [t2.2 (Or.inl t)]; norm_num
    · rw [t2.2 (Or.inr t)]; norm_num
  exact Finset.mem_filter.2 ⟨h, v, u, rfl, (twelveBases x S.flat12 v u p (pos.trans_le (give_le p))).1⟩

/-- **The table.** -/
theorem table_says (L : SixUntouched.LoadBound) (O : OrdinaryPairs) : ∀ r ∈ table ++ further, Says r := fun r hr V _ x ks h29 ⟨e, he⟩ more hE => by
  obtain ⟨hF, h12, l, d, c⟩ := line_numbers he (line_data r hr) h29
  have S : Twelve29 x := ⟨⟨ks, hF, h12⟩, h29⟩
  have H : Types := types L O
  have low := (inequality x S.flat12.rays hF).1
  have B : 4 * (numExtra (orthGraph x) : ℤ) - 96 - 3 * r.l - r.d - corr (orthGraph x) ≤ totalCharge (orthGraph x) := by
    unfold lower at low; rw [h12, seven S, l, d] at low; push_cast at low; linarith
  have hE' : (r.e : ℤ) + more ≤ numExtra (orthGraph x) := by exact_mod_cast hE
  have hC : (corr (orthGraph x) : ℤ) ≤ r.c := by rw [← c]; exact_mod_cast corr_le O S
  have two := total_typed H S (fun v u p => (H x S v u p).2.2) (by norm_num)
  unfold Entry.B
  refine ⟨typed_useful H S, by linarith, fun n => ?_, fun n => ?_⟩
  · have one := total_typed H S (b := 1) (fun v u p => ?_) (by norm_num)
    · linarith
    · obtain ⟨t1, t2, t3⟩ := H x S v u p
      have : give (orthGraph x) v u + give (orthGraph x) u v ≠ 2 := fun h => (t2.1 h).elim (n v u p) (n u v (partner_symm p))
      omega
  · rw [corr_zero n] at B; push_cast at B; linarith

/-- From a lower bound for `E` to useful pairs. -/
theorem useful_of (L : SixUntouched.LoadBound) (O : OrdinaryPairs) {r : Entry} (hr : r ∈ table ++ further) (A : HigherCounts.AtLeast r.i r.e) {n : ℕ} (hn : 2 * (n : ℤ) ≤ r.B + 1) : UsefulPairs r.i n := fun x ks h29 a => by
  obtain ⟨h1, h2, -⟩ := table_says L O r hr x ks h29 a 0 (by simpa using (A x ks h29 a).1)
  have := Finset.card_le_card h1
  push_cast at h2; omega

end UsefulAngles
