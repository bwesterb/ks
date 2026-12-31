import OneFailure.Check
import OneFailure.Main
import PathsGenerate.ConwayKochen
import TenDetermine.Controls

/-!
# Conway and Kochen (31 rays): every selection with one failure generates alone (table of 064, section 4)

31 rays are more than the theorem covers.  Kernel computation: the complete list of the 66 selections, and the closure of each.  No hypothesis.
-/

open TriangleRules SixPaths.Examples PathsGenerate.Checker
open Exchange.Examples (ck ck_isKS)

namespace OneFailure.ConwayKochen

open Check

set_option maxRecDepth 100000

def nb (i : ℕ) : ℕ := ClosedNeighbourhood.Examples.nbs.getD i 0

theorem base_ok : (Exchange.Examples.tris.all fun t => decide (ckG.Adj t.1 t.2.1 ∧ ckG.Adj t.1 t.2.2 ∧ ckG.Adj t.2.1 t.2.2)) = true := by decide +kernel

theorem model : Model ckG nb Exchange.Examples.tris where
  adj i j := by rw [← ckG_eq]; exact TenDetermine.Controls.ck_adj
  small := by decide +kernel
  base t ht := by
    have h := List.all_eq_true.1 base_ok t ht
    have h' := of_decide_eq_true h
    exact h'
  all a b h1 c h2 h3 := by
    obtain ⟨t, ht, e⟩ := PathsGenerate.ConwayKochen.bases_ok a b h1 c h2 h3
    exact ⟨t, ht, e⟩

/-- The 66 selections, as bit patterns. -/
def sets : List ℕ :=
  [946471, 4612915, 4667431, 6500659, 9320519, 9334855, 9335047, 25173070, 25958478, 27000910, 27156550, 27189248, 39986097, 40051121,
   40055089, 50333624, 56624056, 57671864, 57876656, 57909248, 60293324, 60555340, 61866200, 62390472, 62562304, 66060440, 71590707, 100665272,
   201328442, 201328568, 273094695, 276831310, 402660398, 402660430, 469765674, 469765706, 469765800, 469765832, 563896390, 563929088,
   599302144, 604267315, 604791587, 614260736, 738223922, 738224048, 738256640, 739042048, 740089856, 1006683904, 1131610288, 1131642880,
   1136295936, 1346574375, 1348671523, 1383301120, 1476598822, 1476598854, 1476631552, 1482921984, 1483964416, 1543609344, 1673035776,
   2080411136, 2080425472, 2080476160]

theorem runs : (Exchange.Examples.tris.all fun t₀ => run nb (fun ch ex => Nat.beq (Nat.lor ch ex) (2 ^ 31 - 1) && sets.elem ch)
    (Exchange.Examples.tris.filter fun t => !Nat.beq (mask t) (mask t₀)) 0 (mask t₀)) = true := by decide +kernel

theorem all_valid : (sets.all fun s => Nat.blt s (2 ^ 31) && Exchange.Examples.tris.any (valid nb Exchange.Examples.tris s)) = true := by decide +kernel

theorem nodup : sets.Nodup := by decide +kernel

theorem closures : (sets.all fun s => Nat.beq (close PathsGenerate.ConwayKochen.adj 40 s) (2 ^ 31 - 1)) = true := by decide +kernel

theorem listed {S : Set (Fin 31)} {F : Fin 3 → Fin 31} (h : IsOneFailure (orthGraph ck) S F) : ∃ s ∈ sets, S = bits 31 s := by
  rw [ckG_eq] at h
  exact complete (sets := sets) model runs h

/-- **In the system of Conway and Kochen every independent set that meets every base except one generates all 31 rays, alone.** -/
theorem alone {S : Set (Fin 31)} {F : Fin 3 → Fin 31} (h : IsOneFailure (orthGraph ck) S F) : SevenPairs.reached ck S = Set.univ := by
  obtain ⟨s, hs, rfl⟩ := listed h
  have hl : Lists (orthGraph ck) PathsGenerate.ConwayKochen.adj := by rw [ckG_eq]; exact PathsGenerate.ConwayKochen.adj_ok
  have := List.all_eq_true.1 closures s hs
  exact reached_of_close hl this

theorem count_all (P : Set (Fin 31) → Prop) (p : ℕ → Bool) (hp : ∀ s ∈ sets, P (bits 31 s) ↔ p s = true) :
    {S | (∃ F, IsOneFailure (orthGraph ck) S F) ∧ P S}.ncard = (sets.filter p).length := by
  rw [ckG_eq]
  exact count model (fun S F h => complete model runs h) all_valid nodup P p hp

/-- **There are exactly 66.** -/
theorem number : {S | ∃ F, IsOneFailure (orthGraph ck) S F}.ncard = 66 := by
  have := count_all (fun _ => True) (fun _ => true) (by simp)
  simp only [and_true] at this
  rw [this]; decide +kernel

/-- **The sizes**: 38 with 9 rays, 4 with 10, 24 with 11. -/
theorem sizes : {S | (∃ F, IsOneFailure (orthGraph ck) S F) ∧ S.ncard = 9}.ncard = 38 ∧ {S | (∃ F, IsOneFailure (orthGraph ck) S F) ∧ S.ncard = 10}.ncard = 4 ∧
    {S | (∃ F, IsOneFailure (orthGraph ck) S F) ∧ S.ncard = 11}.ncard = 24 := by
  have k : ∀ m : ℕ, {S | (∃ F, IsOneFailure (orthGraph ck) S F) ∧ S.ncard = m}.ncard =
      (sets.filter fun s => decide ((Finset.univ.filter fun v : Fin 31 => s.testBit v = true).card = m)).length := fun m =>
    count_all _ _ fun s _ => by rw [ncard_bits, decide_eq_true_eq]
  rw [k, k, k]; decide +kernel

/-- **Four of them have three single blockers.** -/
theorem three_single : {S | (∃ F, IsOneFailure (orthGraph ck) S F) ∧
    ∀ F, IsOneFailure (orthGraph ck) S F → ∀ i, ∃! a, a ∈ blockers (orthGraph ck) S (F i)}.ncard = 4 := by
  rw [count_all _ (fun s => Exchange.Examples.tris.any fun t => valid nb Exchange.Examples.tris s t && singles nb s t)]
  · decide +kernel
  intro s hs
  have hv := List.all_eq_true.1 all_valid s hs
  rw [Bool.and_eq_true] at hv
  obtain ⟨t, ht, hv⟩ := List.any_eq_true.1 hv.2
  have ks := noColouring_of_ks ck_isKS
  have sq := square_of_ks ck_isKS
  rw [ckG_eq] at ks sq ⊢
  constructor
  · intro h
    refine List.any_eq_true.2 ⟨t, ht, ?_⟩
    rw [hv, Bool.true_and]
    exact (singles_iff model (image_vec t).symm).2 fun i a ha b hb => (h _ (valid_sound model ht hv) i).unique ha hb
  · intro h F hF i
    obtain ⟨t', ht', h'⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true] at h'
    obtain ⟨a, ha⟩ := blockers_nonempty sq hF ks i
    exact ⟨a, ha, fun b hb => (singles_iff model (valid_base model ht' h'.1 hF)).1 h'.2 i b hb a ha⟩

end OneFailure.ConwayKochen
