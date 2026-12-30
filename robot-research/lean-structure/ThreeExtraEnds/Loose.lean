import ThreeExtraEnds.TightC
import ThreeExtraEnds.OneRay

/-!
# Minimal lists: `S` and `C` empty, `h` and `g` inside parts

`Loose`: what is left after `Min.S_empty`, `Min.outside`, `Min.empty_C`.  Ways to finish and the cases that need no further search.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds
open NoFourfold (NoSquare)

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g p q : V}
variable {P : Finset (Finset (Finset V))} {F J : Finset (Finset V)}

/-- **A minimal list that splits into its parts `P`**, with `h` inside `F` and `g` inside `J`. -/
structure Loose (G : SimpleGraph V) (T : Finset (Finset V)) (h g p q : V) (P : Finset (Finset (Finset V))) (F J : Finset (Finset V)) : Prop where
  min : Min G T h g p q
  strict : Strict (baseGraph V) T ∅ P ∅
  hF : F ∈ P
  hJ : J ∈ P
  inh : Inside h F
  ing : Inside g J

/-- **Every minimal list is of this kind.** -/
theorem Min.loose (E : Min G T h g p q) : ∃ P F J, Loose G T h g p q P F J := by
  -- `h` and `g` are shared
  have sh : ∀ {h g p q : V}, Min G T h g p q → IsShared T h := fun {h g p q} E => by
    by_contra hn
    refine E.bad (one_ray (h := g) (p := q) (q := q) ⟨E.square, E.three, E.clique, E.two, fun A hA B hB n v v1 v2 C hC w hw e => ?_, E.away_g, E.away_g,
      E.priv_q, E.priv_q, E.adj_g, E.adj_g, E.ten, E.fixed, E.avoid, E.card⟩)
    rcases E.only A hA B hB n v v1 v2 C hC w hw e with h3 | h3 | ⟨rfl, -⟩ | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
    · exact absurd ⟨A, hA, B, hB, n, v1, v2⟩ hn
    · exact Or.inr (Or.inr (Or.inl h3))
  obtain ⟨S, P, C, hs⟩ := exists_strict (baseGraph V) T
  obtain rfl := E.S_empty hs
  have n1 : ¬Inside h C := fun hi => E.outside hs hi
  have n2 : ¬Inside g C := fun hi => E.swap.outside hs hi
  obtain rfl := E.empty_C hs n1 n2
  obtain ⟨F, hF, hh⟩ := (E.inside_or hs (sh E)).resolve_right n1
  obtain ⟨J, hJ, hg⟩ := (E.inside_or hs (sh E.swap)).resolve_right n2
  exact ⟨P, F, J, E, hs, hF, hJ, hh, hg⟩

namespace Loose
variable (L : Loose G T h g p q P F J)
include L

theorem swap : Loose G T g h q p P J F := ⟨L.min.swap, L.strict, L.hJ, L.hF, L.ing, L.inh⟩

theorem two : Two G T h g p q := L.min.toTwo
theorem square : NoSquare G := L.min.square

theorem table {D : Finset (Finset V)} (hD : D ∈ P) : (D.card = 1 ∧ rho D = 3 ∧ (bd D).card = 3) ∨
    (D.card = 5 ∧ (bd D).card = 5 ∧ rho D = 10) ∨ (D.card = 7 ∧ 5 ≤ (bd D).card ∧ 13 ≤ rho D) ∨
      (D.card = 9 ∧ 3 ≤ (bd D).card ∧ 15 ≤ rho D) ∨ (11 ≤ D.card ∧ 1 ≤ (bd D).card ∧ 17 ≤ rho D) := by
  by_cases h1 : D.card = 1
  · obtain ⟨B, hB, -, h3, h4⟩ := L.two.single L.strict hD h1
    have e : D.biUnion id = B := by rw [hB]; simp
    have e' : bd D = B := by
      ext v; rw [mem_bd]; refine ⟨fun h => ?_, h4 v⟩
      rw [← e]; exact mem_biU.2 h.1
    exact Or.inl ⟨h1, by rw [rho, e, h3], by rw [e', h3]⟩
  · exact Or.inr (L.two.table L.strict hD h1)

theorem sing {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card = 1) : Cl G (bd D) := by
  obtain ⟨B, hB, hBT, h3, h4⟩ := L.two.single L.strict hD h1
  have e' : bd D = B := by
    ext v; rw [mem_bd]; refine ⟨fun h => ?_, h4 v⟩
    obtain ⟨A, hA, hv⟩ := h.1
    rw [hB, Finset.mem_singleton] at hA; exact hA ▸ hv
  rw [e']; exact ⟨h3, L.two.clique B hBT⟩

theorem rays : ∑ D ∈ P, rho D ≤ 30 := by
  have := L.two.sum_rays L.strict
  unfold rho; omega

theorem bases : T.card = ∑ D ∈ P, D.card := by
  have hs := L.strict
  have e : T = P.biUnion id := by
    ext A; refine ⟨fun hA => ?_, fun hA => Two.subT hs hA⟩
    obtain ⟨D, hD, h⟩ := (Two.cases_mem hs hA).resolve_right (by simp)
    exact Finset.mem_biUnion.2 ⟨D, hD, h⟩
  have e3 : (P.biUnion id).card = ∑ D ∈ P, D.card := Finset.card_biUnion fun D hD D' hD' n =>
    Finset.disjoint_left.2 fun A a b => n (hs.parts.disj D hD D' hD' A a b)
  rw [e]; exact e3

theorem pdisj {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (n : D ≠ D') : Disjoint (bd D) (bd D') :=
  Finset.disjoint_left.2 fun v h1 h2 => L.two.bd_out L.strict hD hD' n (mem_bd.1 h1) (mem_biU.2 (mem_bd.1 h2).1)

theorem dj {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (n : D ≠ D') {X Y : Finset V} (hX : X ⊆ bd D) (hY : Y ⊆ bd D') : Dj X Y :=
  fun v h1 h2 => Finset.disjoint_left.1 (L.pdisj hD hD' n) (hX h1) (hY h2)

theorem hit {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (n : D ≠ D') (h1 : D'.card ≠ 1) {z : V} (hz : z ∈ bd D) {X : Finset V} (hX : X ⊆ bd D') :
    2 * (X.filter fun u => G.Adj z u).card + 1 ≤ D'.card ∧ X.card = (X.filter fun u => G.Adj z u).card + (X.filter fun u => ¬G.Adj z u).card := by
  have h2 := L.two.hits L.strict hD hD' n h1 (mem_bd.1 hz)
  have h3 := Finset.card_le_card (Finset.filter_subset_filter (fun u => G.Adj z u) hX)
  exact ⟨by omega, (Finset.card_filter_add_card_filter_not _).symm⟩

theorem cap5 {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (n : D ≠ D') (h5 : D'.card = 5) {X Y : Finset V} (hY : Y ⊆ bd D) (hX : X ⊆ bd D') :
    Cap G Y X := fun z hz => by
  have := (L.hit hD hD' n (by omega) (hY hz) hX).1; omega

theorem excl {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (n : D ≠ D') (v : V) :
    (if v ∈ bd D then 1 else 0) + (if v ∈ bd D' then 1 else 0) ≤ 1 := by
  split_ifs with a b
  · exact absurd b (Finset.disjoint_left.1 (L.pdisj hD hD' n) a)
  all_goals omega

theorem not_in {D : Finset (Finset V)} (hD : D ∈ P) : (D ≠ F → ¬Inside h D) ∧ (D ≠ J → ¬Inside g D) :=
  ⟨fun n hi => n (L.two.inside_unique L.strict hD L.hF hi L.inh), fun n hi => n (L.two.inside_unique L.strict hD L.hJ hi L.ing)⟩

/-! ### Ways to finish -/

/-- **From boundary rays to a colouring**: `F` with a safe ray or without `p`, `J` with a safe ray or without `q`. -/
theorem fin {c : Set V} (hc : Ind G c) (hf : (p ∈ c → ∃ u ∈ c, Two.Safe h F u ∧ (q ∈ c → F ≠ J))) (hj : (q ∈ c → ∃ u ∈ c, Two.Safe g J u ∧ (p ∈ c → F ≠ J)))
    (hm : ∀ D ∈ P, ∃ v ∈ bd D, v ∈ c) : False := by
  refine L.min.bad (L.two.close L.strict hc (fun D hD => ?_) (Done.full (by simp)))
  obtain ⟨v, v1, v2⟩ := hm D hD
  obtain ⟨n1, n2⟩ := L.not_in hD
  by_cases a : p ∈ c ∧ D = F
  · obtain ⟨a, rfl⟩ := a
    obtain ⟨u, u1, u2, u3⟩ := hf a
    exact L.two.done_safe L.strict hD u2 u1 fun hq => Or.inr (n2 (u3 hq))
  by_cases b : q ∈ c ∧ D = J
  · obtain ⟨b, rfl⟩ := b
    obtain ⟨u, u1, u2, u3⟩ := hj b
    have := L.two.swap.done_safe L.strict hD u2 u1 fun hp => Or.inr (n1 (u3 hp).symm)
    unfold Ok at this ⊢
    simpa only [and_comm] using this
  · exact L.two.done_of L.strict hD (mem_bd.1 v1) v2 (fun hp => n1 fun e => a ⟨hp, e⟩) fun hq => n2 fun e => b ⟨hq, e⟩

/-- A safe ray of `F` with `h` and `g` in different parts. -/
theorem fix_safe (n : F ≠ J) (h7 : T.card ≤ 7 + F.card) : False := by
  obtain ⟨v, hb, A, hA, hvA, m, hm⟩ := L.two.exists_safe L.strict L.hF L.inh
  refine L.min.bad (L.two.all_but L.strict L.hF hA hvA hb h7 fun c hc hvc => ⟨m, fun B hB => ?_⟩)
  obtain ⟨h3, ⟨h4, w, h5, h6, h7⟩, h8⟩ := hm B hB
  exact ⟨h3, ⟨h4, w, ⟨fun _ => h5, fun _ e => (L.not_in L.hF).2 n ⟨B, Finset.mem_of_mem_erase hB, m B, Finset.mem_of_mem_erase h3, h4, e ▸ h6, e ▸ h7⟩⟩, h6, h7⟩, h8⟩

/-- At most seven bases outside a part without `h` and `g`. -/
theorem fix_other {D : Finset (Finset V)} (hD : D ∈ P) (n : D ≠ F) (n' : D ≠ J) (h7 : T.card ≤ 7 + D.card) : False := by
  obtain ⟨v, hb⟩ := L.two.exists_bd L.strict hD
  obtain ⟨A, hA, hvA⟩ := hb.1
  refine L.min.bad (L.two.all_but L.strict hD hA hvA hb h7 fun c hc hvc => matchable_use (L.strict.critical D hD A hA) fun u hu hi => ?_)
  obtain ⟨X, hX, Y, hY, r⟩ := hi
  have hi : Inside u D := ⟨X, Finset.mem_of_mem_erase hX, Y, Finset.mem_of_mem_erase hY, r⟩
  rcases not_ok hu with rfl | rfl
  · exact (L.not_in hD).1 n hi
  · exact (L.not_in hD).2 n' hi

/-! ### `h` and `g` in different parts -/

theorem bd_ge (n : F.card ≤ 9) : 3 ≤ (bd F).card := by have := L.table L.hF; omega

/-- **`h` and `g` in different parts**: only two parts of five bases with three single ones are left. -/
theorem apart (n : F ≠ J) : F.card = 5 ∧ J.card = 5 ∧ ((P.erase F).erase J).card = 3 ∧ ∀ D ∈ (P.erase F).erase J, D.card = 1 := by
  have f1 := Two.inside_ne L.inh
  have j1 := Two.inside_ne L.ing
  have tF := L.table L.hF
  have tJ := L.table L.hJ
  have hJ' := Finset.mem_erase.2 ⟨n.symm, L.hJ⟩
  set O := (P.erase F).erase J with hO
  have mO : ∀ {D}, D ∈ O → D ∈ P ∧ D ≠ F ∧ D ≠ J := fun h => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 h
    obtain ⟨h2, h3⟩ := Finset.mem_erase.1 h2
    exact ⟨h3, h2, h1⟩
  have part : ∀ D ∈ P, D = F ∨ D = J ∨ D ∈ O := fun K hK => by
    by_cases n : K = F
    · exact Or.inl n
    by_cases n' : K = J
    · exact Or.inr (Or.inl n')
    · exact Or.inr (Or.inr (Finset.mem_erase.2 ⟨n', Finset.mem_erase.2 ⟨n, hK⟩⟩))
  have r := L.rays
  have b := L.bases
  have e1 := Finset.add_sum_erase _ rho L.hF
  have e2 := Finset.add_sum_erase _ rho hJ'
  have e3 := Finset.add_sum_erase _ (fun D => D.card) L.hF
  have e4 := Finset.add_sum_erase _ (fun D => D.card) hJ'
  rw [← hO] at e2 e4
  have w1 := L.fix_safe n
  have w2 := L.swap.fix_safe n.symm
  by_cases hall : ∀ D ∈ O, D.card = 1
  · have o1 : ∑ D ∈ O, rho D = 3 * O.card := by
      rw [Finset.sum_congr rfl (g := fun _ => 3) fun D hD => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
      have := L.table (mO hD).1; have := hall D hD; omega
    have o2 : ∑ D ∈ O, D.card = O.card := by rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, mul_one]
    by_cases k1 : T.card ≤ 7 + F.card
    · exact (w1 k1).elim
    by_cases k2 : T.card ≤ 7 + J.card
    · exact (w2 k2).elim
    by_cases k0 : O.card = 0
    · -- two safe rays on each side
      exfalso
      obtain ⟨u, hu⟩ := L.two.exists_safe L.strict L.hF L.inh
      obtain ⟨u', nu, hu'⟩ := L.two.exists_safe_ne L.strict L.hF L.inh (by omega) u
      obtain ⟨v, hv⟩ := L.two.swap.exists_safe L.strict L.hJ L.ing
      obtain ⟨v', nv, hv'⟩ := L.two.swap.exists_safe_ne L.strict L.hJ L.ing (by omega) v
      obtain ⟨a, ha, b, hb, hab⟩ := free_pair L.square (X := {u', u}) (Y := {v', v}) (by rw [Finset.card_pair nu]) (by rw [Finset.card_pair nv])
      have sa : Two.Safe h F a := by simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl <;> assumption
      have sb : Two.Safe g J b := by simp only [Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with rfl | rfl <;> assumption
      refine L.fin (ind_two hab) (fun _ => ⟨a, by simp, sa, fun _ => n⟩) (fun _ => ⟨b, by simp, sb, fun _ => n⟩) fun D hD => ?_
      rcases part D hD with rfl | rfl | h
      · exact ⟨a, mem_bd.2 sa.1, by simp⟩
      · exact ⟨b, mem_bd.2 sb.1, by simp⟩
      · rw [Finset.card_eq_zero.1 k0] at h; simp at h
    by_cases k3 : O.card = 1
    · refine (L.min.bad (L.two.pair_avoid L.strict L.hF L.hJ n (fun D hD D' hD' n1 n2 n3 n4 => ?_) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩)).elim
      have h1 := ((part D hD).resolve_left n1).resolve_left n2
      have h2 := ((part D' hD').resolve_left n3).resolve_left n4
      exact ⟨Finset.card_le_one.1 k3.le D h1 D' h2, hall D h1⟩
    · exact ⟨by omega, by omega, by omega, hall⟩
  · -- three parts of five bases
    exfalso
    push Not at hall
    obtain ⟨K, hK, hK1⟩ := hall
    have tK := L.table (mO hK).1
    have e5 := Finset.add_sum_erase _ rho hK
    have e6 := Finset.card_nsmul_le_sum (O.erase K) rho 3 fun D hD => by have := L.table (mO (Finset.mem_of_mem_erase hD)).1; omega
    rw [smul_eq_mul] at e6
    change _ ≤ ∑ x ∈ O.erase K, rho x at e6
    obtain ⟨u, hu⟩ := L.two.exists_safe L.strict L.hF L.inh
    obtain ⟨u', nu, hu'⟩ := L.two.exists_safe_ne L.strict L.hF L.inh (by omega) u
    obtain ⟨v, hv⟩ := L.two.swap.exists_safe L.strict L.hJ L.ing
    obtain ⟨v', nv, hv'⟩ := L.two.swap.exists_safe_ne L.strict L.hJ L.ing (by omega) v
    obtain ⟨a, ha, b, hb, hab⟩ := free_pair L.square (X := {u', u}) (Y := {v', v}) (by rw [Finset.card_pair nu]) (by rw [Finset.card_pair nv])
    have sa : Two.Safe h F a := by simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl <;> assumption
    have sb : Two.Safe g J b := by simp only [Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with rfl | rfl <;> assumption
    obtain ⟨h1, h2⟩ := L.hit L.hF (mO hK).1 (mO hK).2.1.symm hK1 (mem_bd.2 sa.1) (subset_refl (bd K))
    obtain ⟨h3, h4⟩ := L.hit L.hJ (mO hK).1 (mO hK).2.2.symm hK1 (mem_bd.2 sb.1) (Finset.filter_subset (fun u => ¬G.Adj a u) (bd K))
    obtain ⟨d, hd⟩ := Finset.card_pos.1 (by omega : 0 < (((bd K).filter fun u => ¬G.Adj a u).filter fun u => ¬G.Adj b u).card)
    obtain ⟨d1, d2⟩ := Finset.mem_filter.1 hd
    obtain ⟨d1, d3⟩ := Finset.mem_filter.1 d1
    refine L.fin (ind_three hab d3 d2) (fun _ => ⟨a, by simp, sa, fun _ => n⟩) (fun _ => ⟨b, by simp, sb, fun _ => n⟩) fun D hD => ?_
    rcases part D hD with rfl | rfl | h
    · exact ⟨a, mem_bd.2 sa.1, by simp⟩
    · exact ⟨b, mem_bd.2 sb.1, by simp⟩
    · have : D = K := by
        by_contra n'
        have := Finset.card_pos.2 ⟨D, Finset.mem_erase.2 ⟨n', h⟩⟩
        omega
      exact ⟨d, this ▸ d1, by simp⟩

end Loose

end ThreeExtraEnds
