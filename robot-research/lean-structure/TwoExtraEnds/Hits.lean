import TwoExtraEnds.Fill

/-!
# Counting: hits on a part, rays of `C`, sums over the parts (math-model 041e, section 3)
-/

set_option linter.unusedSectionVars false

open Classical
open SharedDegree
open NoFourfold (NoSquare)

namespace TwoExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)}

section
variable (S : Setting G T) {D : Finset (Finset V)} (hD : D ⊆ T)
include S hD

theorem bd_le_one (hc : FactorCritical (baseGraph V) D) (h1 : D.card ≠ 1) {A : Finset V} (hA : A ∈ D) :
    (A.filter (IsBoundary D)).card ≤ 1 := by
  have := S.deg_add hD hA
  have := Setting.two_le_nb hc h1 hA
  omega

/-- **An outside ray hits at most `(d - 1) / 2` boundary rays** of a part of `d > 1` bases. -/
theorem hits_half (hc : FactorCritical (baseGraph V) D) (hne : D.Nonempty) (h1 : D.card ≠ 1) {w : V} (hw : w ∉ D.biUnion id) :
    2 * ((bd D).filter fun u => G.Adj w u).card + 1 ≤ D.card := by
  set X := (bd D).filter fun u => G.Adj w u with hX
  have mX : ∀ u ∈ X, IsBoundary D u ∧ G.Adj w u := fun u hu => ⟨mem_bd.1 (Finset.mem_filter.1 hu).1, (Finset.mem_filter.1 hu).2⟩
  have hex : ∀ u ∈ X, ∃ A ∈ D, u ∈ A := fun u hu => (mX u hu).1.1
  choose! a ha hua using hex
  have ainj : ∀ u ∈ X, ∀ v ∈ X, a u = a v → u = v := fun u hu v hv e =>
    Finset.card_le_one.1 (bd_le_one S hD hc h1 (ha u hu)) u (Finset.mem_filter.2 ⟨hua u hu, (mX u hu).1⟩) v
      (Finset.mem_filter.2 ⟨e ▸ hua v hv, (mX v hv).1⟩)
  have apart : ∀ u ∈ X, ∀ v ∈ X, ¬(baseGraph V).Adj (a u) (a v) := fun u hu v hv ⟨hn, s, sA, sB⟩ => by
    have su : s ≠ u := fun e => hn ((mX u hu).1.2 _ (ha u hu) _ (ha v hv) (hua u hu) (e ▸ sB))
    have sv : s ≠ v := fun e => hn ((mX v hv).1.2 _ (ha u hu) _ (ha v hv) (e ▸ sA) (hua v hv))
    exact nosq S.square (a := w) (b := s) (fun e => hw (mem_biU.2 ⟨_, ha u hu, e ▸ sA⟩)) (fun e => hn (by rw [e])) (mX u hu).2 (mX v hv).2
      (S.plain.clique _ (hD (ha u hu)) _ sA _ (hua u hu) su) (S.plain.clique _ (hD (ha v hv)) _ sB _ (hua v hv) sv)
  rcases X.eq_empty_or_nonempty with e | ⟨u, hu⟩
  · rw [e, Finset.card_empty]; have := hne.card_pos; omega
  · obtain ⟨B, hB⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (Setting.two_le_nb hc h1 (ha u hu)))
    obtain ⟨hBD, hB⟩ := mem_nb.1 hB
    obtain ⟨m, hm⟩ := hc B hBD
    have hIB : ∀ v ∈ X, a v ∈ D.erase B := fun v hv => Finset.mem_erase.2 ⟨fun e => apart u hu v hv (e ▸ hB), ha v hv⟩
    have hd : Disjoint (X.image a) (X.image fun v => m (a v)) := Finset.disjoint_left.2 fun A h2 h3 => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h2
      obtain ⟨v', hv', e⟩ := Finset.mem_image.1 h3
      exact apart v' hv' v hv (e ▸ (hm _ (hIB v' hv')).2.1)
    have hsub : X.image a ∪ (X.image fun v => m (a v)) ⊆ D.erase B := fun A hA => by
      rcases Finset.mem_union.1 hA with hA | hA <;> obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hA
      · exact hIB v hv
      · exact (hm _ (hIB v hv)).1
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn fun u hu v hv e => ainj u hu v hv e,
      Finset.card_image_of_injOn fun u hu v hv e => ainj u hu v hv (by
        have : m (m (a u)) = m (m (a v)) := congrArg m e
        rwa [(hm _ (hIB u hu)).2.2, (hm _ (hIB v hv)).2.2] at this), Finset.card_erase_of_mem hBD] at h2
    have := Finset.card_pos.2 ⟨B, hBD⟩
    omega

/-- **The cost of `C` in rays.** -/
theorem cost : (D.card = 2 → 5 ≤ (D.biUnion id).card) ∧ (D.card = 4 → 9 ≤ (D.biUnion id).card) ∧
    (D.card = 6 → 12 ≤ (D.biUnion id).card) ∧ (8 ≤ D.card → 14 ≤ (D.biUnion id).card) := by
  have e1 := S.card_rays hD
  have e2 := S.sum_squares hD
  have e3 : ∑ A ∈ D, (nb D A).card + (bd D).card = 3 * D.card := by
    rw [← Setting.sum_bd, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun A hA => S.deg_add hD hA, Finset.sum_const, smul_eq_mul, mul_comm]
  have e4 : 3 * ∑ A ∈ D, (nb D A).card ≤ ∑ A ∈ D, (nb D A).card * (nb D A).card + 2 * D.card := by
    rw [Finset.mul_sum, mul_comm 2, ← smul_eq_mul (a := D.card), ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ => ?_
    rcases lt_or_ge (nb D A).card 3 with h | h
    · interval_cases (nb D A).card <;> norm_num
    · nlinarith
  have e5 : 5 * ∑ A ∈ D, (nb D A).card ≤ ∑ A ∈ D, (nb D A).card * (nb D A).card + 6 * D.card := by
    rw [Finset.mul_sum, mul_comm 6, ← smul_eq_mul (a := D.card), ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ => ?_
    rcases lt_or_ge (nb D A).card 5 with h | h
    · interval_cases (nb D A).card <;> norm_num
    · nlinarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · generalize D.card = d at *; subst h; omega
  · generalize D.card = d at *; subst h; omega
  · generalize D.card = d at *; subst h; omega
  · rcases Nat.lt_or_ge D.card 9 with h' | h'
    · have : D.card = 8 := by omega
      clear h h'; generalize D.card = d at *; subst this; omega
    · omega

end

namespace Exc
variable {h z : V} (E : Exc G T h z) {S : Finset (Finset V)} {P : Finset (Finset (Finset V))} {C : Finset (Finset V)}
  (hs : Strict (baseGraph V) T S P C)
include E hs

theorem subD {D : Finset (Finset V)} (hD : D ∈ P) : D ⊆ T := fun _ hA => (E.parts_sub hs hD hA).1

/-- **The table of section 3.** -/
theorem table {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card ≠ 1) :
    (D.card = 5 ∧ (bd D).card = 5 ∧ (D.biUnion id).card = 10) ∨ (D.card = 7 ∧ 5 ≤ (bd D).card ∧ 13 ≤ (D.biUnion id).card) ∨
      (D.card = 9 ∧ 3 ≤ (bd D).card ∧ 15 ≤ (D.biUnion id).card) ∨
      (11 ≤ D.card ∧ 1 ≤ (bd D).card ∧ 17 ≤ (D.biUnion id).card) :=
  E.setting.table (E.subD hs hD) (hs.parts.part D hD).2 (hs.critical D hD) h1

theorem bd_out {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (hne : D ≠ D') {v : V} (hv : IsBoundary D v) :
    v ∉ D'.biUnion id := fun h' => by
  obtain ⟨A, hA, h1⟩ := hv.1
  obtain ⟨B, hB, h2⟩ := mem_biU.1 h'
  exact hne (E.disj hs hD hD' hA hB h1 h2)

/-- Hits of a boundary ray on another part. -/
theorem hits {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (hne : D ≠ D') (h1 : D'.card ≠ 1) {v : V} (hv : IsBoundary D v) :
    2 * ((bd D').filter fun u => (cut G h z).Adj v u).card + 1 ≤ D'.card :=
  hits_half E.setting (E.subD hs hD') (hs.critical D' hD') (Finset.card_pos.1 (hs.parts.part D' hD').2.pos) h1 (E.bd_out hs hD hD' hne hv)

/-- The single base of a part of one base. -/
theorem single {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card = 1) : ∃ B, D = {B} ∧ B ∈ T ∧ B.card = 3 ∧ ∀ v ∈ B, IsBoundary D v := by
  obtain ⟨B, hB, h2, -, h3⟩ := (E.setD hs).single (dec hs) hD h1
  exact ⟨B, h2, E.subT hs hB, E.three B (E.subT hs hB), h3⟩

theorem not_adj_self (v : V) : ¬(cut G h z).Adj v v := fun e => e.ne rfl

/-- **From a set of rays to a choice with a safe ray `p`.** -/
theorem pick_safe {F : Finset (Finset V)} (hF : F ∈ P) (hh : Inside h F) {p : V} (hS : Safe h F p) {c : Set V}
    (hc : Ind (cut G h z) c) (hp : p ∈ c) (hm : ∀ D ∈ P, D ≠ F → ∃ v, IsBoundary D v ∧ v ∈ c) : False := by
  have hex : ∀ D ∈ P, ∃ v, IsBoundary D v ∧ v ∈ c ∧ (D = F → v = p) := fun D hD => by
    by_cases e : D = F
    · subst e; exact ⟨p, hS.1, hp, fun _ => rfl⟩
    · obtain ⟨v, h1, h2⟩ := hm D hD e; exact ⟨v, h1, h2, fun h => absurd h e⟩
  have : Nonempty V := ⟨p⟩
  choose! b h1 h2 h3 using hex
  exact E.choice_safe hs hF hh h1 (fun D hD D' hD' _ => hc _ (h2 D hD) _ (h2 D' hD')) (by rw [h3 F hF rfl]; exact hS)

/-- **From a set of rays to a choice without `z`.** -/
theorem pick_avoid {c : Set V} (hc : Ind (cut G h z) c) (hz : z ∉ c) (hm : ∀ D ∈ P, ∃ v, IsBoundary D v ∧ v ∈ c) : False := by
  have : Nonempty V := ⟨z⟩
  choose! b h1 h2 using hm
  exact E.choice_avoid hs h1 (fun D hD D' hD' _ => hc _ (h2 D hD) _ (h2 D' hD')) fun D hD e => hz (e ▸ h2 D hD)

/-- Boundary rays of a part without `h` inside are safe. -/
theorem safe_of {D : Finset (Finset V)} (hD : D ∈ P) (hn : ¬Inside h D) {v : V} (hv : IsBoundary D v) : Safe h D v := by
  obtain ⟨A, hA, hvA⟩ := hv.1
  exact ⟨hv, A, hA, hvA, E.crit_avoid hs hD hn A hA⟩

theorem exists_bd {D : Finset (Finset V)} (hD : D ∈ P) : ∃ v, IsBoundary D v := (E.setD hs).exists_boundary (dec hs) hD

/-- **Sums over the parts**: single bases `O`, others `N`. -/
theorem sums : ∃ O N : Finset (Finset (Finset V)), (∀ D, D ∈ O ↔ D ∈ P ∧ D.card = 1) ∧ (∀ D, D ∈ N ↔ D ∈ P ∧ D.card ≠ 1) ∧
    3 * O.card + ∑ D ∈ N, (D.biUnion id).card + (C.biUnion id).card ≤ 30 ∧
    ∀ F ∈ P, ∑ D ∈ P.erase F, D.card + F.card = O.card + ∑ D ∈ N, D.card := by
  have split : ∀ f : Finset (Finset V) → ℕ, ∑ D ∈ P, f D = ∑ D ∈ P.filter (fun D => D.card = 1), f D + ∑ D ∈ P.filter (fun D => ¬D.card = 1), f D :=
    fun f => (Finset.sum_filter_add_sum_filter_not P _ f).symm
  refine ⟨P.filter fun D => D.card = 1, P.filter fun D => ¬D.card = 1, by simp, by simp, ?_, fun F hF => ?_⟩
  · have h1 := E.sum_rays hs
    rw [split, Finset.sum_congr rfl (g := fun _ => 3) fun D hD => ?_, Finset.sum_const, smul_eq_mul, mul_comm] at h1
    · exact h1
    · obtain ⟨hD, h2⟩ := Finset.mem_filter.1 hD
      exact ((E.setD hs).single (dec hs) hD h2).choose_spec.2.2.1
  · rw [Finset.sum_erase_add P (fun D => D.card) hF, split, Finset.sum_congr rfl (g := fun _ => 1) fun D hD => (Finset.mem_filter.1 hD).2]
    simp

/-- Two parts with two boundary rays each other than `z`, and nothing else. -/
theorem two_free {F J : Finset (Finset V)} (hF : 3 ≤ (bd F).card) (hJ : 3 ≤ (bd J).card) (hP : ∀ D ∈ P, D = F ∨ D = J) : False := by
  obtain ⟨p, hp, q, hq, hpq⟩ := free_pair E.setting.square (X := (bd F).erase z) (Y := (bd J).erase z)
    (by have := Finset.pred_card_le_card_erase (s := bd F) (a := z); omega)
    (by have := Finset.pred_card_le_card_erase (s := bd J) (a := z); omega)
  obtain ⟨p1, p2⟩ := Finset.mem_erase.1 hp
  obtain ⟨q1, q2⟩ := Finset.mem_erase.1 hq
  refine E.pick_avoid hs (c := {p, q}) ?_ (by rintro (h | h); exacts [p1 h.symm, q1 h.symm]) fun D hD => ?_
  · rintro a (rfl | rfl) b (rfl | rfl) hab <;> first | exact hab.ne rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
  · rcases hP D hD with rfl | rfl
    · exact ⟨p, mem_bd.1 p2, by simp⟩
    · exact ⟨q, mem_bd.1 q2, by simp⟩

end Exc

end TwoExtraEnds
