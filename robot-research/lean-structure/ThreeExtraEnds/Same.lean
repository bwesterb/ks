import ThreeExtraEnds.Loose
import ThreeExtraEnds.RowF

/-!
# `h` and `g` inside the same part `F`

`Loose.same`: what is left.  Either `q` is avoided and a boundary ray safe for `h` taken, or the other way round.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds
open NoFourfold (NoSquare)

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g p q : V}
variable {P : Finset (Finset (Finset V))} {F J : Finset (Finset V)}

theorem fitF : Rows.Fit Rows.RowF.shape 3 (seq4 2 3 3 0) 2 0 := by constructor <;> decide

/-- A row for three single bases and one set. -/
theorem row3 (hG : NoSquare G) {K₁ K₂ K₃ A₁ A₂ A₃ X : Finset V} {sh : Rows.Shape} {n1 n2 n3 m : ℕ} (hf : Rows.Fit sh 3 (seq4 n1 n2 n3 0) m 0)
    (hch : ∀ g, Rows.Gr sh g → Rows.Sol sh g) (hm : 0 < m) (h1 : Cl G K₁) (h2 : Cl G K₂) (h3 : Cl G K₃) (d12 : Dj K₁ K₂) (d13 : Dj K₁ K₃) (d23 : Dj K₂ K₃)
    (s1 : A₁ ⊆ K₁) (s2 : A₂ ⊆ K₂) (s3 : A₃ ⊆ K₃) (c1 : n1 ≤ A₁.card) (c2 : n2 ≤ A₂.card) (c3 : n3 ≤ A₃.card) (cX : m ≤ X.card)
    (x1 : Dj K₁ X) (x2 : Dj K₂ X) (x3 : Dj K₃ X) (y1 : Cap G K₁ X) (y2 : Cap G K₂ X) (y3 : Cap G K₃ X) :
    ∃ c : Set V, Ind G c ∧ (∀ v ∈ c, v ∈ A₁ ∨ v ∈ A₂ ∨ v ∈ A₃ ∨ v ∈ X) ∧ (∃ v ∈ A₁, v ∈ c) ∧ (∃ v ∈ A₂, v ∈ c) ∧ (∃ v ∈ A₃, v ∈ c) ∧ ∃ v ∈ X, v ∈ c := by
  obtain ⟨c, k1, k2, k3, k4, -⟩ := (singles3 hG h1 h2 h3 d12 d13 d23 s1 s2 s3).row hf hch (lt3 c1 c2 c3) (Y := ∅) cX
    (by simp) hm (lt3 x1 x2 x3) (fun h => absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _))
    (by rintro z (⟨i, hi, hz⟩ | ⟨h, -⟩)
        · revert hz; exact lt3 (P := fun i => z ∈ seq4 K₁ K₂ K₃ ∅ i → _) (y1 z) (y2 z) (y3 z) i hi
        · exact absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _))
  refine ⟨c, k1, fun v hv => ?_, k3 0 (by norm_num), k3 1 (by norm_num), k3 2 (by norm_num), k4⟩
  rcases k2 v hv with ⟨i, hi, h⟩ | h | ⟨h, -⟩
  · revert h
    exact lt3 (P := fun i => v ∈ seq4 A₁ A₂ A₃ ∅ i → _) Or.inl (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h))) i hi
  · exact Or.inr (Or.inr (Or.inr h))
  · exact absurd h (lt_irrefl _)

namespace Loose
variable (L : Loose G T h g p q P F F)
include L

/-- **A ray safe for `h`, and `q` not used.** -/
theorem fin_q {c : Set V} (hc : Ind G c) (hq : q ∉ c) (hu : ∃ u ∈ c, Two.Safe h F u) (hm : ∀ D ∈ P, D ≠ F → ∃ v ∈ bd D, v ∈ c) : False := by
  obtain ⟨u, u1, u2⟩ := hu
  refine L.fin hc (fun _ => ⟨u, u1, u2, fun h => absurd h hq⟩) (fun h => absurd h hq) fun D hD => ?_
  by_cases e : D = F
  · exact ⟨u, e ▸ mem_bd.2 u2.1, u1⟩
  · exact hm D hD e

/-- At most seven bases outside `F`, and `q` in no other part. -/
theorem fix_q (h7 : T.card ≤ 7 + F.card) {u : V} (hu : Two.Safe h F u) (n : u ≠ q) (hq : ∀ D ∈ P, D ≠ F → q ∉ bd D) : False := by
  have hs := L.strict
  obtain ⟨A, hA, huA⟩ := hu.1.1
  obtain ⟨c, hc, huc, hm⟩ := L.two.fixed (T \ F) Finset.sdiff_subset u (fun B hB huB => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hB
    obtain ⟨D, hD, h3⟩ := (Two.cases_mem hs h1).resolve_right (by simp)
    exact h2 (L.two.disj hs L.hF hD hA h3 huA huB ▸ h3)) (by have := (Two.card_out hs L.hF).1; omega)
  refine L.fin_q (c := c \ {q}) (fun a ha b hb => hc a ha.1 b hb.1) (fun h => h.2 rfl) ⟨u, ⟨huc, n⟩, hu⟩ fun D hD nD => ?_
  obtain ⟨v, v1, v2⟩ := L.two.bd_of hs hD hc fun B hB => hm B (Finset.mem_sdiff.2 ⟨Two.subD hs hD hB, fun h => nD (hs.parts.disj D hD F L.hF B hB h)⟩)
  exact ⟨v, mem_bd.2 v1, v2, fun e => hq D hD nD (e ▸ mem_bd.2 v1)⟩

/-- **`q` in a single part, up to three single parts.** -/
theorem few_q (h7 : F.card ≠ 1) (hs : ∀ D ∈ P.erase F, D.card = 1) {K : Finset (Finset V)} (hK : K ∈ P.erase F) (hq : q ∈ bd K)
    (hk : (P.erase F).card ≤ 2 ∨ ((P.erase F).card = 3 ∧ 2 ≤ (bd F).card)) : False := by
  have hG := L.square
  have cl : ∀ {D}, D ∈ P.erase F → Cl G (bd D) := fun h => L.sing (Finset.mem_of_mem_erase h) (hs _ h)
  have mP : ∀ {D}, D ∈ P.erase F → D ∈ P ∧ D ≠ F := fun h => ⟨Finset.mem_of_mem_erase h, (Finset.mem_erase.1 h).1⟩
  have dd : ∀ {D D'}, D ∈ P.erase F → D' ∈ P.erase F → D ≠ D' → Dj (bd D) (bd D') := fun h1 h2 n => L.dj (mP h1).1 (mP h2).1 n subset_rfl subset_rfl
  have dF : ∀ {D}, D ∈ P.erase F → ∀ v ∈ bd F, v ∉ bd D := fun h => L.dj L.hF (mP h).1 (mP h).2.symm subset_rfl subset_rfl
  have nq : ∀ {D}, D ∈ P.erase F → D ≠ K → ∀ v ∈ bd D, v ≠ q := fun h n v hv e => dd h hK n v hv (e ▸ hq)
  have nqF : ∀ v ∈ bd F, v ≠ q := fun v hv e => dF hK v hv (e ▸ hq)
  obtain ⟨u, hu⟩ := L.two.exists_safe L.strict L.hF L.inh
  have huF : u ∈ bd F := mem_bd.2 hu.1
  have hKq : 2 ≤ ((bd K).erase q).card := by have := Finset.pred_card_le_card_erase (s := bd K) (a := q); have := (cl hK).1; omega
  have hpos := Finset.card_pos.2 ⟨K, hK⟩
  have l1 := Cl.left hG (cl hK) (Finset.erase_subset q _) (dF hK u huF)
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < (((bd K).erase q).filter fun v => ¬G.Adj u v).card)
  obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
  obtain ⟨a3, a4⟩ := Finset.mem_erase.1 a1
  have hc : (P.erase F).card = 1 ∨ (P.erase F).card = 2 ∨ ((P.erase F).card = 3 ∧ 2 ≤ (bd F).card) := by omega
  rcases hc with e | e | ⟨e, hb⟩
  · refine L.fin_q (ind_two a2) (by rintro (h | h); exacts [nqF u huF h.symm, a3 h.symm]) ⟨u, by simp, hu⟩ fun D hD n => ?_
    have := Finset.card_le_one.1 e.le D (Finset.mem_erase.2 ⟨n, hD⟩) K hK
    exact ⟨a, this ▸ a4, by simp⟩
  · obtain ⟨K', hK'⟩ := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hK]; omega : 0 < ((P.erase F).erase K).card)
    obtain ⟨n, hK'⟩ := Finset.mem_erase.1 hK'
    have l2 := Cl.left hG (cl hK') (subset_refl _) (dF hK' u huF)
    have l3 := Cl.left hG (cl hK') (Finset.filter_subset (fun v => ¬G.Adj u v) _) (dd hK hK' n.symm a a4)
    have := (cl hK').1
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < (((bd K').filter fun v => ¬G.Adj u v).filter fun v => ¬G.Adj a v).card)
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
    obtain ⟨b1, b3⟩ := Finset.mem_filter.1 b1
    refine L.fin_q (ind_three a2 b3 b2) (by rintro (h | h | h); exacts [nqF u huF h.symm, a3 h.symm, nq hK' n b b1 h.symm]) ⟨u, by simp, hu⟩ fun D hD nD => ?_
    by_cases e1 : D = K
    · exact ⟨a, e1 ▸ a4, by simp⟩
    · have : D = K' := by
        by_contra e2
        have h1 : ({K, K', D} : Finset _) ⊆ P.erase F := by
          intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl | rfl
          exacts [hK, hK', Finset.mem_erase.2 ⟨nD, hD⟩]
        have h2 := Finset.card_le_card h1
        rw [Finset.card_eq_three.2 ⟨K, K', D, n.symm, Ne.symm e1, Ne.symm e2, rfl⟩] at h2
        omega
      exact ⟨b, this ▸ b1, by simp⟩
  · obtain ⟨u', nu, hu'⟩ := L.two.exists_safe_ne L.strict L.hF L.inh hb u
    have e2 : ((P.erase F).erase K).card = 2 := by rw [Finset.card_erase_of_mem hK, e]
    obtain ⟨K₂, K₃, n23, hKe⟩ := Finset.card_eq_two.1 e2
    obtain ⟨n2, h2⟩ := Finset.mem_erase.1 (show K₂ ∈ (P.erase F).erase K by rw [hKe]; simp)
    obtain ⟨n3, h3⟩ := Finset.mem_erase.1 (show K₃ ∈ (P.erase F).erase K by rw [hKe]; simp)
    have hX : ({u', u} : Finset V) ⊆ bd F := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      exacts [mem_bd.2 hu'.1, huF]
    have cap : ∀ K, Cap G K ({u', u} : Finset V) := fun K z hz => (Finset.card_le_card (Finset.filter_subset _ _)).trans Finset.card_le_two
    have dX : ∀ {D}, D ∈ P.erase F → Dj (bd D) ({u', u} : Finset V) := fun h => L.dj (mP h).1 L.hF (mP h).2 subset_rfl hX
    obtain ⟨c, c1, c2, c3, c4, c5, c6⟩ := row3 hG fitF (fun g => Rows.RowF.choice) (by norm_num) (cl hK) (cl h2) (cl h3) (dd hK h2 n2.symm) (dd hK h3 n3.symm) (dd h2 h3 n23)
      (Finset.erase_subset q _) subset_rfl subset_rfl hKq (cl h2).1.ge (cl h3).1.ge (by rw [Finset.card_pair nu]) (dX hK) (dX h2) (dX h3) (cap _) (cap _) (cap _)
    refine L.fin_q c1 (fun hqc => ?_) ?_ fun D hD nD => ?_
    · rcases c2 q hqc with h | h | h | h
      · exact (Finset.mem_erase.1 h).1 rfl
      · exact nq h2 n2 q h rfl
      · exact nq h3 n3 q h rfl
      · exact nqF q (hX h) rfl
    · obtain ⟨v, v1, v2⟩ := c6
      simp only [Finset.mem_insert, Finset.mem_singleton] at v1
      rcases v1 with rfl | rfl
      exacts [⟨_, v2, hu'⟩, ⟨_, v2, hu⟩]
    · by_cases e1 : D = K
      · obtain ⟨v, v1, v2⟩ := c3; exact ⟨v, e1 ▸ Finset.mem_of_mem_erase v1, v2⟩
      · have := Finset.mem_erase.2 ⟨e1, Finset.mem_erase.2 ⟨nD, hD⟩⟩
        rw [hKe] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> assumption

/-- **Only single parts beside `F`**: what is left. -/
theorem same_single (hs : ∀ D ∈ P.erase F, D.card = 1) : (4 ≤ (P.erase F).card ∧ 2 ≤ (bd F).card) ∨ ((bd F).card = 1 ∧ (3 ≤ (P.erase F).card ∨ (p = q ∧ p ∈ bd F))) := by
  by_contra hcon
  have f1 := Two.inside_ne L.inh
  have tF := L.table L.hF
  have r := L.rays
  have b := L.bases
  have e1 := Finset.add_sum_erase _ rho L.hF
  have e3 := Finset.add_sum_erase _ (fun D => D.card) L.hF
  have o1 : ∑ D ∈ P.erase F, rho D = 3 * (P.erase F).card := by
    rw [Finset.sum_congr rfl (g := fun _ => 3) fun D hD => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
    have := L.table (Finset.mem_of_mem_erase hD); have := hs D hD; omega
  have o2 : ∑ D ∈ P.erase F, D.card = (P.erase F).card := by rw [Finset.sum_congr rfl hs, Finset.sum_const, smul_eq_mul, mul_one]
  have h7 : T.card ≤ 7 + F.card := by omega
  have hk : (P.erase F).card ≤ 2 ∨ ((P.erase F).card = 3 ∧ 2 ≤ (bd F).card) := by omega
  -- `q` in a single part, or `p`
  by_cases q1 : ∃ K ∈ P.erase F, q ∈ bd K
  · obtain ⟨K, hK, hq⟩ := q1; exact L.few_q f1 hs hK hq hk
  by_cases p1 : ∃ K ∈ P.erase F, p ∈ bd K
  · obtain ⟨K, hK, hp⟩ := p1; exact L.swap.few_q f1 hs hK hp hk
  push Not at q1 p1
  obtain ⟨u, hu⟩ := L.two.exists_safe L.strict L.hF L.inh
  obtain ⟨v, hv⟩ := L.two.swap.exists_safe L.strict L.hF L.ing
  have q2 : ∀ D ∈ P, D ≠ F → q ∉ bd D := fun D hD n => q1 D (Finset.mem_erase.2 ⟨n, hD⟩)
  have p2 : ∀ D ∈ P, D ≠ F → p ∉ bd D := fun D hD n => p1 D (Finset.mem_erase.2 ⟨n, hD⟩)
  by_cases a : u = q
  · by_cases b : v = p
    · by_cases hb : 2 ≤ (bd F).card
      · obtain ⟨u', nu, hu'⟩ := L.two.exists_safe_ne L.strict L.hF L.inh hb q
        exact L.fix_q h7 hu' nu q2
      · have hb1 : (bd F).card = 1 := by omega
        refine hcon (Or.inr ⟨hb1, Or.inr ⟨?_, b ▸ mem_bd.2 hv.1⟩⟩)
        exact Finset.card_le_one.1 hb1.le p (b ▸ mem_bd.2 hv.1) q (a ▸ mem_bd.2 hu.1)
    · exact L.swap.fix_q h7 hv b p2
  · exact L.fix_q h7 hu a q2

/-- `F` and `J` are the only parts, `J` of at most seven bases. -/
theorem two_q (hJP : J ∈ P) (nJ : J ≠ F) (hJ1 : J.card ≠ 1) (h7 : J.card ≤ 7) (hP : ∀ D ∈ P, D ≠ F → D = J) {u : V} (hu : Two.Safe h F u) (n : u ≠ q) : False := by
  have tJ := L.table hJP
  obtain ⟨h1, h2⟩ := L.hit L.hF hJP nJ.symm hJ1 (mem_bd.2 hu.1) (Finset.erase_subset q (bd J))
  have h3 := Finset.pred_card_le_card_erase (s := bd J) (a := q)
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (((bd J).erase q).filter fun v => ¬G.Adj u v).card)
  obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
  obtain ⟨v3, v4⟩ := Finset.mem_erase.1 v1
  exact L.fin_q (ind_two v2) (by rintro (h | h); exacts [n h.symm, v3 h.symm]) ⟨u, by simp, hu⟩ fun D hD nD => ⟨v, (hP D hD nD) ▸ v4, by simp⟩

/-- `F`, `J`, `K` are the only parts, `J` and `K` of five bases, `q` not in `K`. -/
theorem three_q {K : Finset (Finset V)} (hJP : J ∈ P) (nJ : J ≠ F) (hKP : K ∈ P) (nK : K ≠ F) (nJK : J ≠ K) (hJ5 : J.card = 5) (hK5 : K.card = 5)
    (hP : ∀ D ∈ P, D ≠ F → D = J ∨ D = K) (hq : q ∉ bd K) {u : V} (hu : Two.Safe h F u) (n : u ≠ q) : False := by
  have tJ := L.table hJP
  have tK := L.table hKP
  obtain ⟨h1, h2⟩ := L.hit L.hF hJP nJ.symm (by omega) (mem_bd.2 hu.1) (Finset.erase_subset q (bd J))
  have h3 := Finset.pred_card_le_card_erase (s := bd J) (a := q)
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (((bd J).erase q).filter fun v => ¬G.Adj u v).card)
  obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
  obtain ⟨v3, v4⟩ := Finset.mem_erase.1 v1
  obtain ⟨h4, h5⟩ := L.hit L.hF hKP nK.symm (by omega) (mem_bd.2 hu.1) (subset_refl (bd K))
  obtain ⟨h6, h7⟩ := L.hit hJP hKP nJK (by omega) v4 (Finset.filter_subset (fun v => ¬G.Adj u v) (bd K))
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < (((bd K).filter fun w => ¬G.Adj u w).filter fun w => ¬G.Adj v w).card)
  obtain ⟨w1, w2⟩ := Finset.mem_filter.1 hw
  obtain ⟨w1, w3⟩ := Finset.mem_filter.1 w1
  refine L.fin_q (ind_three v2 w3 w2) (by rintro (h | h | h); exacts [n h.symm, v3 h.symm, hq (h ▸ w1)]) ⟨u, by simp, hu⟩ fun D hD nD => ?_
  rcases hP D hD nD with rfl | rfl
  · exact ⟨v, v4, by simp⟩
  · exact ⟨w, w1, by simp⟩

set_option maxHeartbeats 2000000 in
/-- **A second part `J` with more than one base**: what is left. -/
theorem same_other (hJ : J ∈ P.erase F) (hJ1 : J.card ≠ 1) :
    (∀ D ∈ (P.erase F).erase J, D.card = 1) ∧ ((F.card = 5 ∧ J.card = 5 ∧ ((P.erase F).erase J).card = 3) ∨
      (F.card = 7 ∧ J.card = 5 ∧ ((P.erase F).erase J).card = 2) ∨ (9 ≤ F.card ∧ J.card = 5 ∧ ((P.erase F).erase J).card = 1) ∨
      (F.card = 9 ∧ J.card = 9 ∧ ((P.erase F).erase J).card = 0) ∨
      ((bd F).card = 1 ∧ p = q ∧ p ∈ bd F ∧ ((P.erase F).erase J).card = 0)) := by
  have hG := L.square
  have f1 := Two.inside_ne L.inh
  have tF := L.table L.hF
  obtain ⟨nJ, hJP⟩ := Finset.mem_erase.1 hJ
  have tJ := L.table hJP
  set O := (P.erase F).erase J with hO
  have mO : ∀ {D}, D ∈ O → D ∈ P ∧ D ≠ F ∧ D ≠ J := fun h => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 h
    obtain ⟨h2, h3⟩ := Finset.mem_erase.1 h2
    exact ⟨h3, h2, h1⟩
  have part : ∀ D ∈ P, D ≠ F → D = J ∨ D ∈ O := fun K hK n => by
    by_cases n' : K = J
    · exact Or.inl n'
    · exact Or.inr (Finset.mem_erase.2 ⟨n', Finset.mem_erase.2 ⟨n, hK⟩⟩)
  have r := L.rays
  have b := L.bases
  have e1 := Finset.add_sum_erase _ rho L.hF
  have e2 := Finset.add_sum_erase _ rho hJ
  have e3 := Finset.add_sum_erase _ (fun D => D.card) L.hF
  have e4 := Finset.add_sum_erase _ (fun D => D.card) hJ
  rw [← hO] at e2 e4
  have w := L.fix_other hJP nJ nJ
  obtain ⟨u, hu⟩ := L.two.exists_safe L.strict L.hF L.inh
  obtain ⟨v, hv⟩ := L.two.swap.exists_safe L.strict L.hF L.ing
  have exF := fun x => L.excl L.hF hJP nJ.symm x
  by_cases hall : ∀ D ∈ O, D.card = 1
  · refine ⟨hall, ?_⟩
    by_contra hcon
    have o1 : ∑ D ∈ O, rho D = 3 * O.card := by
      rw [Finset.sum_congr rfl (g := fun _ => 3) fun D hD => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
      have := L.table (mO hD).1; have := hall D hD; omega
    have o2 : ∑ D ∈ O, D.card = O.card := by rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, mul_one]
    by_cases k1 : T.card ≤ 7 + J.card
    · exact w k1
    by_cases k0 : O.card = 0
    · have hP : ∀ D ∈ P, D ≠ F → D = J := fun D hD n => (part D hD n).resolve_right fun h => by
        rw [Finset.card_eq_zero.1 k0] at h; simp at h
      have g4 : ¬(F.card = 9 ∧ J.card = 9 ∧ O.card = 0) := fun a => hcon (Or.inr (Or.inr (Or.inr (Or.inl a))))
      have h7' : J.card ≤ 7 := by
        clear hcon exF
        rcases tF with t | t | t | t | t <;> rcases tJ with t' | t' | t' | t' | t' <;> omega
      by_cases a : u = q
      · by_cases b : v = p
        · by_cases hb : 2 ≤ (bd F).card
          · obtain ⟨u', nu, hu'⟩ := L.two.exists_safe_ne L.strict L.hF L.inh hb q
            exact L.two_q hJP nJ hJ1 h7' hP hu' nu
          · have hb1 : (bd F).card = 1 := by clear hcon; omega
            refine hcon (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb1, ?_, b ▸ mem_bd.2 hv.1, k0⟩))))
            exact Finset.card_le_one.1 hb1.le p (b ▸ mem_bd.2 hv.1) q (a ▸ mem_bd.2 hu.1)
        · exact L.swap.two_q hJP nJ hJ1 h7' hP hv b
      · exact L.two_q hJP nJ hJ1 h7' hP hu a
    by_cases k3 : O.card = 1
    · have g3 : ¬(9 ≤ F.card ∧ J.card = 5 ∧ O.card = 1) := fun a => hcon (Or.inr (Or.inr (Or.inl a)))
      have h77 : F.card ≤ 7 ∧ J.card ≤ 7 := by
        clear hcon exF
        rcases tF with t | t | t | t | t <;> rcases tJ with t' | t' | t' | t' | t' <;> omega
      clear hcon exF
      refine L.min.bad (L.two.pair_avoid L.strict L.hF hJP nJ.symm (fun D hD D' hD' n1 n2 n3 n4 => ?_) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩)
      have h1 := (part D hD n1).resolve_left n2
      have h2 := (part D' hD' n3).resolve_left n4
      exact ⟨Finset.card_le_one.1 k3.le D h1 D' h2, hall D h1⟩
    · have g1 : ¬(F.card = 5 ∧ J.card = 5 ∧ O.card = 3) := fun a => hcon (Or.inl a)
      have g2 : ¬(F.card = 7 ∧ J.card = 5 ∧ O.card = 2) := fun a => hcon (Or.inr (Or.inl a))
      clear hcon exF
      rcases tF with t | t | t | t | t <;> rcases tJ with t' | t' | t' | t' | t' <;> omega
  · -- three parts of five bases
    exfalso
    push Not at hall
    obtain ⟨K, hK, hK1⟩ := hall
    obtain ⟨hKP, nKF, nKJ⟩ := mO hK
    have tK := L.table hKP
    have e5 := Finset.add_sum_erase _ rho hK
    have e6 := Finset.card_nsmul_le_sum (O.erase K) rho 3 fun D hD => by have := L.table (mO (Finset.mem_of_mem_erase hD)).1; omega
    rw [smul_eq_mul] at e6
    change _ ≤ ∑ x ∈ O.erase K, rho x at e6
    have e7 : (O.erase K).card = 0 := by omega
    have hP : ∀ D ∈ P, D ≠ F → D = J ∨ D = K := fun D hD n => (part D hD n).imp id fun h => by
      by_contra n'
      have := Finset.mem_erase.2 ⟨n', h⟩
      rw [Finset.card_eq_zero.1 e7] at this; simp at this
    obtain ⟨u', nu, hu'⟩ := L.two.exists_safe_ne L.strict L.hF L.inh (by omega) q
    by_cases hq : q ∈ bd K
    · exact L.three_q hKP nKF hJP nJ nKJ (by omega) (by omega) (fun D hD n => (hP D hD n).symm)
        (fun h => Finset.disjoint_left.1 (L.pdisj hJP hKP nKJ.symm) h hq) hu' nu
    · exact L.three_q hJP nJ hKP nKF nKJ.symm (by omega) (by omega) hP hq hu' nu

end Loose

end ThreeExtraEnds
