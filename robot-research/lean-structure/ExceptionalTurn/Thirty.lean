import ExceptionalTurn.Pay
import TwoAverages.Main

/-!
# Section 5 of 057v: the count (1), and at least 36 contacts, from the local estimates
-/

open MeasureTheory
open scoped InnerProductSpace
open TriangleRules Classical

namespace ExceptionalTurn

open Turns hiding mates
open PatternRule (dir)
open TwoAverages (partners marks numContacts repeats NoChoice h0 Con marks_le_partners sum_partners)
open TurnsHarmonic (Fend)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-! ### The two averages -/

/-- Some winner is weaker than a winner in contact with it. -/
theorem some_win (hT : Bases x T) (hN : NoChoice (orthGraph x) T) {p : E}
    (hp : ∀ u v : {v // v ∈ T.biUnion id}, (orthGraph x).Adj u.1 v.1 → ⟪p, nx x u⟫_ℝ ^ 2 ≠ ⟪p, nx x v⟫_ℝ ^ 2) :
    ∃ A ∈ T, ∃ v ∈ A, p ∈ Wb x T A v := by
  have mem : ∀ {A v}, A ∈ T → v ∈ A → v ∈ T.biUnion id := fun hA hv => Finset.mem_biUnion.2 ⟨_, hA, hv⟩
  have ex : ∀ A : {A // A ∈ T}, ∃ v ∈ A.1, ∀ w ∈ A.1, w ≠ v → ⟪p, nx x w⟫_ℝ ^ 2 < ⟪p, nx x v⟫_ℝ ^ 2 := by
    intro A
    obtain ⟨v, hv, m⟩ := A.1.exists_max_image (fun v => ⟪p, nx x v⟫_ℝ ^ 2) (TwoAverages.clique hT A.1 A.2).1
    exact ⟨v, hv, fun w hw ne => lt_of_le_of_ne (m w hw)
      (hp ⟨w, mem A.2 hw⟩ ⟨v, mem A.2 hv⟩ ((hT A.1 A.2).isClique hw hv ne))⟩
  choose f h1 h2 using ex
  obtain ⟨A, B, d, e⟩ := hN f h1
  have key : ∀ A B : {A // A ∈ T}, Disjoint A.1 B.1 → (orthGraph x).Adj (f A) (f B) →
      ⟪p, nx x (f A)⟫_ℝ ^ 2 < ⟪p, nx x (f B)⟫_ℝ ^ 2 → ∃ A ∈ T, ∃ v ∈ A, p ∈ Wb x T A v := fun A B d e l =>
    ⟨A.1, A.2, f A, h1 A, h2 A, B.1, mem_partners.2 ⟨B.2, d, f B, h1 B, e⟩, f B, h1 B, e, l, h2 B⟩
  rcases lt_or_gt_of_ne (hp ⟨_, mem A.2 (h1 A)⟩ ⟨_, mem B.2 (h1 B)⟩ e) with l | l
  · exact key A B d e l
  · exact key B A d.symm e.symm l

/-- `∑ W ≥ 1`. -/
theorem sum_W (hx : BowTies.IsRays x) (hT : Bases x T) (hN : NoChoice (orthGraph x) T) :
    1 ≤ ∑ o ∈ T.sigma fun A => A, dir.real (Wb x T o.1 o.2) := by
  have h : ∀ᵐ p ∂dir, p ∈ ⋃ a ∈ T.sigma fun A => A, Wb x T a.1 a.2 := by
    filter_upwards [TwoAverages.no_ties hx] with p hp
    obtain ⟨A, hA, v, hv, hw⟩ := some_win hT hN hp
    exact Set.mem_iUnion₂.2 ⟨⟨A, v⟩, Finset.mem_sigma.2 ⟨hA, hv⟩, hw⟩
  have e : dir.real (⋃ a ∈ T.sigma fun A => A, Wb x T a.1 a.2) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  rw [← e]
  exact measureReal_biUnion_finset_le _ _

/-- `∑ 2C ≥ 2`. -/
theorem sum_C (hx : BowTies.IsRays x) (hT : Bases x T) (hN : NoChoice (orthGraph x) T) :
    2 ≤ ∑ o ∈ T.sigma fun A => A, ((partners x T o.1 o.2).card * h0 - dir.real (Cb x T o.1 o.2)) := by
  have := TwoAverages.second hx hT hN
  rw [Finset.sum_sigma'] at this
  exact this

/-- **The total score from below.** -/
theorem total_score (hx : BowTies.IsRays x) (hT : Bases x T) (hN : NoChoice (orthGraph x) T) :
    1074000 + 200 * ∑ q ∈ T ×ˢ T with Con x q.1 q.2, JB φ4 x q.1 q.2 ≤ ∑ o ∈ T.sigma fun A => A, score x T o.1 o.2 := by
  have a := sum_W hx hT hN
  have b := sum_C hx hT hN
  have c := sum_prices hx hT
  rw [Finset.sum_sigma'] at c
  unfold score
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, c]
  linarith

/-! ### No marks -/

theorem no_marks {A : Finset V} {v : V} (h : (marks x T A v).card = 0) :
    (partners x T A v).card = 0 ∧ score x T A v = 0 := by
  have hm : marks x T A v = ∅ := Finset.card_eq_zero.1 h
  have hp : partners x T A v = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro B hB
    obtain ⟨h1, h2, y, hy, e⟩ := mem_partners.1 hB
    have : y ∈ marks x T A v := mem_marks.2 ⟨e, B, h1, h2, hy⟩
    rw [hm] at this; exact absurd this (Finset.notMem_empty _)
  refine ⟨by rw [hp]; rfl, ?_⟩
  have w : Wb x T A v = ∅ := by unfold Wb; rw [hp]; ext p; simp
  have c : Cb x T A v = ∅ := by unfold Cb; rw [hm]; ext p; simp
  unfold score; rw [w, c, hp]; simp

/-! ### The turn of an occurrence -/

/-- `m = r = 2`, different quarters, marks not perpendicular. -/
def Good (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : Prop :=
  (partners x T A v).card = 2 ∧ (marks x T A v).card = 2 ∧ ¬SameQ x T A v ∧ ¬Perp x T A v

theorem exists_turn (hx : BowTies.IsRays x) (hT : Bases x T) {A : Finset V} {v : V} (hv : v ∈ A) (h : Good x T A v) :
    ∃ p : Turn V, IsTurn x T p ∧ p.m = v ∧ marks x T A v = {p.y, p.z} ∧ p.B ∈ partners x T A v ∧ p.C ∈ partners x T A v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨y, z, hyz, e⟩ := Finset.card_eq_two.1 h2
  have hy : y ∈ marks x T A v := by rw [e]; simp
  have hz : z ∈ marks x T A v := by rw [e]; simp
  obtain ⟨ay, B, hB, dB, yB⟩ := mem_marks.1 hy
  obtain ⟨az, C, hC, dC, zC⟩ := mem_marks.1 hz
  obtain ⟨u, hu, huy⟩ := Finset.exists_mem_ne (by rw [(hT B hB).card_eq]; norm_num) y
  obtain ⟨w, hw, hwz⟩ := Finset.exists_mem_ne (by rw [(hT C hC).card_eq]; norm_num) z
  exact ⟨⟨y, v, z, B, C, u, w⟩, ⟨ay.2, az.2, hyz, fun h0 => h4 ⟨h1, h2, y, hy, z, hz, hyz, h0⟩, hB, hC, yB, zC,
    fun h => Finset.disjoint_left.1 dB hv h, fun h => Finset.disjoint_left.1 dC hv h, hu, hw, huy, hwz⟩, rfl, e,
    mem_partners.2 ⟨hB, dB, y, yB, ay⟩, mem_partners.2 ⟨hC, dC, z, zC, az⟩⟩

/-! ### The count -/

/-- **(1) of 057v for any number of bases** in which no choice of representatives avoids the contacts, with at most four
repeated occurrences. -/
theorem inequality_general (H : LocalScores) (hx : BowTies.IsRays x) (hT : Bases x T)
    (hN : NoChoice (orthGraph x) T) (h4 : 3 * T.card ≤ (T.biUnion id).card + 4) :
    (1074000 : ℝ) + 1290 * repeats x T + 12060 * Z0 x T + 4920 * Z1 x T + 7150 * LL x T + 650 * HH x T ≤
      1050 * (T.card : ℝ) ^ 2 + 36180 * T.card + 15600 * numContacts x T + 460 * bb x T + 2220 * cc x T := by
  set O := T.sigma fun A => A with hO
  have memO : ∀ {o}, o ∈ O → o.1 ∈ T ∧ o.2 ∈ o.1 := fun h => Finset.mem_sigma.1 h
  -- the turns
  have ex : ∀ o : (_ : Finset V) × V, ∃ p : Turn V, o ∈ O → Good x T o.1 o.2 → IsTurn x T p ∧ p.m = o.2 ∧
      marks x T o.1 o.2 = {p.y, p.z} ∧ p.B ∈ partners x T o.1 o.2 ∧ p.C ∈ partners x T o.1 o.2 := by
    intro o
    by_cases h : o ∈ O ∧ Good x T o.1 o.2
    · obtain ⟨p, hp⟩ := exists_turn hx hT (memO h.1).2 h.2; exact ⟨p, fun _ _ => hp⟩
    · obtain ⟨A, v⟩ := o
      exact ⟨⟨v, v, v, A, A, v, v⟩, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose τ hτ using ex
  -- one kept occurrence for each turn
  let key : (_ : Finset V) × V → V × Finset V := fun o => (o.2, marks x T o.1 o.2)
  let G := O.filter fun o => Good x T o.1 o.2
  have memG : ∀ {o}, o ∈ G ↔ o ∈ O ∧ Good x T o.1 o.2 := fun {o} => Finset.mem_filter
  have ex : ∀ k : V × Finset V, ∃ o : Option ((_ : Finset V) × V), ∀ o' ∈ G, key o' = k → ∃ r ∈ G, o = some r ∧ key r = k := by
    intro k
    by_cases h : ∃ o' ∈ G, key o' = k
    · obtain ⟨r, hr, e⟩ := h; exact ⟨some r, fun _ _ _ => ⟨r, hr, rfl, e⟩⟩
    · exact ⟨none, fun o' h1 h2 => absurd ⟨o', h1, h2⟩ h⟩
  choose rep hrep using ex
  let K := G.filter fun o => rep (key o) = some o
  let X := G.filter fun o => ¬rep (key o) = some o
  have memK : ∀ {o}, o ∈ K ↔ o ∈ G ∧ rep (key o) = some o := fun {o} => Finset.mem_filter
  have memX : ∀ {o}, o ∈ X ↔ o ∈ G ∧ ¬rep (key o) = some o := fun {o} => Finset.mem_filter
  -- (6)
  have six : 2 * X.card ≤ repeats x T := by
    have h := dup_general hx hT X (fun o ho => (memG.1 (memX.1 ho).1).1) (by
      intro o ho
      obtain ⟨r, hr, e1, e2⟩ := hrep (key o) o (memX.1 ho).1 rfl
      have e3 : r.2 = o.2 := congrArg Prod.fst e2
      have e4 : marks x T r.1 r.2 = marks x T o.1 o.2 := congrArg Prod.snd e2
      have er : (⟨r.1, o.2⟩ : (_ : Finset V) × V) = r := by rw [← e3]
      have rO := memO (memG.1 hr).1
      refine ⟨r.1, ?_, rO.1, by rw [← e3]; exact rO.2, by rw [← e3] at e4 ⊢; exact e4⟩
      rw [er]
      intro h
      exact (memX.1 h).2 (by rw [e2]; exact e1))
    have h2 : ∑ o ∈ X, (marks x T o.1 o.2).card = X.card * 2 := by
      rw [Finset.sum_congr rfl fun o ho => (memG.1 (memX.1 ho).1).2.2.1, Finset.sum_const, smul_eq_mul]
    omega
  -- the kept turns
  have inj : ∀ o ∈ K, ∀ r ∈ K, (τ o).m = (τ r).m → s((τ o).y, (τ o).z) = s((τ r).y, (τ r).z) → o = r := by
    intro o ho r hr e1 e2
    obtain ⟨oG, o1⟩ := memK.1 ho
    obtain ⟨rG, r1⟩ := memK.1 hr
    obtain ⟨-, a1, a2, -⟩ := hτ o (memG.1 oG).1 (memG.1 oG).2
    obtain ⟨-, b1, b2, -⟩ := hτ r (memG.1 rG).1 (memG.1 rG).2
    have : key o = key r := by
      refine Prod.ext (a1.symm.trans (e1.trans b1)) ?_
      change marks x T o.1 o.2 = marks x T r.1 r.2
      rw [a2, b2]
      rcases Sym2.eq_iff.1 e2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Finset.pair_comm]
    rw [this, r1] at o1
    exact (Option.some.inj o1).symm
  have hP : TurnList x T (K.image τ) := by
    refine ⟨fun p hp => ?_, fun p hp q hq e1 e2 => ?_⟩
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hp
      have := memG.1 (memK.1 ho).1
      exact (hτ o this.1 this.2).1
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hq
      rw [inj o ho r hr e1 e2]
  -- the sharing pairs
  let Bo := O.filter fun o => Bocc x T o.1 o.2 ∧ ¬SameQ x T o.1 o.2
  have memB : ∀ {o}, o ∈ Bo ↔ o ∈ O ∧ Bocc x T o.1 o.2 ∧ ¬SameQ x T o.1 o.2 := fun {o} => Finset.mem_filter
  let sp : (_ : Finset V) × V → Finset V × Finset V := fun o => (o.1, insert o.2 (marks x T o.1 o.2))
  have ne' : ∀ {o}, o ∈ Bo → o.1 ≠ insert o.2 (marks x T o.1 o.2) := by
    intro o ho
    obtain ⟨h1, h2, -⟩ := memB.1 ho
    rcases all_shared (memO h1).1 (memO h1).2 h2.2 with h | h
    · exact h
    · have := h2.1.2.1; rw [h] at this; simp at this
  have uni : ∀ {o r}, o ∈ Bo → r ∈ Bo → insert o.2 (marks x T o.1 o.2) = insert r.2 (marks x T r.1 r.2) := by
    intro o r ho hr
    obtain ⟨h1, h2, -⟩ := memB.1 ho
    obtain ⟨h3, h4', -⟩ := memB.1 hr
    exact triple_unique hx hT h4 (memO h1).1 (memO h1).2 h2 (memO h3).1 (memO h3).2 h4'
  have spi : ∀ o ∈ Bo, ∀ r ∈ Bo, sp o = sp r → o = r := by
    intro o ho r hr e
    have e1 : o.1 = r.1 := congrArg Prod.fst e
    have u := uni ho hr
    obtain ⟨h1, h2, -⟩ := memB.1 ho
    obtain ⟨h3, -, -⟩ := memB.1 hr
    have c := TurnsHarmonic.inter_le hx (hT _ (memO h1).1) (hT _ h2.2) (ne' ho)
    have := Finset.card_le_one.1 c o.2 (Finset.mem_inter.2 ⟨(memO h1).2, Finset.mem_insert_self _ _⟩) r.2
      (Finset.mem_inter.2 ⟨by rw [e1]; exact (memO h3).2, by rw [u]; exact Finset.mem_insert_self _ _⟩)
    exact Sigma.ext e1 (heq_of_eq this)
  have pay := payments hx hT hP (Bo.image sp) (by
      intro q hq
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨h1, h2, -⟩ := memB.1 ho
      refine ⟨Finset.mem_offDiag.2 ⟨(memO h1).1, h2.2, ne' ho⟩, fun d => ?_⟩
      exact Finset.disjoint_left.1 d (memO h1).2 (Finset.mem_insert_self _ _)) (by
      intro q hq r hr e
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨o', ho', rfl⟩ := Finset.mem_image.1 hr
      have e2 : o.1 = insert o'.2 (marks x T o'.1 o'.2) := congrArg Prod.snd e
      exact ne' ho (e2.trans (uni ho' ho)))
  rw [Finset.sum_image (fun o ho r hr e => inj o ho r hr (by rw [e]) (by rw [e])), Finset.sum_image spi] at pay
  -- one occurrence
  have one : ∀ o ∈ O, score x T o.1 o.2
      - 400 * (if o ∈ K then rew (sT x (τ o)) (tT x (τ o)) (uT x (τ o)) else 0)
      - 400 * (if o ∈ Bo then 21 / 4 - JB φ4 x (sp o).1 (sp o).2 else 0) ≤
      12060 + 8850 * ((partners x T o.1 o.2).card : ℝ) - 2400 * ((partners x T o.1 o.2).card - (marks x T o.1 o.2).card : ℕ)
      - 12060 * (if (marks x T o.1 o.2).card = 0 then 1 else 0) - 4920 * (if (marks x T o.1 o.2).card = 1 then 1 else 0)
      - 7150 * (if (marks x T o.1 o.2).card = 2 ∧ SameQ x T o.1 o.2 then 1 else 0)
      - 650 * ((marks x T o.1 o.2).card - 3 : ℕ)
      + 460 * (if Perp x T o.1 o.2 ∧ insert o.2 (marks x T o.1 o.2) ∈ T then 1 else 0)
      + 2220 * (if Perp x T o.1 o.2 ∧ insert o.2 (marks x T o.1 o.2) ∉ T then 1 else 0)
      + 2220 * (if o ∈ X then 1 else 0) := by
    intro o ho
    obtain ⟨hA, hv⟩ := memO ho
    have L := H x T hx hT o.1 hA o.2 hv
    have mr := marks_le_partners hx hT hA hv
    have pos : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by split_ifs <;> norm_num
    have p1 := pos (Perp x T o.1 o.2 ∧ insert o.2 (marks x T o.1 o.2) ∈ T)
    have p2 := pos (Perp x T o.1 o.2 ∧ insert o.2 (marks x T o.1 o.2) ∉ T)
    have p3 := pos (o ∈ X)
    -- outside the case `m = r = 2`, different quarters, nothing is subtracted
    have nK : ¬((partners x T o.1 o.2).card = 2 ∧ (marks x T o.1 o.2).card = 2 ∧ ¬SameQ x T o.1 o.2) → o ∉ K ∧ o ∉ Bo := by
      intro h
      constructor
      · intro hK; have g := (memG.1 (memK.1 hK).1).2; exact h ⟨g.1, g.2.1, g.2.2.1⟩
      · intro hB; have g := (memB.1 hB).2; exact h ⟨g.1.1.1, g.1.1.2.1, g.2⟩
    rw [Nat.cast_sub mr]
    obtain ⟨r, hr⟩ : ∃ r, r = (marks x T o.1 o.2).card := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = (partners x T o.1 o.2).card := ⟨_, rfl⟩
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r) with r0 | r1 | r2 | r3
    · obtain ⟨n1, n2⟩ := nK (fun h => by have := h.2.1; omega)
      have e0 : (marks x T o.1 o.2).card = 0 := by omega
      obtain ⟨e1, e2⟩ := no_marks e0
      rw [ite_eq_right n1, ite_eq_right n2, e0, e1, e2]
      norm_num [-mul_ite, -mul_boole]
      linarith
    · obtain ⟨n1, n2⟩ := nK (fun h => by have := h.2.1; omega)
      have e0 : (marks x T o.1 o.2).card = 1 := by omega
      have := L.one e0
      rw [ite_eq_right n1, ite_eq_right n2, e0]
      norm_num [-mul_ite, -mul_boole] at this ⊢
      linarith
    · have e0 : (marks x T o.1 o.2).card = 2 := by omega
      rw [e0]
      by_cases q : SameQ x T o.1 o.2
      · obtain ⟨n1, n2⟩ := nK (fun h => h.2.2 q)
        have := L.same e0 q
        rw [ite_eq_right n1, ite_eq_right n2, ite_eq_left (⟨rfl, q⟩ : 2 = 2 ∧ _)]
        norm_num [-mul_ite, -mul_boole] at this ⊢
        linarith
      · rw [ite_eq_right (fun h => q h.2 : ¬(2 = 2 ∧ _))]
        by_cases m3 : 3 ≤ (partners x T o.1 o.2).card
        · obtain ⟨n1, n2⟩ := nK (fun h => by have := h.1; omega)
          have := L.dup e0 q m3
          rw [ite_eq_right n1, ite_eq_right n2]
          norm_num [-mul_ite, -mul_boole] at this ⊢
          linarith
        · have m2 : (partners x T o.1 o.2).card = 2 := by omega
          by_cases pp : Perp x T o.1 o.2
          · have nG : o ∉ G := fun h => (memG.1 h).2.2.2.2 pp
            have n1 : o ∉ K := fun h => nG (memK.1 h).1
            rw [ite_eq_right n1]
            by_cases bt : insert o.2 (marks x T o.1 o.2) ∈ T
            · have n2 : o ∈ Bo := memB.2 ⟨ho, ⟨pp, bt⟩, q⟩
              obtain ⟨y, hy⟩ := Finset.card_pos.1 (by rw [e0]; norm_num : 0 < (marks x T o.1 o.2).card)
              have := L.perp q pp y hy
              have js := JB_share hx.ne_zero hT hA bt hv (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hy)
                (mem_marks.1 hy).1.ne'
              rw [ite_eq_left n2, ite_eq_left (⟨pp, bt⟩ : Perp x T o.1 o.2 ∧ _), m2, js]
              norm_num [-mul_ite, -mul_boole] at this ⊢
              linarith
            · have n2 : o ∉ Bo := fun h => bt (memB.1 h).2.1.2
              have := L.two e0 q m2
              rw [ite_eq_right n2, ite_eq_left (⟨pp, bt⟩ : Perp x T o.1 o.2 ∧ _), m2]
              norm_num [-mul_ite, -mul_boole] at this ⊢
              linarith
          · have oG : o ∈ G := memG.2 ⟨ho, m2, e0, q, pp⟩
            have n2 : o ∉ Bo := fun h => pp (memB.1 h).2.1.1
            rw [ite_eq_right n2]
            by_cases oK : rep (key o) = some o
            · have n1 : o ∈ K := memK.2 ⟨oG, oK⟩
              obtain ⟨t1, t2, t3, t4, t5⟩ := hτ o ho (memG.1 oG).2
              have := L.turn e0 q m2 (τ o) t1 t2 (by rw [t3]; simp) (by rw [t3]; simp) t4 t5
              rw [ite_eq_left n1, m2]
              norm_num [-mul_ite, -mul_boole] at this ⊢
              linarith
            · have n1 : o ∉ K := fun h => oK (memK.1 h).2
              have n3 : o ∈ X := memX.2 ⟨oG, oK⟩
              have := L.two e0 q m2
              rw [ite_eq_right n1, ite_eq_left n3, m2]
              norm_num [-mul_ite, -mul_boole] at this ⊢
              linarith
    · obtain ⟨n1, n2⟩ := nK (fun h => by have := h.2.1; omega)
      have := L.more (by omega)
      rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega : ¬(_ ∧ _)),
        Nat.cast_sub (by omega : 3 ≤ (marks x T o.1 o.2).card)]
      norm_num [-mul_ite, -mul_boole] at this ⊢
      linarith
  -- the sums
  have tot := Finset.sum_le_sum one
  have sub : ∀ (S : Finset ((_ : Finset V) × V)) (f : (_ : Finset V) × V → ℝ), S ⊆ O →
      ∑ o ∈ O, (if o ∈ S then f o else 0) = ∑ o ∈ S, f o := by
    intro S f h
    rw [← Finset.sum_filter]
    congr 1; ext o; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h' => ⟨h h', h'⟩⟩
  have cn : ∀ P : Finset V → V → Prop, ∑ o ∈ O, (if P o.1 o.2 then (1 : ℝ) else 0) = cnt T P := by
    intro P
    rw [cnt_eq, hO, Finset.sum_sigma]; push_cast; rfl
  have KO : K ⊆ O := fun o h => (memG.1 (memK.1 h).1).1
  have XO : X ⊆ O := fun o h => (memG.1 (memX.1 h).1).1
  have BO : Bo ⊆ O := fun o h => (memB.1 h).1
  have s1 : ∑ o ∈ O, ((partners x T o.1 o.2).card : ℝ) = 2 * numContacts x T := by
    have := sum_partners hx hT
    rw [Finset.sum_sigma'] at this; exact_mod_cast this
  have s2 : ∑ o ∈ O, (((partners x T o.1 o.2).card - (marks x T o.1 o.2).card : ℕ) : ℝ) = repeats x T := by
    unfold repeats; rw [Finset.sum_sigma']; push_cast; rfl
  have s3 : ∑ o ∈ O, (((marks x T o.1 o.2).card - 3 : ℕ) : ℝ) = HH x T := by
    unfold HH; rw [Finset.sum_sigma']; push_cast; rfl
  have s4 : (O.card : ℝ) = 3 * T.card := by
    have : O.card = T.card * 3 := by
      rw [hO, Finset.card_sigma, Finset.sum_congr rfl fun B hB => (hT B hB).card_eq]; simp
    rw [this]; push_cast; ring
  have c0 : ∑ o ∈ O, (if (marks x T o.1 o.2).card = 0 then (1 : ℝ) else 0) = cnt T fun A v => (marks x T A v).card = 0 := by
    rw [← cn]; exact Finset.sum_congr rfl fun o _ => by congr
  have c1 : ∑ o ∈ O, (if (marks x T o.1 o.2).card = 1 then (1 : ℝ) else 0) = cnt T fun A v => (marks x T A v).card = 1 := by
    rw [← cn]; exact Finset.sum_congr rfl fun o _ => by congr
  have c2 : ∑ o ∈ O, (if (marks x T o.1 o.2).card = 2 ∧ SameQ x T o.1 o.2 then (1 : ℝ) else 0) = cnt T fun A v => (marks x T A v).card = 2 ∧ SameQ x T A v := by
    rw [← cn]; exact Finset.sum_congr rfl fun o _ => by congr
  have c3 : ∑ o ∈ O, (if Perp x T o.1 o.2 ∧ insert o.2 (marks x T o.1 o.2) ∈ T then (1 : ℝ) else 0) = cnt T fun A v => Perp x T A v ∧ insert v (marks x T A v) ∈ T := by
    rw [← cn]; exact Finset.sum_congr rfl fun o _ => by congr
  have c4 : ∑ o ∈ O, (if Perp x T o.1 o.2 ∧ insert o.2 (marks x T o.1 o.2) ∉ T then (1 : ℝ) else 0) = cnt T fun A v => Perp x T A v ∧ insert v (marks x T A v) ∉ T := by
    rw [← cn]; exact Finset.sum_congr rfl fun o _ => by congr
  have c5 := sub X (fun _ => 1) XO
  have k1 := sub K (fun o => rew (sT x (τ o)) (tT x (τ o)) (uT x (τ o))) KO
  have k2 := sub Bo (fun o => 21 / 4 - JB φ4 x (sp o).1 (sp o).2) BO
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at c5
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at tot
  rw [Finset.sum_const, nsmul_eq_mul, s1, s2, s3, s4] at tot
  rw [c0, c1, c2, c3, c4, c5] at tot
  rw [k1] at tot
  have k2' : ∑ o ∈ O, (if o ∈ Bo then 21 / 4 - JB φ4 x (sp o).1 (sp o).2 else 0) = ∑ o ∈ Bo, (21 / 4 - JB φ4 x (sp o).1 (sp o).2) := k2
  rw [k2'] at tot
  have low := total_score hx hT hN
  have six' : (2 : ℝ) * X.card ≤ repeats x T := by exact_mod_cast six
  unfold Z0 Z1 LL bb cc
  linarith

theorem noChoice_of (hx : BowTies.IsRays x) (hT : Bases x T) (h4 : 3 * T.card ≤ (T.biUnion id).card + 4)
    (unc : GraphUncolourable (orthGraph x) T) : NoChoice (orthGraph x) T :=
  (TwoAverages.representatives _ _ (TwoAverages.clique hT) (TwoAverages.separate_of_rays hx hT)
    (TwoAverages.noOdd_of_card (TwoAverages.clique hT) (TwoAverages.separate_of_rays hx hT) (by
      rw [Finset.sum_congr rfl fun t ht => (hT t ht).card_eq, Finset.sum_const, smul_eq_mul]; omega))).1 unc

/-- **(1) of 057v**, from the local estimates. -/
theorem inequalityOne (H : LocalScores) : InequalityOne := by
  intro V x T hx hT h11 h29 unc
  have h4 : 3 * T.card ≤ (T.biUnion id).card + 4 := by omega
  have := inequality_general H hx hT (noChoice_of hx hT h4 unc) h4
  rw [h11] at this
  have : (548970 : ℝ) + 1290 * repeats x T + 12060 * Z0 x T + 4920 * Z1 x T + 7150 * LL x T + 650 * HH x T ≤
      15600 * numContacts x T + 460 * bb x T + 2220 * cc x T := by norm_num at this ⊢; linarith
  exact_mod_cast this

/-- In the full case `c = 0`. -/
theorem cc_zero (hx : BowTies.IsRays x)
    (full : ∀ B, B ⊆ T.biUnion id → (orthGraph x).IsNClique 3 B → B ∈ T) : cc x T = 0 := by
  unfold cc
  rw [cnt_eq]
  refine Finset.sum_eq_zero fun A hA => Finset.sum_eq_zero fun v hv => ite_eq_right ?_
  rintro ⟨⟨-, h2, y, hy, z, hz, hyz, h0⟩, hn⟩
  have e : marks x T A v = {y, z} := (Finset.eq_of_subset_of_card_le (by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption)
    (by rw [h2, Finset.card_pair hyz])).symm
  have ay := (mem_marks.1 hy).1
  have az := (mem_marks.1 hz).1
  refine hn (full _ ?_ ?_)
  · intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact Finset.mem_biUnion.2 ⟨A, hA, hv⟩
    · obtain ⟨-, B, hB, -, h⟩ := mem_marks.1 hw; exact Finset.mem_biUnion.2 ⟨B, hB, h⟩
  · rw [e]
    exact SimpleGraph.is3Clique_iff.2 ⟨v, y, z, ay, az, ⟨hyz, h0⟩, rfl⟩

/-- **At least 36 contacts**, from the local estimates. -/
theorem thirtySix (H : LocalScores) : ThirtySix := by
  intro V x T hx hT h11 h29 full unc
  have h1 := inequalityOne H x T hx hT h11 h29 unc
  have h2 := b_le hx hT (by omega : 3 * T.card ≤ (T.biUnion id).card + 4)
  rw [cc_zero hx full] at h1
  omega

/-- **"Even `N = 36` requires `D ≤ 9` when `b = c = 0`."** -/
theorem thirtySix_repeats (H : LocalScores) (hx : BowTies.IsRays x) (hT : Bases x T) (h11 : T.card = 11)
    (h29 : 29 ≤ (T.biUnion id).card) (unc : GraphUncolourable (orthGraph x) T) (hb : bb x T = 0) (hc : cc x T = 0)
    (hN : numContacts x T = 36) : repeats x T ≤ 9 := by
  have := inequalityOne H x T hx hT h11 h29 unc
  omega

end ExceptionalTurn
