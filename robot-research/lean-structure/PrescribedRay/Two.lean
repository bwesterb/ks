import PrescribedRay.Main

/-!
# Two active bases at fifteen (math-model 107zzi, section 4)
-/

open scoped InnerProductSpace
open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open RotatingSectors (proj IsB proj_base)
open FifteenOff (Indep second)
open OneCut (RayCritical)
open GeneratingMinimum (rg mem_rg)
open GenerationFifteen (Theorem107zzf)
open ManyMisses

namespace PrescribedRay
variable {V : Type} [Fintype V] {x : V → E} {v : V}

/-- **The weighted bound with subtracted units.**  Weights `c` on a list `T` of bases, and units `D` taken away at rays not at a right angle to `d`: some independent selection, without rays at a right angle to `d`, meets bases of
total weight at least `0.8677765 (∑ c - ∑ D (d·a)²) + ` the units taken away at its members. -/
theorem weigh (hx : BowTies.IsRays x) (n30 : Fintype.card V ≤ 30) {d : E} (d0 : d ≠ 0) (T : Finset (Finset V)) (hT : ∀ t ∈ T, t ∈ bases (orthGraph x)) (c : Finset V → ℕ) (D : V → ℕ)
    (D0 : ∀ a, D a ≠ 0 → ⟪d, x a⟫_ℝ ≠ 0) (Dle : ∀ a, D a ≤ ∑ t ∈ T with a ∈ t, c t) :
    ∃ S : Finset V, Indep x S ∧ (∀ a ∈ S, ⟪d, x a⟫_ℝ ≠ 0) ∧ 8677765 / 10000000 * (((∑ t ∈ T, c t : ℕ) : ℝ) - ∑ a, (D a : ℝ) * proj d (x a)) + ((∑ a ∈ S, D a : ℕ) : ℝ) ≤ ((∑ t ∈ T with ∃ a ∈ t, a ∈ S, c t : ℕ) : ℝ) := by
  have Tb : ∀ t ∈ T, IsB x t := fun t ht => isB_of (hT t ht)
  let m : V → ℕ := fun a => ∑ t ∈ T with a ∈ t, c t
  let w : V → ℝ := fun a => if ⟪d, x a⟫_ℝ = 0 then 0 else (m a : ℝ) - D a
  have w0 : ∀ a, 0 ≤ w a := fun a => by
    simp only [w]; split_ifs
    · exact le_rfl
    · have : (D a : ℝ) ≤ m a := by exact_mod_cast Dle a
      linarith
  obtain ⟨I, ind, le⟩ := (second OverlapCertificate.overlap_certificate V x hx w w0 d d0).2 ((card_le_univ _).trans n30)
  have total : ∑ a, w a * proj d (x a) = ((∑ t ∈ T, c t : ℕ) : ℝ) - ∑ a, (D a : ℝ) * proj d (x a) := by
    have e : ∀ a, w a * proj d (x a) = (∑ t ∈ T, if a ∈ t then (c t : ℝ) * proj d (x a) else 0) - D a * proj d (x a) := fun a => by
      rw [← sum_filter, ← sum_mul]; simp only [w, m]; split_ifs with h
      · simp [proj, h]
      · push_cast; ring
    rw [sum_congr rfl fun a _ => e a, sum_sub_distrib, sum_comm]
    congr 1
    push_cast
    refine sum_congr rfl fun t ht => ?_
    rw [← sum_filter, ← mul_sum, show ({a | a ∈ t} : Finset V) = t by ext a; simp, proj_base d0 hx.1 (Tb t ht), mul_one]
  rw [total] at le
  refine ⟨I.filter fun a => ⟪d, x a⟫_ℝ ≠ 0, fun a ha b hb => ind a (mem_filter.1 ha).1 b (mem_filter.1 hb).1, fun a ha => (mem_filter.1 ha).2, ?_⟩
  have g1 : ∑ a ∈ I, w a = ((∑ a ∈ I with ⟪d, x a⟫_ℝ ≠ 0, m a : ℕ) : ℝ) - ((∑ a ∈ I with ⟪d, x a⟫_ℝ ≠ 0, D a : ℕ) : ℝ) := by
    push_cast
    rw [← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    simp only [w]; split_ifs <;> simp_all
  have g2 : ∑ a ∈ I with ⟪d, x a⟫_ℝ ≠ 0, m a = ∑ t ∈ T with ∃ a ∈ t, a ∈ I.filter fun a => ⟪d, x a⟫_ℝ ≠ 0, c t := by
    simp only [m]
    rw [sum_congr rfl fun a _ => sum_filter (s := T) (fun t => a ∈ t) fun t => c t, sum_comm]
    conv_rhs => rw [sum_filter]
    refine sum_congr rfl fun t ht => ?_
    split_ifs with h
    · obtain ⟨a, at', aI⟩ := h
      rw [sum_eq_single a (fun b hb ba => ite_eq_right fun bt => ind b (mem_filter.1 hb).1 a (mem_filter.1 aI).1 ba ((Tb t ht).2 b bt a at' ba)) fun h => absurd aI h, ite_eq_left at']
    · exact sum_eq_zero fun a ha => ite_eq_right fun at' => h ⟨a, at', ha⟩
  rw [g1, g2] at le
  linarith

section
variable {F u : Finset V → Fin 3 → V} (Z : ForcedOne.OneNeeds 25) (ks : IsKS x) (n30 : Fintype.card V ≤ 30) (g : Groups x v F u)
include Z ks n30 g

/-- A selection without rays at a right angle to `v` that meets all but at most one of the bases that are not active and omit `v` contains a group of contacts, up to `v` itself. -/
theorem Groups.near {S : Finset V} (ind : Indep x S) (perp : ∀ a ∈ S, ⟪x v, x a⟫_ℝ ≠ 0)
    (hit : #{s ∈ bases (orthGraph x) | (¬Active x v s ∧ v ∉ s) ∧ ∀ a ∈ s, a ∉ S} ≤ 1) : ∃ t, Active x v t ∧ ∀ i, u t i ∈ insert v S := by
  let S' : Finset V := (insert v S).filter fun a => ∀ s, Active x v s → a ∉ s
  have ind' : Indep x (insert v S) := fun a ha b hb ab => by
    rcases mem_insert.1 ha with e | ha <;> rcases mem_insert.1 hb with e' | hb
    · exact absurd (e.trans e'.symm) ab
    · rw [e]; exact perp b hb
    · rw [e', real_inner_comm]; exact perp a ha
    · exact ind a ha b hb ab
  have sm : Small x v S' := ⟨fun a ha b hb => ind' a (mem_filter.1 ha).1 b (mem_filter.1 hb).1, fun s hs a as k => (mem_filter.1 k).2 s hs as⟩
  have vS : v ∈ S' := mem_filter.2 ⟨mem_insert_self _ _, fun s hs => hs.notMem ks⟩
  have up : ∀ s ∈ bases (orthGraph x), ¬Active x v s → (¬∃ a ∈ s, a ∈ S') → s ∈ ({s ∈ bases (orthGraph x) | (¬Active x v s ∧ v ∉ s) ∧ ∀ a ∈ s, a ∉ S} : Finset (Finset V)) := fun s hs n no => by
    refine mem_filter.2 ⟨hs, ⟨n, fun vs => no ⟨v, vs, vS⟩⟩, fun a as aS => no ⟨a, as, mem_filter.2 ⟨mem_insert_of_mem aS, fun r hr ar => n ?_⟩⟩⟩
    have : s = r := by rw [← g.rg_eq r hr]; exact (g.exc r hr).only hs as (by rw [g.rg_eq r hr]; exact ar)
    rw [this]; exact hr
  have res : ∃ t, Active x v t ∧ ∀ i, u t i ∈ S' := by
    by_cases all : ∀ s ∈ bases (orthGraph x), ¬Active x v s → ∃ a ∈ s, a ∈ S'
    · exact g.full Z ks n30 sm all
    · push Not at all
      obtain ⟨t₀, h0, n0, k0⟩ := all
      have k0 : ¬∃ a ∈ t₀, a ∈ S' := by push Not; exact k0
      refine g.but_one Z ks n30 sm vS h0 n0 fun s hs n st => ?_
      by_contra k
      exact st (card_le_one.1 hit s (up s hs n k) t₀ (up t₀ h0 n0 k0))
  obtain ⟨t, ht, k⟩ := res
  exact ⟨t, ht, fun i => (mem_filter.1 (k i)).1⟩

/-- **Section 4**: fifteen bases, `v` in one of them, two active bases.  A contact of each, other than `v`. -/
theorem Groups.angles (T15 : #(bases (orthGraph x)) = 15) (r1 : mul (orthGraph x) v = 1) {s₁ s₂ : Finset V} (act : actives x v = {s₁, s₂}) (ne : s₁ ≠ s₂) {i j : Fin 3} (pv : u s₁ i ≠ v) (qv : u s₂ j ≠ v) :
    85 / 1000 < proj (x v) (x (u s₁ i)) ∧ 238 / 1000 < proj (x v) (x (u s₁ i)) + proj (x v) (x (u s₂ j)) := by
  have hx : BowTies.IsRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  have a1 : Active x v s₁ := (mem_filter.1 (show s₁ ∈ actives x v by rw [act]; simp)).2
  have a2 : Active x v s₂ := (mem_filter.1 (show s₂ ∈ actives x v by rw [act]; simp)).2
  have or' : ∀ t, Active x v t → t = s₁ ∨ t = s₂ := fun t ht => by
    have : t ∈ actives x v := mem_filter.2 ⟨ht.1, ht⟩
    rw [act] at this; simpa using this
  set p := u s₁ i with hp
  set q := u s₂ j with hq
  have pq : p ≠ q := fun e => ne (g.inj Z ks n30 a1 a2 e).1
  set L : Finset (Finset V) := {s ∈ bases (orthGraph x) | ¬Active x v s ∧ v ∉ s} with hL
  have cL : #L = 12 := by
    have c1 := card_filter_add_card_filter_not (s := bases (orthGraph x)) fun s => v ∈ s
    have c2 := card_filter_add_card_filter_not (s := ({s ∈ bases (orthGraph x) | v ∉ s} : Finset (Finset V))) fun s => Active x v s
    have e1 : ({s ∈ ({s ∈ bases (orthGraph x) | v ∉ s} : Finset (Finset V)) | Active x v s} : Finset (Finset V)) = actives x v := by
      ext s; simp only [actives, mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.notMem ks⟩, h.2⟩⟩
    have e2 : ({s ∈ ({s ∈ bases (orthGraph x) | v ∉ s} : Finset (Finset V)) | ¬Active x v s} : Finset (Finset V)) = L := by
      ext s; simp only [hL, mem_filter]; tauto
    have e3 : #{s ∈ bases (orthGraph x) | v ∈ s} = mul (orthGraph x) v := rfl
    have e4 : #(actives x v) = 2 := by rw [act, card_pair ne]
    rw [e1, e2] at c2
    omega
  have twice : ∀ {t k}, Active x v t → u t k ≠ v → 2 ≤ ∑ s ∈ L with u t k ∈ s, 1 := fun {t k} ht n => by
    have := g.shared Z ks n30 ht k n
    rw [← card_eq_sum_ones, hL, filter_filter]; exact this
  have together : ∀ {t k}, Active x v t → u t k ≠ v → ⟪x v, x (u t k)⟫_ℝ ≠ 0 := fun {t k} ht n => by
    obtain ⟨-, S, ind, vS, hit⟩ := id ht
    exact ind v vS _ ((contacts_in ks (g.exc t ht) ind (by rw [g.rg_eq t ht]; exact hit)).2 k) n.symm
  have sumD : ∀ (f : V → ℝ) (r : V), ∑ a, (if a = r then (2 : ℝ) else 0) * f a = 2 * f r := fun f r => by simp
  have miss : ∀ S : Finset V, #{s ∈ L | ∃ a ∈ s, a ∈ S} + #{s ∈ bases (orthGraph x) | (¬Active x v s ∧ v ∉ s) ∧ ∀ a ∈ s, a ∉ S} = 12 := fun S => by
    rw [← cL, ← card_filter_add_card_filter_not (s := L) fun s => ∃ a ∈ s, a ∈ S]
    congr 2; rw [hL, filter_filter]; ext s; simp
  constructor
  · -- the slots of `s₂` have weight two, two units are taken away at `p`
    have nL : s₂ ∉ L := fun k => (mem_filter.1 k).2.1 a2
    let c : Finset V → ℕ := fun t => if t = s₂ then 2 else 1
    have cc : ∀ M : Finset (Finset V), M ⊆ L → ∑ t ∈ M, c t = #M := fun M hM => by
      rw [card_eq_sum_ones]; exact sum_congr rfl fun t ht => ite_eq_right fun e : t = s₂ => nL (by rw [← e]; exact hM ht)
    obtain ⟨S, ind, perp, le⟩ := weigh hx n30 (ks.ne_zero v) (insert s₂ L) (fun t ht => by
      rcases mem_insert.1 ht with rfl | ht; exacts [a2.1, (mem_filter.1 ht).1]) c (fun a => if a = p then 2 else 0)
      (fun a ha => by split_ifs at ha with e <;> [(rw [e]; exact together a1 pv); exact absurd rfl ha])
      (fun a => by
        split_ifs with e
        · have h1 := twice a1 pv
          rw [e]
          refine h1.trans ((le_of_eq ?_).trans (sum_le_sum_of_subset (filter_subset_filter _ (subset_insert s₂ L))))
          rw [cc _ (filter_subset _ _), card_eq_sum_ones]
        · exact Nat.zero_le _)
    have tot : ∑ t ∈ insert s₂ L, c t = 14 := by rw [sum_insert nL, cc L subset_rfl, cL]; simp [c]
    have hits : ∑ t ∈ insert s₂ L with ∃ a ∈ t, a ∈ S, c t ≤ 2 + #{s ∈ L | ∃ a ∈ s, a ∈ S} := by
      rw [filter_insert]; split_ifs
      · rw [sum_insert fun k => nL (mem_filter.1 k).1, cc _ (filter_subset _ _)]; simp [c]
      · rw [cc _ (filter_subset _ _)]; omega
    have small : ∑ t ∈ insert s₂ L with ∃ a ∈ t, a ∈ S, c t ≤ 12 + ∑ a ∈ S, if a = p then 2 else 0 := by
      by_contra big
      have m := miss S
      have pS : p ∉ S := fun k => by
        have : ∑ a ∈ S, (if a = p then 2 else 0) = 2 := by rw [sum_ite_eq' S p]; simp [k]
        omega
      have hs2 : ∃ a ∈ s₂, a ∈ S := by
        by_contra k
        rw [filter_insert, ite_eq_right k, cc _ (filter_subset _ _)] at big; omega
      obtain ⟨t, ht, all⟩ := g.near Z ks n30 ind perp (by omega)
      rcases or' t ht with rfl | rfl
      · rcases mem_insert.1 (all i) with e | e; exacts [pv e, pS e]
      · -- a selected ray of `s₂` excludes its own contact
        obtain ⟨a, as, aS⟩ := hs2
        rw [← g.rg_eq t a2] at as
        obtain ⟨k, -, rfl⟩ := mem_image.1 as
        have o := ((g.exc t a2).nbr k (u t k)).2 (Or.inl rfl)
        rcases mem_insert.1 (all k) with e | e
        · rw [e] at o; exact perp _ aS o.symm.2
        · exact not_adj ind aS e o
    rw [tot] at le
    have small : ((∑ t ∈ insert s₂ L with ∃ a ∈ t, a ∈ S, c t : ℕ) : ℝ) ≤ 12 + ((∑ a ∈ S, if a = p then 2 else 0 : ℕ) : ℝ) := by exact_mod_cast small
    have e := sumD (fun a => proj (x v) (x a)) p
    push_cast at le small e
    rw [e] at le
    linarith
  · obtain ⟨S, ind, perp, le⟩ := weigh hx n30 (ks.ne_zero v) L (fun t ht => (mem_filter.1 ht).1) (fun _ => 1) (fun a => (if a = p then 2 else 0) + if a = q then 2 else 0)
      (fun a ha => by
        by_cases e : a = p
        · rw [e]; exact together a1 pv
        · by_cases e' : a = q
          · rw [e']; exact together a2 qv
          · simp [e, e'] at ha)
      (fun a => by
        by_cases e : a = p
        · have := twice a1 pv; rw [e]; simpa [pq] using this
        · by_cases e' : a = q
          · have := twice a2 qv; rw [e']; simpa [pq.symm] using this
          · simp [e, e'])
    have small : ∑ t ∈ L with ∃ a ∈ t, a ∈ S, 1 ≤ 10 + ∑ a ∈ S, ((if a = p then 2 else 0) + if a = q then 2 else 0) := by
      by_contra big
      have m := miss S
      rw [← card_eq_sum_ones, sum_add_distrib, sum_ite_eq' S p, sum_ite_eq' S q] at big
      have pS : p ∉ S := fun k => by rw [ite_eq_left k] at big; omega
      have qS : q ∉ S := fun k => by rw [ite_eq_left k] at big; omega
      obtain ⟨t, ht, all⟩ := g.near Z ks n30 ind perp (by omega)
      rcases or' t ht with rfl | rfl
      · rcases mem_insert.1 (all i) with e | e; exacts [pv e, pS e]
      · rcases mem_insert.1 (all j) with e | e; exacts [qv e, qS e]
    have small : ((∑ t ∈ L with ∃ a ∈ t, a ∈ S, 1 : ℕ) : ℝ) ≤ 10 + ((∑ a ∈ S, ((if a = p then 2 else 0) + if a = q then 2 else 0) : ℕ) : ℝ) := by exact_mod_cast small
    have tot : ∑ _t ∈ L, 1 = 12 := by rw [← card_eq_sum_ones, cL]
    rw [tot] at le
    have e : ∑ a, (((if a = p then 2 else 0) + if a = q then 2 else 0 : ℕ) : ℝ) * proj (x v) (x a) = 2 * proj (x v) (x p) + 2 * proj (x v) (x q) := by
      rw [← sumD (fun a => proj (x v) (x a)) p, ← sumD (fun a => proj (x v) (x a)) q, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      push_cast; ring
    rw [e] at le
    push_cast at le small
    linarith
end

/-- **Section 4 of 107zzi.**  Fifteen bases, a private ray `v` in no generating selection with exactly one miss, two active bases: with contacts `p ≠ v`, `q ≠ v` of the two, `(v·p)², (v·q)² > 0.085` and `(v·p)² + (v·q)² > 0.238`
for unit vectors (`proj` is the squared cosine). -/
theorem two_groups (O : Theorem107zzf) (Z : ForcedOne.OneNeeds 25) (rc : RayCritical x) (n30 : Fintype.card V ≤ 30) (T15 : #(bases (orthGraph x)) = 15) (fail : ¬Generated x v) (r1 : mul (orthGraph x) v = 1) (e2 : #(actives x v) = 2) :
    ∃ F u, Groups x v F u ∧ ∀ s t, Active x v s → Active x v t → s ≠ t → ∀ i j, u s i ≠ v → u t j ≠ v →
      85 / 1000 < proj (x v) (x (u s i)) ∧ 85 / 1000 < proj (x v) (x (u t j)) ∧ 238 / 1000 < proj (x v) (x (u s i)) + proj (x v) (x (u t j)) := by
  obtain ⟨F, u, g⟩ := groups (exceptional O rc n30 T15.le fail)
  refine ⟨F, u, g, fun s t hs ht st i j ne nf => ?_⟩
  have act : actives x v = {s, t} := (eq_of_subset_of_card_le (fun a ha => by
    rcases mem_insert.1 ha with rfl | ha
    · exact mem_filter.2 ⟨hs.1, hs⟩
    · rw [mem_singleton.1 ha]; exact mem_filter.2 ⟨ht.1, ht⟩) (by rw [e2, card_pair st])).symm
  have a := g.angles Z rc.ks n30 T15 r1 act st ne nf
  have b := g.angles Z rc.ks n30 T15 r1 (act.trans (pair_comm _ _)) st.symm nf ne
  exact ⟨a.1, b.1, a.2⟩
end PrescribedRay
