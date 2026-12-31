import TwoHoles.Flat
import TwoHoles.Odd
import SinksCandidates.Moore

/-!
# The second check, part 3: the end

Five bases with five shared rays between them would be a pentagon, so the numbers of `Flat` apply; what is left is excluded in `Trees` and `Odd`.
-/

open Classical TriangleRules OddHoles
open ReflectedRepairs (RayCritical)
open NoFourfold (through Shared)
open SinksCandidates (inner mem_inner)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace TwoHoles
variable {V : Type} [Fintype V] {x : V → E}

section Rays
variable (h : IsKS x) (H : Slim (orthGraph x))
include h H

/-- (6) of 046b for the bases of a system without a ray in three bases. -/
lemma six_in {S : Finset (Finset V)} (hS : S ⊆ bases (orthGraph x)) :
    4 * (inner (bases (orthGraph x)) S).card ^ 2 ≤ S.card ^ 2 * (S.card - 1) :=
  SinksCandidates.six (ks_rays h) (fun t ht => mem_bases.1 ht) (fun v => H.two v) hS

/-- **Five bases with five shared rays between them contain a pentagon.** -/
lemma no_five {S : Finset (Finset V)} (hS : S ⊆ bases (orthGraph x)) (h5 : S.card = 5) (m5 : (inner (bases (orthGraph x)) S).card = 5) : False := by
  set I := inner (bases (orthGraph x)) S with hI
  -- every base of `S` has two of the rays
  have deg : ∀ A ∈ S, 2 ≤ (A.filter (· ∈ I)).card := fun A hA => by
    have s := six_in h H ((Finset.erase_subset A S).trans hS)
    rw [Finset.card_erase_of_mem hA, h5] at s
    have sub : I ⊆ inner (bases (orthGraph x)) (S.erase A) ∪ A.filter (· ∈ I) := fun v hv => by
      obtain ⟨h1, h2⟩ := mem_inner.1 hv
      by_cases vA : v ∈ A
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨vA, hv⟩)
      · refine Finset.mem_union_left _ (mem_inner.2 ⟨h1, fun B hB => Finset.mem_erase.2 ⟨?_, h2 hB⟩⟩)
        rintro rfl
        exact vA (Finset.mem_filter.1 hB).2
    have c := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [m5] at c
    by_contra hd
    have : 4 ≤ (inner (bases (orthGraph x)) (S.erase A)).card := by omega
    have := Nat.pow_le_pow_left this 2
    omega
  have ray : ∀ A ∈ S, ∀ v, ∃ u ∈ A, u ∈ I ∧ u ≠ v := fun A hA v => by
    obtain ⟨u, hu, n⟩ := Finset.exists_mem_ne (show 1 < (A.filter (· ∈ I)).card by have := deg A hA; omega) v
    exact ⟨u, (Finset.mem_filter.1 hu).1, (Finset.mem_filter.1 hu).2, n⟩
  have base : ∀ v ∈ I, ∀ A : Finset V, ∃ B ∈ S, v ∈ B ∧ B ≠ A := fun v hv A => by
    obtain ⟨h1, h2⟩ := mem_inner.1 hv
    obtain ⟨s, hs, t, ht, st, vs, vt⟩ := h1
    by_cases e : s = A
    · exact ⟨t, h2 (Finset.mem_filter.2 ⟨ht, vt⟩), vt, by rw [← e]; exact st.symm⟩
    · exact ⟨s, h2 (Finset.mem_filter.2 ⟨hs, vs⟩), vs, e⟩
  -- the walk
  obtain ⟨A0, S0⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  obtain ⟨w, -⟩ := Finset.card_pos.1 (show 0 < A0.card by rw [(mem_bases.1 (hS S0)).card_eq]; norm_num)
  obtain ⟨v0, a0, i0, -⟩ := ray A0 S0 w
  obtain ⟨A1, S1, b0, n1⟩ := base v0 i0 A0
  obtain ⟨v1, a1, i1, m1⟩ := ray A1 S1 v0
  obtain ⟨A2, S2, b1, n2⟩ := base v1 i1 A1
  obtain ⟨v2, a2, i2, m2⟩ := ray A2 S2 v1
  obtain ⟨A3, S3, b2, n3⟩ := base v2 i2 A2
  obtain ⟨v3, a3, i3, m3⟩ := ray A3 S3 v2
  obtain ⟨A4, S4, b3, n4⟩ := base v3 i3 A3
  obtain ⟨v4, a4, i4, m4⟩ := ray A4 S4 v3
  obtain ⟨A5, S5, b4, n5⟩ := base v4 i4 A4
  have uq := fun {s t : Finset V} (hs : s ∈ S) (ht : t ∈ S) {a b : V} (ab : a ≠ b) (as : a ∈ s) (bs : b ∈ s) (at' : a ∈ t) (bt : b ∈ t) =>
    base_unique H.h4 (hS hs) (hS ht) ab as bs at' bt
  -- no return after two steps
  have two' : ∀ {A B C : Finset V} {u v : V}, A ∈ S → B ∈ S → v ≠ u → u ∈ A → u ∈ B → v ∈ B → v ∈ C → B ≠ A → C ≠ A := by
    rintro A B C u v hA hB vu uA uB vB vC BA rfl
    exact BA (uq hB hA vu vB uB vC uA)
  have d20 : A2 ≠ A0 := two' S0 S1 m1 a0 b0 a1 b1 n1
  have d31 : A3 ≠ A1 := two' S1 S2 m2 a1 b1 a2 b2 n2
  have d42 : A4 ≠ A2 := two' S2 S3 m3 a2 b2 a3 b3 n3
  have d53 : A5 ≠ A3 := two' S3 S4 m4 a3 b3 a4 b4 n4
  -- after three steps
  have d30 : A3 ≠ A0 := by
    rintro rfl
    exact H.no_triangle (hS S0) (hS S1) (hS S2) n1.symm d20.symm n2.symm a0 b0 a1 b1 a2 b2 m1.symm
  have d41 : A4 ≠ A1 := by
    rintro rfl
    exact H.no_triangle (hS S1) (hS S2) (hS S3) n2.symm d31.symm n3.symm a1 b1 a2 b2 a3 b3 m2.symm
  have d52 : A5 ≠ A2 := by
    rintro rfl
    exact H.no_triangle (hS S2) (hS S3) (hS S4) n3.symm d42.symm n4.symm a2 b2 a3 b3 a4 b4 m3.symm
  -- three different bases have no common ray
  have fl : ∀ {A B C : Finset V} {v : V}, A ∈ S → B ∈ S → C ∈ S → v ∈ A → v ∈ B → v ∈ C → A ≠ B → A ≠ C → B = C := fun hA hB hC a b c AB AC =>
    SharedOnce.flat_three (fun v => H.two v) (hS hA) (hS hB) (hS hC) a b c AB AC
  have v02 : v0 ≠ v2 := by rintro rfl; exact n2 (fl S0 S1 S2 a0 b0 a2 n1.symm d20.symm).symm
  have v13 : v1 ≠ v3 := by rintro rfl; exact n3 (fl S1 S2 S3 a1 b1 a3 n2.symm d31.symm).symm
  have v24 : v2 ≠ v4 := by rintro rfl; exact n4 (fl S2 S3 S4 a2 b2 a4 n3.symm d42.symm).symm
  have v03 : v0 ≠ v3 := by rintro rfl; exact d31 (fl S0 S1 S3 a0 b0 a3 n1.symm d30.symm).symm
  have v14 : v1 ≠ v4 := by rintro rfl; exact d42 (fl S1 S2 S4 a1 b1 a4 n2.symm d41.symm).symm
  have ad := fun {t : Finset V} (ht : t ∈ S) {u v : V} (hu : u ∈ t) (hv : v ∈ t) (n : u ≠ v) => adj_of (hS ht) hu hv n
  -- after four steps
  have d40 : A4 ≠ A0 := by
    rintro rfl
    exact v13 (H.h4 v0 v2 v02 v1 v3 (ad S1 b0 a1 m1.symm) (ad S2 a2 b1 m2) (ad S0 a0 b3 v03) (ad S3 b2 a3 m3.symm))
  have d51 : A5 ≠ A1 := by
    rintro rfl
    exact v24 (H.h4 v1 v3 v13 v2 v4 (ad S2 b1 a2 m2.symm) (ad S3 a3 b2 m3) (ad S1 a1 b4 v14) (ad S4 b3 a4 m4.symm))
  have all : ({A0, A1, A2, A3, A4} : Finset (Finset V)) = S := by
    refine Finset.eq_of_subset_of_card_le (fun A hA => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [h5, Finset.card_insert_of_notMem (by simp [n1.symm, d20.symm, d30.symm, d40.symm]), Finset.card_insert_of_notMem (by simp [n2.symm, d31.symm, d41.symm]),
        Finset.card_insert_of_notMem (by simp [n3.symm, d42.symm]), Finset.card_pair n4.symm]
  rw [← all] at S5
  simp only [Finset.mem_insert, Finset.mem_singleton, d51, d52, d53, n5, or_false] at S5
  subst S5
  have v04 : v0 ≠ v4 := by rintro rfl; exact d41 (fl S0 S1 S4 a0 b0 a4 n1.symm d40.symm).symm
  refine H.nr ![v0, v1, v2, v3, v4] ⟨?_, ?_⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at e; first | exact v02 e | exact v02 e.symm | exact v13 e | exact v13 e.symm | exact v24 e | exact v24 e.symm | exact v03 e | exact v03 e.symm | exact v14 e | exact v14 e.symm | exact v04 e | exact v04 e.symm | exact m1 e | exact m1 e.symm | exact m2 e | exact m2 e.symm | exact m3 e | exact m3 e.symm | exact m4 e | exact m4 e.symm)
  · intro i
    fin_cases i
    exacts [ad S1 b0 a1 m1.symm, ad S2 b1 a2 m2.symm, ad S3 b2 a3 m3.symm, ad S4 b3 a4 m4.symm, ad S0 b4 a0 v04.symm]

/-- The bases with at least two shared rays. -/
noncomputable def rich (G : SimpleGraph V) : Finset (Finset V) := {t ∈ bases G | qq G t = 2 ∨ qq G t = 3}

omit h H in
lemma card_or (P : Finset V → Prop) (G : SimpleGraph V) : ({t ∈ bases G | P t ∧ (qq G t = 2 ∨ qq G t = 3)} : Finset (Finset V)).card =
    ({t ∈ bases G | P t ∧ qq G t = 2} : Finset (Finset V)).card + ({t ∈ bases G | P t ∧ qq G t = 3} : Finset (Finset V)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    have := (Finset.mem_filter.1 h1).2.2; have := (Finset.mem_filter.1 h2).2.2; omega

omit h H in
lemma card_rich (G : SimpleGraph V) : (rich G).card = numQ G 2 + numQ G 3 := by
  have := card_or (fun _ => True) G
  simp only [true_and] at this
  exact this

omit h in
lemma sub_inner (Q : Finset V → Prop) : ({v ∈ sh (orthGraph x) | ({t ∈ bases (orthGraph x) | v ∈ t ∧ Q t} : Finset (Finset V)).card = 2} : Finset V) ⊆
    inner (bases (orthGraph x)) {t ∈ bases (orthGraph x) | Q t} := fun v hv => by
  obtain ⟨hv, e⟩ := Finset.mem_filter.1 hv
  have r2 : 2 ≤ r (orthGraph x) v := (Finset.mem_filter.1 hv).2
  refine mem_inner.2 ⟨(qq_shared v).2 r2, ?_⟩
  have : ({t ∈ bases (orthGraph x) | v ∈ t ∧ Q t} : Finset (Finset V)) = through (bases (orthGraph x)) v :=
    Finset.eq_of_subset_of_card_le (fun t ht => by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_filter.2 ⟨h1, h2⟩) (by rw [e]; exact H.two v)
  rw [← this]
  intro t ht
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
  exact Finset.mem_filter.2 ⟨h1, h3⟩

end Rays

/-- **The second integer check, proved**: a ray-critical system with twelve bases on 29 or 30 rays, every ray in a base, has a pentagon. -/
theorem has_ring (h : IsKS x) (hc : RayCritical (orthGraph x) (bases (orthGraph x))) (cov : ∀ v, 1 ≤ r (orthGraph x) v)
    (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) (h12 : (bases (orthGraph x)).card = 12) : ∃ c, Ring (orthGraph x) c := by
  by_contra nr
  push Not at nr
  have h4 := noFourCycle (ks_rays h)
  have two := flat h hc cov h12 hn nr
  have H : Slim (orthGraph x) := ⟨h4, nr, unc h, cov, two, h12⟩
  have sm := sum_mult h hc cov h12
  have np1 := np_sh h hc cov h12
  have hs : (sh (orthGraph x)).card + Fintype.card V = 36 := by
    rw [Finset.sum_congr rfl fun v hv => show (r (orthGraph x) v : ℤ) - 1 = 1 by
      rw [le_antisymm (two v) (Finset.mem_filter.1 hv).2]; norm_num] at sm
    simp at sm; exact_mod_cast sm
  have s1 : ({v ∈ sh (orthGraph x) | c2 (orthGraph x) v + cc (orthGraph x) v = 2} : Finset V).card ≤
      (inner (bases (orthGraph x)) (rich (orthGraph x))).card := by
    have s := Finset.card_le_card (sub_inner H fun t => qq (orthGraph x) t = 2 ∨ qq (orthGraph x) t = 3)
    refine le_of_eq_of_le ?_ (s.trans (le_of_eq ?_))
    · congr 1
      refine Finset.filter_congr fun v _ => ?_
      have e := card_or (fun t => v ∈ t) (orthGraph x)
      have e' : c2 (orthGraph x) v + cc (orthGraph x) v =
          ({t ∈ bases (orthGraph x) | v ∈ t ∧ (qq (orthGraph x) t = 2 ∨ qq (orthGraph x) t = 3)} : Finset (Finset V)).card := by
        unfold c2 cc; convert e.symm
      rw [e']; exact Eq.to_iff (by congr!)
    · unfold rich; congr!
  have s2 : ({v ∈ sh (orthGraph x) | cc (orthGraph x) v = 2} : Finset V).card ≤
      (inner (bases (orthGraph x)) {t ∈ bases (orthGraph x) | qq (orthGraph x) t = 3}).card := by
    have s := Finset.card_le_card (sub_inner H fun t => qq (orthGraph x) t = 3)
    unfold cc; convert s
  have t1 := six_in h H (S := rich (orthGraph x)) (Finset.filter_subset _ _)
  have t2 := six_in h H (S := {t ∈ bases (orthGraph x) | qq (orthGraph x) t = 3}) (Finset.filter_subset _ _)
  rw [card_rich] at t1
  have six := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left s1 2)).trans t1
  have six' := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left s2 2)).trans t2
  have five : ¬(numQ (orthGraph x) 2 + numQ (orthGraph x) 3 = 5 ∧
      ({v ∈ sh (orthGraph x) | c2 (orthGraph x) v + cc (orthGraph x) v = 2} : Finset V).card = 5) := fun ⟨a, b⟩ => by
    have low : 5 ≤ (inner (bases (orthGraph x)) (rich (orthGraph x))).card := b ▸ s1
    rw [a] at t1
    have up : (inner (bases (orthGraph x)) (rich (orthGraph x))).card ≤ 5 := by
      by_contra hu
      have := Nat.pow_le_pow_left (show 6 ≤ (inner (bases (orthGraph x)) (rich (orthGraph x))).card by omega) 2
      omega
    exact no_five h H (Finset.filter_subset _ _) ((card_rich _).trans a) (le_antisymm up low)
  have hh := sum_sh_card' H.cov H.two
  have pr := fun v (hv : r (orthGraph x) v = 1) => priv_pos h hc cov hv
  have thin : jo (orthGraph x) = 0 → Thin (orthGraph x) := fun j => ⟨H, fun v hv => by
    have := pr v hv
    have : ex (orthGraph x) v ≠ 1 := fun e => by
      have m : v ∈ ({v | r (orthGraph x) v = 1 ∧ ex (orthGraph x) v = 1} : Finset V) := Finset.mem_filter.2 ⟨Finset.mem_univ v, hv, e⟩
      rw [Finset.card_eq_zero.1 j] at m; simp at m
    omega⟩
  have act := active_of h4 (unc h) hc
  rcases hn with n | n
  · obtain ⟨S, eS, sp, lS, lj⟩ := flat_rows h hc cov h12 two nr Check.sec29 (by omega) (by omega) (by omega) six six' five
    unfold Check.shape at sp
    simp only [cond_false, Bool.and_eq_true, Nat.beq_eq] at sp lS
    have j0 : jo (orthGraph x) = 0 := by rcases lj with j | ⟨-, j, -⟩ <;> [exact j; simp at j]
    have lS : S ≤ 4 := by rcases lS with ⟨j, -⟩ | j <;> [simp at j; exact j]
    exact (thin j0).no29 (by omega) (by omega) (by omega) (by omega)
  · obtain ⟨S, eS, sp, lS, lj⟩ := flat_rows h hc cov h12 two nr Check.sec30 (by omega) (by omega) (by omega) six six' five
    unfold Check.shape at sp
    simp only [cond_true, Bool.and_eq_true, Nat.beq_eq] at sp lS
    rcases lj with j | ⟨j, -, c1, M, M0⟩
    · refine (thin j).no30 act (by omega) (by omega) (by omega) fun hcc => ?_
      rcases lS with ⟨-, c1⟩ | lS
      · obtain ⟨X, hX⟩ := Finset.card_pos.1 (show 0 < ({v ∈ sh (orthGraph x) | cc (orthGraph x) v = 2} : Finset V).card by omega)
        have := hcc X; have := (Finset.mem_filter.1 hX).2; omega
      · omega
    · obtain ⟨X, hX⟩ := Finset.card_pos.1 (show 0 < ({v ∈ sh (orthGraph x) | cc (orthGraph x) v = 2} : Finset V).card by omega)
      exact H.no_odd pr act (show jo (orthGraph x) ≤ 1 by omega) (by omega) (by omega) (by omega) M (Finset.mem_filter.1 hX).2
        (Finset.sum_eq_zero_iff.1 M0 X hX)

end TwoHoles
