import ForcedTwentyEight.Seven
import ForcedTwentyEight.Cover
import PentagonCut.Main
import NineCuts.Main

/-!
# Two rays in two of ten bases, all other rays in one (057e, sections 4 to 6: the combinatorial steps)

`missing x T` counts ordered pairs, so its number of members is `2 U`.
-/

open scoped InnerProductSpace
open Classical

namespace ForcedTwentyEight

open TriangleRules Exchange Cutting
open FlatBudget
open NoFourfold (Covered Shared through)
open HighMultiplicity (mult)
open ReflectedRepairs (ex)
open PentagonCut (ForcedAt ColoursList)
open ThreeSquares (cosSq)

variable {V : Type} {T : Finset (Finset V)} {x : V → E} {c d : V}

/-- The setting. -/
structure Two (x : V → E) (T : Finset (Finset V)) (c d : V) : Prop where
  sys : Sys x T
  ten : T.card = 10
  ne : c ≠ d
  hc : (through T c).card = 2
  hd : (through T d).card = 2
  only : ∀ v, ∀ s ∈ T, ∀ t ∈ T, v ∈ s → v ∈ t → s ≠ t → v = c ∨ v = d

lemma mem_missing {p : Finset V × Finset V} : p ∈ missing x T ↔ p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2 ∧ NoContact x p.1 p.2 := by
  unfold missing; rw [Finset.mem_filter, Finset.mem_offDiag]; tauto

lemma missing_symm : ∀ p ∈ missing x T, p.swap ∈ missing x T := fun p hp => by
  obtain ⟨h1, h2, h3, h4⟩ := mem_missing.1 hp
  exact mem_missing.2 ⟨h2, h1, h3.symm, h4.symm⟩

lemma missing_ne : ∀ p ∈ missing x T, p.1 ≠ p.2 := fun _ hp => (mem_missing.1 hp).2.2.1

namespace Two

lemma symm (Z : Two x T c d) : Two x T d c := ⟨Z.sys, Z.ten, Z.ne.symm, Z.hd, Z.hc, fun v s hs t ht h1 h2 h3 => (Z.only v s hs t ht h1 h2 h3).symm⟩

lemma good (Z : Two x T c d) {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) (hne : s ≠ t) (h1 : ¬(c ∈ s ∧ c ∈ t)) (h2 : ¬(d ∈ s ∧ d ∈ t))
    (hM : (s, t) ∉ missing x T) : Good x s t := by
  refine ⟨Finset.disjoint_left.2 fun v k1 k2 => ?_, fun h => hM (mem_missing.2 ⟨hs, ht, hne, h⟩)⟩
  rcases Z.only v s hs t ht k1 k2 hne with rfl | rfl
  · exact h1 ⟨k1, k2⟩
  · exact h2 ⟨k1, k2⟩

/-- Among the bases through `c`, at most one is outside a set that contains one of them. -/
lemma one_out (hc : (through T c).card = 2) {K : Finset (Finset V)} {A s t : Finset V} (hA : A ∈ through T c) (hK : A ∈ K) (hs : s ∈ T) (ht : t ∈ T)
    (h1 : s ∉ K) (h2 : t ∉ K) (hne : s ≠ t) : ¬(c ∈ s ∧ c ∈ t) := by
  rintro ⟨a, b⟩
  have : ({A, s, t} : Finset (Finset V)) ⊆ through T c := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    exacts [hA, mem_through.2 ⟨hs, a⟩, mem_through.2 ⟨ht, b⟩]
  have := Finset.card_le_card this
  rw [Finset.card_eq_three.2 ⟨A, s, t, by rintro rfl; exact h1 hK, by rintro rfl; exact h2 hK, hne, rfl⟩] at this
  omega

/-- **No vertex cover of size three.** -/
theorem no_cover (Z : Two x T c d) {K : Finset (Finset V)} (h3 : K.card ≤ 3) {A B : Finset V} (hA : A ∈ through T c) (kA : A ∈ K) (hB : B ∈ through T d) (kB : B ∈ K)
    (hM : ∀ p ∈ missing x T, p.1 ∈ K ∨ p.2 ∈ K) : False := by
  refine free Z.sys c (R := T \ K) Finset.sdiff_subset ?_ fun s hs t ht hne => ?_
  · have := Finset.le_card_sdiff K T; have := Z.ten; omega
  · obtain ⟨s1, s2⟩ := Finset.mem_sdiff.1 hs
    obtain ⟨t1, t2⟩ := Finset.mem_sdiff.1 ht
    exact Z.good s1 t1 hne (one_out Z.hc hA kA s1 t1 s2 t2 hne) (one_out Z.hd hB kB s1 t1 s2 t2 hne) fun h => (hM _ h).elim s2 t2

lemma card_even : Even (missing x T).card := even_card _ missing_symm missing_ne

/-- The centres in a common base: at least three contacts are missing. -/
theorem common (Z : Two x T c d) {t : Finset V} (ht : t ∈ T) (h1 : c ∈ t) (h2 : d ∈ t) : 6 ≤ (missing x T).card := by
  by_contra hn
  have ev := card_even (x := x) (T := T)
  obtain ⟨C, c1, -, -, c4⟩ := cover ∅ 2 (missing x T) missing_symm missing_ne (by simp) (by obtain ⟨k, hk⟩ := ev; omega)
  exact Z.no_cover (K := insert t C) ((Finset.card_insert_le _ _).trans (by omega)) (mem_through.2 ⟨ht, h1⟩) (by simp) (mem_through.2 ⟨ht, h2⟩) (by simp)
    fun p hp => (c4 p hp).imp (Finset.mem_insert_of_mem) Finset.mem_insert_of_mem

/-- At least two contacts are missing. -/
theorem two_missing (Z : Two x T c d) : 4 ≤ (missing x T).card := by
  by_contra hn
  have ev := card_even (x := x) (T := T)
  obtain ⟨A, hA⟩ := Finset.card_pos.1 (by rw [Z.hc]; norm_num : 0 < (through T c).card)
  obtain ⟨B, hB⟩ := Finset.card_pos.1 (by rw [Z.hd]; norm_num : 0 < (through T d).card)
  obtain ⟨C, c1, -, -, c4⟩ := cover ∅ 1 (missing x T) missing_symm missing_ne (by simp) (by obtain ⟨k, hk⟩ := ev; omega)
  exact Z.no_cover (K := insert A (insert B C)) ((Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le B C; omega)) hA (by simp) hB (by simp)
    fun p hp => (c4 p hp).imp (fun h => by simp [h]) fun h => by simp [h]

/-- With two missing contacts, none of them is at a base of a centre. -/
lemma avoid (Z : Two x T c d) (h4 : (missing x T).card ≤ 4) {p : Finset V × Finset V} (hp : p ∈ missing x T) : p.1 ∉ through T c := by
  intro h
  obtain ⟨B, hB⟩ := Finset.card_pos.1 (by rw [Z.hd]; norm_num : 0 < (through T d).card)
  obtain ⟨C, c1, -, c4⟩ := cover_after ∅ 1 (missing x T) missing_symm missing_ne (by simp) (by omega) hp
  refine Z.no_cover (K := insert p.1 (insert B C)) ((Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le B C; omega)) h (by simp) hB (by simp)
    fun r hr => ?_
  by_cases h1 : r.1 = p.1
  · exact Or.inl (by simp [h1])
  by_cases h2 : r.2 = p.1
  · exact Or.inr (by simp [h2])
  exact (c4 r hr h1 h2).imp (fun h => by simp [h]) fun h => by simp [h]

/-- **Section 5**: with at most two missing contacts, two centres in separate bases are at a right angle. -/
theorem orth_of_two (Z : Two x T c d) (sep : ∀ t ∈ T, ¬(c ∈ t ∧ d ∈ t)) (h4 : (missing x T).card ≤ 4) : ⟪x c, x d⟫_ℝ = 0 := by
  have Z' := Z.symm
  obtain ⟨A, B, hAB, eA⟩ := Finset.card_eq_two.1 Z.hc
  obtain ⟨A', B', hAB', eB⟩ := Finset.card_eq_two.1 Z.hd
  have a1 : A ∈ through T c := by rw [eA]; simp
  have a2 : B ∈ through T c := by rw [eA]; simp
  have b1 : A' ∈ through T d := by rw [eB]; simp
  have b2 : B' ∈ through T d := by rw [eB]; simp
  have av : ∀ {s t}, s ∈ through T c ∪ through T d → (s, t) ∉ missing x T := fun hs hp => by
    rcases Finset.mem_union.1 hs with h | h
    · exact Z.avoid h4 hp h
    · exact Z'.avoid h4 hp h
  let D : Fin 4 → Finset V := ![A, B, A', B']
  have Dc : ∀ i, D i ∈ through T c ∪ through T d := by
    intro i
    fin_cases i
    exacts [Finset.mem_union_left _ a1, Finset.mem_union_left _ a2, Finset.mem_union_right _ b1, Finset.mem_union_right _ b2]
  have sub : through T c ∪ through T d ⊆ T := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have DT : ∀ i, D i ∈ T := fun i => sub (Dc i)
  obtain ⟨C, c1, c2, -, c4⟩ := cover (through T c ∪ through T d) 2 (missing x T) missing_symm missing_ne (fun p hp h => av h.1 hp) (by omega)
  have cross : ∀ {s t}, s ∈ through T c → t ∈ through T d → Good x s t := fun {s t} hs ht => by
    obtain ⟨s1, s2⟩ := mem_through.1 hs
    obtain ⟨t1, t2⟩ := mem_through.1 ht
    exact Z.good s1 t1 (by rintro rfl; exact sep _ s1 ⟨s2, t2⟩) (fun h => sep _ t1 ⟨h.2, t2⟩) (fun h => sep _ s1 ⟨s2, h.1⟩) (av (Finset.mem_union_left _ hs))
  have out : ∀ {s}, s ∈ T \ ((through T c ∪ through T d) ∪ C) → s ∈ T ∧ c ∉ s ∧ d ∉ s ∧ s ∉ C := fun {s} hs => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hs
    simp only [Finset.mem_union, not_or] at h2
    exact ⟨h1, fun h => h2.1.1 (mem_through.2 ⟨h1, h⟩), fun h => h2.1.2 (mem_through.2 ⟨h1, h⟩), h2.2⟩
  refine right_angle Z.sys (D := D) (R := T \ ((through T c ∪ through T d) ∪ C)) DT hAB hAB' (mem_through.1 a1).2 (mem_through.1 a2).2 (mem_through.1 b1).2
    (mem_through.1 b2).2 (cross a1 b1) (cross a1 b2) (cross a2 b1) (cross a2 b2) Finset.sdiff_subset ?_ (fun s hs t ht hne => ?_) fun i s hs => ?_
  · have k1 := Finset.le_card_sdiff ((through T c ∪ through T d) ∪ C) T
    have k2 := Finset.card_union_le (through T c ∪ through T d) C
    have k3 := Finset.card_union_le (through T c) (through T d)
    have := Z.ten; have := Z.hc; have := Z.hd; omega
  · obtain ⟨s1, s2, s3, s4⟩ := out hs
    obtain ⟨t1, t2, t3, t4⟩ := out ht
    exact Z.good s1 t1 hne (fun h => s2 h.1) (fun h => s3 h.1) fun h => (c4 _ h).elim s4 t4
  · obtain ⟨s1, s2, s3, s4⟩ := out hs
    refine Z.good (DT i) s1 ?_ (fun h => s2 h.2) (fun h => s3 h.2) (av (Dc i))
    intro e
    rcases Finset.mem_union.1 (Dc i) with h | h <;> rw [e] at h
    · exact s2 (mem_through.1 h).2
    · exact s3 (mem_through.1 h).2

/-- **Section 6, end**: with at most three missing contacts, one of them between a base of `c` and one of `d`, the ray `c` has three extra neighbours. -/
theorem three_extra [Fintype V] (Z : Two x T c d) (cov : ∀ v, Covered T v) (sep : ∀ t ∈ T, ¬(c ∈ t ∧ d ∈ t)) (h6 : (missing x T).card ≤ 6)
    {p : Finset V × Finset V} (hp : p ∈ missing x T) (h2 : p.2 ∈ through T d) : 3 ≤ ex (orthGraph x) T c := by
  obtain ⟨A, B, hAB, eA⟩ := Finset.card_eq_two.1 Z.hc
  have a1 : A ∈ through T c := by rw [eA]; simp
  have a2 : B ∈ through T c := by rw [eA]; simp
  obtain ⟨C, c1, c2, c4⟩ := cover_after (through T c) 2 (missing x T) missing_symm missing_ne (fun r hr h => by
    obtain ⟨-, -, -, h3⟩ := mem_missing.1 hr
    exact Finset.disjoint_left.1 h3.1 (mem_through.1 h.1).2 (mem_through.1 h.2).2) (by omega) (missing_symm p hp)
  have c4 : ∀ r ∈ missing x T, r.1 ≠ p.2 → r.2 ≠ p.2 → r.1 ∈ C ∨ r.2 ∈ C := c4
  set R := T \ (through T c ∪ insert p.2 C) with hR
  have out : ∀ {s}, s ∈ R → s ∈ T ∧ c ∉ s ∧ s ≠ p.2 ∧ s ∉ C := fun {s} hs => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hs
    simp only [Finset.mem_union, Finset.mem_insert, not_or] at h2
    exact ⟨h1, fun h => h2.1 (mem_through.2 ⟨h1, h⟩), h2.2.1, h2.2.2⟩
  have pair : ∀ {s t}, s ∈ R → t ∈ R → s ≠ t → Good x s t := fun {s t} hs ht hne => by
    obtain ⟨s1, s2, s3, s4⟩ := out hs
    obtain ⟨t1, t2, t3, t4⟩ := out ht
    refine Z.good s1 t1 hne (fun h => s2 h.1) (one_out Z.hd (K := {p.2}) h2 (by simp) s1 t1 (by simpa using s3) (by simpa using t3) hne) fun h => ?_
    exact (c4 _ h s3 t3).elim s4 t4
  have link : ∀ {D s}, D ∈ through T c → s ∈ R → Good x D s := fun {D s} hD hs => by
    obtain ⟨s1, s2, s3, s4⟩ := out hs
    obtain ⟨D1, D2⟩ := mem_through.1 hD
    refine Z.good D1 s1 (by rintro rfl; exact s2 D2) (fun h => s2 h.2) (fun h => sep _ D1 ⟨D2, h.1⟩) fun h => ?_
    refine (c4 _ h (fun e => ?_) s3).elim (fun k => Finset.disjoint_left.1 c2 k hD) s4
    have e : D = p.2 := e
    exact sep _ D1 ⟨D2, by rw [e]; exact (mem_through.1 h2).2⟩
  have h3 := three_contacts Z.sys (mem_through.1 a1).1 (mem_through.1 a2).1 hAB (mem_through.1 a1).2 (mem_through.1 a2).2 (R := R) Finset.sdiff_subset (by
      have k1 := Finset.le_card_sdiff (through T c ∪ insert p.2 C) T
      have k2 := Finset.card_union_le (through T c) (insert p.2 C)
      have k3 := Finset.card_insert_le p.2 C
      have := Z.ten; have := Z.hc; rw [hR]; omega) (fun s hs t ht hne => pair hs ht hne) fun s hs => ⟨link a1 hs, link a2 hs⟩
  refine h3.trans ?_
  have sel : ∀ t, ∃ u, t ∈ R.filter (fun t => ∃ u ∈ t, ⟪x c, x u⟫_ℝ = 0) → u ∈ t ∧ ⟪x c, x u⟫_ℝ = 0 := fun t => by
    by_cases h : t ∈ R.filter (fun t => ∃ u ∈ t, ⟪x c, x u⟫_ℝ = 0)
    · obtain ⟨u, h1, h2⟩ := (Finset.mem_filter.1 h).2; exact ⟨u, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨c, fun h' => absurd h' h⟩
  choose u hu using sel
  show _ ≤ (ext (orthGraph x) T c).card
  refine Finset.card_le_card_of_injOn u (fun t ht => ?_) fun t ht t' ht' e => ?_
  · obtain ⟨u1, u2⟩ := hu t ht
    have tR := (Finset.mem_filter.1 ht).1
    refine mem_ext.2 ⟨⟨⟨?_, u2⟩, fun s hs cs us => ?_⟩, cov _, cov _⟩
    · intro e; exact (out tR).2.1 (e ▸ u1)
    · exact Finset.disjoint_left.1 (link (mem_through.2 ⟨hs, cs⟩) tR).1 us u1
  · by_contra hne
    exact Finset.disjoint_left.1 (pair (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht').1 hne).1 (hu t ht).1 (by have := (hu t' ht').1; rwa [← e] at this)

end Two

/-- **Section 6, first paragraph**: the common perpendicular of two forced rays with `|cos| ≤ 1/3` is in no base through one of them. -/
theorem no_perp (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (ten : T.card = 10) (fa : ForcedAt x T c) (hd : (through T d).card = 2) (hne : c ≠ d)
    (low : cosSq (x c) (x d) ≤ 1 / 9) {s : Finset V} (hs : s ∈ T) (cs : c ∈ s) (ds : d ∉ s) {h : V} (h1 : h ∈ s) (h2 : ⟪x h, x c⟫_ℝ = 0) (h3 : ⟪x h, x d⟫_ℝ = 0) :
    False := by
  have hch : c ≠ h := by rintro rfl; exact hx.ne_zero c (inner_self_eq_zero.1 h2)
  obtain ⟨a, a1, a2, e⟩ := TakeOver.third (hT s hs) cs h1 hch
  have n0 := hx.ne_zero
  have as : a ∈ s := by rw [e]; simp
  have big : 8 / 9 ≤ cosSq (x a) (x d) := by
    have fr := StarBases.norm_sq_frame (StarBases.norm_un (n0 c)) (StarBases.norm_un (n0 h)) (StarBases.norm_un (n0 a))
      (StarBases.inner_un (by rw [real_inner_comm]; exact h2)) (StarBases.inner_un a1.2) (StarBases.inner_un a2.2) (x d) (x d)
    unfold StarBases.un at fr
    simp only [inner_smul_right] at fr
    have q : ⟪x d, x h⟫_ℝ = 0 := by rw [real_inner_comm]; exact h3
    rw [q, real_inner_self_eq_norm_sq, real_inner_comm, real_inner_comm (x a)] at fr
    have p1 := norm_pos_iff.2 (n0 a)
    have p2 := norm_pos_iff.2 (n0 c)
    have p3 := norm_pos_iff.2 (n0 d)
    unfold ThreeSquares.cosSq at *
    have k : ⟪x a, x d⟫_ℝ ^ 2 / (‖x a‖ ^ 2 * ‖x d‖ ^ 2) + ⟪x c, x d⟫_ℝ ^ 2 / (‖x c‖ ^ 2 * ‖x d‖ ^ 2) = 1 := by
      field_simp at fr ⊢
      rw [zero_pow (by norm_num), mul_zero, zero_div, add_zero] at fr
      linarith
    linarith
  have hac : a ≠ c := a1.ne'
  have had : a ≠ d := by rintro rfl; exact ds as
  have both : NineCuts.Both x (x a) (x d) {t ∈ T | a ∉ t ∧ d ∉ t} := by
    by_contra hn
    have := NineCuts.budget hx (F := {t ∈ T | a ∉ t ∧ d ∉ t}) (j := 7) (fun t ht => hT t (Finset.mem_filter.1 ht).1) (by norm_num) (by
      have k := Finset.card_filter_add_card_filter_not (s := T) (fun t => a ∉ t ∧ d ∉ t)
      have k2 : insert s (through T d) ⊆ {t ∈ T | ¬(a ∉ t ∧ d ∉ t)} := fun t ht => by
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact Finset.mem_filter.2 ⟨hs, fun h => h.1 as⟩
        · exact Finset.mem_filter.2 ⟨(mem_through.1 ht).1, fun h => h.2 (mem_through.1 ht).2⟩
      have k3 := Finset.card_le_card k2
      rw [Finset.card_insert_of_notMem fun h => ds (mem_through.1 h).2, hd] at k3
      omega) (n0 a) (n0 d) hn
    norm_num [NineCuts.bud] at this
    linarith
  obtain ⟨b0, S, c1, c2, c3⟩ := both
  have hS : ColoursList x T ({a, d} ∪ S) := by
    refine ⟨NineCuts.noRight_union (NineCuts.noRight_pair b0) c1 ?_, fun t ht => ?_⟩
    · rintro q (rfl | rfl) y hy
      · exact (c3 y hy).1
      · exact (c3 y hy).2
    · by_cases h1 : a ∈ t
      · exact ⟨a, h1, Or.inl (Or.inl rfl)⟩
      by_cases h2 : d ∈ t
      · exact ⟨d, h2, Or.inl (Or.inr rfl)⟩
      obtain ⟨y, h3, h4⟩ := c2 t (Finset.mem_filter.2 ⟨ht, h1, h2⟩); exact ⟨y, h3, Or.inr h4⟩
  rcases fa _ hS with (h | h) | h
  · exact hac h.symm
  · exact hne h
  · exact (c3 c h).1 (by rw [real_inner_comm]; exact a1.2)

set_option maxHeartbeats 2000000 in
/-- **Section 6**: a contact is missing between the bases of the two terminals. -/
theorem Two.cross (Z : Two x T c d) (sep : ∀ t ∈ T, ¬(c ∈ t ∧ d ∈ t)) (fa : ForcedAt x T c) (fb : ForcedAt x T d) (low : cosSq (x c) (x d) ≤ 1 / 9)
    (h0 : ⟪x c, x d⟫_ℝ ≠ 0) : ∃ p ∈ missing x T, p.1 ∈ through T c ∧ p.2 ∈ through T d := by
  have hx := Z.sys.rays
  obtain ⟨A, B, hAB, eA⟩ := Finset.card_eq_two.1 Z.hc
  obtain ⟨A', B', hAB', eB⟩ := Finset.card_eq_two.1 Z.hd
  let P : Fin 2 → Finset V := ![A, B]
  let Q : Fin 2 → Finset V := ![A', B']
  have hP : ∀ i, P i ∈ through T c := by intro i; rw [eA]; fin_cases i <;> simp [P]
  have hQ : ∀ i, Q i ∈ through T d := by intro i; rw [eB]; fin_cases i <;> simp [Q]
  have PT := fun i => (mem_through.1 (hP i)).1
  have QT := fun i => (mem_through.1 (hQ i)).1
  obtain ⟨f, hf⟩ := exists_lists c Z.sys.base
  have ea : ∀ i, ∃ k, f (P i) k = c := fun i => ((hf _ (PT i)).2 c).1 (mem_through.1 (hP i)).2
  have eb : ∀ i, ∃ k, f (Q i) k = d := fun i => ((hf _ (QT i)).2 d).1 (mem_through.1 (hQ i)).2
  choose ka hka using ea
  choose kb hkb using eb
  have nPQ : ∀ i j, P i ≠ Q j := fun i j e => sep _ (PT i) ⟨(mem_through.1 (hP i)).2, by rw [e]; exact (mem_through.1 (hQ j)).2⟩
  have dis : ∀ i j, Disjoint (P i) (Q j) := fun i j => Finset.disjoint_left.2 fun v h1 h2 => by
    rcases Z.only v _ (PT i) _ (QT j) h1 h2 (nPQ i j) with rfl | rfl
    · exact sep _ (QT j) ⟨h2, (mem_through.1 (hQ j)).2⟩
    · exact sep _ (PT i) ⟨(mem_through.1 (hP i)).2, h1⟩
  have low' : cosSq (x d) (x c) ≤ 1 / 9 := by rw [PentagonCut.cosSq_comm]; exact low
  obtain ⟨i, j, hij⟩ := SevenFrames.four_contacts (A := fun i => fr x f (P i)) (B := fun i => fr x f (Q i)) (a := ka) (b := kb) (x := x c) (y := x d)
    (fun i => fr_base Z.sys hf (PT i)) (fun i => fr_base Z.sys hf (QT i)) (fr_same Z.sys hf (PT 0) (PT 1) hAB) (fr_same Z.sys hf (QT 0) (QT 1) hAB')
    (fun i => by show SevenFrames.OnRay (x (f (P i) (ka i))) _; rw [hka]; exact onRay_refl c)
    (fun i => by show SevenFrames.OnRay (x (f (Q i) (kb i))) _; rw [hkb]; exact onRay_refl d) (hx.ne_zero c) (hx.ne_zero d)
    (fun i j => (fr_apart Z.sys hf (PT i) (QT j)).2 (dis i j)) h0
    (fun i s h => no_perp hx Z.sys.base Z.ten fa Z.hd Z.ne low (PT i) (mem_through.1 (hP i)).2 (fun h' => sep _ (PT i) ⟨(mem_through.1 (hP i)).2, h'⟩)
      (mem_f hf (PT i) s) h.1 h.2)
    (fun i s h => no_perp hx Z.sys.base Z.ten fb Z.hc Z.ne.symm low' (QT i) (mem_through.1 (hQ i)).2 (fun h' => sep _ (QT i) ⟨h', (mem_through.1 (hQ i)).2⟩)
      (mem_f hf (QT i) s) h.2 h.1)
  refine ⟨(P i, Q j), mem_missing.2 ⟨PT i, QT j, nPQ i j, dis i j, fun a ha b hb e => hij ?_⟩, hP i, hQ j⟩
  obtain ⟨k, rfl⟩ := ((hf _ (PT i)).2 a).1 ha
  obtain ⟨l, rfl⟩ := ((hf _ (QT j)).2 b).1 hb
  exact ⟨k, l, e⟩

end ForcedTwentyEight
