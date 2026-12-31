import Pentagons.Eleven
import ManyMates.Main
import ManyMates.Plain
import NineRequired.Main
import Cutting.Main

/-! # Kochen-Specker systems with eleven bases -/

open Classical Finset OddHoles TriangleRules

namespace Pentagons
variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

omit [Fintype V] in
lemma ks_four (h : IsKS x) : NoFourCycle 𝔾 := noFourCycle ⟨h.ne_zero, h.not_parallel⟩

/-- 027c: a ray of a system with `T` bases lies in at most `T - 9` of them. -/
lemma rr_le (h : IsKS x) (v : V) : rr 𝔾 v + 9 ≤ (triangles 𝔾).card := by
  have h1 := NineRequired.through_le h v
  have h2 : Cutting.bases x = triangles 𝔾 := by
    ext t; rw [Cutting.mem_bases, mem_tri]; rfl
  have h3 : (Cutting.through x v).card = rr 𝔾 v := by
    unfold Cutting.through rr; rw [h2]
  have h5 := congrArg card h2
  omega

/-- The assumptions of 040d. -/
lemma flat11 (h : IsKS x) (h11 : (triangles 𝔾).card = 11) (cov : ∀ v, 1 ≤ rr 𝔾 v) : ManyMates.Flat11 x :=
  ⟨h, fun v => by
    have h1 := rr_le h v
    have h2 := cov v
    change rr 𝔾 v = 1 ∨ rr 𝔾 v = 2
    omega, h11⟩

/-- **Section 3, with the number `E` of extra pairs from 040d** (theorems `total_unconditional`, `lines_plain` there). -/
theorem eleven_flat (S : ManyMates.Flat11 x) (deg : ∀ v, 3 ≤ (𝔾).degree v) :
    (Fintype.card V = 29 → 22 ≤ (pentagons 𝔾).card) ∧ (Fintype.card V = 30 → 15 ≤ (pentagons 𝔾).card) := by
  have h4 := ks_four S.ks
  have flat : ∀ v, rr 𝔾 v = 1 ∨ rr 𝔾 v = 2 := S.flat
  have hr : ∀ v, 1 ≤ rr 𝔾 v := fun v => by rcases flat v with h | h <;> omega
  have h2 : ∀ v, rr 𝔾 v ≤ 2 := fun v => by rcases flat v with h | h <;> omega
  have hT : (triangles 𝔾).card = 11 := S.eleven
  -- numbers
  have w : Fintype.card V + (sh 𝔾).card = 33 := by
    have h1 : ∑ v, rr 𝔾 v = 3 * (triangles 𝔾).card := by exact_mod_cast sum_rr (G := 𝔾)
    have h3 : ∑ v, rr 𝔾 v = ∑ v, (1 + if Shared 𝔾 v then 1 else 0) := sum_congr rfl fun v _ => by
      unfold Shared; rcases flat v with h | h <;> rw [h] <;> simp
    rw [sum_add_distrib, ← card_filter, sum_const, card_univ, smul_eq_mul, mul_one] at h3
    have h5 : (sh 𝔾).card = ({v | Shared 𝔾 v} : Finset V).card := rfl
    omega
  have hm := edges_eq h4 hr
  have hm' := ManyMates.edges S
  have hc := crowd_ge h4 hr
  have hz : ∑ v ∈ sh 𝔾, zz 𝔾 v = 2 * EndpointCaps.numWith 𝔾 2 + 6 * EndpointCaps.numWith 𝔾 3 := by
    rw [← EndpointCaps.sum_zz S.sq S.flat]
    exact sum_congr rfl fun v _ => (zz_eq v).symm
  have win := SharedOnce.winner x 𝔾 (triangles 𝔾) S.ks.embedding (fun t ht => mem_tri.1 ht)
    (fun v => (h2 v : (NoFourfold.through (triangles 𝔾) v).card ≤ 2)) S.ks.uncol
  rw [numPairs_eq, numEnds_eq h4 hr] at win
  have m1 := min_le_left (numEnds 𝔾) (SharedOnce.room (triangles 𝔾))
  have m2 := min_le_right (numEnds 𝔾) (SharedOnce.room (triangles 𝔾))
  have five := total_flat h4 hr h2 deg
  have hg : ∑ x with Shared 𝔾 x, (ee 𝔾 x : ℤ) * (ee 𝔾 x + zz 𝔾 x + 1) = gain 𝔾 := rfl
  rw [hg, twoShared_eq, hT] at five
  have g2 := gain_two (G := 𝔾)
  obtain ⟨six4, six3, six0⟩ := total_six h4 h2
  obtain ⟨t29, t30⟩ := ManyMates.total_unconditional x S
  obtain ⟨l29, l30⟩ := ManyMates.lines_plain S
  obtain ⟨c29, c30⟩ := ManyMates.complete x S
  have hE : ThreeLoose.numExtra 𝔾 = FlatBudget.numExtra 𝔾 (triangles 𝔾) := by omega
  rw [hE] at t29 t30 l29 l30
  have zlt : ∀ v ∈ sh 𝔾, zz 𝔾 v + 1 ≤ (sh 𝔾).card := fun v hv => by
    rw [← zz_eq]; exact ManyMates.zz_lt v (mem_sh.1 hv)
  -- one shared mate at most
  have mates1 : (∀ v ∈ sh 𝔾, zz 𝔾 v ≤ 1) →
      5 * (numEnds 𝔾 : ℤ) - (4 * (sh 𝔾).card - 2 * ∑ x ∈ sh 𝔾, (zz 𝔾 x : ℤ)) ≤ gain 𝔾 := fun h => gain_line 5 4 2 fun v hv => by
    have := h v hv
    interval_cases zz 𝔾 v
    · push_cast; nlinarith [sq_nonneg ((ee 𝔾 v : ℤ) - 2)]
    · have := parab (ee 𝔾 v) 1 2; push_cast at this ⊢; linarith
  have hzZ : ∑ v ∈ sh 𝔾, (zz 𝔾 v : ℤ) = 2 * EndpointCaps.numWith 𝔾 2 + 6 * EndpointCaps.numWith 𝔾 3 := by exact_mod_cast hz
  rw [hzZ] at mates1
  have elevenCase : ∀ s, TurnsHarmonic.Eleven x s → (∀ v ∈ sh 𝔾, zz 𝔾 v ≤ 1) ∧ EndpointCaps.numWith 𝔾 2 = s := fun s Q =>
    ⟨fun v hv => by rw [← zz_eq]; exact Q.mate v (mem_sh.1 hv), Q.two⟩
  -- no triangle of shared rays if everyone has at most one shared mate
  have noTri : (∀ v ∈ sh 𝔾, zz 𝔾 v ≤ 1) → EndpointCaps.numWith 𝔾 3 = 0 := fun h => by
    by_contra hn
    obtain ⟨t, ht, hs⟩ := full_of hn
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < t.card by rw [tri_card ht]; norm_num)
    obtain ⟨a, b, k1, k2, k3, rfl⟩ := tri_at ht hv
    have : 1 < zz 𝔾 v := one_lt_card.2 ⟨a, mem_filter.2 ⟨mem_univ _, ⟨k1, b, k2, k3⟩, mem_sh.1 (hs (by simp))⟩, b,
      mem_filter.2 ⟨mem_univ _, ⟨k2, a, k1, k3.symm⟩, mem_sh.1 (hs (by simp))⟩, k3.ne⟩
    have := h v (hs hv)
    omega
  refine ⟨fun hV => ?_, fun hV => ?_⟩
  · -- 29 rays
    have hw : (sh 𝔾).card = 4 := by omega
    have s4 := six4 (by omega)
    obtain ⟨e31, -⟩ := t29 hV
    obtain ⟨-, a2, a3, a4⟩ := l29 hV
    rw [hV, hm, hT] at five
    push_cast at five
    by_cases q : EndpointCaps.numWith 𝔾 3 = 1 ∧ EndpointCaps.numWith 𝔾 2 = 1
    · -- a triangle with a leaf
      obtain ⟨q3, q2⟩ := q
      have zpos : ∀ v ∈ sh 𝔾, zz 𝔾 v ≠ 0 := fun v hv => by
        rw [← zz_eq]; exact EndpointCaps.zz_pos S.sq S.flat hw q3 q2 (mem_sh.1 hv)
      have L : SharedOnce.room (triangles 𝔾) ≤ 1 := by
        obtain ⟨t, ht, hs⟩ := full_of (G := 𝔾) (by omega)
        rw [room_full ht hs]
        have k : (sh 𝔾 \ t).card = 1 := by rw [card_sdiff_of_subset hs, tri_card ht]; omega
        refine (sum_le_card_nsmul _ _ 1 fun v hv => ?_).trans (by rw [k]; rfl)
        have hv := (mem_sdiff.1 hv).1
        have := most_pos (mem_sh.1 hv) (zpos v hv)
        omega
      have g := gain_line (G := 𝔾) 5 3 1 fun v hv => by
        have h1 := zpos v hv
        have h3 := zlt v hv
        have h3 : zz 𝔾 v ≤ 3 := by omega
        interval_cases zz 𝔾 v
        · exact absurd rfl h1
        · have := parab (ee 𝔾 v) 1 2; push_cast at this ⊢; linarith
        · push_cast; nlinarith [sq_nonneg ((ee 𝔾 v : ℤ) - 1)]
        · have := parab (ee 𝔾 v) 0 4; push_cast at this ⊢; linarith
      rw [hzZ] at g
      have E3 : FlatBudget.numExtra 𝔾 (triangles 𝔾) = 31 ∨ FlatBudget.numExtra 𝔾 (triangles 𝔾) = 32 ∨ 33 ≤ FlatBudget.numExtra 𝔾 (triangles 𝔾) := by omega
      rcases E3 with E3 | E3 | E3
      · have : 5 ≤ numEnds 𝔾 := by by_contra k; omega
        omega
      · have : 5 ≤ numEnds 𝔾 := by by_contra k; omega
        omega
      · omega
    · have cases : (EndpointCaps.numWith 𝔾 3 = 1 ∧ EndpointCaps.numWith 𝔾 2 = 0) ∨ (EndpointCaps.numWith 𝔾 3 = 0 ∧ EndpointCaps.numWith 𝔾 2 = 3) ∨
          (EndpointCaps.numWith 𝔾 3 = 0 ∧ EndpointCaps.numWith 𝔾 2 = 2 ∧ 33 ≤ FlatBudget.numExtra 𝔾 (triangles 𝔾)) ∨
          ∃ s ≤ 2, TurnsHarmonic.Eleven x s := by
        rcases c29 hV with ⟨h, h'⟩ | h | ⟨h, h', -⟩ | h
        · left; omega
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl ⟨h, h', a4 h h'⟩))
        · exact .inr (.inr (.inr h))
      rcases cases with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩ | ⟨s, hs, Q⟩
      · have := a2 h h'; omega
      · have := a3 h h'; omega
      · omega
      · obtain ⟨z1, h2⟩ := elevenCase s Q
        have h3 := noTri z1
        have g := mates1 z1
        omega
  · -- 30 rays
    have hw : (sh 𝔾).card = 3 := by omega
    have s3 := six3 (by omega)
    obtain ⟨e32, -⟩ := t30 hV
    obtain ⟨-, a2⟩ := l30 hV
    rw [hV, hm, hT] at five
    push_cast at five
    rcases c30 hV with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨s, hs, Q⟩
    · obtain ⟨t, ht, hs⟩ := full_of (G := 𝔾) (by omega)
      have e : t = sh 𝔾 := eq_of_subset_of_card_le hs (by rw [tri_card ht]; omega)
      have s0 := six0 (by omega) (e ▸ ht)
      have L : SharedOnce.room (triangles 𝔾) = 0 := by rw [room_full ht hs, e]; simp
      have g := gain_line (G := 𝔾) 6 6 2 fun v hv => by
        have z : zz 𝔾 v = 2 := by
          have h1 : 2 ≤ zz 𝔾 v := by
            obtain ⟨a, b, k1, k2, k3, r⟩ := tri_at ht (e ▸ hv)
            have ha : a ∈ sh 𝔾 := hs (by rw [r]; simp)
            have hb : b ∈ sh 𝔾 := hs (by rw [r]; simp)
            exact one_lt_card.2 ⟨a, mem_filter.2 ⟨mem_univ _, ⟨k1, b, k2, k3⟩, mem_sh.1 ha⟩, b,
              mem_filter.2 ⟨mem_univ _, ⟨k2, a, k1, k3.symm⟩, mem_sh.1 hb⟩, k3.ne⟩
          have := zlt v hv; omega
        rw [z]
        have := parab (ee 𝔾 v) 1 3; push_cast at this ⊢; linarith
      rw [hzZ] at g
      have E3 : FlatBudget.numExtra 𝔾 (triangles 𝔾) = 32 ∨ FlatBudget.numExtra 𝔾 (triangles 𝔾) = 33 ∨ 34 ≤ FlatBudget.numExtra 𝔾 (triangles 𝔾) := by omega
      rcases E3 with E3 | E3 | E3
      · have : 4 ≤ numEnds 𝔾 := by by_contra k; omega
        omega
      · have : 3 ≤ numEnds 𝔾 := by by_contra k; omega
        omega
      · omega
    · have := a2 h h'; omega
    · obtain ⟨z1, h2⟩ := elevenCase s Q
      have h3 := noTri z1
      have g := mates1 z1
      have L := room_mates z1
      rw [hz] at L
      omega

/-- **Eleven bases.**  A Kochen-Specker system with exactly eleven bases (orthogonal triples), every ray in a base and at a right angle to at least
three others, has at least 22 pentagons on 29 rays and at least 15 on 30 rays. -/
theorem eleven_bases (h : IsKS x) (h11 : (triangles 𝔾).card = 11) (cov : ∀ v, ∃ t ∈ triangles 𝔾, v ∈ t) (deg : ∀ v, 3 ≤ (𝔾).degree v) :
    (Fintype.card V = 29 → 22 ≤ (pentagons 𝔾).card) ∧ (Fintype.card V = 30 → 15 ≤ (pentagons 𝔾).card) :=
  eleven_flat (flat11 h h11 fun v => let ⟨t, ht, hv⟩ := cov v; card_pos.2 ⟨t, mem_filter.2 ⟨ht, hv⟩⟩) deg

/-- The same for ray-critical systems: every ray is needed. -/
theorem eleven_critical (h : IsKS x) (hc : Critical 𝔾) (h11 : (triangles 𝔾).card = 11) :
    (Fintype.card V = 29 → 22 ≤ (pentagons 𝔾).card) ∧ (Fintype.card V = 30 → 15 ≤ (pentagons 𝔾).card) :=
  eleven_bases h h11 (fun v => let ⟨_, _, h1, h2, h3⟩ := hc.in_triangle v; ⟨_, tri_of h1 h2 h3, by simp⟩) hc.three_le_degree

end Pentagons
