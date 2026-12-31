import FiveOnAPlane.Five
import FiveOnAPlane.RigidSeven
import FiveOnAPlane.SevenTable

/-! # Seven or more marked rays: one graph (math-model 053c, section 1)

The text starts from the 1386 graphs of 030c, 63 of them with seven or more pairs, and an interval test leaves one.  Here:
the 57 graphs after that test (`graphs17`, the list that the hypothesis about the search at 17 names) hold exactly one
with more than six kept pairs. -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive EighteenActive ThreeOnAPlane

namespace FiveOnAPlane

variable {Y : Type} {y : Y → E} {n : E}

/-- **The unique necessary graph** (section 1).  At least seven marked rays and exactly `k + 17` rays: then `k = 7`, and
with the right labels the rays and the normal have the right angles of the table `rows7`. -/
theorem seven_graph [Fintype Y] (h : Searches) (hy : IsRays y) (hn : n ≠ 0) {S : Set Y} (hS : S ⊆ plane y n)
    (hi : Irredundant y S) (h7 : 7 ≤ S.ncard) (hN : Fintype.card Y = S.ncard + 17) :
    S.ncard = 7 ∧ ∃ l : ℕ → Y, Set.BijOn l (Set.Iio 24) Set.univ ∧ S = l '' (Finset.Ico 17 24 : Finset ℕ) ∧
      Fits rows7 25 fun i => if i < 24 then y (l i) else n := by
  classical
  rcases five_or h hy hn hS hi (by omega) with ⟨h5, -⟩ | ⟨-, h1⟩
  · omega
  obtain ⟨B, hBc, hBA, hB, hm, hpl, hpole⟩ := h1 (by omega) hN
  have hA : ∀ w ∈ B, Active y n w := fun w hw => by
    have : w ∈ (B : Set Y) := hw
    rw [hBA] at this; exact this
  obtain ⟨gg, ga, gb, gm⟩ := least_minimal hy hn hA hB hm
  obtain ⟨g, hg, l, hl, hP, hk⟩ := h.2.2 _ _ _ _ ⟨gg, ga, by simpa using hBc, gb, gm⟩
  -- the kept pairs
  have pr : ∀ i < g.k, ⟪y (l (2 * i)), y (l (2 * i + 1))⟫_ℝ = 0 ∧ 2 * i + 1 < 17 := fun i hi => by
    obtain ⟨a1, a2, -⟩ := TwoZeros.three_clash g hg
    have : 2 * i + 1 < 17 := by omega
    exact ⟨hP.orth _ (by omega) _ (by omega) (a2 i (Finset.mem_range.2 hi)), this⟩
  have lne : ∀ {i j}, i < 17 → j < 17 → i ≠ j → l i ≠ l j := fun hi hj hij e => hij (hl.injOn hi hj e)
  -- each marked ray completes a kept pair
  have key : ∀ x ∈ S, ∃ i < g.k, ⟪y x, y (l (2 * i))⟫_ℝ = 0 ∧ ⟪y x, y (l (2 * i + 1))⟫_ℝ = 0 := by
    intro x hx
    obtain ⟨c, hc, hxc, h0⟩ := hi.single x hx
    have gd : ThreeOnAPlane.Good g.rows 17 {i | (l i : Y) ∈ c} := by
      constructor
      · intro i hi j hj h1 h2
        by_contra hb
        rw [Bool.not_eq_false] at hb
        have o := hP.orth i hi j hj hb
        exact hc.not_orth _ h1 _ h2 (hy.ne_of_orth o) o
      · intro i hi j hj k hk h1 h2 h3
        have o1 := hP.orth i hi j (by omega) h1
        have o2 := hP.orth i hi k (by omega) h2
        have o3 := hP.orth j (by omega) k (by omega) h3
        obtain ⟨m, hm⟩ := hc.meets ![(l i : Y), l j, l k] (by
          intro a b hab
          fin_cases a <;> fin_cases b <;> first
            | exact absurd rfl hab
            | exact o1
            | exact o2
            | exact o3
            | exact symm0 o1
            | exact symm0 o2
            | exact symm0 o3) fun _ => trivial
        fin_cases m
        exacts [Or.inl hm, Or.inr (Or.inl hm), Or.inr (Or.inr hm)]
    obtain ⟨O, hO, -, hb⟩ := enum_complete 17 gd
    obtain ⟨i, hi', b1, b2⟩ := kept_pairs g hg O hO
    have hi' := Finset.mem_range.1 hi'
    obtain ⟨o, hlt⟩ := pr i hi'
    have n1 : (l (2 * i) : Y) ∉ c := fun h => by
      have := (hb (2 * i) (by omega)).2 h; rw [b1] at this; exact absurd this (by decide)
    have n2 : (l (2 * i + 1) : Y) ∉ c := fun h => by
      have := (hb (2 * i + 1) (by omega)).2 h; rw [b2] at this; exact absurd this (by decide)
    obtain ⟨t, ht, ht'⟩ := hk i hi'
    have et : t = {l (2 * i), l (2 * i + 1)} := by ext w; simpa using ht' w
    have c2 : (t.map (Function.Embedding.subtype _) : Finset Y).card = 2 := by
      rw [Finset.card_map, et]; exact Finset.card_pair (lne (by omega) (by omega) (by omega))
    rcases ht with ht | ⟨-, -, h', hh, hh'⟩
    · exact absurd (ht.1.symm.trans c2) (by decide)
    have p1 := hh' (l (2 * i)) (Finset.mem_map_of_mem _ (by simp [et]))
    have p2 := hh' (l (2 * i + 1)) (Finset.mem_map_of_mem _ (by simp [et]))
    obtain ⟨m, hm⟩ := hc.meets ![h', (l (2 * i) : Y), l (2 * i + 1)] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab
        | exact p1
        | exact p2
        | exact o
        | exact symm0 p1
        | exact symm0 p2
        | exact symm0 o) fun _ => trivial
    have hc' : h' ∈ c := by
      fin_cases m
      exacts [hm, absurd hm n1, absurd hm n2]
    have : h' = x := by
      by_contra hne; exact h0 h' (hpl ▸ hh) hne hc'
    subst this
    exact ⟨i, hi', p1, p2⟩
  choose! q hq using key
  -- different marked rays complete different pairs
  have qi : Set.InjOn q S := by
    intro a ha b hb e
    obtain ⟨a0, a1, a2⟩ := hq a ha
    obtain ⟨-, b1, b2⟩ := hq b hb
    rw [← e] at b1 b2
    exact (not_dir hy.not_parallel (dir_perp (hy.ne_zero _) (hy.ne_zero _) (pr _ a0).1 (hy.ne_zero a) (hy.ne_zero b) a1 a2
      b1 b2)).symm
  have qm : Set.MapsTo q S (Finset.range g.k : Set ℕ) := fun a ha => by simpa using (hq a ha).1
  have k1 := one_with_seven.1 g hg
  have c1 := Set.ncard_le_ncard_of_injOn q qm qi (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Finset.card_range] at c1
  have hS7 : S.ncard = 7 := by omega
  have hk7 : g.k = 7 := by omega
  refine ⟨hS7, ?_⟩
  have qs : ∀ i < 7, ∃ x ∈ S, q x = i := by
    have : q '' S = (Finset.range g.k : Set ℕ) := Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.2 qm) (by
      rw [Set.InjOn.ncard_image qi, Set.ncard_coe_finset, Finset.card_range]; omega) (Finset.finite_toSet _)
    intro i hi'
    have : i ∈ q '' S := by rw [this]; simp; omega
    exact this
  have : Nonempty Y := ⟨(Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)).some⟩
  choose! r hrS hr using qs
  let l' : ℕ → Y := fun i => if i < 17 then l i else r (i - 17)
  have l1 : ∀ i < 17, l' i = l i := fun i hi => by simp [l', hi]
  have l2 : ∀ i, 17 ≤ i → l' i = r (i - 17) := fun i hi => by simp [l', not_lt.2 hi]
  have rp : ∀ i, 17 ≤ i → i < 24 → l' i ∈ plane y n := fun i h1 h2 => by
    rw [l2 i h1]; exact hS (hrS _ (by omega))
  have la : ∀ i < 17, Active y n (l' i) := fun i hi => by rw [l1 i hi]; exact hA _ (l i).2
  have inj : Set.InjOn l' (Set.Iio 24) := by
    intro i hi j hj e
    have hi : i < 24 := hi
    have hj : j < 24 := hj
    by_cases h1 : i < 17 <;> by_cases h2 : j < 17
    · rw [l1 i h1, l1 j h2] at e; exact hl.injOn h1 h2 (Subtype.ext e)
    · exact absurd (la i h1) (not_active_plane (e ▸ rp j (by omega) hj))
    · exact absurd (la j h2) (not_active_plane (e ▸ rp i (by omega) hi))
    · rw [l2 i (by omega), l2 j (by omega)] at e
      have := congrArg q e
      rw [hr _ (by omega), hr _ (by omega)] at this
      omega
  have bij : Set.BijOn l' (Set.Iio 24) Set.univ := by
    refine ⟨fun _ _ => trivial, inj, fun w _ => ?_⟩
    have hI : (Finset.range 24).image l' = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, Finset.card_image_of_injOn (by simpa using inj), Finset.card_range]; omega
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 (hI ▸ Finset.mem_univ w)
    exact ⟨i, by simpa using hi, e⟩
  refine ⟨l', bij, ?_, ?_⟩
  · refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · rintro _ ⟨i, hi, rfl⟩
      have := Finset.mem_Ico.1 (Finset.mem_coe.1 hi)
      rw [l2 i this.1]; exact hrS _ (by omega)
    · rw [Set.InjOn.ncard_image (inj.mono fun i hi => (Finset.mem_Ico.1 (Finset.mem_coe.1 hi)).2), Set.ncard_coe_finset]
      simp; omega
  · have rr : ∀ m < 7, ⟪y (l' (17 + m)), y (l' (2 * m))⟫_ℝ = 0 ∧ ⟪y (l' (17 + m)), y (l' (2 * m + 1))⟫_ℝ = 0 := by
      intro m hm
      obtain ⟨-, a1, a2⟩ := hq _ (hrS m hm)
      rw [hr m hm] at a1 a2
      rw [l2 _ (by omega), l1 _ (by omega), l1 _ (by omega), show 17 + m - 17 = m by omega]
      exact ⟨a1, a2⟩
    refine ⟨fun i hi => ?_, fun i hi j hj hij s => ?_, fun i hi j hj hb => ?_⟩
    · split_ifs
      exacts [hy.ne_zero _, hn]
    · split_ifs with h1 h2 h2
      · exact hy.not_parallel _ _ (fun e => hij (inj h2 h1 e)) s
      · intro e; exact hpole (l' j) ⟨s, by rintro rfl; exact hy.ne_zero _ (by rw [e, zero_smul]), e⟩
      · intro e
        have s0 : s ≠ 0 := by rintro rfl; exact hn (by rw [e, zero_smul])
        exact hpole (l' i) ⟨s⁻¹, inv_ne_zero s0, by rw [e, smul_smul, inv_mul_cancel₀ s0, one_smul]⟩
      · omega
    · rcases one_with_seven.2.2 g hg (by omega) i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj) hb with
        ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · have b1 : i < 24 := by omega
        have b2 : j < 24 := by omega
        simp only [b1, b2, ite_true, l1 i a1, l1 j a2]; exact hP.orth i a1 j a2 a3
      · have b2 : j < 24 := by omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le a1
        simp only [a2, b2, ite_true]
        rw [show 17 + m - 17 = m by omega] at a3
        rcases a3 with rfl | rfl
        exacts [(rr m (by omega)).1, (rr m (by omega)).2]
      · have b2 : i < 24 := by omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le a1
        simp only [a2, b2, ite_true]
        rw [show 17 + m - 17 = m by omega] at a3
        rcases a3 with rfl | rfl
        exacts [symm0 (rr m (by omega)).1, symm0 (rr m (by omega)).2]
      · subst a1
        simp only [lt_irrefl, a3, ite_true, ite_false]; exact rp j a2 a3
      · subst a1
        simp only [lt_irrefl, a3, ite_true, ite_false]; exact symm0 (rp i a2 a3)

/-- **Eight or more marked rays: at least `k + 18` rays.** -/
theorem eight_up [Fintype Y] (h : Searches) (hy : IsRays y) (hn : n ≠ 0) {S : Set Y} (hS : S ⊆ plane y n)
    (hi : Irredundant y S) (h8 : 8 ≤ S.ncard) : S.ncard + 18 ≤ Fintype.card Y := by
  have h1 := (six_up h hy hn hS hi (by omega)).1
  by_contra hlt
  have := (seven_graph h hy hn hS hi (by omega) (by omega)).1
  omega

/-- **Seven marked rays: at least 24 rays, and with 24 one of the two placements**, up to rotation and relabelling, the
marking included. -/
theorem seven_marked [Fintype Y] (h : Searches) (hy : IsRays y) (hn : n ≠ 0) {S : Set Y} (hS : S ⊆ plane y n)
    (hi : Irredundant y S) (h7 : S.ncard = 7) : 24 ≤ Fintype.card Y ∧ (Fintype.card Y = 24 →
      S = plane y n ∧ ∃ e : Bool, ∃ l : ℕ → Y, IsCopy y 24 (ex7 e) l ∧ S = l '' (Finset.Ico 17 24 : Finset ℕ)) := by
  obtain ⟨h1, h2⟩ := six_up h hy hn hS hi (by omega)
  refine ⟨by omega, fun hN => ⟨(h2 (by omega)).2.1.symm, ?_⟩⟩
  obtain ⟨-, l, hl, e, hF⟩ := seven_graph h hy hn hS hi h7.ge (by omega)
  obtain ⟨b, L, hL⟩ := rigid7 hF
  exact ⟨b, l, ⟨hl, L, fun i hi => by have := hL i (by omega); simpa [hi, Dir] using this⟩, e⟩

end FiveOnAPlane
