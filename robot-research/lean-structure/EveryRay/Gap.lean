import EveryRay.Count
import EveryRay.Slack

/-!
# The gap at an exceptional ray (end of par. 2)

`{u, q, q'}` is the base at `u`.  Its two mates cut the circle of `u` into two halves of 90 degrees:
the rays `± (cos θ q + s sin θ q')`, `0 ≤ θ ≤ 90` degrees, for the sign `s = 1` and `s = -1`.
-/

open scoped InnerProductSpace
open Classical Real

namespace EveryRay

open TriangleRules

variable {V : Type} [Fintype V] {x : V → E}

/-- The neighbours of `u` strictly inside the half with sign `s`. -/
noncomputable def half (x : V → E) (u q q' : V) (s : ℝ) : Finset V :=
  (nb x u).filter fun y => 0 < s * (⟪x y, x q⟫_ℝ * ⟪x y, x q'⟫_ℝ)

/-- The angle from `q` to `y`, between 0 and 90 degrees. -/
noncomputable def angle (x : V → E) (q y : V) : ℝ := arccos |⟪x y, x q⟫_ℝ|

/-- The differences of consecutive members of a list. -/
def gaps : List ℝ → List ℝ
  | a :: b :: l => (b - a) :: gaps (b :: l)
  | _ => []

/-- The angular gaps of a half: between consecutive members of `q`, the neighbours inside, `q'`. -/
noncomputable def halfGaps (x : V → E) (u q q' : V) (s : ℝ) : List ℝ :=
  gaps (0 :: (((half x u q q' s).image (angle x q)).sort (· ≤ ·) ++ [π / 2]))

/-! ### Lists -/

theorem gaps_sum (a b : ℝ) (l : List ℝ) : (gaps (a :: (l ++ [b]))).sum = b - a := by
  induction l generalizing a with
  | nil => simp [gaps]
  | cons c l ih => simp only [List.cons_append, gaps, List.sum_cons, ih]; ring

theorem gaps_length (a : ℝ) (l : List ℝ) : (gaps (a :: l)).length = l.length := by
  induction l generalizing a with
  | nil => simp [gaps]
  | cons c l ih => simp [gaps, ih]

theorem gaps_nonneg {l : List ℝ} (h : l.Pairwise (· ≤ ·)) : ∀ t ∈ gaps l, 0 ≤ t := by
  induction l with
  | nil => simp [gaps]
  | cons a l ih =>
    cases l with
    | nil => simp [gaps]
    | cons b l =>
      intro t ht
      rw [List.pairwise_cons] at h
      simp only [gaps, List.mem_cons] at ht
      rcases ht with rfl | ht
      · have := h.1 b (by simp); linarith
      · exact ih h.2 t ht

theorem gaps_mem {l : List ℝ} (h : l.Pairwise (· ≤ ·)) {a b : ℝ} (ha : a ∈ l) (hb : b ∈ l) (ab : a < b)
    (no : ∀ c ∈ l, ¬(a < c ∧ c < b)) : b - a ∈ gaps l := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [List.pairwise_cons] at h
    have ih := fun a' b' => ih h.2 a' b' fun c hc => no c (by simp [hc])
    have hb' : b ∈ l := by
      rcases List.mem_cons.1 hb with rfl | hb
      · rcases List.mem_cons.1 ha with rfl | ha
        · exact absurd ab (lt_irrefl _)
        · exact absurd (h.1 a ha) (not_le.2 ab)
      · exact hb
    cases l with
    | nil => simp at hb'
    | cons d l =>
      simp only [gaps, List.mem_cons]
      by_cases ha' : a ∈ d :: l
      · exact Or.inr (ih ha' hb')
      · have e : a = c := (List.mem_cons.1 ha).resolve_right ha'
        subst e
        have h1 := h.1 d (by simp)
        have h2 : d ≤ b := by
          rcases List.mem_cons.1 hb' with rfl | h'
          · exact le_rfl
          · exact (List.pairwise_cons.1 h.2).1 b h'
        have h3 := no d (by simp)
        have h4 : a ≠ d := fun h => ha' (by simp [h])
        have h5 : d = b := by
          by_contra n; exact h3 ⟨lt_of_le_of_ne h1 h4, lt_of_le_of_ne h2 n⟩
        left; rw [h5]

/-- Points on a line, each (but the last) followed by another at distance at most `c`, have at least
one close pair less than points. -/
theorem chain {P : Finset V} {θ : V → ℝ} (inj : ∀ y ∈ P, ∀ z ∈ P, θ y = θ z → y = z) (c : ℝ) (hc : 0 ≤ c)
    (next : ∀ y ∈ P, (∃ z ∈ P, θ y < θ z) → ∃ z ∈ P, θ y < θ z ∧ θ z ≤ θ y + c) :
    P.card ≤ ((P.powersetCard 2).filter fun s => ∀ y ∈ s, ∀ z ∈ s, |θ y - θ z| ≤ c).card + 1 := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  obtain ⟨m, hm, hm'⟩ := P.exists_max_image θ hP
  haveI : Nonempty V := ⟨m⟩
  have key : ∀ y ∈ P.erase m, ∃ z, z ∈ P ∧ θ y < θ z ∧ θ z ≤ θ y + c := by
    intro y hy
    obtain ⟨n, hy⟩ := Finset.mem_erase.1 hy
    obtain ⟨z, h1, h2⟩ := next y hy ⟨m, hm, lt_of_le_of_ne (hm' y hy) fun e => n (inj y hy m hm e)⟩
    exact ⟨z, h1, h2⟩
  choose! f hf using key
  rw [← Finset.card_erase_add_one hm]
  gcongr
  apply Finset.card_le_card_of_injOn (fun y => {y, f y})
  · intro y hy
    have hy := Finset.mem_coe.1 hy
    obtain ⟨h1, h2, h3⟩ := hf y hy
    have n : y ≠ f y := by rintro e; rw [← e] at h2; exact lt_irrefl _ h2
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.card_pair n]
    refine ⟨⟨by intro t ht; simp at ht; rcases ht with rfl | rfl; exacts [Finset.mem_of_mem_erase hy, h1], rfl⟩, ?_⟩
    intro a ha b hb
    simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simpa using hc
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · simpa using hc
  · intro y hy z hz e
    have hy := hf y (Finset.mem_coe.1 hy)
    have hz := hf z (Finset.mem_coe.1 hz)
    have e : ({y, f y} : Finset V) = {z, f z} := e
    have h1 : y ∈ ({z, f z} : Finset V) := by rw [← e]; simp
    have h2 : z ∈ ({y, f y} : Finset V) := by rw [e]; simp
    simp at h1 h2
    rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2
      · exact h2.symm
      · have a1 := hy.2.1; have a2 := hz.2.1
        rw [← h1] at a2; rw [← h2] at a1
        exact absurd a1 (lt_asymm a2)

/-! ### The theorem -/

/-- **The gap at an exceptional ray.**  Let `{u, q, q'}` be its base.  In one of the two halves there are
two extra neighbours `y`, `z` of `u`, with no neighbour of `u` between them, more than 45 degrees apart
(in the half and as rays).  So this half has at least three gaps, and its loss is below the affine bound
of 077b by more than 861 millionths. -/
theorem IsRays.exceptional_gap (h : IsRays x) {u : V} (hu : Exceptional x u) :
    ∃ q q' : V, basesAt x u = {{u, q, q'}} ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (∃ y ∈ extra x u, ∃ z ∈ extra x u, y ∈ half x u q q' s ∧ z ∈ half x u q q' s ∧
        angle x q y + π / 4 < angle x q z ∧ ¬Close x y z ∧
        ∀ t ∈ half x u q q' s, ¬(angle x q y < angle x q t ∧ angle x q t < angle x q z)) ∧
      3 ≤ (halfGaps x u q q' s).length ∧
      ((halfGaps x u q q' s).map loss).sum + 0.000861 <
        fullLoss 2 + (((halfGaps x u q q' s).length : ℝ) - 2) * (fullLoss 3 - fullLoss 2) := by
  have hp := pi_pos
  obtain ⟨r1, -, -, hB, -⟩ := hu
  obtain ⟨B, hBu⟩ := Finset.card_eq_one.1 r1
  have hBm : B ∈ basesAt x u := by rw [hBu]; simp
  obtain ⟨q, q', rfl, uq, uq', qq'⟩ := base_eq hBm
  have F := h.frame uq uq' qq'
  refine ⟨q, q', hBu, ?_⟩
  -- coordinates
  have pl : ∀ y, (orthGraph x).Adj u y → ⟪x y, x q⟫_ℝ ^ 2 + ⟪x y, x q'⟫_ℝ ^ 2 = 1 := fun y a => h.plane uq uq' qq' a
  have inn : ∀ y z, (orthGraph x).Adj u y → ⟪x y, x z⟫_ℝ = ⟪x y, x q⟫_ℝ * ⟪x z, x q⟫_ℝ + ⟪x y, x q'⟫_ℝ * ⟪x z, x q'⟫_ℝ := by
    intro y z a
    have := F.inner (x y) (x z)
    rwa [a.symm.2, zero_mul, zero_add] at this
  have cosA : ∀ y, (orthGraph x).Adj u y → cos (angle x q y) = |⟪x y, x q⟫_ℝ| := by
    intro y a
    have := pl y a
    have h1 : |⟪x y, x q⟫_ℝ| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg ⟪x y, x q'⟫_ℝ]
    exact cos_arccos (by linarith [abs_nonneg ⟪x y, x q⟫_ℝ]) h1
  have rng : ∀ y, 0 ≤ angle x q y ∧ angle x q y ≤ π / 2 := fun y =>
    ⟨arccos_nonneg _, arccos_le_pi_div_two.2 (abs_nonneg _)⟩
  have sinA : ∀ y, (orthGraph x).Adj u y → sin (angle x q y) = |⟪x y, x q'⟫_ℝ| := by
    intro y a
    have h1 := sin_sq_add_cos_sq (angle x q y)
    have h0 : 0 ≤ sin (angle x q y) := sin_nonneg_of_nonneg_of_le_pi (rng y).1 (by linarith [(rng y).2])
    rw [cosA y a, sq_abs] at h1
    rw [← abs_of_nonneg h0, ← sq_eq_sq_iff_abs_eq_abs]
    have := pl y a; linarith
  -- rays of one half
  have cosD : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ y ∈ half x u q q' s, ∀ z ∈ half x u q q' s,
      cos (angle x q y - angle x q z) = |⟪x y, x z⟫_ℝ| := by
    intro s hs y hy z hz
    obtain ⟨hy, py⟩ := Finset.mem_filter.1 hy
    obtain ⟨hz, pz⟩ := Finset.mem_filter.1 hz
    have ay := mem_nb.1 hy
    have az := mem_nb.1 hz
    rw [cos_sub, cosA y ay, cosA z az, sinA y ay, sinA z az, inn y z ay, ← abs_mul, ← abs_mul]
    have : 0 < (⟪x y, x q⟫_ℝ * ⟪x z, x q⟫_ℝ) * (⟪x y, x q'⟫_ℝ * ⟪x z, x q'⟫_ℝ) := by
      have := mul_pos py pz
      have s2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      calc 0 < _ := this
        _ = (s * s) * ((⟪x y, x q⟫_ℝ * ⟪x z, x q⟫_ℝ) * (⟪x y, x q'⟫_ℝ * ⟪x z, x q'⟫_ℝ)) := by ring
        _ = _ := by rw [s2, one_mul]
    rw [(abs_add_eq_add_abs_iff _ _).2]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos this with h' | h'
    · exact Or.inl ⟨h'.1.le, h'.2.le⟩
    · exact Or.inr ⟨h'.1.le, h'.2.le⟩
  have dist : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ y ∈ half x u q q' s, ∀ z ∈ half x u q q' s,
      (|angle x q y - angle x q z| ≤ π / 4 ↔ Close x y z) := by
    intro s hs y hy z hz
    have hd : |angle x q y - angle x q z| ≤ π := by
      rw [abs_le]; constructor <;> linarith [(rng y).1, (rng y).2, (rng z).1, (rng z).2]
    have e : cos |angle x q y - angle x q z| = |⟪x y, x z⟫_ℝ| := by rw [cos_abs]; exact cosD s hs y hy z hz
    have sq2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    have s0 : 0 < √2 := by positivity
    unfold Close
    rw [← sq_abs, ← e]
    constructor
    · intro hl
      have := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hl
      rw [cos_pi_div_four] at this
      have := pow_le_pow_left₀ (by positivity) this 2
      rw [div_pow, sq2] at this; linarith
    · intro hl
      by_contra hc
      push Not at hc
      have := cos_lt_cos_of_nonneg_of_le_pi (by linarith) hd hc
      rw [cos_pi_div_four, e] at this
      rw [e] at hl
      have := pow_lt_pow_left₀ this (abs_nonneg _) two_ne_zero
      rw [div_pow, sq2] at this; linarith
  have inj : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ y ∈ half x u q q' s, ∀ z ∈ half x u q q' s, angle x q y = angle x q z → y = z := by
    intro s hs y hy z hz e
    have := cosD s hs y hy z hz
    rw [e, sub_self, cos_zero] at this
    by_contra n
    have := h.abs_lt n
    linarith
  -- the neighbours inside a half are extra
  have sub : ∀ s, half x u q q' s ⊆ extra x u := by
    intro s y hy
    obtain ⟨hy, py⟩ := Finset.mem_filter.1 hy
    refine mem_extra.2 ⟨mem_nb.1 hy, ?_⟩
    rw [hBu]
    intro B hB yB
    rw [Finset.mem_singleton.1 hB] at yB
    simp only [Finset.mem_insert, Finset.mem_singleton] at yB
    rcases yB with rfl | rfl | rfl
    · exact (mem_nb.1 hy).ne rfl
    · rw [qq'.2] at py; simp at py
    · rw [qq'.symm.2] at py; simp at py
  have cover : extra x u ⊆ half x u q q' 1 ∪ half x u q q' (-1) := by
    intro y hy
    obtain ⟨uy, hn⟩ := mem_extra.1 hy
    have hn := hn _ hBm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have h1 : ⟪x y, x q⟫_ℝ ≠ 0 := fun e => by
      have := h.third_mem hBm (y := q) (z := y) (by simp) uq.ne' uy (show (orthGraph x).Adj y q from ⟨hn.2.1, e⟩).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
    have h2 : ⟪x y, x q'⟫_ℝ ≠ 0 := fun e => by
      have := h.third_mem hBm (y := q') (z := y) (by simp) uq'.ne' uy (show (orthGraph x).Adj y q' from ⟨hn.2.2, e⟩).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
    rw [Finset.mem_union, half, half, Finset.mem_filter, Finset.mem_filter]
    rcases lt_or_gt_of_ne (mul_ne_zero h1 h2) with h' | h'
    · exact Or.inr ⟨mem_nb.2 uy, by linarith⟩
    · exact Or.inl ⟨mem_nb.2 uy, by linarith⟩
  -- one half has a gap
  have main : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ y ∈ half x u q q' s, (∃ z ∈ half x u q q' s, angle x q y < angle x q z) ∧
      ∀ z ∈ half x u q q' s, angle x q y < angle x q z → angle x q y + π / 4 < angle x q z := by
    by_contra hc
    push Not at hc
    have bound : ∀ s : ℝ, (s = 1 ∨ s = -1) → (half x u q q' s).card ≤
        ((closePairs x u).filter fun t => t ⊆ half x u q q' s).card + 1 := by
      intro s hs
      refine (chain (inj s hs) (π / 4) (by linarith) fun y hy ⟨z, hz, hl⟩ => ?_).trans ?_
      · obtain ⟨w, h1, h2, h3⟩ := hc s hs y hy ⟨z, hz, hl⟩
        exact ⟨w, h1, h2, h3⟩
      · gcongr
        intro t ht
        obtain ⟨ht, hc⟩ := Finset.mem_filter.1 ht
        obtain ⟨ht, h2⟩ := Finset.mem_powersetCard.1 ht
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨ht.trans (sub s), h2⟩, ?_⟩, ht⟩
        intro a ha b hb
        exact (dist s hs a (ht ha) b (ht hb)).1 (hc a ha b hb)
    have b1 := bound 1 (Or.inl rfl)
    have b2 := bound (-1) (Or.inr rfl)
    have b3 := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have b4 : ((closePairs x u).filter fun t => t ⊆ half x u q q' 1).card +
        ((closePairs x u).filter fun t => t ⊆ half x u q q' (-1)).card ≤ (closePairs x u).card := by
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      · rw [Finset.disjoint_left]
        intro t ht ht'
        obtain ⟨ht, h1⟩ := Finset.mem_filter.1 ht
        obtain ⟨-, h2⟩ := Finset.mem_filter.1 ht'
        have h3 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 ht).1).2
        obtain ⟨y, hy⟩ : t.Nonempty := by rw [← Finset.card_pos, h3]; norm_num
        have p1 := (Finset.mem_filter.1 (h1 hy)).2
        have p2 := (Finset.mem_filter.1 (h2 hy)).2
        linarith
    omega
  obtain ⟨s, hs, y, hy, hz, far⟩ := main
  obtain ⟨z, hz, hmin⟩ := ((half x u q q' s).filter fun z => angle x q y < angle x q z).exists_min_image (angle x q)
    (by obtain ⟨z, hz, hl⟩ := hz; exact ⟨z, Finset.mem_filter.2 ⟨hz, hl⟩⟩)
  obtain ⟨hz, yz⟩ := Finset.mem_filter.1 hz
  have big := far z hz yz
  have no : ∀ t ∈ half x u q q' s, ¬(angle x q y < angle x q t ∧ angle x q t < angle x q z) := fun t ht h' =>
    absurd (hmin t (Finset.mem_filter.2 ⟨ht, h'.1⟩)) (not_le.2 h'.2)
  have len : 3 ≤ (halfGaps x u q q' s).length := by
    rw [halfGaps, gaps_length, List.length_append, Finset.length_sort]
    have : 1 < ((half x u q q' s).image (angle x q)).card :=
      Finset.one_lt_card.2 ⟨_, Finset.mem_image_of_mem _ hy, _, Finset.mem_image_of_mem _ hz, yz.ne⟩
    simp only [List.length_singleton]; omega
  refine ⟨s, hs, ⟨y, sub s hy, z, sub s hz, hy, hz, big, ?_, no⟩, len, ?_⟩
  · rw [← dist s hs y hy z hz, abs_sub_comm, abs_of_pos (by linarith)]; linarith
  · have srt : (0 :: (((half x u q q' s).image (angle x q)).sort (· ≤ ·) ++ [π / 2])).Pairwise (· ≤ ·) := by
      rw [List.pairwise_cons, List.pairwise_append]
      refine ⟨?_, Finset.pairwise_sort _ _, by simp, ?_⟩
      · intro t ht
        rw [List.mem_append, Finset.mem_sort, Finset.mem_image, List.mem_singleton] at ht
        rcases ht with ⟨v, -, rfl⟩ | rfl
        · exact (rng v).1
        · positivity
      · intro t ht t' ht'
        rw [Finset.mem_sort, Finset.mem_image] at ht
        obtain ⟨v, -, rfl⟩ := ht
        rw [List.mem_singleton.1 ht']; exact (rng v).2
    refine slack (t := angle x q z - angle x q y) (gaps_nonneg srt) ?_ len (gaps_mem srt ?_ ?_ yz ?_) (by linarith)
    · rw [halfGaps, gaps_sum, sub_zero]
    · simp only [List.mem_cons, List.mem_append, Finset.mem_sort]
      exact Or.inr (Or.inl (Finset.mem_image_of_mem _ hy))
    · simp only [List.mem_cons, List.mem_append, Finset.mem_sort]
      exact Or.inr (Or.inl (Finset.mem_image_of_mem _ hz))
    · intro c hc h'
      simp only [List.mem_cons, List.mem_append, Finset.mem_sort, Finset.mem_image, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | ⟨v, hv, rfl⟩ | rfl
      · linarith [(rng y).1]
      · exact no v hv h'
      · linarith [(rng z).2]

end EveryRay
