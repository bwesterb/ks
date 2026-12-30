import HighMultiplicity.Branch
import SinksCandidates.Moore

/-!
# The two cases that the certificates leave for 29 rays, 14 bases and 13

* `L = 1`, `b = 3`, `c = 6`: impossible by counting alone, `no_six`.  The six wholly shared bases with two of the other three contain the pattern of
  two stars (eight bases, ten shared rays, `SinksCandidates.few_centres`).  The text needs prices for the same case (046g, section 4).
* `L = 3`, `b = 7`, `c = 3`: three high rays cannot be joined in pairs by three bases with two shared rays, `both_three`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighMultiplicity

open Classical TriangleRules
open PatternRule TakeOver FlatBudget
open NoFourfold (Covered Shared through)
open ReflectedRepairs (mass vv cm ex priv pay kk uplus)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- With one ray in three bases and all others in at most two, `r = 3` for one ray only. -/
lemma one_high (h1 : excess T = 1) {v u : V} (hv : Shared T v) (hu : Shared T u) (h3 : mult T v ≠ 2) (h3' : mult T u ≠ 2) :
    v = u ∧ mult T v = 3 := by
  have a : 2 ≤ mult T v := shared_iff.1 hv
  have b : 2 ≤ mult T u := shared_iff.1 hu
  have mv : v ∈ Finset.univ.filter (Shared T) := by simpa using hv
  have mu : u ∈ Finset.univ.filter (Shared T) := by simpa using hu
  constructor
  · by_contra hne
    have := Finset.sum_le_sum_of_subset (f := fun v => mult T v - 2) (Finset.insert_subset mv (Finset.singleton_subset_iff.2 mu))
    rw [Finset.sum_pair hne] at this
    change _ ≤ excess T at this
    omega
  · have := Finset.single_le_sum (f := fun v => mult T v - 2) (fun _ _ => Nat.zero_le _) mv
    change mult T v - 2 ≤ excess T at this
    omega

/-- **The case of six wholly shared bases.** -/
theorem no_six (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (h1 : excess T = 1) (hh : numSh T = 12)
    (hb : bases T 2 = 3) (hc : bases T 3 = 6) : False := by
  have hL := linear_of_embedding hx hT
  have mB : ∀ {t}, t ∈ T.filter (fun t => (sharedIn T t).card = 2) ↔ t ∈ T ∧ (sharedIn T t).card = 2 := by simp
  have sb : ∑ v with Shared T v, occ T 2 v = 6 := by rw [sum_occ, hb]
  have sc : ∑ v with Shared T v, occ T 3 v = 18 := by rw [sum_occ, hc]
  have r3 : ∀ v, Shared T v → mult T v ≤ 3 := fun v hv => by
    by_contra h
    have := (one_high h1 hv hv (by omega) (by omega)).2; omega
  -- every shared ray lies in one or two of the six bases
  have one : ∀ v, Shared T v → occ T 3 v = 1 ∨ occ T 3 v = 2 := by
    have p := path_three hx hT 2
    rw [hb, hc] at p
    set f : V → ℤ := fun v => 10 - 2 * (occ T 2 v : ℤ) - 10 * occ T 3 v + ((occ T 3 v * (occ T 3 v - 1) * (2 * (2:ℕ) + 3 - occ T 3 v) : ℤ) +
      if 0 < occ T 3 v then 2 * (occ T 2 v : ℤ) else 0) with hf
    have hs : ∑ v with Shared T v, f v ≤ 0 := by
      rw [hf]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have a : (∑ v with Shared T v, (occ T 2 v : ℤ)) = 6 := by exact_mod_cast sb
      have b : (∑ v with Shared T v, (occ T 3 v : ℤ)) = 18 := by exact_mod_cast sc
      have c : ((Finset.univ.filter (Shared T)).card : ℤ) = 12 := by exact_mod_cast hh
      rw [a, b, c]; push_cast at p ⊢; linarith
    have key : ∀ v, Shared T v → 0 ≤ f v ∧ (f v ≤ 0 → occ T 3 v = 1 ∨ occ T 3 v = 2) := fun v hv => by
      have a := (zz_eq hT hv).2
      have b := r3 v hv
      simp only [hf]
      generalize occ T 2 v = i at *
      generalize occ T 3 v = j at *
      have hi : i ≤ 3 := by omega
      have hj : j ≤ 3 := by omega
      interval_cases j <;> interval_cases i <;> omega
    intro v hv
    refine (key v hv).2 ((Finset.single_le_sum (f := f) (fun u hu => (key u (Finset.mem_filter.1 hu).2).1)
      (show v ∈ Finset.univ.filter (Shared T) by simpa using hv)).trans hs)
  -- a ray of a base with two shared rays lies in only one of the six
  have two : ∀ v, Shared T v → 1 ≤ occ T 2 v → occ T 3 v = 1 := by
    have hS : big T 3 ⊆ T := Finset.filter_subset _ _
    have p := path_sum hx hT hS 2
    rw [card_big_three hT, hc] at p
    simp only [big_three hT] at p
    have low : ∑ t ∈ T.filter (fun t => (sharedIn T t).card = 2), (2 * ∑ v ∈ sharedIn T t, (occ T 3 v : ℤ) - 2) ≤
        ∑ t ∈ T \ big T 3, ∑ q ∈ t.offDiag, ((occ T 3 q.1 * occ T 3 q.2 : ℤ)) := by
      refine le_trans (Finset.sum_le_sum fun t ht => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_)
        fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      · obtain ⟨tT, h2⟩ := mB.1 ht
        obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.1 h2
        have ha := Finset.mem_filter.1 (show a ∈ sharedIn T t by rw [e]; simp)
        have hb := Finset.mem_filter.1 (show b ∈ sharedIn T t by rw [e]; simp)
        have s : ({(a, b), (b, a)} : Finset (V × V)) ⊆ t.offDiag := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact Finset.mem_offDiag.2 ⟨ha.1, hb.1, hab⟩
          · exact Finset.mem_offDiag.2 ⟨hb.1, ha.1, hab.symm⟩
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg s fun _ _ _ => by positivity)
        rw [Finset.sum_pair (by simp [hab]), e, Finset.sum_pair hab]
        rcases one a ha.2 with h | h <;> rcases one b hb.2 with h' | h' <;> rw [h, h'] <;> norm_num
      · obtain ⟨tT, h2⟩ := mB.1 ht
        exact Finset.mem_sdiff.2 ⟨tT, fun h => by have := (Finset.mem_filter.1 h).2; omega⟩
    have sw : ∑ t ∈ T.filter (fun t => (sharedIn T t).card = 2), ∑ v ∈ sharedIn T t, (occ T 3 v : ℤ) = ∑ v with Shared T v, occ T 2 v * (occ T 3 v : ℤ) := by
      rw [Finset.sum_comm' (t' := Finset.univ.filter (Shared T)) (s' := fun v => (through T v).filter fun t => (sharedIn T t).card = 2)
        (fun t v => by rw [sharedIn, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, mem_through]; have := Finset.mem_univ v; tauto)]
      exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_const, nsmul_eq_mul]; rfl
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sw, Finset.sum_const, nsmul_eq_mul] at low
    have e1 : ((T.filter fun t => (sharedIn T t).card = 2).card : ℤ) = 3 := by exact_mod_cast hb
    rw [e1] at low
    have g : ∑ v with Shared T v, (10 * (occ T 3 v : ℤ) - 10) ≤ ∑ v, (occ T 3 v * (occ T 3 v - 1) * (2 * (2:ℕ) + 3 - occ T 3 v) : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs with hv
      · rcases one v hv with h | h <;> rw [h] <;> norm_num
      · have := through_sub hS hv
        rw [big_three hT] at this
        interval_cases occ T 3 v <;> simp
    have b : (∑ v with Shared T v, (occ T 3 v : ℤ)) = 18 := by exact_mod_cast sc
    have c : ((Finset.univ.filter (Shared T)).card : ℤ) = 12 := by exact_mod_cast hh
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, b, Finset.sum_const, nsmul_eq_mul, c] at g
    have up : ∑ v with Shared T v, ((occ T 2 v : ℤ) * occ T 3 v - occ T 2 v) ≤ 0 := by
      have a : (∑ v with Shared T v, (occ T 2 v : ℤ)) = 6 := by exact_mod_cast sb
      rw [Finset.sum_sub_distrib, a]; push_cast at p g; linarith
    intro v hv h2
    have := (Finset.single_le_sum (f := fun v => ((occ T 2 v : ℤ) * occ T 3 v - occ T 2 v)) (fun u hu => by
      rcases one u (Finset.mem_filter.1 hu).2 with h | h <;> rw [h] <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℤ) (occ T 2 u)])
      (show v ∈ Finset.univ.filter (Shared T) by simpa using hv)).trans up
    rcases one v hv with h | h
    · exact h
    · rw [h] at this; push_cast at this
      have : (1:ℤ) ≤ occ T 2 v := by exact_mod_cast h2
      linarith
  -- two of the three bases without a common shared ray
  have mem_occ : ∀ {t v}, t ∈ T → (sharedIn T t).card = 2 → v ∈ sharedIn T t → t ∈ (through T v).filter (fun t => (sharedIn T t).card = 2) :=
    fun ht h2 hv => Finset.mem_filter.2 ⟨mem_through.2 ⟨ht, (Finset.mem_filter.1 hv).1⟩, h2⟩
  have dis : ∃ s ∈ T, ∃ t ∈ T, s ≠ t ∧ (sharedIn T s).card = 2 ∧ (sharedIn T t).card = 2 ∧ Disjoint (sharedIn T s) (sharedIn T t) := by
    obtain ⟨t1, t2, t3, n12, n13, n23, e⟩ := Finset.card_eq_three.1 hb
    obtain ⟨a1, b1⟩ := mB.1 (show t1 ∈ _ by rw [e]; simp)
    obtain ⟨a2, b2⟩ := mB.1 (show t2 ∈ _ by rw [e]; simp)
    obtain ⟨a3, b3⟩ := mB.1 (show t3 ∈ _ by rw [e]; simp)
    by_contra hno
    push Not at hno
    obtain ⟨v, v1, v2⟩ := Finset.not_disjoint_iff.1 (hno t1 a1 t2 a2 n12 b1 b2)
    obtain ⟨u, u1, u3⟩ := Finset.not_disjoint_iff.1 (hno t1 a1 t3 a3 n13 b1 b3)
    have high : ∀ {v s t}, s ∈ T → t ∈ T → s ≠ t → (sharedIn T s).card = 2 → (sharedIn T t).card = 2 → v ∈ sharedIn T s → v ∈ sharedIn T t →
        mult T v ≠ 2 := by
      intro v s t hs ht hst cs ct vs vt h
      have hv := (Finset.mem_filter.1 vs).2
      have : 2 ≤ occ T 2 v := by
        refine (Finset.card_pair hst).symm.le.trans (Finset.card_le_card fun r hr => ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        exacts [mem_occ hs cs vs, mem_occ ht ct vt]
      have := (zz_eq hT hv).2
      have := one v hv
      omega
    have hv := (Finset.mem_filter.1 v1).2
    have hu := (Finset.mem_filter.1 u1).2
    obtain ⟨rfl, m3⟩ := one_high h1 hv hu (high a1 a2 n12 b1 b2 v1 v2) (high a1 a3 n13 b1 b3 u1 u3)
    have : 3 ≤ occ T 2 v := by
      have c3 : ({t1, t2, t3} : Finset (Finset V)).card = 3 := Finset.card_eq_three.2 ⟨t1, t2, t3, n12, n13, n23, rfl⟩
      rw [← c3]
      refine Finset.card_le_card fun r hr => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      exacts [mem_occ a1 b1 v1, mem_occ a2 b2 v2, mem_occ a3 b3 u3]
    have := (zz_eq hT hv).2
    have := one v hv
    omega
  obtain ⟨s, hs, t, ht, hst, cs, ct, d⟩ := dis
  -- the eight bases
  have nb : ∀ {r}, (sharedIn T r).card = 2 → r ∉ big T 3 := fun h2 h => by have := (Finset.mem_filter.1 h).2; omega
  set S := insert s (insert t (big T 3)) with hSdef
  have hS : S ⊆ T := Finset.insert_subset hs (Finset.insert_subset ht (Finset.filter_subset _ _))
  have c8 : S.card = 8 := by
    rw [hSdef, Finset.card_insert_of_notMem (by simp [hst, nb cs]), Finset.card_insert_of_notMem (nb ct), card_big_three hT, hc]
  have thr : ∀ v, (through S v).card = (if v ∈ s then 1 else 0) + ((if v ∈ t then 1 else 0) + occ T 3 v) := fun v => by
    rw [← big_three hT]
    unfold through
    rw [hSdef, Finset.filter_insert, Finset.filter_insert]
    by_cases h1 : v ∈ s <;> by_cases h2 : v ∈ t <;> simp only [h1, h2, ite_true, ite_false, zero_add]
    · rw [Finset.card_insert_of_notMem (by simp [hst, nb cs]), Finset.card_insert_of_notMem (by simp [nb ct])]; omega
    · rw [Finset.card_insert_of_notMem (by simp [nb cs])]; omega
    · rw [Finset.card_insert_of_notMem (by simp [nb ct])]; omega
  have val : ∀ v, Shared T v → (through S v).card = 1 ∨ (through S v).card = 2 := fun v hv => by
    have o := one v hv
    have ps : v ∈ s → 1 ≤ occ T 2 v := fun h => Finset.card_pos.2 ⟨s, mem_occ hs cs (Finset.mem_filter.2 ⟨h, hv⟩)⟩
    have pt : v ∈ t → 1 ≤ occ T 2 v := fun h => Finset.card_pos.2 ⟨t, mem_occ ht ct (Finset.mem_filter.2 ⟨h, hv⟩)⟩
    have w := two v hv
    rw [thr]
    by_cases h1 : v ∈ s <;> by_cases h2 : v ∈ t <;> simp only [h1, h2, ite_true, ite_false]
    · exact (Finset.disjoint_left.1 d (Finset.mem_filter.2 ⟨h1, hv⟩) (Finset.mem_filter.2 ⟨h2, hv⟩)).elim
    · have := w (ps h1); omega
    · have := w (pt h2); omega
    · omega
  have flat : Flat S := fun v => by
    by_cases hv : Shared T v
    · rcases val v hv with h | h <;> omega
    · have := through_sub hS hv; omega
  have ten : (SinksCandidates.inner S S).card = 10 := by
    have e : SinksCandidates.inner S S = Finset.univ.filter (Shared S) := by
      ext v; rw [SinksCandidates.mem_inner]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      exact fun _ => Finset.filter_subset _ _
    have st : ∀ v, Shared S v → Shared T v := fun v h => by
      by_contra h'
      have := through_sub hS h'
      have := shared_iff.1 h
      omega
    have h1 : ∑ v with Shared T v, (through S v).card = 22 := by
      have a : ∀ {r}, r ∈ T → ∑ v with Shared T v, (if v ∈ r then 1 else 0) = (sharedIn T r).card := fun hr => by
        rw [← Finset.card_filter]; unfold sharedIn
        congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      simp only [thr]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, a hs, a ht, cs, ct, sc]
      norm_num
    have h2 : ∑ v with Shared T v, (through S v).card = ∑ v with Shared T v, (1 + if Shared S v then 1 else 0) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv := (Finset.mem_filter.1 hv).2
      rcases val v hv with h | h
      · rw [ite_eq_right (fun h' => by have := shared_iff.1 h'; omega), h]
      · rw [ite_eq_left (shared_iff.2 h.ge), h]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter, Finset.filter_filter] at h2
    have h3 : (Finset.univ.filter fun v => Shared T v ∧ Shared S v) = Finset.univ.filter (Shared S) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]; exact st v
    rw [h3] at h2
    change 22 = numSh T + _ at h2
    rw [e]; omega
  have ort : ∀ r ∈ S, (orthGraph x).IsNClique 3 r := fun r hr =>
    (hT r (hS hr)).mono fun a b h => orthGraph_adj.2 ⟨h.ne, hx.orth a b h⟩
  exact (SinksCandidates.few_centres x S S (rays_of hx) ort flat subset_rfl).2.1 ⟨c8, ten⟩

/-! ### Three high rays -/

/-- The high rays. -/
noncomputable def highs (T : Finset (Finset V)) : Finset V := Finset.univ.filter fun v => Shared T v ∧ mult T v ≠ 2

/-- If `v` has as many bases of the kind counted by `both` as there are other high rays, it has one with each of them. -/
lemma joined (hL : Linear T) {v : V} (hv : Shared T v) (h : ((highs T).erase v).card ≤ both T v) {u : V}
    (hu : u ∈ (highs T).erase v) : ∃ t ∈ T, (sharedIn T t).card = 2 ∧ v ∈ t ∧ u ∈ t := by
  set S := (through T v).filter fun t => (sharedIn T t).card = 2 ∧ ∀ u ∈ sharedIn T t, mult T u ≠ 2 with hS
  have q : ∀ t ∈ S, ∃ u, u ∈ t ∧ u ≠ v ∧ Shared T u ∧ mult T u ≠ 2 := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
    obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (by omega : 1 < (sharedIn T t).card) v
    exact ⟨u, (Finset.mem_filter.1 hu).1, huv, (Finset.mem_filter.1 hu).2, h3 u hu⟩
  have : Nonempty V := ⟨v⟩
  choose! f hf using q
  have inj : Set.InjOn f S := fun s hs t ht e => by
    obtain ⟨a1, a2, -⟩ := hf s hs
    obtain ⟨b1, b2, -⟩ := hf t ht
    have ms := mem_through.1 (Finset.mem_filter.1 hs).1
    have mt := mem_through.1 (Finset.mem_filter.1 ht).1
    exact hL.eq ms.1 mt.1 a2 a1 ms.2 (e ▸ b1) mt.2
  have sub : S.image f ⊆ (highs T).erase v := fun u hu => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨-, h2, h3, h4⟩ := hf t ht
    exact Finset.mem_erase.2 ⟨h2, Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h4⟩⟩
  have e := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injOn inj]; exact h)
  rw [← e] at hu
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 ht
  exact ⟨t, (mem_through.1 h1).1, h2, (mem_through.1 h1).2, (hf t ht).1⟩

/-- **At `L = 3` at most two bases have exactly two shared rays, both high.** -/
theorem both_three (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (h3 : excess T = 3) :
    ∑ v with Shared T v, both T v ≤ 4 := by
  have hL := linear_of_embedding hx hT
  have mH : ∀ {v}, v ∈ highs T ↔ Shared T v ∧ mult T v ≠ 2 := by simp [highs]
  have big3 : ∀ {v}, v ∈ highs T → 3 ≤ mult T v := fun h => by
    have := shared_iff.1 (mH.1 h).1; have := (mH.1 h).2; unfold mult at *; omega
  have e : ∑ v with Shared T v, both T v = ∑ v ∈ highs T, both T v := by
    refine (Finset.sum_subset (fun v hv => by simpa using (mH.1 hv).1) fun v hv h => ?_).symm
    have hv := (Finset.mem_filter.1 hv).2
    have h2 : mult T v = 2 := by by_contra h'; exact h (mH.2 ⟨hv, h'⟩)
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t ht h' => h'.2 v ?_ h2)
    exact Finset.mem_filter.2 ⟨(mem_through.1 ht).2, hv⟩
  have le2 : ∀ v ∈ highs T, both T v ≤ 2 := fun v hv => by
    have := both_le hL (mH.1 hv).1; have := big3 hv; omega
  have c3 : (highs T).card ≤ 3 := by
    rw [← h3, Finset.card_eq_sum_ones]
    refine (Finset.sum_le_sum fun v hv => ?_).trans (Finset.sum_le_sum_of_subset (f := fun v => mult T v - 2) fun _ hv => by simpa using (mH.1 hv).1)
    have := big3 hv; show 1 ≤ mult T v - 2; omega
  -- two of the three rays with two such bases each give a triangle
  have no : ∀ a b c, highs T = {a, b, c} → a ≠ b → a ≠ c → b ≠ c → both T a = 2 → both T b = 2 → False := by
    intro a b c e ab ac bc ha hb
    have ma : a ∈ highs T := by rw [e]; simp
    have mb : b ∈ highs T := by rw [e]; simp
    have mc : c ∈ highs T := by rw [e]; simp
    have ca : ∀ {v}, v ∈ highs T → ((highs T).erase v).card ≤ 2 := fun h => by rw [Finset.card_erase_of_mem h]; omega
    obtain ⟨t1, h1, q1, a1, b1⟩ := joined hL (mH.1 ma).1 ((ca ma).trans ha.ge) (Finset.mem_erase.2 ⟨ab.symm, mb⟩)
    obtain ⟨t2, h2, -, a2, c2⟩ := joined hL (mH.1 ma).1 ((ca ma).trans ha.ge) (Finset.mem_erase.2 ⟨ac.symm, mc⟩)
    obtain ⟨t3, h3, -, b3, c3⟩ := joined hL (mH.1 mb).1 ((ca mb).trans hb.ge) (Finset.mem_erase.2 ⟨bc.symm, mc⟩)
    obtain ⟨z, z1, z2, et⟩ := TakeOver.third (hT t1 h1) a1 b1 ab
    have cz : c = z := square hx ((hT t2 h2).isClique a2 c2 ac) ((hT t3 h3).isClique c3 b3 bc.symm) z2 z1.symm ab
    subst cz
    have : ({a, b, c} : Finset V) ⊆ sharedIn T t1 := fun v hv => by
      refine Finset.mem_filter.2 ⟨by rw [et]; exact hv, (mH.1 (show v ∈ highs T by rw [e]; exact hv)).1⟩
    have := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩] at this
    omega
  rw [e]
  rcases Nat.lt_or_ge (highs T).card 3 with h | h
  · refine (Finset.sum_le_card_nsmul _ _ 2 le2).trans ?_
    rw [smul_eq_mul]; omega
  · obtain ⟨a, b, c, ab, ac, bc, e'⟩ := Finset.card_eq_three.1 (le_antisymm c3 h)
    have a2 := le2 a (by rw [e']; simp)
    have b2 := le2 b (by rw [e']; simp)
    have c2 := le2 c (by rw [e']; simp)
    have n1 := no a b c e' ab ac bc
    have n2 := no a c b (by rw [e', Finset.pair_comm b c]) ac ab bc.symm
    have n3 := no b c a (by rw [e']; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) bc ab.symm ac.symm
    rw [e', Finset.sum_insert (by simp [ab, ac]), Finset.sum_pair bc]
    by_contra hlt
    have : (both T a = 2 ∧ both T b = 2) ∨ (both T a = 2 ∧ both T c = 2) ∨ (both T b = 2 ∧ both T c = 2) := by omega
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [n1 h1 h2, n2 h1 h2, n3 h1 h2]

/-- The certificate for the case `L = 3`, `b = 7`, `c = 3`. -/
def lastCert : Mult := ⟨true, 548388, -404580, 0, 239144, 550192, 0, 0, 0, 0⟩

lemma lastCert_ok : ∀ r < 3 + 3, ∀ b < r + 1, ∀ c < r + 1, 2 ≤ r → b + c ≤ r → (pT true 0 r b c : ℤ) ≤ lastCert.val r b c := by
  decide +kernel

theorem case_three (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) (hA : Active G T)
    (hn : (T.biUnion id).card = 29) (hN : T.card = 14) (h3 : excess T = 3) (hb : bases T 2 = 7) (hc : bases T 3 = 3) :
    16 ≤ numExtra G T := by
  have hL := linear_of_embedding hx hT
  have b := budget_both (pos_of hx) hT hL hG hA
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at b
  have b4 := both_three hx hT h3
  have a := price_sum (q := lastCert) (L := 0) hT (by rw [h3]; exact lastCert_ok)
  have c := val_sum (q := lastCert) hx hT (by decide) (by decide) (by decide)
  have w := sum_mult hT
  have w' := sum_excess (T := T)
  have p := card_rays (T := T)
  have hh : numSh T = 10 := by omega
  have hp : (priv T).card = 19 := by omega
  rw [hn, hN, hh, hb, hc] at c
  have e : lastCert.total (3 * (14:ℕ) - (29:ℕ)) (10:ℕ) (7:ℕ) (3:ℕ) = 13 * 548388 - 404580 * 10 + 239144 * 14 + 550192 * 9 := by decide
  rw [e] at c
  have a' : ((∑ v with Shared T v, pT true 0 (mult T v) (occ T 2 v) (occ T 3 v) : ℕ) : ℤ) ≤ 13 * 548388 - 404580 * 10 + 239144 * 14 + 550192 * 9 := by
    push_cast; exact a.trans c
  rw [hp] at b
  have s1 : sv true = 71000 := rfl
  have s2 : sl true = 226524 := rfl
  rw [s1, s2] at b
  omega

end HighMultiplicity
