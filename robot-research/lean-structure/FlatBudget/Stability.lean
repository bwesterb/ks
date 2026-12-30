import FlatBudget.Budget
import FlatBudget.Match

/-!
# Eleven bases, at most two counting neighbours: at least 32 rays (math-model 015)

Units of `10⁻⁷`, `A = 155524`.  Every ray has the allowance `2A` per base; the *saving* of a ray is its
allowance minus its share.  No saving is negative, and all together they are at most
`33 · 2A - 10⁷ = 264584` (`saving_sum`).
-/

open MeasureTheory
open scoped InnerProductSpace

namespace FlatBudget

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra)
open TakeOver PatternRule

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- Allowance minus share. -/
noncomputable def sav (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) : ℝ :=
  311048 * (through T v).card - 10 ^ 7 * dir.real (Lo G T x v)

/-- The hypotheses of the theorem. -/
structure Setup (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) : Prop where
  emb : IsEmbedding G x
  eleven : T.card = 11
  tri : ∀ t ∈ T, G.IsNClique 3 t
  uncol : GraphUncolourable G T
  two : ∀ t ∈ T, ∀ v ∈ t, deg G T t v ≤ 2

namespace Setup
variable (h : Setup G T x)
include h

lemma lin : Linear T := linear_of_embedding h.emb h.tri

lemma sav_nonneg (v : V) : 0 ≤ sav G T x v := by
  have h1 := lo_deg (pos_of h.emb) h.tri v
  have h2 : ∑ t ∈ through T v, (deg G T t v : ℝ) ≤ (through T v).card * 2 := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun t ht => ?_
    exact_mod_cast h.two t (mem_through.1 ht).1 v (mem_through.1 ht).2
  unfold sav; linarith

/-- **The slack.** -/
lemma saving_sum (F : Finset V) : ∑ v ∈ F, sav G T x v ≤ 264584 := by
  refine (Finset.sum_le_univ_sum_of_nonneg fun v => h.sav_nonneg v).trans ?_
  have h1 := cover (pos_of h.emb) h.tri h.uncol
  have h2 : ∑ v with Covered T v, dir.real (Lo G T x v) ≤ ∑ v, dir.real (Lo G T x v) :=
    Finset.sum_le_univ_sum_of_nonneg fun v => measureReal_nonneg
  have h3 : (∑ v, ((through T v).card : ℝ)) = 33 := by
    have := sum_through h.tri; rw [h.eleven] at this; exact_mod_cast this
  unfold sav
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3]; linarith

lemma sum1 (v : V) : sav G T x v ≤ 264584 := by simpa using h.saving_sum {v}

lemma sum2 {a b : V} (ab : a ≠ b) : sav G T x a + sav G T x b ≤ 264584 := by
  have := h.saving_sum {a, b}; rwa [Finset.sum_pair ab] at this

lemma sum3 {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    sav G T x a + (sav G T x b + sav G T x c) ≤ 264584 := by
  have := h.saving_sum {a, b, c}
  rwa [Finset.sum_insert (by simp [ab, ac]), Finset.sum_pair bc] at this

lemma sum4 {a b c d : V} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    sav G T x a + (sav G T x b + (sav G T x c + sav G T x d)) ≤ 264584 := by
  have := h.saving_sum {a, b, c, d}
  rwa [Finset.sum_insert (by simp [ab, ac, ad]), Finset.sum_insert (by simp [bc, bd]),
    Finset.sum_pair cd] at this

lemma deg_Z {v : V} {t : Finset V} (ht : t ∈ through T v) :
    (ext G T v).card + Z T v ≤ 2 + (mt T t v).card := by
  have h1 := h.two t (mem_through.1 ht).1 v (mem_through.1 ht).2
  rw [deg_eq h.tri h.lin ht] at h1
  have h2 := Finset.add_sum_erase (through T v) (fun s => (mt T s v).card) ht
  unfold Z; omega

/-! ### Rays in three or more bases -/

lemma many {v : V} (hv : 3 ≤ (through T v).card) :
    (∀ t ∈ through T v, (mt T t v).card = 1) ∧ 228332 ≤ sav G T x v := by
  have hp := pos_of h.emb
  have a1 := lo_all h.tri h.lin v (x := x)
  have c := card_blk (G := G) h.lin (Finset.Subset.refl (through T v))
  change _ = _ + Z T v at c
  have adjb : ∀ u ∈ blk G T v (through T v), G.Adj v u := fun u hu => adj_blk h.tri subset_rfl hu
  have hne : (through T v).Nonempty := Finset.card_pos.1 (by omega)
  have s1 := h.sum1 v
  unfold sav at s1 ⊢
  rcases le_or_gt (blk G T v (through T v)).card 2 with h2 | h2
  · exfalso
    rcases hv.eq_or_lt with h3 | h3
    · have := lf_three_two hp (cl h.tri) adjb h3.symm h2
      rw [← h3] at s1; push_cast at s1; linarith
    · have := lf_any_two hp (cl h.tri) adjb hne h2
      have : (4:ℝ) ≤ (through T v).card := by exact_mod_cast h3
      linarith
  · have one : ∀ t ∈ through T v, 1 ≤ (mt T t v).card := fun t ht => by have := h.deg_Z ht; omega
    have k3 : (through T v).card = 3 := by
      obtain ⟨t, ht⟩ := hne
      have h4 := Finset.card_nsmul_le_sum ((through T v).erase t) (fun s => (mt T s v).card) 1
        fun s hs => one s (Finset.mem_of_mem_erase hs)
      have h5 := h.two t (mem_through.1 ht).1 v (mem_through.1 ht).2
      rw [deg_eq h.tri h.lin ht] at h5
      rw [Finset.card_erase_of_mem ht, smul_eq_mul, mul_one] at h4; omega
    obtain ⟨a, b, d, ab, ad, bd, e⟩ := Finset.card_eq_three.1 k3
    have ha : a ∈ through T v := by rw [e]; simp
    have hb : b ∈ through T v := by rw [e]; simp
    have hd : d ∈ through T v := by rw [e]; simp
    have zz : Z T v = (mt T a v).card + ((mt T b v).card + (mt T d v).card) := by
      unfold Z; rw [e, Finset.sum_insert (by simp [ab, ad]), Finset.sum_pair bd]
    have := h.deg_Z ha; have := h.deg_Z hb; have := h.deg_Z hd
    have := one a ha; have := one b hb; have := one d hd
    refine ⟨?_, ?_⟩
    · intro t ht
      rw [e] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    · have := lf_three_three hp (cl h.tri) adjb k3 (by omega)
      rw [k3]; push_cast; linarith

/-! ### Rays in two bases -/

lemma sav_pair {v : V} {s t : Finset V} (hst : s ≠ t) (e : through T v = {s, t}) :
    ((sharedIn T s).card = 1 → (sharedIn T t).card = 1 → 152208 ≤ sav G T x v) ∧
    ((sharedIn T s).card = 1 → (sharedIn T t).card = 2 → 231000 ≤ sav G T x v) ∧
    ((sharedIn T s).card = 1 → (sharedIn T t).card = 3 → 311048 ≤ sav G T x v) ∧
    ((sharedIn T s).card = 2 → (sharedIn T t).card = 2 → 76000 ≤ sav G T x v) ∧
    ((sharedIn T s).card = 2 → (sharedIn T t).card = 3 → 155524 ≤ sav G T x v) := by
  have hp := pos_of h.emb
  have k2 : (through T v).card = 2 := by rw [e, Finset.card_pair hst]
  have hs : s ∈ through T v := by rw [e]; simp
  have ht : t ∈ through T v := by rw [e]; simp
  have hv := shared_iff.2 k2.ge
  have a2 := lo_split hp h.tri h.lin v
  have adje : ∀ u ∈ ext G T v, G.Adj v u := fun u hu => (mem_ext.1 hu).1.1
  have zz : Z T v = (mt T s v).card + (mt T t v).card := by unfold Z; rw [e, Finset.sum_pair hst]
  have d1 := h.deg_Z hs
  have d2 := h.deg_Z ht
  have e0 : ∑ r ∈ through T v, ∑ s ∈ (through T v).erase r, ((mt T s v).card : ℝ) = Z T v := by
    have h1 : ∀ r ∈ through T v, ∑ s ∈ (through T v).erase r, ((mt T s v).card : ℝ) =
        Z T v - (mt T r v).card := fun r hr => by
      have := Finset.add_sum_erase (through T v) (fun s => ((mt T s v).card : ℝ)) hr
      unfold Z; push_cast; linarith
    rw [Finset.sum_congr rfl h1, e, Finset.sum_pair hst, zz]; push_cast; ring
  rw [e0] at a2
  have b0 : (ext G T v).card = 0 → dir.real (LF x v (through T v) (ext G T v)) ≤ 0 := fun hm => by
    rw [Finset.card_eq_zero.1 hm, lf_empty, measureReal_empty]
  have b1 : (ext G T v).card ≤ 1 → dir.real (LF x v (through T v) (ext G T v)) ≤ 234944 / 10 ^ 7 :=
    fun hm => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with h0 | h1
      · exact (b0 h0).trans (by norm_num)
      · exact lf_two_one hp (cl h.tri) adje k2 h1
  have b2 : (ext G T v).card ≤ 2 → dir.real (LF x v (through T v) (ext G T v)) ≤ 469888 / 10 ^ 7 :=
    lf_two_two hp (cl h.tri) adje k2
  have c1 := card_mt hs hv
  have c2 := card_mt ht hv
  unfold sav
  rw [k2]
  generalize (mt T s v).card = zs at *
  generalize (mt T t v).card = zt at *
  refine ⟨fun x1 x2 => ?_, fun x1 x2 => ?_, fun x1 x2 => ?_, fun x1 x2 => ?_, fun x1 x2 => ?_⟩ <;>
    rw [x1] at c1 <;> rw [x2] at c2 <;> norm_num at c1 c2 <;> rw [c1, c2] at zz <;>
    rw [zz] at a2 d1 d2 <;> push_cast at a2 ⊢
  · linarith [b2 (by omega)]
  · linarith [b1 (by omega)]
  · linarith [b0 (by omega)]
  · linarith [b1 (by omega)]
  · linarith [b0 (by omega)]

omit [Fintype V] h in
lemma one_le_d {v : V} {s : Finset V} (hs : s ∈ through T v) (hv : Shared T v) :
    1 ≤ (sharedIn T s).card :=
  Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨(mem_through.1 hs).2, hv⟩⟩

lemma sav_two {v : V} {s t : Finset V} (hst : s ≠ t) (e : through T v = {s, t})
    (d : (sharedIn T s).card = 2) : 76000 ≤ sav G T x v := by
  have ht : t ∈ through T v := by rw [e]; simp
  have k2 : (through T v).card = 2 := by rw [e, Finset.card_pair hst]
  have h1 := one_le_d ht (shared_iff.2 k2.ge)
  have h2 := card_sharedIn_le h.tri (mem_through.1 ht).1
  obtain ⟨-, -, -, p4, p5⟩ := h.sav_pair hst e
  obtain ⟨-, q2, -⟩ := h.sav_pair hst.symm (e.trans (Finset.pair_comm s t))
  have : (sharedIn T t).card = 1 ∨ (sharedIn T t).card = 2 ∨ (sharedIn T t).card = 3 := by omega
  rcases this with k | k | k
  · linarith [q2 k d]
  · linarith [p4 d k]
  · linarith [p5 d k]

omit [Fintype V] h in
lemma split {v : V} {s : Finset V} (k : (through T v).card = 2) (hs : s ∈ through T v) :
    ∃ t, s ≠ t ∧ through T v = {s, t} ∧ t ∈ T ∧ v ∈ t := by
  obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.1 k
  have ha := mem_through.1 (show a ∈ through T v by rw [e]; simp)
  have hb := mem_through.1 (show b ∈ through T v by rw [e]; simp)
  rw [e] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact ⟨b, hab, e, hb⟩
  · exact ⟨a, hab.symm, e.trans (Finset.pair_comm _ _), ha⟩

/-- **Every ray lies in at most two bases.** -/
theorem flat (v : V) : (through T v).card ≤ 2 := by
  by_contra hv
  obtain ⟨h1, h2⟩ := h.many (v := v) (by omega)
  have vs : Shared T v := shared_iff.2 (by omega)
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (through T v).card)
  have h3 := h1 t ht
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < (mt T t v).card)
  obtain ⟨hbv, hbt, bs⟩ := mem_mt.1 hb
  have s2 := h.sum2 hbv
  by_cases kb : 3 ≤ (through T b).card
  · linarith [(h.many kb).2]
  · have k2 : (through T b).card = 2 := by have := shared_iff.1 bs; omega
    obtain ⟨r, htr, e, -⟩ := split k2 (mem_through.2 ⟨(mem_through.1 ht).1, hbt⟩)
    have := card_mt ht vs
    linarith [h.sav_two htr e (by omega)]

lemma k2 {v : V} (hv : Shared T v) : (through T v).card = 2 :=
  le_antisymm (h.flat v) (shared_iff.1 hv)

/-- No ray lies in three different bases. -/
lemma no3 {v : V} {a b c : Finset V} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (va : v ∈ a) (vb : v ∈ b)
    (vc : v ∈ c) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : False := by
  have h1 : ({a, b, c} : Finset (Finset V)) ⊆ through T v := by
    intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> exact mem_through.2 ⟨‹_›, ‹_›⟩
  have := Finset.card_le_card h1
  rw [Finset.card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩] at this
  have := h.flat v; omega

/-- **No triangle of bases.** -/
lemma notri {a b c : V} {r s t : Finset V} (hr : r ∈ T) (hs : s ∈ T) (ht : t ∈ T) (rs : r ≠ s)
    (st : s ≠ t) (tr : t ≠ r) (ar : a ∈ r) (as : a ∈ s) (bs : b ∈ s) (bt : b ∈ t) (ct : c ∈ t)
    (cr : c ∈ r) : False := by
  have ab : a ≠ b := by rintro rfl; exact h.no3 hr hs ht ar as bt rs st tr.symm
  have bc : b ≠ c := by rintro rfl; exact h.no3 hr hs ht cr bs bt rs st tr.symm
  have ac : a ≠ c := by rintro rfl; exact h.no3 hr hs ht ar as ct rs st tr.symm
  obtain ⟨y, h1, h2, e⟩ := TakeOver.third (h.tri s hs) as bs ab
  have h3 := (h.tri t ht).isClique bt ct bc
  have h4 := (h.tri r hr).isClique cr ar ac.symm
  have := square h.emb h1 h2.symm h3 h4 ab
  subst this
  exact rs (h.lin.eq hr hs ac ar cr as (by rw [e]; simp))

/-! ### Types of shared rays -/

omit [Fintype V] h in
lemma exists_other {v : V} {s : Finset V} (d : 2 ≤ (sharedIn T s).card) :
    ∃ u ∈ s, u ≠ v ∧ Shared T u := by
  obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (by omega : 1 < (sharedIn T s).card) v
  exact ⟨u, (Finset.mem_filter.1 hu).1, huv, (Finset.mem_filter.1 hu).2⟩

/-- A base with one shared ray meets only such bases. -/
lemma leaf {v : V} {s t : Finset V} (hst : s ≠ t) (e : through T v = {s, t})
    (d : (sharedIn T s).card = 1) : (sharedIn T t).card = 1 := by
  have ht : t ∈ through T v := by rw [e]; simp
  have k2 : (through T v).card = 2 := by rw [e, Finset.card_pair hst]
  have h1 := one_le_d ht (shared_iff.2 k2.ge)
  have h2 := card_sharedIn_le h.tri (mem_through.1 ht).1
  obtain ⟨-, p2, p3, -⟩ := h.sav_pair hst e
  by_contra hn
  have : (sharedIn T t).card = 2 ∨ (sharedIn T t).card = 3 := by omega
  rcases this with k | k
  · obtain ⟨u, hu, huv, us⟩ := exists_other (v := v) k.ge
    obtain ⟨r, hr, e', -⟩ := split (h.k2 us) (mem_through.2 ⟨(mem_through.1 ht).1, hu⟩)
    linarith [h.sum2 huv, h.sav_two hr e' k, p2 d k]
  · linarith [h.sum1 v, p3 d k]

/-- No two bases with two shared rays each meet: four savings of 76000 would be too much. -/
lemma no22 {v : V} {s t : Finset V} (hst : s ≠ t) (e : through T v = {s, t})
    (d : (sharedIn T s).card = 2) (d' : (sharedIn T t).card = 2) : False := by
  obtain ⟨hs, vs⟩ := mem_through.1 (show s ∈ through T v by rw [e]; simp)
  obtain ⟨ht, vt⟩ := mem_through.1 (show t ∈ through T v by rw [e]; simp)
  obtain ⟨a, as, av, aS⟩ := exists_other (v := v) d.ge
  obtain ⟨b, bt, bv, bS⟩ := exists_other (v := v) d'.ge
  have ab : a ≠ b := by rintro rfl; exact hst (h.lin.eq hs ht av as vs bt vt)
  obtain ⟨r, sr, ea, hr, ar⟩ := split (h.k2 aS) (mem_through.2 ⟨hs, as⟩)
  obtain ⟨r', tr', eb, -⟩ := split (h.k2 bS) (mem_through.2 ⟨ht, bt⟩)
  have s1 := h.sav_two hst e d
  have s2 := h.sav_two sr ea d
  have s3 := h.sav_two tr' eb d'
  have h1 := one_le_d (s := r) (by rw [ea]; simp) aS
  have h2 := card_sharedIn_le h.tri hr
  have rt : r ≠ t := by rintro rfl; exact hst (h.lin.eq hs ht av as vs ar vt)
  have : (sharedIn T r).card = 1 ∨ (sharedIn T r).card = 2 ∨ (sharedIn T r).card = 3 := by omega
  rcases this with k | k | k
  · have := h.leaf sr.symm (ea.trans (Finset.pair_comm _ _)) k; omega
  · obtain ⟨c, cr, ca, cS⟩ := exists_other (v := a) k.ge
    obtain ⟨q, rq, ec, -⟩ := split (h.k2 cS) (mem_through.2 ⟨hr, cr⟩)
    have s4 := h.sav_two rq ec k
    have cv : c ≠ v := by rintro rfl; exact h.no3 hs ht hr vs vt cr hst rt.symm sr
    have cb : c ≠ b := by
      rintro rfl; exact h.notri hs ht hr hst rt.symm sr.symm vs vt bt cr ar as
    linarith [h.sum4 av ab ca.symm bv.symm cv.symm cb.symm]
  · linarith [h.sum3 av ab bv.symm, (h.sav_pair sr ea).2.2.2.2 d k]

/-- No base has exactly two shared rays. -/
lemma no2 {s : Finset V} (hs : s ∈ T) : (sharedIn T s).card ≠ 2 := by
  intro d
  have key : ∀ v ∈ sharedIn T s, 155524 ≤ sav G T x v := by
    intro v hv
    obtain ⟨vs, vS⟩ := Finset.mem_filter.1 hv
    obtain ⟨t, st, e, ht, vt⟩ := split (h.k2 vS) (mem_through.2 ⟨hs, vs⟩)
    have h1 := one_le_d (s := t) (by rw [e]; simp) vS
    have h2 := card_sharedIn_le h.tri ht
    have : (sharedIn T t).card = 1 ∨ (sharedIn T t).card = 2 ∨ (sharedIn T t).card = 3 := by omega
    rcases this with k | k | k
    · have := h.leaf st.symm (e.trans (Finset.pair_comm _ _)) k; omega
    · exact (h.no22 st e d k).elim
    · exact (h.sav_pair st e).2.2.2.2 d k
  obtain ⟨a, b, ab, e⟩ := Finset.card_eq_two.1 d
  linarith [h.sum2 ab, key a (by rw [e]; simp), key b (by rw [e]; simp)]

/-! ### Bases with three shared rays -/

omit h in
/-- The graph of the bases: joined if they have a ray in common. -/
def baseGraph (T : Finset (Finset V)) : SimpleGraph T where
  Adj s t := s ≠ t ∧ ∃ v, v ∈ s.1 ∧ v ∈ t.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h => ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma degree_eq (s : T) : (baseGraph T).degree s = (sharedIn T s).card := by
  have ex : ∀ t, (baseGraph T).Adj s t → ∃ v, v ∈ s.1 ∧ v ∈ t.1 := fun t ht => ht.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun t ht => (ex t (by simpa using ht)).choose) ?_ ?_ ?_
  · intro t ht
    have ht' : (baseGraph T).Adj s t := by simpa using ht
    have := (ex t ht').choose_spec
    exact Finset.mem_filter.2 ⟨this.1, s, s.2, t, t.2, fun e => ht'.1 (Subtype.ext e), this⟩
  · intro t ht t' ht' e
    have h1' : (baseGraph T).Adj s t := by simpa using ht
    have h2' : (baseGraph T).Adj s t' := by simpa using ht'
    have h1 := (ex t h1').choose_spec
    have h2 := (ex t' h2').choose_spec
    change (ex t h1').choose = (ex t' h2').choose at e
    rw [← e] at h2
    by_contra hn
    exact h.no3 s.2 t.2 t'.2 h1.1 h1.2 h2.2 (fun e => h1'.1 (Subtype.ext e))
      (fun e => hn (Subtype.ext e)) (fun e => h2'.1 (Subtype.ext e))
  · intro v hv
    obtain ⟨vs, vS⟩ := Finset.mem_filter.1 hv
    obtain ⟨t, st, e, ht, vt⟩ := split (h.k2 vS) (mem_through.2 ⟨s.2, vs⟩)
    have a : (baseGraph T).Adj s ⟨t, ht⟩ := ⟨fun e => st (congrArg Subtype.val e), v, vs, vt⟩
    refine ⟨⟨t, ht⟩, by simpa using a, ?_⟩
    have h1 := (ex _ a).choose_spec
    by_contra hn
    exact st (h.lin.eq s.2 ht hn h1.1 vs h1.2 vt)

/-- **No base has three shared rays**: ten bases would form the graph of `matching`; the five rays of a
matching and a ray of the eleventh base would be a colouring. -/
lemma no_cubic {r : Finset V} (hr : r ∈ T) : (sharedIn T r).card ≠ 3 := by
  intro d
  set H := baseGraph T
  have dg := h.degree_eq
  have pair : ∀ {a b : T} {v : V}, a ≠ b → v ∈ a.1 → v ∈ b.1 → Shared T v ∧ through T v = {a.1, b.1} := by
    intro a b v ab va vb
    have ab' : a.1 ≠ b.1 := fun e => ab (Subtype.ext e)
    have vS : Shared T v := ⟨a, a.2, b, b.2, ab', va, vb⟩
    refine ⟨vS, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact mem_through.2 ⟨a.2, va⟩
      · exact mem_through.2 ⟨b.2, vb⟩
    · rw [h.k2 vS, Finset.card_pair ab']
  have h33 : ∀ a b, H.Adj a b → H.degree a = 3 → H.degree b = 3 := by
    rintro a b ⟨ab, v, va, vb⟩ ha
    rw [dg] at ha ⊢
    obtain ⟨vS, e⟩ := pair ab va vb
    have ab' : a.1 ≠ b.1 := fun e => ab (Subtype.ext e)
    have h1 := one_le_d (s := b.1) (by rw [e]; simp) vS
    have h2 := card_sharedIn_le h.tri b.2
    have h4 := h.no2 b.2
    have : (sharedIn T b.1).card ≠ 1 := fun k => by
      have := h.leaf ab'.symm (e.trans (Finset.pair_comm _ _)) k; omega
    omega
  have val : ∀ {a b : T}, a ≠ b → a.1 ≠ b.1 := fun ab e => ab (Subtype.ext e)
  obtain ⟨p, q, adj, cov, dis, o, ho, ho'⟩ := matching (H := H) (by simp [h.eleven]) h33
    (fun a b c ⟨ab, u, ua, ub⟩ ⟨bc, v, vb, vc⟩ ⟨ca, w, wc, wa⟩ =>
      h.notri a.2 b.2 c.2 (val ab) (val bc) (val ca) ua ub vb vc wc wa)
    (by
      rintro a b c d ⟨ab, r1, r1a, r1b⟩ ⟨bc, r2, r2b, r2c⟩ ⟨cd, r3, r3c, r3d⟩ ⟨da, r4, r4d, r4a⟩
      by_contra hn
      push Not at hn
      obtain ⟨ac, bd⟩ := hn
      have n12 : r1 ≠ r2 := by
        rintro rfl; exact h.no3 a.2 b.2 c.2 r1a r1b r2c (val ab) (val bc) (val ac)
      have n23 : r2 ≠ r3 := by
        rintro rfl; exact h.no3 b.2 c.2 d.2 r2b r2c r3d (val bc) (val cd) (val bd)
      have n34 : r3 ≠ r4 := by
        rintro rfl; exact h.no3 c.2 d.2 a.2 r3c r3d r4a (val cd) (val da) (val ac.symm)
      have n41 : r4 ≠ r1 := by
        rintro rfl; exact h.no3 d.2 a.2 b.2 r4d r4a r1b (val da) (val ab) (val bd.symm)
      have n13 : r1 ≠ r3 := by
        rintro rfl; exact h.no3 a.2 b.2 c.2 r1a r1b r3c (val ab) (val bc) (val ac)
      have := square h.emb ((h.tri _ b.2).isClique r1b r2b n12) ((h.tri _ c.2).isClique r2c r3c n23)
        ((h.tri _ d.2).isClique r3d r4d n34) ((h.tri _ a.2).isClique r4a r1a n41) n13
      subst this
      exact h.no3 b.2 c.2 d.2 r2b r2c r4d (val bc) (val cd) (val bd))
    (r := ⟨r, hr⟩) (by rw [dg]; exact d)
  choose ρ ρp ρq using fun i => (adj i).2
  have pd : ∀ i, H.degree (p i) = 3 := fun i => (cov _).2 ⟨i, Or.inl rfl⟩
  have qd : ∀ i, H.degree (q i) = 3 := fun i => (cov _).2 ⟨i, Or.inr rfl⟩
  -- no extra neighbour
  have noext : ∀ i, ext G T (ρ i) = ∅ := by
    intro i
    obtain ⟨vS, e⟩ := pair (adj i).1 (ρp i) (ρq i)
    have hp : (p i).1 ∈ through T (ρ i) := by rw [e]; simp
    have hq : (q i).1 ∈ through T (ρ i) := by rw [e]; simp
    have h1 := h.deg_Z hp
    have h2 := card_mt hp vS
    have h3 := card_mt hq vS
    rw [← dg, pd] at h2; rw [← dg, qd] at h3
    have : Z T (ρ i) = (mt T (p i).1 (ρ i)).card + (mt T (q i).1 (ρ i)).card := by unfold Z; rw [e, Finset.sum_pair (val (adj i).1)]
    exact Finset.card_eq_zero.1 (by omega)
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (by rw [(h.tri o o.2).card_eq]; norm_num : 0 < o.1.card)
  have hwo : ∀ a : T, H.degree a = 3 → w ∉ a.1 := fun a ha wa => by
    have ao : a ≠ o := by rintro rfl; exact ho ha
    exact ho (h33 a o ⟨ao, w, wa, hw⟩ ha)
  have key : ∀ i u, G.Adj (ρ i) u → ((∃ j, u = ρ j) ∨ u = w) → False := by
    intro i u hu hc
    have cu : Covered T u := by
      rcases hc with ⟨j, rfl⟩ | rfl
      · exact ⟨p j, (p j).2, ρp j⟩
      · exact ⟨o, o.2, hw⟩
    have : ∃ t ∈ T, ρ i ∈ t ∧ u ∈ t := by
      by_contra hn
      push Not at hn
      have : u ∈ ext G T (ρ i) := mem_ext.2 ⟨⟨hu, hn⟩, ⟨p i, (p i).2, ρp i⟩, cu⟩
      rw [noext i] at this; simp at this
    obtain ⟨t, ht, rt, ut⟩ := this
    have mem : ∀ j, ρ j ∈ t → (⟨t, ht⟩ : T) = p j ∨ (⟨t, ht⟩ : T) = q j := fun j hj => by
      have : t ∈ through T (ρ j) := mem_through.2 ⟨ht, hj⟩
      rw [(pair (adj j).1 (ρp j) (ρq j)).2] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.imp Subtype.ext Subtype.ext
    rcases hc with ⟨j, rfl⟩ | rfl
    · have ij : i = j := by
        rcases mem i rt with h1 | h1 <;> rcases mem j ut with h2 | h2
        · exact dis i j (Or.inl (h1.symm.trans h2))
        · exact dis i j (Or.inr (Or.inr (h1.symm.trans h2)))
        · exact (dis j i (Or.inr (Or.inr (h2.symm.trans h1)))).symm
        · exact dis i j (Or.inr (Or.inl (h1.symm.trans h2)))
      subst ij; exact G.irrefl hu
    · refine hwo ⟨t, ht⟩ ?_ ut
      rcases mem i rt with h1 | h1 <;> rw [h1]
      · exact pd i
      · exact qd i
  obtain ⟨t, ht, hm⟩ := h.uncol {v | (∃ i, v = ρ i) ∨ v = w} (by
    rintro v (⟨i, rfl⟩ | rfl) u hu a
    · exact key i u a hu
    · rcases hu with ⟨i, rfl⟩ | rfl
      · exact key i _ a.symm (Or.inr rfl)
      · exact G.irrefl a)
  by_cases k : H.degree ⟨t, ht⟩ = 3
  · obtain ⟨i, e | e⟩ := (cov _).1 k
    · exact hm (ρ i) (by have := ρp i; rwa [← e] at this) (Or.inl ⟨i, rfl⟩)
    · exact hm (ρ i) (by have := ρq i; rwa [← e] at this) (Or.inl ⟨i, rfl⟩)
  · have e := ho' _ k
    exact hm w (by have := hw; rwa [← e] at this) (Or.inr rfl)

/-- Two shared rays are too many. -/
lemma unique {u v : V} (hu : Shared T u) (hv : Shared T v) : u = v := by
  have key : ∀ w, Shared T w → 152208 ≤ sav G T x w := by
    intro w hw
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (by rw [h.k2 hw]; norm_num : 0 < (through T w).card)
    obtain ⟨t, st, e, ht, -⟩ := split (h.k2 hw) hs
    have one : ∀ r ∈ through T w, (sharedIn T r).card = 1 := fun r hr => by
      have := one_le_d hr hw
      have := card_sharedIn_le h.tri (mem_through.1 hr).1
      have := h.no2 (mem_through.1 hr).1
      have := h.no_cubic (mem_through.1 hr).1
      omega
    exact (h.sav_pair st e).1 (one s hs) (one t (by rw [e]; simp))
  by_contra hn
  linarith [h.sum2 hn, key u hu, key v hv]

end Setup

/-- **math-model 015.** -/
theorem stability : StabilityTheorem := by
  intro V _ x G T hx hc hT hG hd
  have h : Setup G T x := ⟨hx, hc, hT, hG, hd⟩
  refine ⟨?_, ?_⟩
  · by_cases hn : ∃ v, Shared T v
    · obtain ⟨v, hv⟩ := hn
      exact Or.inr ⟨v, h.k2 hv, fun u hu => h.unique hu hv⟩
    · exact Or.inl fun v hv => hn ⟨v, hv⟩
  · have h1 := card_union hT h.flat
    have h2 : numShared T ≤ 1 := Finset.card_le_one.2 fun a ha b hb =>
      h.unique (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
    rw [hc] at h1; omega

end FlatBudget
