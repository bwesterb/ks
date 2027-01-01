import SeventyTwo.Faces

/-!
# Five triangles around a pentagon (104c, section 2)
-/

open Finset
namespace SeventyTwo
namespace Arr
variable {L : Type*} [Fintype L] [DecidableEq L] {A : Arr L}

theorem flip_inj {T : Sg L} (hT : T ∈ A.F) {b c : L} (h : flip b T = flip c T) : b = c := by
  by_contra hne
  have := congrFun h b
  rw [flip_same, flip_ne hne] at this
  exact neg_ne (A.F_ne T hT b) this

/-- In a triangle only one side misses a given corner. -/
theorem miss_unique {T v : Sg L} (hT : T ∈ A.F) (h3 : (A.sd T).card = 3) (hv : v ∈ A.cn T)
    {a b : L} (ha : a ∈ A.sd T) (hb : b ∈ A.sd T) (va : v a ≠ 0) (vb : v b ≠ 0) : a = b := by
  have h1 := card_lines_at hT hv
  have h2 := card_filter_add_card_filter_not (s := A.sd T) fun a => v a = 0
  have h4 : ((A.sd T).filter fun a => ¬v a = 0).card ≤ 1 := by omega
  exact card_le_one.1 h4 a (by simp [ha, va]) b (by simp [hb, vb])

/-- `T` is a centre at `v`: a triangle with corner `v` whose side `a` opposite to `v` belongs to a
pentagon with triangles all around, and none of the exterior triangles at the two neighbouring
sides of `a` has three ordinary corners. -/
def IsCen (A : Arr L) (v T : Sg L) : Prop :=
  (A.sd T).card = 3 ∧ ∃ a ∈ A.sd T, v a ≠ 0 ∧ A.Pent (flip a T) ∧
    ∀ b, A.Adj (flip a T) a b → ¬A.AllOd (flip b (flip a T))

noncomputable def cen (A : Arr L) (v : Sg L) : Finset (Sg L) := by
  classical exact (A.sec v).filter (A.IsCen v)

theorem mem_cen {v T : Sg L} : T ∈ A.cen v ↔ (T ∈ A.F ∧ Le v T) ∧ A.IsCen v T := by
  simp [cen, mem_sec]

theorem cen_od {v T : Sg L} (hv : v ∈ A.V) (h : T ∈ A.cen v) {x : Sg L} (hx : x ∈ A.cn T)
    (hxv : x ≠ v) : Od x := by
  obtain ⟨⟨hT, hvT⟩, h3, a, ha, va, hP, -⟩ := mem_cen.1 h
  have hv' : v ∈ A.cn T := mem_cn.2 ⟨hv, hvT⟩
  obtain ⟨v1, w, u, b, c, -, -, -, -, -, -, hcn, -, v1a, -, -, wa, -, -, -, -, ua⟩ :=
    tri_struct hT h3 ha
  have hvu : v = u := by
    rw [hcn] at hv'; simp only [mem_insert, mem_singleton] at hv'
    rcases hv' with rfl | rfl | rfl
    · exact absurd v1a va
    · exact absurd wa va
    · rfl
  have xa : x a = 0 := by
    have hx' := hx
    rw [hcn] at hx'; simp only [mem_insert, mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl
    · exact v1a
    · exact wa
    · exact absurd hvu.symm hxv
  exact hP.2.1 x (mem_cn.2 ⟨(mem_cn.1 hx).1, (mem_cn.1 hx).2.flip xa⟩)

/-- The sector beside a centre has a second corner on at least three lines. -/
theorem wing {v T : Sg L} (hv : v ∈ A.V) (h : T ∈ A.cen v) {b : L} (hb : b ∈ A.sd T)
    (vb : v b = 0) : ∃ w ∈ A.cn (flip b T), ¬Od w ∧ w ≠ v ∧ w b ≠ 0 := by
  obtain ⟨⟨hT, hvT⟩, h3, a, ha, va, hP, hab⟩ := mem_cen.1 h
  have hne : a ≠ b := by rintro rfl; exact va vb
  obtain ⟨-, o, ho, oa, ob⟩ := tri_adj hT h3 ha hb hne
  have oo : Od o := cen_od hv h ho (by rintro rfl; exact va oa)
  have hf : flip a T ∈ A.F := mem_sd.1 ha
  have hof : o ∈ A.cn (flip a T) := mem_cn.2 ⟨(mem_cn.1 ho).1, (mem_cn.1 ho).2.flip oa⟩
  have hbf : b ∈ A.sd (flip a T) := od_lines hf hof oo ob
  have hg : flip b (flip a T) ∈ A.F := mem_sd.1 hbf
  have hog : o ∈ A.cn (flip b (flip a T)) := mem_cn.2 ⟨(mem_cn.1 ho).1, (mem_cn.1 hof).2.flip ob⟩
  have h1 := hab b ⟨hne, o, hof, oa, ob⟩
  unfold AllOd at h1; push Not at h1
  obtain ⟨w, hw, ow⟩ := h1
  have wb : w b ≠ 0 := fun h0 => ow (hP.2.1 w (mem_cn.2 ⟨(mem_cn.1 hw).1, by
    have := (mem_cn.1 hw).2.flip h0; rwa [flip_flip] at this⟩))
  have wa : w a = 0 := by
    by_contra h0
    exact hne (miss_unique hg (hP.2.2 b hbf) hw (od_lines hg hog oo oa) (od_lines hg hog oo ob)
      h0 wb)
  refine ⟨w, mem_cn.2 ⟨(mem_cn.1 hw).1, ?_⟩, ow, by rintro rfl; exact va wa, wb⟩
  have := (mem_cn.1 hw).2.flip wa
  rwa [flip_comm b a, flip_flip] at this

/-- The centre `T` covers itself and the two sectors beside it. -/
def Cov (A : Arr L) (v T N : Sg L) : Prop := N = T ∨ ∃ b ∈ A.sd T, v b = 0 ∧ N = flip b T

open Classical in
theorem cov_three {v T : Sg L} (hv : v ∈ A.V) (h : T ∈ A.cen v) :
    ((A.sec v).filter (A.Cov v T)).card = 3 := by
  obtain ⟨⟨hT, hvT⟩, -⟩ := mem_cen.1 h
  have h1 := card_lines_at hT (mem_cn.2 ⟨hv, hvT⟩)
  have : (A.sec v).filter (A.Cov v T) =
      insert T (((A.sd T).filter fun a => v a = 0).image fun b => flip b T) := by
    ext N; simp only [mem_filter, mem_sec, Cov, mem_insert, mem_image]
    constructor
    · rintro ⟨-, h | ⟨b, hb, vb, rfl⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨b, ⟨hb, vb⟩, rfl⟩
    · rintro (rfl | ⟨b, ⟨hb, vb⟩, rfl⟩)
      · exact ⟨⟨hT, hvT⟩, Or.inl rfl⟩
      · exact ⟨⟨mem_sd.1 hb, hvT.flip vb⟩, Or.inr ⟨b, hb, vb, rfl⟩⟩
  rw [this, card_insert_of_notMem, card_image_of_injective _ fun b c h => flip_inj hT h, h1]
  simp only [mem_image, not_exists, not_and]
  intro b _ hb
  have := congrFun hb b
  rw [flip_same] at this; exact neg_ne (A.F_ne T hT b) this

theorem cov_unique {v T T' N : Sg L} (hv : v ∈ A.V) (h : T ∈ A.cen v) (h' : T' ∈ A.cen v)
    (hN : N ∈ A.F) (h3 : (A.sd N).card = 3) (c : A.Cov v T N) (c' : A.Cov v T' N) : T = T' := by
  rcases c with rfl | ⟨b, hb, vb, rfl⟩ <;> rcases c' with e | ⟨b', hb', vb', e⟩
  · exact e
  · obtain ⟨w, hw, ow, hwv, -⟩ := wing hv h' hb' vb'
    rw [← e] at hw
    exact absurd (cen_od hv h hw hwv) ow
  · subst e
    obtain ⟨w, hw, ow, hwv, -⟩ := wing hv h hb vb
    exact absurd (cen_od hv h' hw hwv) ow
  · by_cases hbb : b = b'
    · subst hbb
      have := congrArg (flip b) e; rwa [flip_flip, flip_flip] at this
    · exfalso
      obtain ⟨w, hw, ow, hwv, wb⟩ := wing hv h hb vb
      have h1 : b' ∈ A.sd (flip b T) := by rw [e]; exact mem_sd_flip (mem_cen.1 h').1.1 b'
      have h2 : b ∈ A.sd (flip b T) := mem_sd_flip (mem_cen.1 h).1.1 b
      have wb' : w b' = 0 := by
        by_contra h0; exact hbb (miss_unique hN h3 hw h2 h1 wb h0)
      refine ow (cen_od hv h' (mem_cn.2 ⟨(mem_cn.1 hw).1, ?_⟩) hwv)
      have := (mem_cn.1 hw).2.flip wb'
      rwa [e, flip_flip] at this

open Classical in
theorem cov_le {v N : Sg L} (hv : v ∈ A.V) (hN : N ∈ A.sec v) :
    ((A.cen v).filter fun T => A.Cov v T N).card ≤ 1 + if (A.sd N).card ≠ 3 then 1 else 0 := by
  rw [mem_sec] at hN
  by_cases h3 : (A.sd N).card = 3
  · rw [ite_eq_right (not_not.2 h3), card_le_one]
    intro T hT T' hT'
    rw [mem_filter] at hT hT'
    exact cov_unique hv hT.1 hT'.1 hN.1 h3 hT.2 hT'.2
  · rw [ite_eq_left h3, show 1 + 1 = 2 from rfl, ← card_lines_at hN.1 (mem_cn.2 ⟨hv, hN.2⟩)]
    refine le_trans (card_le_card (t := ((A.sd N).filter fun a => v a = 0).image
      fun b => flip b N) ?_) card_image_le
    intro T hT
    rw [mem_filter, mem_cen] at hT
    rcases hT.2 with e | ⟨b, hb, vb, e⟩
    · exact absurd (e ▸ hT.1.2.1) h3
    · rw [mem_image]
      exact ⟨b, mem_filter.2 ⟨by rw [e]; exact mem_sd_flip hT.1.1.1 b, vb⟩, by rw [e, flip_flip]⟩

/-- Faces at `v` that are no triangles. -/
def fv (A : Arr L) (v : Sg L) : ℕ := ((A.sec v).filter fun T => (A.sd T).card ≠ 3).card
/-- Triangles at `v` without ordinary corner. -/
def cv (A : Arr L) (v : Sg L) : ℕ :=
  ((A.sec v).filter fun T => (A.sd T).card = 3 ∧ A.AllHv T).card

open Classical in
theorem cov_sum {v : Sg L} (hv : v ∈ A.V) : 3 * (A.cen v).card =
    ∑ N ∈ A.sec v, ((A.cen v).filter fun T => A.Cov v T N).card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A.cen v) (t := A.sec v)
    (A.Cov v)
  have h1 : ∀ T ∈ A.cen v, (bipartiteAbove (A.Cov v) (A.sec v) T).card = 3 :=
    fun T hT => cov_three hv hT
  rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_comm] at h
  exact h

/-- **104c (5)**. -/
theorem three_cen {v : Sg L} (hv : v ∈ A.V) :
    3 * (A.cen v).card ≤ 2 * (zer v).card + A.fv v := by
  classical
  rw [cov_sum hv]
  refine le_trans (sum_le_sum fun N hN => cov_le hv hN) ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_sec hv, fv, card_filter]

/-- A vertex on five lines with only triangles around it, each with an ordinary corner, has at
most two centres. -/
theorem five {v : Sg L} (hv : v ∈ A.V) (h5 : (zer v).card = 5) (hf : A.fv v = 0)
    (hc : A.cv v = 0) : (A.cen v).card ≤ 2 := by
  classical
  by_contra hk
  have h3 := three_cen hv
  have hk3 : (A.cen v).card = 3 := by omega
  have hs := cov_sum hv
  have h10 := card_sec hv
  have htri : ∀ N ∈ A.sec v, (A.sd N).card = 3 := by
    intro N hN; by_contra h
    rw [fv, card_eq_zero, filter_eq_empty_iff] at hf; exact hf hN h
  have hle : ∀ N ∈ A.sec v, ((A.cen v).filter fun T => A.Cov v T N).card ≤ 1 := by
    intro N hN; have := cov_le hv hN; rwa [ite_eq_right (not_not.2 (htri N hN))] at this
  -- exactly one sector is not covered
  have hone : ((A.sec v).filter fun N => ¬∃ T ∈ A.cen v, A.Cov v T N).card = 1 := by
    have e : ∑ N ∈ A.sec v, ((A.cen v).filter fun T => A.Cov v T N).card =
        ((A.sec v).filter fun N => ∃ T ∈ A.cen v, A.Cov v T N).card := by
      rw [card_filter]; refine sum_congr rfl fun N hN => ?_
      split_ifs with h
      · obtain ⟨T, hT, hc⟩ := h
        exact le_antisymm (hle N hN) (card_pos.2 ⟨T, mem_filter.2 ⟨hT, hc⟩⟩)
      · rw [card_eq_zero, filter_eq_empty_iff]; intro T hT hc; exact h ⟨T, hT, hc⟩
    have := card_filter_add_card_filter_not (s := A.sec v) fun N => ∃ T ∈ A.cen v, A.Cov v T N
    omega
  obtain ⟨N, hN⟩ := card_eq_one.1 hone
  have hmem : ∀ M, (M ∈ A.sec v ∧ ¬∃ T ∈ A.cen v, A.Cov v T M) ↔ M = N := by
    intro M; rw [← mem_singleton, ← hN, mem_filter]
  obtain ⟨hNs, hNc⟩ := (hmem N).2 rfl
  have hNF := mem_sec.1 hNs
  have hvN : v ∈ A.cn N := mem_cn.2 ⟨hv, hNF.2⟩
  have key : ∀ b ∈ A.sd N, v b = 0 → ∃ w ∈ A.cn N, ¬Od w ∧ w ≠ v ∧ w b = 0 := by
    intro b hb vb
    have hMs : flip b N ∈ A.sec v := mem_sec.2 ⟨mem_sd.1 hb, hNF.2.flip vb⟩
    have hMN : flip b N ≠ N := fun e => by
      have := congrFun e b
      rw [flip_same] at this; exact neg_ne (A.F_ne N hNF.1 b) this
    obtain ⟨T, hT, hTc⟩ : ∃ T ∈ A.cen v, A.Cov v T (flip b N) := by
      by_contra h; exact hMN ((hmem _).1 ⟨hMs, h⟩)
    rcases hTc with e | ⟨d, hd, vd, e⟩
    · exact absurd ⟨T, hT, Or.inr ⟨b, by rw [← e]; exact mem_sd_flip hNF.1 b, vb,
        by rw [← e, flip_flip]⟩⟩ hNc
    · by_cases hdb : d = b
      · subst hdb
        have := congrArg (flip d) e; rw [flip_flip, flip_flip] at this
        exact absurd ⟨T, hT, Or.inl this⟩ hNc
      · obtain ⟨w, hw, ow, hwv, wd⟩ := wing hv hT hd vd
        rw [← e] at hw
        have h1 : d ∈ A.sd (flip b N) := by rw [e]; exact mem_sd_flip (mem_cen.1 hT).1.1 d
        have wb : w b = 0 := by
          by_contra h0
          exact hdb (miss_unique (mem_sd.1 hb) (htri _ hMs) hw h1 (mem_sd_flip hNF.1 b) wd h0)
        refine ⟨w, mem_cn.2 ⟨(mem_cn.1 hw).1, ?_⟩, ow, hwv, wb⟩
        have := (mem_cn.1 hw).2.flip wb; rwa [flip_flip] at this
  obtain ⟨b, c, hbc, hbce⟩ := card_eq_two.1 (card_lines_at hNF.1 hvN)
  have hb : b ∈ A.sd N ∧ v b = 0 := by rw [← mem_filter (p := fun a => v a = 0), hbce]; simp
  have hc' : c ∈ A.sd N ∧ v c = 0 := by rw [← mem_filter (p := fun a => v a = 0), hbce]; simp
  obtain ⟨w, hw, ow, hwv, wb⟩ := key b hb.1 hb.2
  obtain ⟨x, hx, ox, hxv, xc⟩ := key c hc'.1 hc'.2
  have hwx : w ≠ x := by
    rintro rfl; exact hwv (share hvN hw hbc hb.2 hc'.2 wb xc)
  have hcn : ({v, w, x} : Finset (Sg L)) = A.cn N := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro y; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
    · rw [card_cn hNF.1, htri N hNs, card_eq_three.2 ⟨v, w, x, hwv.symm, hxv.symm, hwx, rfl⟩]
  have hall : A.AllHv N := by
    intro y; rw [← hcn]; simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl)
    · unfold Od; omega
    · exact ow
    · exact ox
  rw [cv, card_eq_zero, filter_eq_empty_iff] at hc
  exact hc hNs ⟨htri N hNs, hall⟩

/-- **104c (4)**. -/
theorem cen_le {v : Sg L} (hv : v ∈ A.V) (ho : ¬Od v) : ((A.cen v).card : ℤ) ≤
    ((zer v).card : ℤ) ^ 2 - 9 * (zer v).card + 22 + A.fv v + A.cv v := by
  have h2 := A.V_two v hv
  have h3 : 3 ≤ (zer v).card := by unfold Od at ho; omega
  have h := three_cen hv
  have h5 := five hv
  generalize (zer v).card = m at *
  by_cases hm : 7 ≤ m
  · zify at h hm; nlinarith
  · interval_cases m
    · push_cast; omega
    · push_cast; omega
    · have := h5 rfl
      by_cases hf : A.fv v = 0 <;> by_cases hc : A.cv v = 0
      · have := this hf hc; push_cast; omega
      all_goals push_cast; omega
    · push_cast; omega

/-! ### Summing over the vertices -/

theorem sum_sec (P : Sg L → Prop) [DecidablePred P] :
    ∑ v ∈ A.V.filter (fun v => ¬Od v), ((A.sec v).filter P).card =
      ∑ T ∈ A.F, if P T then hv A T else 0 := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A.F.filter P)
    (t := A.V.filter fun v => ¬Od v) (fun T v => Le v T)
  rw [← sum_filter]
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine sum_congr rfl fun v _ => ?_
    congr 1; ext T; simp [bipartiteBelow, sec]; tauto
  · refine sum_congr rfl fun T _ => ?_
    rw [hv]; congr 1; ext v; simp [bipartiteAbove, cn]; tauto

theorem sum_fv : ∑ v ∈ A.V.filter (fun v => ¬Od v), A.fv v = sh A := sum_sec _

theorem sum_cv : ∑ v ∈ A.V.filter (fun v => ¬Od v), A.cv v = 3 * m3 A := by
  rw [show (∑ v ∈ A.V.filter (fun v => ¬Od v), A.cv v) = _ from sum_sec _, m3, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  split_ifs with h
  · have : oc A T = 0 := by
      rw [oc, card_eq_zero, filter_eq_empty_iff]; exact fun v hv => h.2 v hv
    have := oc_add_hv hT; omega
  · rfl

open Classical in
/-- Positions (pentagon, side) that are not spoilt give centres. -/
theorem positions : 5 * nq A ≤ ∑ v ∈ A.V.filter (fun v => ¬Od v), (A.cen v).card + 9 * m0 A := by
  set pos := (A.F ×ˢ univ).filter fun p : Sg L × L => A.Pent p.1 ∧ p.2 ∈ A.sd p.1 with hpos
  set bad := (A.F ×ˢ univ).filter fun p : Sg L × L => A.Pent p.1 ∧ (p.2 ∈ A.sd p.1 ∧
    A.AllOd (flip p.2 p.1)) with hbad
  set good := pos.filter fun p => ¬A.AllOd (flip p.2 p.1) ∧
    ∀ b, A.Adj p.1 p.2 b → ¬A.AllOd (flip b p.1) with hgood
  have h1 : pos.card = 5 * nq A := by
    rw [hpos, sum_pairs A.F (fun T => A.Pent T) (fun T a => a ∈ A.sd T), nq, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    split_ifs with h
    · rw [← h.1]; simp
    · rfl
  have h2 : bad.card ≤ 3 * m0 A := by
    have : ((A.F ×ˢ univ).filter fun p : Sg L × L => ((A.sd p.1).card = 3 ∧ A.AllOd p.1) ∧
        p.2 ∈ A.sd p.1).card = 3 * m0 A := by
      rw [sum_pairs A.F (fun T => (A.sd T).card = 3 ∧ A.AllOd T) (fun T a => a ∈ A.sd T), m0,
        mul_sum]
      refine sum_congr rfl fun T _ => ?_
      split_ifs with h
      · rw [← h.1]; simp
      · rfl
    rw [← this]
    apply card_le_card_of_injOn fun p => (flip p.2 p.1, p.2)
    · rintro ⟨T, a⟩ hp
      simp only [hbad, coe_filter, mem_product, mem_univ, and_true, Set.mem_ofPred_eq] at hp ⊢
      exact ⟨mem_sd.1 hp.2.2.1, ⟨hp.2.1.2.2 a hp.2.2.1, hp.2.2.2⟩, mem_sd_flip hp.1 a⟩
    · rintro ⟨T, a⟩ - ⟨T', a'⟩ - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have := congrArg (flip a) h1
      rw [flip_flip, flip_flip] at this; rw [this]
  have h3 : (pos.filter fun p => ¬(¬A.AllOd (flip p.2 p.1) ∧
      ∀ b, A.Adj p.1 p.2 b → ¬A.AllOd (flip b p.1))).card ≤ bad.card * 3 := by
    refine le_trans (card_le_card (t := bad.biUnion fun q =>
      (insert q.2 ((A.sd q.1).filter (A.Adj q.1 q.2))).image fun a => (q.1, a)) ?_)
      (card_biUnion_le_card_mul _ _ _ ?_)
    · rintro ⟨T, a⟩ hp
      simp only [hpos, mem_filter, mem_product, mem_univ, and_true] at hp
      obtain ⟨⟨hT, hP, ha⟩, hn⟩ := hp
      simp only [hbad, mem_biUnion, mem_image, mem_insert, mem_filter, mem_product, mem_univ,
        and_true]
      by_cases h0 : A.AllOd (flip a T)
      · exact ⟨(T, a), ⟨hT, hP, ha, h0⟩, a, Or.inl rfl, rfl⟩
      · have : ∃ b, A.Adj T a b ∧ A.AllOd (flip b T) := by
          by_contra hh; push Not at hh; exact hn ⟨h0, hh⟩
        obtain ⟨b, hab, hb⟩ := this
        obtain ⟨-, x, hx, xa, xb⟩ := id hab
        exact ⟨(T, b), ⟨hT, hP, od_lines hT hx (hP.2.1 x hx) xb, hb⟩, a,
          Or.inr ⟨ha, hab.symm⟩, rfl⟩
    · rintro ⟨T, a⟩ hq
      simp only [hbad, mem_filter, mem_product, mem_univ, and_true] at hq
      refine le_trans card_image_le (le_trans (card_insert_le _ _) ?_)
      simp only
      rw [card_adj hq.1 hq.2.2.1]
  have h4 : good.card ≤ ∑ v ∈ A.V.filter (fun v => ¬Od v), (A.cen v).card := by
    rw [← card_sigma (A.V.filter fun v => ¬Od v) (fun v => A.cen v)]
    have ex : ∀ p ∈ good, ∃ v ∈ A.V, ¬Od v ∧ flip p.2 p.1 ∈ A.cen v ∧ v p.2 ≠ 0 := by
      rintro ⟨T, a⟩ hp
      simp only [hgood, hpos, mem_filter, mem_product, mem_univ, and_true] at hp
      obtain ⟨⟨hT, hP, ha⟩, h0, hb⟩ := hp
      unfold AllOd at h0; push Not at h0
      obtain ⟨v, hv, ov⟩ := h0
      have va : v a ≠ 0 := fun h => ov (hP.2.1 v (mem_cn.2 ⟨(mem_cn.1 hv).1, by
        have := (mem_cn.1 hv).2.flip h; rwa [flip_flip] at this⟩))
      refine ⟨v, (mem_cn.1 hv).1, ov, mem_cen.2 ⟨⟨mem_sd.1 ha, (mem_cn.1 hv).2⟩, hP.2.2 a ha, a,
        mem_sd_flip hT a, va, ?_⟩, va⟩
      rw [flip_flip]; exact ⟨hP, hb⟩
    choose! g hg using ex
    apply card_le_card_of_injOn fun p => (⟨g p, flip p.2 p.1⟩ : Σ _ : Sg L, Sg L)
    · intro p hp
      obtain ⟨g1, g2, g3, -⟩ := hg p hp
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter]
      exact ⟨⟨g1, g2⟩, g3⟩
    · rintro p hp p' hp' h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨e1, e2⟩ := h
      obtain ⟨g1, g2, g3, g4⟩ := hg p hp
      obtain ⟨-, -, -, g4'⟩ := hg p' hp'
      have hp1 := (mem_filter.1 hp).1
      have hp1' := (mem_filter.1 hp').1
      rw [hpos, mem_filter, mem_product] at hp1 hp1'
      have hc := mem_cen.1 g3
      have ha : p.2 = p'.2 := by
        refine miss_unique hc.1.1 hc.2.1 (mem_cn.2 ⟨g1, hc.1.2⟩) (mem_sd_flip hp1.1.1 _) ?_ g4
          (by rw [e1]; exact g4')
        rw [e2]; exact mem_sd_flip hp1'.1.1 _
      rw [← ha] at e2
      have := congrArg (flip p.2) e2
      rw [flip_flip, flip_flip] at this
      exact Prod.ext this ha
  have h5 := card_filter_add_card_filter_not (s := pos) fun p => ¬A.AllOd (flip p.2 p.1) ∧
      ∀ b, A.Adj p.1 p.2 b → ¬A.AllOd (flip b p.1)
  rw [← hgood] at h5
  omega

/-- `5q ≤ B + S + 3M₃ + 9M₀`. -/
theorem pent_bound : (5 * nq A : ℤ) ≤ ∑ v ∈ A.V.filter (fun v => ¬Od v),
    (((zer v).card : ℤ) ^ 2 - 9 * (zer v).card + 22) + sh A + 3 * m3 A + 9 * m0 A := by
  have h := positions (A := A)
  have h1 := sum_le_sum fun v (hv : v ∈ A.V.filter fun v => ¬Od v) =>
    cen_le (mem_filter.1 hv).1 (mem_filter.1 hv).2
  have h2 := sum_fv (A := A)
  have h3 := sum_cv (A := A)
  rw [sum_add_distrib, sum_add_distrib] at h1
  zify at h h2 h3
  linarith

/-- **The arrangement inequality of 104c §3** (every vertex counted together with its antipode):
if each line contains two vertices on at least three lines, then
`11 t ≥ 210 + Σ (-i² + 38 i - 127)`, the sum over the vertices on `i ≥ 3` lines. -/
theorem arrangement (H : A.Heavy2) : (210 : ℤ) + ∑ v ∈ A.V.filter (fun v => ¬Od v),
    (-((zer v).card : ℤ) ^ 2 + 38 * (zer v).card - 127) ≤ 11 * nt A := by
  have h1 := faces_bound H
  have h2 := nq_le (A := A)
  have h3 := pent_bound (A := A)
  have h4 := sum_oc (A := A)
  have h5 := sum_sd (A := A)
  have h6 := A.euler
  have h7 : ∑ v ∈ A.V, ((zer v).card - 1) =
      nt A + ∑ v ∈ A.V.filter (fun v => ¬Od v), ((zer v).card - 1) := by
    rw [← sum_filter_add_sum_filter_not A.V (fun v => Od v), nt, card_eq_sum_ones]
    congr 1
    refine sum_congr rfl fun v hv => ?_
    have := (mem_filter.1 hv).2
    unfold Od at this; omega
  rw [h7] at h6
  have h8 : ((∑ v ∈ A.V.filter (fun v => ¬Od v), ((zer v).card - 1) : ℕ) : ℤ) =
      ∑ v ∈ A.V.filter (fun v => ¬Od v), ((zer v).card : ℤ) - (A.V.filter fun v => ¬Od v).card := by
    rw [card_eq_sum_ones]; push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    have := A.V_two v (mem_filter.1 hv).1
    push_cast [Nat.cast_sub (by omega : 1 ≤ (zer v).card)]; ring
  have h9 : ∑ v ∈ A.V.filter (fun v => ¬Od v), (22 : ℤ) = 22 * (A.V.filter fun v => ¬Od v).card := by
    simp [mul_comm]
  have h10 : ∑ v ∈ A.V.filter (fun v => ¬Od v), (127 : ℤ) =
      127 * (A.V.filter fun v => ¬Od v).card := by simp [mul_comm]
  have h6' : (2 : ℤ) + (nt A + (∑ v ∈ A.V.filter (fun v => ¬Od v), ((zer v).card - 1) : ℕ)) ≤
      A.F.card := by exact_mod_cast h6
  clear h6 h7
  zify at h4 h5
  rw [h8] at h6'
  simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_sum] at h1 h3 h5 ⊢
  rw [h9] at h3; rw [h10]
  push_cast at *
  have m0n : (0 : ℤ) ≤ m0 A := by positivity
  have m3n : (0 : ℤ) ≤ m3 A := by positivity
  linarith

end Arr
end SeventyTwo
