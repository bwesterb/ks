import SeventyFive.Sep

/-!
# The count at a heavy vertex (104d, section 3)
-/

open Finset SeventyTwo
open scoped Classical
namespace SeventyFive

variable {L : Type*} [Fintype L] [DecidableEq L] {A : Arr L}

/-- The edge of the pair `d` at `v` ends at an ordinary vertex. -/
def Oe (A : Arr L) (v : Sg L) (d : Sg L × L) : Prop := ∃ w ∈ A.cn d.1, w ≠ v ∧ w d.2 = 0 ∧ Arr.Od w

/-- A triangle with exactly one ordinary corner (OHH). -/
def YY (A : Arr L) (T : Sg L) : Prop := (A.sd T).card = 3 ∧ A.oc T = 1
/-- A quadrilateral with exactly one heavy corner. -/
def RQ (A : Arr L) (T : Sg L) : Prop := (A.sd T).card = 4 ∧ A.hv T = 1

theorem cn_flip {T : Sg L} {a : L} {w : Sg L} (wa : w a = 0) : w ∈ A.cn (SeventyTwo.flip a T) ↔ w ∈ A.cn T := by
  rw [Arr.mem_cn, Arr.mem_cn]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => h.flip wa⟩
  have := h.flip wa; rwa [SeventyTwo.flip_flip] at this

theorem oe_sig {v : Sg L} (d : Sg L × L) : Oe A v (sig d) ↔ Oe A v d := by
  refine exists_congr fun w => ?_
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨(cn_flip h3).1 h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨(cn_flip h3).2 h1, h2, h3, h4⟩

/-- The other end of the edge of `d`. -/
theorem end_of {v : Sg L} (hv : v ∈ A.V) {d : Sg L × L} (hd : d ∈ darts A v) : ∃ w ∈ A.cn d.1, w ≠ v ∧ w d.2 = 0 ∧
    (Oe A v d ↔ Arr.Od w) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_darts.1 hd
  obtain ⟨w, w1, w2, w3, w4⟩ := Arr.end_of_side h1 (Arr.mem_cn.2 ⟨hv, h2⟩) h3 h4
  refine ⟨w, w1, w2, w3, ?_, fun o => ⟨w, w1, w2, w3, o⟩⟩
  rintro ⟨u, u1, u2, u3, u4⟩
  exact (w4 u u1 u3).resolve_left u2 ▸ u4

/-- Two corners of a triangle share a side. -/
theorem tri_side {T : Sg L} (hT : T ∈ A.F) (h3 : (A.sd T).card = 3) {v w : Sg L} (hv : v ∈ A.cn T) (hw : w ∈ A.cn T) :
    ∃ a ∈ A.sd T, v a = 0 ∧ w a = 0 := by
  by_contra h
  push Not at h
  have h1 := Arr.card_lines_at hT hv
  have h2 := Arr.card_lines_at hT hw
  have h4 : Disjoint ((A.sd T).filter fun a => v a = 0) ((A.sd T).filter fun a => w a = 0) := by
    rw [disjoint_filter]; exact fun a ha va wa => h a ha va wa
  have := card_le_card (union_subset (filter_subset (fun a => v a = 0) (A.sd T)) (filter_subset (fun a => w a = 0) (A.sd T)))
  rw [card_union_of_disjoint h4] at this
  omega

theorem mem_darts_of {v : Sg L} {T : Sg L} (hT : T ∈ A.sec v) {a : L} (ha : a ∈ A.sd T) (va : v a = 0) : (T, a) ∈ darts A v :=
  mem_darts.2 ⟨Arr.mem_sec.1 hT, ha, va⟩

theorem exists_dart {v : Sg L} (hv : v ∈ A.V) {T : Sg L} (hT : T ∈ A.sec v) : ∃ a, (T, a) ∈ darts A v := by
  have := Arr.card_lines_at (Arr.mem_sec.1 hT).1 (Arr.mem_cn.2 ⟨hv, (Arr.mem_sec.1 hT).2⟩)
  obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < ((A.sd T).filter fun a => v a = 0).card)
  exact ⟨a, mem_darts_of hT (mem_filter.1 ha).1 (mem_filter.1 ha).2⟩

/-- An OHH triangle at a heavy corner changes. -/
theorem yy_change {v : Sg L} (hv : v ∈ A.V) (ho : ¬Arr.Od v) {T : Sg L} (hT : T ∈ A.sec v) (h : YY A T) :
    ∃ a, (T, a) ∈ darts A v ∧ Oe A v (T, a) ∧ ¬Oe A v (tau A v (T, a)) := by
  obtain ⟨h3, h1⟩ := h
  have hTF := (Arr.mem_sec.1 hT).1
  have vT := Arr.mem_cn.2 ⟨hv, (Arr.mem_sec.1 hT).2⟩
  obtain ⟨w, hw⟩ := card_eq_one.1 h1
  have uq : ∀ u, u ∈ A.cn T → Arr.Od u → u = w := fun u h1 h2 => by
    have : u ∈ (A.cn T).filter fun v => Arr.Od v := mem_filter.2 ⟨h1, h2⟩
    rw [hw] at this; exact mem_singleton.1 this
  have w1 : w ∈ (A.cn T).filter fun v => Arr.Od v := by rw [hw]; exact mem_singleton_self w
  rw [mem_filter] at w1
  have wv : w ≠ v := fun e => ho (e ▸ w1.2)
  obtain ⟨a, ha, va, wa⟩ := tri_side hTF h3 vT w1.1
  have hd := mem_darts_of hT ha va
  refine ⟨a, hd, ⟨w, w1.1, wv, wa, w1.2⟩, ?_⟩
  rintro ⟨u, u1, u2, u3, u4⟩
  obtain rfl := uq u u1 u4
  obtain ⟨-, o2, o3, -⟩ := oth_spec hv hd
  exact wv (Arr.share vT u1 o2 o3 va u3 wa)

/-- A quadrilateral with its only heavy corner at `v` does not change there. -/
theorem rq_ends {v : Sg L} (hv : v ∈ A.V) (ho : ¬Arr.Od v) {d : Sg L × L} (hd : d ∈ darts A v) (h : RQ A d.1) : Oe A v d := by
  obtain ⟨w, w1, w2, w3, w4⟩ := end_of hv hd
  rw [w4]
  by_contra ow
  have vT := Arr.mem_cn.2 ⟨hv, (mem_darts.1 hd).1.2⟩
  exact w2 (card_le_one.1 h.2.le w (mem_filter.2 ⟨w1, ow⟩) v (mem_filter.2 ⟨vT, ho⟩))

/-- `2 K(v)`: both sectors at the edge are OHH triangles. -/
noncomputable def K2 (A : Arr L) (v : Sg L) : ℕ := ((darts A v).filter fun d => Oe A v d ∧ YY A d.1 ∧ YY A (sig d).1).card
/-- `L(v)`: an OHH triangle and a quadrilateral with one heavy corner. -/
noncomputable def L1 (A : Arr L) (v : Sg L) : ℕ := ((darts A v).filter fun d => Oe A v d ∧ YY A d.1 ∧ RQ A (sig d).1).card
noncomputable def yv (A : Arr L) (v : Sg L) : ℕ := ((A.sec v).filter fun T => YY A T).card
noncomputable def rv (A : Arr L) (v : Sg L) : ℕ := ((A.sec v).filter fun T => RQ A T).card

/-- **The count at a heavy vertex** (twice (6) at one vertex). -/
theorem heavy_vertex (S : Sep A) {v : Sg L} (hv : v ∈ A.V) (ho : ¬Arr.Od v) :
    10 * yv A v + 6 * rv A v ≤ 10 * cc (zer v).card + 5 * K2 A v + 6 * L1 A v := by
  have hm : 3 ≤ (zer v).card := by
    have := A.V_two v hv; unfold Arr.Od at ho; omega
  have : Nonempty L := ⟨(A.V_ne v hv).choose⟩
  have si := sig_inv (A := A) v
  have ta := tau_inv hv
  have main := changes si ta (O := Oe A v) (fun d _ => oe_sig d) (connected S hv) hm (card_darts hv)
  have fs : ∀ P : Sg L × L → Prop, (darts A v).filter P ⊆ darts A v := fun P => filter_subset _ _
  set D := darts A v with hD
  set K := D.filter fun d => Oe A v d ∧ ¬Oe A v (tau A v d) with hK
  set N := D.filter fun d => Oe A v d ∧ Oe A v (tau A v d) ∧ Oe A v (tau A v (sig d)) ∧ Oe A v (tau A v (sig (tau A v d))) with hN
  set Z := D.filter fun d => Oe A v d ∧ ¬Oe A v (tau A v d) ∧ ¬Oe A v (tau A v (sig d)) with hZ
  -- OHH triangles are changes
  have a1 : yv A v ≤ (K.filter fun d => YY A d.1).card := by
    have : ∀ T ∈ (A.sec v).filter fun T => YY A T, ∃ a, (T, a) ∈ K.filter fun d => YY A d.1 := fun T hT => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hT
      obtain ⟨a, b1, b2, b3⟩ := yy_change hv ho h1 h2
      exact ⟨a, mem_filter.2 ⟨mem_filter.2 ⟨b1, b2, b3⟩, h2⟩⟩
    choose! f hf using this
    exact card_le_card_of_injOn (fun T => (T, f T)) hf fun _ _ _ _ e => congrArg Prod.fst e
  have a2 : (K.filter fun d => YY A d.1).card + (K.filter fun d => ¬YY A d.1).card = K.card := card_filter_add_card_filter_not _
  let nA := (Z.filter fun d => ¬YY A d.1).card
  let nB := ((K.filter fun d => ¬YY A d.1).filter fun d => Oe A v (tau A v (sig d))).card
  have a3 : nA + nB = (K.filter fun d => ¬YY A d.1).card := by
    have := card_filter_add_card_filter_not (s := K.filter fun d => ¬YY A d.1) fun d => Oe A v (tau A v (sig d))
    have e : (Z.filter fun d => ¬YY A d.1) = (K.filter fun d => ¬YY A d.1).filter fun d => ¬Oe A v (tau A v (sig d)) := by
      ext d; simp only [hK, hZ, mem_filter]; tauto
    rw [← this, ← e]; exact add_comm _ _
  have a4 : Z.card ≤ K2 A v + 2 * nA := by
    have sub : Z ⊆ (D.filter fun d => Oe A v d ∧ YY A d.1 ∧ YY A (sig d).1) ∪ ((Z.filter fun d => ¬YY A d.1) ∪
        Z.filter fun d => ¬YY A (sig d).1) := fun d hd => by
      have hd' := mem_filter.1 hd
      by_cases h1 : YY A d.1
      · by_cases h2 : YY A (sig d).1
        · exact mem_union_left _ (mem_filter.2 ⟨hd'.1, hd'.2.1, h1, h2⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hd, h2⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hd, h1⟩))
    have e : (Z.filter fun d => ¬YY A (sig d).1).card ≤ nA := by
      refine si.card_le ((filter_subset _ _).trans (filter_subset _ _)) fun d hd => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hd
      obtain ⟨h3, h4, h5, h6⟩ := mem_filter.1 h1
      refine mem_filter.2 ⟨mem_filter.2 ⟨(si d h3).1, (oe_sig d).2 h4, h6, ?_⟩, h2⟩
      rw [(si d h3).2.1]; exact h5
    have := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have k2 : K2 A v = (D.filter fun d => Oe A v d ∧ YY A d.1 ∧ YY A (sig d).1).card := rfl
    rw [k2]; change _ ≤ _ + 2 * (Z.filter fun d => ¬YY A d.1).card
    change _ ≤ (Z.filter fun d => ¬YY A d.1).card at e
    omega
  -- quadrilaterals with one heavy corner
  let E := (D.filter fun d => RQ A d.1 ∧ ¬Oe A v (tau A v (sig d)))
  have a5 : E.card ≤ L1 A v + nB := by
    have : E.card ≤ ((D.filter fun d => Oe A v d ∧ YY A d.1 ∧ RQ A (sig d).1) ∪ ((K.filter fun d => ¬YY A d.1).filter fun d =>
        Oe A v (tau A v (sig d)))).card := by
      refine si.card_le (filter_subset _ _) fun d hd => ?_
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hd
      have o1 := rq_ends hv ho h1 h2
      have o2 : Oe A v (tau A v d) := rq_ends hv ho (ta d h1).1 h2
      have s2 := (si d h1).2.1
      by_cases h4 : YY A (sig d).1
      · exact mem_union_left _ (mem_filter.2 ⟨(si d h1).1, (oe_sig d).2 o1, h4, by rw [s2]; exact h2⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨(si d h1).1, (oe_sig d).2 o1, h3⟩, h4⟩, by rw [s2]; exact o2⟩)
    exact this.trans (card_union_le _ _)
  have a6 : 2 * rv A v ≤ N.card + 2 * E.card := by
    let R := (A.sec v).filter fun T => RQ A T
    let In : Sg L → Prop := fun T => ∀ a, (T, a) ∈ D → Oe A v (tau A v (sig (T, a)))
    have e0 : (R.filter In).card + (R.filter fun T => ¬In T).card = rv A v := card_filter_add_card_filter_not _
    have e1 : (R.filter fun T => ¬In T).card ≤ E.card := by
      have : ∀ T ∈ R.filter fun T => ¬In T, ∃ a, (T, a) ∈ E := fun T hT => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hT
        simp only [In] at h2; push Not at h2
        obtain ⟨a, b1, b2⟩ := h2
        exact ⟨a, mem_filter.2 ⟨b1, (mem_filter.1 h1).2, b2⟩⟩
      choose! f hf using this
      exact card_le_card_of_injOn (fun T => (T, f T)) hf fun _ _ _ _ e => congrArg Prod.fst e
    have e2 : 2 * (R.filter In).card ≤ N.card := by
      have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := R.filter In) (t := N) (fun T d => d.1 = T)
      have h1 : ∀ T ∈ R.filter In, 2 ≤ (bipartiteAbove (fun T (d : Sg L × L) => d.1 = T) N T).card := fun T hT => by
        obtain ⟨g1, g2⟩ := mem_filter.1 hT
        obtain ⟨g3, g4⟩ := mem_filter.1 g1
        obtain ⟨a, ha⟩ := exists_dart hv g3
        have tt := ta _ ha
        have mem : ∀ d ∈ D, d.1 = T → d ∈ bipartiteAbove (fun T (d : Sg L × L) => d.1 = T) N T := fun d hd e => by
          have q : RQ A d.1 := e ▸ g4
          refine mem_filter.2 ⟨mem_filter.2 ⟨hd, rq_ends hv ho hd q, rq_ends hv ho (ta d hd).1 q, ?_, ?_⟩, e⟩
          · obtain ⟨d1, d2⟩ := d; obtain rfl : d1 = T := e; exact g2 d2 hd
          · obtain ⟨d1, d2⟩ := d; obtain rfl : d1 = T := e; exact g2 _ (ta _ hd).1
        rw [← card_pair tt.2.2]
        refine card_le_card fun d hd => ?_
        rcases mem_insert.1 hd with rfl | hd
        · exact mem _ tt.1 rfl
        · rw [mem_singleton.1 hd]; exact mem _ ha rfl
      have h2 : ∀ d ∈ N, (bipartiteBelow (fun T (d : Sg L × L) => d.1 = T) (R.filter In) d).card ≤ 1 := fun d _ =>
        card_le_one.2 fun a ha b hb => (mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2
      have i1 := Finset.card_nsmul_le_sum _ _ _ h1
      have i2 := Finset.sum_le_card_nsmul _ _ _ h2
      simp only [smul_eq_mul] at i1 i2
      omega
    omega
  omega

end SeventyFive
