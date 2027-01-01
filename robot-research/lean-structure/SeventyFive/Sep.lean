import SeventyTwo.Main
import SeventyFive.Cyc

/-!
# A sector at a vertex is determined by the signs at its two radial edges; the sectors at a vertex are connected
-/

open Finset SeventyTwo
namespace SeventyFive

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Two faces at `v` that agree at the two sides of one of them through `v` are equal. -/
def Sep (A : Arr L) : Prop := ∀ v ∈ A.V, ∀ T ∈ A.F, ∀ T' ∈ A.F, Le v T → Le v T' → ∀ a b, a ≠ b → v a = 0 → v b = 0 →
  flip a T ∈ A.F → flip b T ∈ A.F → T' a = T a → T' b = T b → T' = T

theorem linear_sign {α β p1 p2 q1 q2 r1 r2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) (hq1 : 0 < q1) (hq2 : 0 < q2) (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hT : 0 < α + β) (hp : 0 < -(α * p1) + β * p2) (hq : 0 < α * q1 - β * q2) : 0 < α * r1 + β * r2 := by
  have a0 : 0 ≤ α := by
    by_contra h
    push Not at h
    have b0 : 0 < β := by linarith
    have := mul_neg_of_neg_of_pos h hq1
    have := mul_pos b0 hq2
    linarith
  have b0 : 0 ≤ β := by
    by_contra h
    push Not at h
    have a0 : 0 < α := by linarith
    have := mul_pos a0 hp1
    have := mul_neg_of_neg_of_pos h hp2
    linarith
  rcases a0.eq_or_lt with h | h
  · have : 0 < β := by linarith
    have := mul_pos this hr2
    rw [← h]; linarith
  · have := mul_pos h hr1
    have := mul_nonneg b0 hr2.le
    linarith

theorem same_pos {s t : ℝ} (hs : SignType.sign s ≠ 0) (h : SignType.sign t = SignType.sign s) : 0 < t / s := by
  rcases lt_trichotomy s 0 with k | k | k
  · rw [sign_neg k, sign_eq_neg_one_iff] at h; exact div_pos_of_neg_of_neg h k
  · rw [k] at hs; simp at hs
  · rw [sign_pos k, sign_eq_one_iff] at h; exact div_pos h k

theorem opp_neg {s t : ℝ} (hs : SignType.sign s ≠ 0) (h : SignType.sign t = -SignType.sign s) : 0 < -(t / s) := by
  rw [← neg_div]; exact same_pos hs (by rw [Left.sign_neg, h, neg_neg])

theorem sep {n : L → V3} (hn : Good n) : Sep (arr hn) := by
  intro v hv T hT T' hT' hle hle' a b hab va vb fa fb ea eb
  obtain ⟨⟨x, hx, rfl⟩, -⟩ := mem_verts.1 hv
  have nz := (arr hn).F_ne T hT
  have nz' := (arr hn).F_ne T' hT'
  obtain ⟨⟨t, rfl⟩, -⟩ := mem_faces.1 hT
  obtain ⟨⟨r, rfl⟩, -⟩ := mem_faces.1 hT'
  obtain ⟨⟨p, hp⟩, -⟩ := mem_faces.1 fa
  obtain ⟨⟨q, hq⟩, -⟩ := mem_faces.1 fb
  funext i
  by_cases vi : sg n x i = 0
  swap
  · rw [← hle' i vi, ← hle i vi]
  by_cases ia : i = a
  · rw [ia, ea]
  by_cases ib : i = b
  · rw [ib, eb]
  obtain ⟨α, β, e⟩ := in_plane (n := x) hx (u := n a) (v := n i) (w := n b) (by rw [D_comm]; exact sg_zero.1 va)
    (by rw [D_comm]; exact sg_zero.1 vi) (by rw [D_comm]; exact sg_zero.1 vb) (hn.np a b hab)
  have De : ∀ y, D (n i) y = α * D (n a) y + β * D (n b) y := fun y => by rw [e]; simp [D]; ring
  have p1 := opp_neg (nz a) (t := D (n a) p) (by have := congrFun hp a; rw [flip_same] at this; exact this)
  have p2 := same_pos (nz b) (t := D (n b) p) (by have := congrFun hp b; rw [flip_ne hab.symm] at this; exact this)
  have q1 := same_pos (nz a) (t := D (n a) q) (by have := congrFun hq a; rw [flip_ne hab] at this; exact this)
  have q2 := opp_neg (nz b) (t := D (n b) q) (by have := congrFun hq b; rw [flip_same] at this; exact this)
  have r1 := same_pos (nz a) (t := D (n a) r) ea
  have r2 := same_pos (nz b) (t := D (n b) r) eb
  have pi := same_pos (nz i) (t := D (n i) p) (by have := congrFun hp i; rw [flip_ne ia] at this; exact this)
  have qi := same_pos (nz i) (t := D (n i) q) (by have := congrFun hq i; rw [flip_ne ib] at this; exact this)
  have a0 : D (n a) t ≠ 0 := fun h => nz a (sg_zero.2 h)
  have b0 : D (n b) t ≠ 0 := fun h => nz b (sg_zero.2 h)
  have i0 : D (n i) t ≠ 0 := fun h => nz i (sg_zero.2 h)
  have key := linear_sign (α := α * D (n a) t / D (n i) t) (β := β * D (n b) t / D (n i) t) p1 p2 q1 q2 r1 r2
    (by rw [← add_div, ← De, div_self i0]; exact one_pos)
    (by rw [De p] at pi; refine pi.trans_eq ?_; field_simp)
    (by rw [De q] at qi; refine qi.trans_eq ?_; field_simp; ring)
  have ri : 0 < D (n i) r / D (n i) t := by
    rw [De r]; refine key.trans_eq ?_; field_simp
  rcases div_pos_iff.1 ri with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (sign_pos h1).trans (sign_pos h2).symm
  · exact (sign_neg h1).trans (sign_neg h2).symm

/-! ### The pairs (sector, edge) at a vertex -/

section
variable {A : Arr L}

/-- The pairs (face at `v`, side through `v`). -/
def darts (A : Arr L) (v : Sg L) : Finset (Sg L × L) := (A.sec v ×ˢ univ).filter fun d => d.2 ∈ A.sd d.1 ∧ v d.2 = 0

theorem mem_darts {v : Sg L} {d : Sg L × L} : d ∈ darts A v ↔ (d.1 ∈ A.F ∧ Le v d.1) ∧ d.2 ∈ A.sd d.1 ∧ v d.2 = 0 := by
  simp [darts, Arr.mem_sec]

/-- The other sector at the same edge. -/
def sig (d : Sg L × L) : Sg L × L := (flip d.2 d.1, d.2)

/-- The other side of the sector at `v`. -/
noncomputable def oth (A : Arr L) (v : Sg L) (d : Sg L × L) : L := by
  classical exact if h : ∃ b ∈ A.sd d.1, b ≠ d.2 ∧ v b = 0 then h.choose else d.2

noncomputable def tau (A : Arr L) (v : Sg L) (d : Sg L × L) : Sg L × L := (d.1, oth A v d)

theorem oth_spec {v : Sg L} (hv : v ∈ A.V) {d : Sg L × L} (hd : d ∈ darts A v) : oth A v d ∈ A.sd d.1 ∧ oth A v d ≠ d.2 ∧ v (oth A v d) = 0 ∧
    ∀ y ∈ A.sd d.1, v y = 0 → y = d.2 ∨ y = oth A v d := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_darts.1 hd
  obtain ⟨b, b1, b2, b3, b4⟩ := Arr.side_of_corner h1 (Arr.mem_cn.2 ⟨hv, h2⟩) h3 h4
  have ex : ∃ b ∈ A.sd d.1, b ≠ d.2 ∧ v b = 0 := ⟨b, b1, b2, b3⟩
  have e : oth A v d = ex.choose := by unfold oth; exact dite_eq_left ex
  obtain ⟨c1, c2, c3⟩ := ex.choose_spec
  have : ex.choose = b := (b4 _ c1 c3).resolve_left c2
  rw [e]
  exact ⟨c1, c2, c3, fun y h h' => by rw [this]; exact b4 y h h'⟩

theorem sig_inv (v : Sg L) : Inv (darts A v) sig := by
  intro d hd
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_darts.1 hd
  refine ⟨mem_darts.2 ⟨⟨Arr.mem_sd.1 h3, h2.flip h4⟩, Arr.mem_sd_flip h1 _, h4⟩, ?_, fun e => ?_⟩
  · unfold sig; simp only [SeventyTwo.flip_flip]
  · have := congrFun (congrArg Prod.fst e) d.2
    simp only [sig, flip_same] at this
    exact neg_ne (A.F_ne _ h1 _) this

theorem tau_inv {v : Sg L} (hv : v ∈ A.V) : Inv (darts A v) (tau A v) := by
  intro d hd
  obtain ⟨h1, h2, h3, h4⟩ := oth_spec hv hd
  obtain ⟨k1, k3, k4⟩ := mem_darts.1 hd
  have m : tau A v d ∈ darts A v := mem_darts.2 ⟨k1, h1, h3⟩
  obtain ⟨-, -, -, g4⟩ := oth_spec hv m
  refine ⟨m, Prod.ext rfl ?_, fun e => h2 (congrArg Prod.snd e)⟩
  exact ((g4 d.2 k3 k4).resolve_left h2.symm).symm

/-- **The sectors at a vertex are connected.** -/
theorem connected (S : Sep A) {v : Sg L} (hv : v ∈ A.V) : ∀ C ⊆ darts A v, C.Nonempty → (∀ d ∈ C, sig d ∈ C ∧ tau A v d ∈ C) → C = darts A v := by
  intro C hC hn cl
  refine Subset.antisymm hC fun e he => ?_
  obtain ⟨d, hd, mn⟩ := exists_min_image C (fun d => (univ.filter fun i => d.1 i ≠ e.1 i).card) hn
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := mem_darts.1 (hC hd)
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := mem_darts.1 he
  obtain ⟨h1, h2, h3, h4⟩ := oth_spec hv (hC hd)
  have closer : ∀ c ∈ C, c.1 = d.1 → c.1 c.2 = e.1 c.2 := by
    intro c hc ec
    by_contra ne
    have cF := (mem_darts.1 (hC hc)).1.1
    have := mn _ (cl c hc).1
    rw [← ec] at this
    refine absurd this (not_le.2 (card_lt_card ?_))
    rw [ssubset_iff_of_subset]
    · refine ⟨c.2, mem_filter.2 ⟨mem_univ _, ne⟩, fun k => (mem_filter.1 k).2 ?_⟩
      have := (eq_or_neg (A.F_ne _ cF c.2) (A.F_ne _ l1 c.2)).resolve_left ne
      change SeventyTwo.flip c.2 c.1 c.2 = e.1 c.2
      rw [flip_same, this, neg_neg]
    · intro i k
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h : SeventyTwo.flip c.2 c.1 i ≠ e.1 i := (mem_filter.1 k).2
      by_cases ic : i = c.2
      · rw [ic]; exact ne
      · rwa [flip_ne ic] at h
  have eT : e.1 = d.1 := S v hv d.1 k1 e.1 l1 k2 l2 d.2 (oth A v d) h2.symm k4 h3 (Arr.mem_sd.1 k3) (Arr.mem_sd.1 h1) (closer d hd rfl).symm
    (closer _ (cl d hd).2 rfl).symm
  rcases h4 e.2 (eT ▸ l3) l4 with h | h
  · rw [show e = d from Prod.ext eT h]; exact hd
  · rw [show e = tau A v d from Prod.ext eT h]; exact (cl d hd).2

theorem card_darts {v : Sg L} (hv : v ∈ A.V) : (darts A v).card = 4 * (zer v).card := by
  unfold darts
  rw [card_filter, sum_product]
  simp only [← card_filter]
  rw [Finset.sum_const_nat (m := 2) fun T hT => ?_, Arr.card_sec hv]
  · ring
  · rw [Arr.mem_sec] at hT
    rw [← A.sides_at T hT.1 v hv hT.2]; congr 1; ext a; simp [Arr.mem_sd]

end

end SeventyFive
