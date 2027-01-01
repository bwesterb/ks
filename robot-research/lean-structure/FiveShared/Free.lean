import FiveShared.Form
import FiveShared.FreeStatement

/-! # The common bases do not help: `r - t ≥ 5` (057zzbl) -/

open TriangleRules BowTies BalancedCuts
open EvenBases (mult used OnePattern)
open ParityBlocks (Bases)

namespace FiveShared

variable {V : Type} [DecidableEq V] {x : V → E} {A B R F S : Finset V} {T : Finset (Finset V)} {c d : Set V} {v : V}

/-- The one of a colouring in a base. -/
theorem pick (hx : IsRays x) (hT : Bases x T) {t : Finset V} (ht : t ∈ T) (hS : t ⊆ S) (h : IsColouring x S c) : ∃ a ∈ t, a ∈ c ∧ ∀ b ∈ t, b ∈ c → b = a := by
  obtain ⟨p, q, r, B, rfl⟩ := base_of hT ht
  have k : ∀ a ∈ ({p, q, r} : Finset V), a ∈ c → ∀ b ∈ ({p, q, r} : Finset V), b ∈ c → b = a := fun a ha ac b hb bc => by
    by_contra n
    exact BalancedCuts.apart hx h bc ac ((hT _ ht).isClique hb ha n).2
  rcases meet h (hS (by simp)) (hS (by simp)) (hS (by simp)) B with h | h | h
  exacts [⟨p, by simp, h, k p (by simp) h⟩, ⟨q, by simp, h, k q (by simp) h⟩, ⟨r, by simp, h, k r (by simp) h⟩]

theorem orth_in (hT : Bases x T) {t : Finset V} (ht : t ∈ T) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (n : a ≠ b) : Orth x a b := ((hT _ ht).isClique ha hb n).2

/-- The third ray of a base is one exactly if the two others are zero. -/
theorem third_iff (hx : IsRays x) (h : IsColouring x S c) {a b : V} (hv : v ∈ S) (ha : a ∈ S) (hb : b ∈ S) (B : Base x v a b) : v ∈ c ↔ a ∉ c ∧ b ∉ c :=
  ⟨fun k => ⟨fun l => BalancedCuts.apart hx h k l B.1, fun l => BalancedCuts.apart hx h k l B.2.1⟩, fun k => (meet h hv ha hb B).elim id fun l => absurd l (by tauto)⟩

theorem Kept.omitted (K : Kept R T F) (x : V → E) (hx : IsRays x) (hT : Bases x T) (v : V) (vR : v ∈ R) (vF : v ∉ F) : mult T v ≤ 1 ∧ ∃ a ∈ F, ∃ b ∈ F, Base x v a b ∧ {v, a, b} ∈ T := by
  obtain ⟨m, a, ha, b, hb, t⟩ := K.omit' v vR vF
  have va : v ≠ a := fun e => vF (e ▸ ha)
  have vb : v ≠ b := fun e => vF (e ▸ hb)
  have ab : a ≠ b := by
    rintro rfl
    have := (hT _ t).card_eq
    rw [Finset.pair_eq_singleton, Finset.card_pair va] at this
    omega
  exact ⟨m.le, a, ha, b, hb, ⟨orth_in hT t (by simp) (by simp) va, orth_in hT t (by simp) (by simp) vb, orth_in hT t (by simp) (by simp) ab⟩, t⟩

/-- A pair of sides without agreement with `r = t + 4`, such that every smaller pair agrees. -/
structure LeastFree (x : V → E) (A B R : Finset V) (T : Finset (Finset V)) : Prop where
  rays : IsRays x
  fits : Fits A B
  marks : A ∩ B = R
  bases : Bases x T
  sub : ∀ t ∈ T, t ⊆ R
  card : R.card = T.card + 4
  apart : ¬Agree x A B
  left : ∀ v ∈ A, v ∉ B → Agree x (A.erase v) B
  right : ∀ v ∈ B, v ∉ A → Agree x A (B.erase v)
  markLeft : ∀ v ∈ R, mult T v ≤ 1 → Agree x (A.erase v) B
  markRight : ∀ v ∈ R, mult T v ≤ 1 → Agree x A (B.erase v)

namespace LeastFree

theorem symm (h : LeastFree x A B R T) : LeastFree x B A R T := ⟨h.rays, h.fits.symm, by rw [Finset.inter_comm]; exact h.marks, h.bases, h.sub, h.card, fun k => h.apart k.symm, fun v a b => (h.right v a b).symm, fun v a b => (h.left v a b).symm,
  fun v a b => (h.markRight v a b).symm, fun v a b => (h.markLeft v a b).symm⟩

variable (h : LeastFree x A B R T)
include h

theorem inA : R ⊆ A := h.marks ▸ Finset.inter_subset_left
theorem inB : R ⊆ B := h.marks ▸ Finset.inter_subset_right
theorem dis : ∀ W ∈ typ x A R, W ∉ typ x B R := fun W k l => by rw [← h.marks] at k l; exact typ_disj h.apart k l
theorem both (hv : v ∈ A) (n : v ∉ B) : Agree x (A.erase v) (B.erase v) := by rw [Finset.erase_eq_of_notMem n]; exact h.left v hv n

/-- The marks that are kept determine the others. -/
theorem dis_kept (K : Kept R T F) : ∀ W ∈ typ x A F, W ∉ typ x B F := by
  rintro W ⟨-, c, hc, e⟩ ⟨-, d, hd, e'⟩
  have same : ∀ v ∈ F, v ∈ c ↔ v ∈ d := fun v hv => (e v hv).trans (e' v hv).symm
  refine h.apart ⟨c, d, hc, hd, fun v ha hb => ?_⟩
  have vR : v ∈ R := h.marks ▸ Finset.mem_inter.2 ⟨ha, hb⟩
  by_cases vF : v ∈ F
  · exact same v vF
  · obtain ⟨-, a, aF, b, bF, B, -⟩ := K.omitted x h.rays h.bases v vR vF
    rw [third_iff h.rays hc ha (h.inA (K.sub aF)) (h.inA (K.sub bF)) B, third_iff h.rays hd hb (h.inB (K.sub aF)) (h.inB (K.sub bF)) B, same a aF, same b bF]

theorem noBase (I : Inputs) (K : Kept R T F) : ∀ p ∈ F, ∀ q ∈ F, ∀ r ∈ F, ¬Base x p q r :=
  noBase_of I h.rays h.fits.left h.fits.right (K.sub.trans h.inA) (K.sub.trans h.inB) (h.dis_kept K) K.card

/-- **Every projection to four marks** has all properties of 057zzbj, sections 1 to 3. -/
theorem side (I : Inputs) (K : Kept R T F) : Side x A B F := by
  have hx := h.rays
  have out : ∀ v ∈ A, v ∉ R → v ∉ B := fun v ha n hb => n (h.marks ▸ Finset.mem_inter.2 ⟨ha, hb⟩)
  refine side_on I hx h.fits.left h.fits.right (K.sub.trans h.inA) (K.sub.trans h.inB) K.card (h.dis_kept K) (fun v hv n => ?_) (fun m hm => ?_) (fun v hv n => ?_) fun v hv n => ?_
  · by_cases vR : v ∈ R
    · obtain ⟨-, a, aF, b, bF, B, -⟩ := K.omitted x hx h.bases v vR n
      exact ⟨a, h.inA (K.sub aF), b, h.inA (K.sub bF), B⟩
    · exact (covered_of hx h.apart (h.both hv (out v hv vR))).elim (fun k => k.2) fun k => absurd k.1 (out v hv vR)
  · have mR := K.sub hm
    by_cases k : mult T m ≤ 1
    · obtain ⟨n, hn⟩ := unmarked_of hx h.apart (h.inA mR) (h.inB mR) (h.markLeft m mR k)
      rw [h.marks] at hn
      obtain ⟨⟨a, b⟩, o⟩ := mem_nbs.1 hn
      exact ⟨n, mem_nbs.2 ⟨⟨a, fun l => b (K.sub l)⟩, o⟩⟩
    · obtain ⟨t, ht⟩ := Finset.card_pos.1 (by unfold mult at k; omega : 0 < (T.filter fun t => m ∈ t).card)
      obtain ⟨ht, mt⟩ := Finset.mem_filter.1 ht
      obtain ⟨o, ot, oF⟩ : ∃ o ∈ t, o ∉ F := by
        by_contra l
        push Not at l
        obtain ⟨p, q, r, B, rfl⟩ := base_of h.bases ht
        exact h.noBase I K p (l p (by simp)) q (l q (by simp)) r (l r (by simp)) B
      exact ⟨o, mem_nbs.2 ⟨⟨h.inA (h.sub t ht ot), oF⟩, orth_in h.bases ht mt ot fun e => oF (e ▸ hm)⟩⟩
  · by_cases vR : v ∈ R
    · rintro ⟨p, q, l⟩
      obtain ⟨m1, a, aF, b, bF, B, -⟩ := K.omitted x hx h.bases v vR n
      obtain ⟨u, hu⟩ := unmarked_of hx h.apart (h.inA vR) (h.inB vR) (h.markLeft v vR m1)
      rw [h.marks] at hu
      obtain ⟨⟨uA, uR⟩, o⟩ := mem_nbs.1 hu
      have ab := hx.ne_of_orth B.2.2
      have ua : u ≠ a := fun e => uR (e ▸ K.sub aF)
      have ub : u ≠ b := fun e => uR (e ▸ K.sub bF)
      rcases l a (h.inA (K.sub aF)) B.1 with rfl | rfl <;> rcases l b (h.inA (K.sub bF)) B.2.1 with rfl | rfl <;> rcases l u uA o with rfl | rfl <;> contradiction
    · exact degree_side hx h.apart hv (out v hv vR) (h.both hv (out v hv vR))
  · by_cases vR : v ∈ R
    · exact h.markLeft v vR (K.omitted x hx h.bases v vR n).1
    · exact h.left v hv (out v hv vR)

end LeastFree

/-! ### The shapes -/

section
variable (I : Inputs) (h : LeastFree x A B R T)
include I h

theorem LeastFree.a19 : A.card ≤ 19 := h.fits.left.trans (by norm_num)
theorem LeastFree.b19 : B.card ≤ 19 := h.fits.right.trans (by norm_num)

/-- The five marks: the base choices with both free marks zero. -/
theorem five_choice {t : Finset V} (ht : T = {t}) : ∃ i ∈ t, {i} ∈ typ x A R := by
  have tT : t ∈ T := by simp [ht]
  have tc : t.card = 3 := (h.bases t tT).card_eq
  have tR := h.sub t tT
  have c2 : (R \ t).card = 2 := by rw [Finset.card_sdiff_of_subset tR, h.card, ht, Finset.card_singleton, tc]
  obtain ⟨y, z, -, e⟩ := Finset.card_eq_two.1 c2
  have hy := (Finset.mem_sdiff.1 (e.symm ▸ Finset.mem_insert_self y {z} : y ∈ R \ t)).1
  have hz := (Finset.mem_sdiff.1 (e.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z) : z ∈ R \ t)).1
  obtain ⟨c, hc, k1, k2⟩ := two_zero (zero20 I.searches) (zeros20 I.searches) h.rays (h.a19 I) (h.inA hy) (h.inA hz)
  obtain ⟨i, hi, ic, u⟩ := pick h.rays h.bases tT (tR.trans h.inA) hc
  refine ⟨i, hi, single_typ (tR hi) hc ic fun w hw n k => ?_⟩
  by_cases wt : w ∈ t
  · exact n (u w wt k)
  · have := e ▸ Finset.mem_sdiff.2 ⟨hw, wt⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl; exacts [k1 k, k2 k]

/-- An uncovered free mark `y` of the first side allows a second choice. -/
theorem five_second {t : Finset V} (ht : T = {t}) {y : V} (hy : y ∈ R) (yt : y ∉ t) (u : ¬Covered x A y) {i : V} (hi : i ∈ t) : ∃ j ∈ t, j ≠ i ∧ {j} ∈ typ x A R := by
  have tT : t ∈ T := by simp [ht]
  have tc : t.card = 3 := (h.bases t tT).card_eq
  have tR := h.sub t tT
  have c1 : ((R \ t).erase y).card = 1 := by rw [Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hy, yt⟩), Finset.card_sdiff_of_subset tR, h.card, ht, Finset.card_singleton, tc]
  obtain ⟨z, e⟩ := Finset.card_eq_one.1 c1
  have hz := (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase (e.symm ▸ Finset.mem_singleton_self z : z ∈ (R \ t).erase y))).1
  obtain ⟨c, hc, k1, k2⟩ := two_zero (zero20 I.searches) (zeros20 I.searches) h.rays (h.a19 I) (h.inA hz) (h.inA (tR hi))
  obtain ⟨j, hj, jc, uq⟩ := pick h.rays h.bases tT (tR.trans h.inA) hc
  have jy : j ≠ y := fun e => yt (e ▸ hj)
  refine ⟨j, hj, fun e => k2 (e ▸ jc), single_typ (tR hj) (clear h.rays (N := {y}) (fun w hw => (Finset.mem_singleton.1 hw) ▸ u) hc) ⟨jc, by simp [jy]⟩ fun w hw n k => ?_⟩
  by_cases wt : w ∈ t
  · exact n (uq w wt k.1)
  · by_cases wy : w = y
    · exact k.2 (by simp [wy])
    · have := e ▸ Finset.mem_erase.2 ⟨wy, Finset.mem_sdiff.2 ⟨hw, wt⟩⟩
      rw [Finset.mem_singleton] at this
      exact k1 (this ▸ k.1)
end

theorem shapeFive (I : Inputs) (h : LeastFree x A B R T) {t : Finset V} (ht : T = {t}) : ShapeFive x A B R T ∨ ShapeFive x B A R T := by
  have tT : t ∈ T := by simp [ht]
  have tc : t.card = 3 := (h.bases t tT).card_eq
  have tR := h.sub t tT
  have main : ∀ {A B : Finset V}, LeastFree x A B R T → (∃ i ∈ t, ∀ j ∈ t, {j} ∈ typ x A R ↔ j = i) → ShapeFive x A B R T := by
    rintro A B h ⟨i, hi, u⟩
    refine ⟨t, ht, ⟨i, hi, u⟩, fun y hy yt => ?_, ?_⟩
    · by_contra n
      obtain ⟨j, hj, ji, tj⟩ := five_second I h ht hy yt n hi
      exact ji ((u j hj).1 tj)
    · by_contra k
      obtain ⟨y, hy, z, hz, yz⟩ := Finset.one_lt_card.1 (not_le.1 k)
      obtain ⟨yR, yu⟩ := mem_bare.1 hy
      obtain ⟨zR, zu⟩ := mem_bare.1 hz
      have cov : ∀ w ∈ t, Covered x B w := fun w hw => by
        obtain ⟨a, b, T', e⟩ := base_at h.bases tT hw
        exact ⟨a, h.inB (tR (by rw [e]; simp)), b, h.inB (tR (by rw [e]; simp)), T'⟩
      have yt : y ∉ t := fun k => yu (cov y k)
      have zt : z ∉ t := fun k => zu (cov z k)
      have e : ({y, z} : Finset V) = R \ t := Finset.eq_of_subset_of_card_le (by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl; exacts [Finset.mem_sdiff.2 ⟨yR, yt⟩, Finset.mem_sdiff.2 ⟨zR, zt⟩])
        (by rw [Finset.card_sdiff_of_subset tR, h.card, ht, Finset.card_singleton, tc, Finset.card_pair yz])
      obtain ⟨d, hd, id⟩ := one (zero20 I.searches) h.rays (h.b19 I) (h.inB (tR hi))
      refine h.dis {i} ((u i hi).2 rfl) (single_typ (tR hi) (clear h.rays (N := {y, z}) (fun w hw => ?_) hd) ⟨id, ?_⟩ fun w hw n k => ?_)
      · rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      · intro k; rw [e] at k; exact (Finset.mem_sdiff.1 k).2 hi
      · by_cases wt : w ∈ t
        · exact BalancedCuts.apart h.rays hd k.1 id (orth_in h.bases tT wt hi n)
        · exact k.2 (by rw [e]; exact Finset.mem_sdiff.2 ⟨hw, wt⟩)
  by_cases k : ∃ i ∈ t, ∀ j ∈ t, {j} ∈ typ x A R ↔ j = i
  · exact Or.inl (main h k)
  · refine Or.inr (main h.symm ?_)
    obtain ⟨b, hb, tb⟩ := five_choice I h.symm ht
    obtain ⟨a, ha, ta⟩ := five_choice I h ht
    obtain ⟨a', ha', aa, ta'⟩ : ∃ a' ∈ t, a' ≠ a ∧ {a'} ∈ typ x A R := by
      by_contra l
      push Not at l
      exact k ⟨a, ha, fun j hj => ⟨fun q => by_contra fun n => l j hj n q, fun q => q ▸ ta⟩⟩
    have ba : b ≠ a := fun e => h.dis _ ta (e ▸ tb)
    have ba' : b ≠ a' := fun e => h.dis _ ta' (e ▸ tb)
    have e : ({a, a', b} : Finset V) = t := Finset.eq_of_subset_of_card_le (by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> assumption) (by
      rw [tc, Finset.card_eq_three.2 ⟨a, a', b, aa.symm, ba.symm, ba'.symm, rfl⟩])
    refine ⟨b, hb, fun j hj => ⟨fun q => ?_, fun q => q ▸ tb⟩⟩
    rw [← e] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    exacts [absurd q (h.dis _ ta), absurd q (h.dis _ ta'), rfl]

theorem shapeMeet (I : Inputs) (h : LeastFree x A B R T) {t s : Finset V} (ts : t ≠ s) (hT : T = {t, s}) {u : V} (ut : u ∈ t) (us : u ∈ s) : ShapeMeet x A B R T ∨ ShapeMeet x B A R T := by
  have hx := h.rays
  have tT : t ∈ T := by simp [hT]
  have sT : s ∈ T := by simp [hT]
  have tR := h.sub t tT
  have sR := h.sub s sT
  have int : t ∩ s = {u} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_inter.2 ⟨ut, us⟩, fun w hw => ?_⟩
    obtain ⟨wt, ws⟩ := Finset.mem_inter.1 hw
    by_contra n
    exact ts (base_eq hx h.bases tT sT n wt ut ws us)
  have c5 : (t ∪ s).card = 5 := by
    have := Finset.card_union_add_card_inter t s
    rw [int, Finset.card_singleton, (h.bases t tT).card_eq, (h.bases s sT).card_eq] at this; omega
  have sub : t ∪ s ⊆ R := Finset.union_subset tR sR
  obtain ⟨y, e⟩ := Finset.card_eq_one.1 (by rw [Finset.card_sdiff_of_subset sub, h.card, hT, Finset.card_pair ts, c5] : (R \ (t ∪ s)).card = 1)
  obtain ⟨yR, yn⟩ := Finset.mem_sdiff.1 (e.symm ▸ Finset.mem_singleton_self y)
  have other : ∀ w ∈ R, w ≠ y → w ∈ t ∪ s := fun w hw n => by
    by_contra k
    exact n (Finset.mem_singleton.1 (e ▸ Finset.mem_sdiff.2 ⟨hw, k⟩))
  have eR : R = insert y (t ∪ s) := by
    ext w; rw [Finset.mem_insert]
    exact ⟨fun hw => or_iff_not_imp_left.2 (other w hw), fun hw => hw.elim (fun k => k ▸ yR) fun k => sub k⟩
  have uR := tR ut
  have uy : u ≠ y := fun k => yn (k ▸ Finset.mem_union_left _ ut)
  have near : ∀ w ∈ t ∪ s, w ≠ u → Orth x w u := fun w hw n => by
    rcases Finset.mem_union.1 hw with k | k
    exacts [orth_in h.bases tT k ut n, orth_in h.bases sT k us n]
  have w0 : ∀ {S : Finset V} {c}, IsColouring x S c → u ∈ c → y ∉ c → {u} ∈ typ x S R := fun hc uc yc => single_typ uR hc uc fun w hw n k => by
    by_cases wy : w = y
    · exact yc (wy ▸ k)
    · exact BalancedCuts.apart hx hc k uc (near w (other w hw wy) n)
  have w1 : ∀ {S : Finset V} {c}, IsColouring x S c → u ∈ c → y ∈ c → {u, y} ∈ typ x S R := fun hc uc yc => mem_typ (by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption) hc fun w hw => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun k => ?_, fun k => by rcases k with rfl | rfl <;> assumption⟩
    by_contra n
    push Not at n
    exact BalancedCuts.apart hx hc k uc (near w (other w hw n.2) n.1)
  have main : ∀ {A B : Finset V}, LeastFree x A B R T → {u, y} ∈ typ x A R → {u} ∉ typ x A R → {u, y} ∉ typ x B R → ShapeMeet x A B R T := fun {A B} h k1 k2 k3 => by
    obtain ⟨c, hc, uc⟩ := one (zero20 I.searches) hx (h.a19 I) (h.inA uR)
    have force : ∀ c, IsColouring x A c → u ∈ c → y ∈ c := fun c hc uc => by by_contra n; exact k2 (w0 hc uc n)
    refine ⟨t, s, u, y, ts, hT, int, yn, eR, force, fun d hd ud yd => k3 (w1 hd ud yd), ?_, fun o => BalancedCuts.apart hx hc uc (force c hc uc) o⟩
    by_contra n
    have := force _ (clear hx (N := {y}) (fun w hw => (Finset.mem_singleton.1 hw) ▸ n) hc) ⟨uc, by simp [uy]⟩
    exact this.2 (by simp)
  obtain ⟨c, hc, uc⟩ := one (zero20 I.searches) hx (h.a19 I) (h.inA uR)
  obtain ⟨d, hd, ud⟩ := one (zero20 I.searches) hx (h.b19 I) (h.inB uR)
  by_cases yc : y ∈ c
  · have a1 := w1 hc uc yc
    have b1 := h.dis _ a1
    have yd : y ∉ d := fun k => b1 (w1 hd ud k)
    exact Or.inl (main h a1 (fun k => h.dis _ k (w0 hd ud yd)) b1)
  · have a0 := w0 hc uc yc
    have yd : y ∈ d := by by_contra k; exact h.dis _ a0 (w0 hd ud k)
    have b1 := w1 hd ud yd
    exact Or.inr (main h.symm b1 (h.dis _ a0) fun k => h.dis _ k b1)

/-- At most nine words on both sides together, so at most four on one. -/
theorem four_words (h : LeastFree x A B R T) {t s : Finset V} (tc : t.card = 3) (sc : s.card = 3) (f : V × V → Finset V)
    (k : ∀ S : Finset V, R ⊆ S → ∀ W ∈ typ x S R, ∃ a ∈ t, ∃ b ∈ s, W = f (a, b)) : (typ x A R).ncard ≤ 4 ∨ (typ x B R).ncard ≤ 4 := by
  have inc : ∀ S : Finset V, R ⊆ S → typ x S R ⊆ ((t ×ˢ s).image f : Finset (Finset V)) := fun S hS W hW => by
    obtain ⟨a, ha, b, hb, rfl⟩ := k S hS W hW
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem f (Finset.mem_product.2 ⟨ha, hb⟩))
  have c9 : ((t ×ˢ s).image f).card ≤ 9 := Finset.card_image_le.trans (by rw [Finset.card_product, tc, sc])
  have fa := (Finset.finite_toSet _).subset (inc A h.inA)
  have fb := (Finset.finite_toSet _).subset (inc B h.inB)
  have := Set.ncard_union_eq (Set.disjoint_left.2 h.dis) fa fb
  have := Set.ncard_le_ncard (Set.union_subset (inc A h.inA) (inc B h.inB)) (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at this
  omega

theorem shapeApart (h : LeastFree x A B R T) {t s : Finset V} (ts : t ≠ s) (hT : T = {t, s}) (dj : Disjoint t s) : ShapeApart x A R T ∨ ShapeApart x B R T := by
  have hx := h.rays
  have tT : t ∈ T := by simp [hT]
  have sT : s ∈ T := by simp [hT]
  have tc := (h.bases t tT).card_eq
  have sc := (h.bases s sT).card_eq
  have eR : t ∪ s = R := Finset.eq_of_subset_of_card_le (Finset.union_subset (h.sub t tT) (h.sub s sT)) (by rw [Finset.card_union_of_disjoint dj, h.card, hT, Finset.card_pair ts, tc, sc])
  refine (four_words h tc sc (fun p => {p.1, p.2}) fun S hS W ⟨hW, c, hc, e⟩ => ?_).imp (fun k => ⟨t, s, ts, hT, dj, eR.symm, k⟩) fun k => ⟨t, s, ts, hT, dj, eR.symm, k⟩
  obtain ⟨a, ha, ac, ua⟩ := pick hx h.bases tT ((h.sub t tT).trans hS) hc
  obtain ⟨b, hb, bc, ub⟩ := pick hx h.bases sT ((h.sub s sT).trans hS) hc
  refine ⟨a, ha, b, hb, Finset.ext fun w => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw
    have wc := (e w (hW hw)).2 hw
    rcases Finset.mem_union.1 (eR.symm ▸ hW hw) with k | k
    exacts [Or.inl (ua w k wc), Or.inr (ub w k wc)]
  · rintro (rfl | rfl)
    exacts [(e w (h.sub t tT ha)).1 ac, (e w (h.sub s sT hb)).1 bc]

/-- The path: the base `m` meets the disjoint bases `t`, `s` in `i` and `p`. -/
theorem shapePath (h : LeastFree x A B R T) {t s m : Finset V} (ts : t ≠ s) (tm : t ≠ m) (sm : s ≠ m) (hT : T = {t, s, m}) (dj : Disjoint t s) {i p : V} (it : i ∈ t) (im : i ∈ m) (ps : p ∈ s) (pm : p ∈ m) :
    ShapePath x A R T ∨ ShapePath x B R T := by
  have hx := h.rays
  have tT : t ∈ T := by simp [hT]
  have sT : s ∈ T := by simp [hT]
  have mT : m ∈ T := by simp [hT]
  have tc := (h.bases t tT).card_eq
  have sc := (h.bases s sT).card_eq
  have ip : i ≠ p := fun e => Finset.disjoint_left.1 dj it (e ▸ ps)
  obtain ⟨w, hw, wi, wp, em⟩ : ∃ w ∈ m, w ≠ i ∧ w ≠ p ∧ m = {i, p, w} := by
    obtain ⟨b, c, B', e⟩ := base_at h.bases mT im
    have b1 := hx.ne_of_orth B'.1
    have b2 := hx.ne_of_orth B'.2.1
    have b3 := hx.ne_of_orth B'.2.2
    rw [e] at pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with rfl | rfl | rfl
    · exact absurd rfl ip
    · exact ⟨c, by rw [e]; simp, b2.symm, b3.symm, e⟩
    · exact ⟨b, by rw [e]; simp, b1.symm, b3, by rw [e, Finset.pair_comm]⟩
  have B0 : Base x w i p := ⟨orth_in h.bases mT hw im wi, orth_in h.bases mT hw pm wp, orth_in h.bases mT im pm ip⟩
  have wt : w ∉ t := fun k => tm (base_eq hx h.bases tT mT wi k it hw im)
  have ws : w ∉ s := fun k => sm (base_eq hx h.bases sT mT wp k ps hw pm)
  have wn : w ∉ t ∪ s := fun k => (Finset.mem_union.1 k).elim wt ws
  have eR : insert w (t ∪ s) = R := Finset.eq_of_subset_of_card_le (Finset.insert_subset (h.sub m mT hw) (Finset.union_subset (h.sub t tT) (h.sub s sT))) (by
    rw [Finset.card_insert_of_notMem wn, Finset.card_union_of_disjoint dj, h.card, hT, Finset.card_eq_three.2 ⟨t, s, m, ts, tm, sm, rfl⟩, tc, sc])
  refine (four_words h tc sc (fun q => if q.1 = i ∨ q.2 = p then {q.1, q.2} else {q.1, q.2, w}) fun S hS W ⟨hW, c, hc, e⟩ => ?_).imp (fun k => ⟨t, s, m, i, p, w, hT, dj, it, ps, em, wn, eR.symm, k⟩)
    fun k => ⟨t, s, m, i, p, w, hT, dj, it, ps, em, wn, eR.symm, k⟩
  obtain ⟨a, ha, ac, ua⟩ := pick hx h.bases tT ((h.sub t tT).trans hS) hc
  obtain ⟨b, hb, bc, ub⟩ := pick hx h.bases sT ((h.sub s sT).trans hS) hc
  have aW := (e a (h.sub t tT ha)).1 ac
  have bW := (e b (h.sub s sT hb)).1 bc
  have ww : w ∈ W ↔ ¬(a = i ∨ b = p) := by
    rw [← e w (h.sub m mT hw), third_iff hx hc (hS (h.sub m mT hw)) (hS (h.sub m mT im)) (hS (h.sub m mT pm)) B0, not_or]
    refine and_congr (not_congr ⟨fun k => (ua i it k).symm, fun k => k ▸ ac⟩) (not_congr ⟨fun k => (ub p ps k).symm, fun k => k ▸ bc⟩)
  have all : ∀ v ∈ W, v = a ∨ v = b ∨ v = w := fun v hv => by
    have vc := (e v (hW hv)).2 hv
    have := eR.symm ▸ hW hv
    rw [Finset.mem_insert, Finset.mem_union] at this
    rcases this with k | k | k
    exacts [Or.inr (Or.inr k), Or.inl (ua v k vc), Or.inr (Or.inl (ub v k vc))]
  refine ⟨a, ha, b, hb, Finset.ext fun v => ?_⟩
  by_cases k : a = i ∨ b = p
  · simp only [if_pos k, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hv => ?_, fun hv => by rcases hv with rfl | rfl <;> assumption⟩
    rcases all v hv with l | l | rfl
    exacts [Or.inl l, Or.inr l, absurd k (ww.1 hv)]
  · simp only [if_neg k, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨all v, fun hv => by rcases hv with rfl | rfl | rfl; exacts [aW, bW, ww.2 k]⟩

/-- Three bases with one common ray: this ray is one on both sides. -/
theorem no_star (I : Inputs) (h : LeastFree x A B R T) {u : V} (uR : u ∈ R) (k : ∀ v ∈ R, v ≠ u → Orth x v u) : False := by
  obtain ⟨c, hc, uc⟩ := one (zero20 I.searches) h.rays (h.a19 I) (h.inA uR)
  obtain ⟨d, hd, ud⟩ := one (zero20 I.searches) h.rays (h.b19 I) (h.inB uR)
  exact h.dis _ (single_typ uR hc uc fun v hv n l => BalancedCuts.apart h.rays hc l uc (k v hv n)) (single_typ uR hd ud fun v hv n l => BalancedCuts.apart h.rays hd l ud (k v hv n))

theorem shapeThree (I : Inputs) (h : LeastFree x A B R T) (c3 : T.card = 3) : ShapePath x A R T ∨ ShapePath x B R T := by
  have hx := h.rays
  obtain ⟨a, b, c, ab, ac, bc, hT⟩ := Finset.card_eq_three.1 c3
  have aT : a ∈ T := by simp [hT]
  have bT : b ∈ T := by simp [hT]
  have cT : c ∈ T := by simp [hT]
  have R7 : R.card = 7 := by rw [h.card, c3]
  have ca := (h.bases a aT).card_eq
  have cb := (h.bases b bT).card_eq
  have cc := (h.bases c cT).card_eq
  have i1 : ∀ {s t : Finset V}, s ∈ T → t ∈ T → s ≠ t → (s ∩ t).card ≤ 1 := fun {s t} hs ht n => Finset.card_le_one.2 fun u hu v hv => by
    by_contra uv
    exact n (base_eq hx h.bases hs ht uv (Finset.mem_inter.1 hu).1 (Finset.mem_inter.1 hv).1 (Finset.mem_inter.1 hu).2 (Finset.mem_inter.1 hv).2)
  have jab := i1 aT bT ab
  have jac := i1 aT cT ac
  have jbc := i1 bT cT bc
  have u1 := Finset.card_union_add_card_inter a b
  have u2 := Finset.card_union_add_card_inter (a ∪ b) c
  have sub : a ∪ b ∪ c ⊆ R := Finset.union_subset (Finset.union_subset (h.sub a aT) (h.sub b bT)) (h.sub c cT)
  have le := Finset.card_le_card sub
  have split : ((a ∪ b) ∩ c).card + (a ∩ b ∩ c).card = (a ∩ c).card + (b ∩ c).card := by
    rw [Finset.union_inter_distrib_right, Finset.inter_inter_distrib_right]; exact Finset.card_union_add_card_inter _ _
  by_cases star : (a ∩ b ∩ c).Nonempty
  · exfalso
    obtain ⟨u, hu⟩ := star
    obtain ⟨hab, uc⟩ := Finset.mem_inter.1 hu
    obtain ⟨ua, ub⟩ := Finset.mem_inter.1 hab
    have pos := Finset.card_pos.2 ⟨u, hu⟩
    have eR : a ∪ b ∪ c = R := Finset.eq_of_subset_of_card_le sub (by omega)
    refine no_star I h (h.sub a aT ua) fun v hv n => ?_
    rw [← eR, Finset.mem_union, Finset.mem_union] at hv
    rcases hv with (k | k) | k
    exacts [orth_in h.bases aT k ua n, orth_in h.bases bT k ub n, orth_in h.bases cT k uc n]
  · have e0 : (a ∩ b ∩ c).card = 0 := by rw [Finset.card_eq_zero]; exact Finset.not_nonempty_iff_eq_empty.1 star
    -- not all three pairs meet
    have tri : ¬((a ∩ b).Nonempty ∧ (a ∩ c).Nonempty ∧ (b ∩ c).Nonempty) := by
      rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩
      obtain ⟨ua, ub⟩ := Finset.mem_inter.1 hu
      obtain ⟨va, vc⟩ := Finset.mem_inter.1 hv
      obtain ⟨wb, wc⟩ := Finset.mem_inter.1 hw
      have uv : u ≠ v := fun e => star ⟨u, Finset.mem_inter.2 ⟨hu, e ▸ vc⟩⟩
      have uw : u ≠ w := fun e => star ⟨u, Finset.mem_inter.2 ⟨hu, e ▸ wc⟩⟩
      have vw : v ≠ w := fun e => star ⟨v, Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨va, e ▸ wb⟩, vc⟩⟩
      have o1 := orth_in h.bases aT ua va uv
      have o2 := orth_in h.bases bT ub wb uw
      have o3 := orth_in h.bases cT vc wc vw
      -- the third ray of `a` is at right angles to `u` and `v`, like `w`
      obtain ⟨p, q, B', e⟩ := base_at h.bases aT ua
      have : w ∈ a := by
        rw [e] at va
        simp only [Finset.mem_insert, Finset.mem_singleton] at va
        rcases va with k | k | k
        · exact absurd k.symm uv
        · subst k
          have := normal_unique hx uv (orth_symm o2) (orth_symm o3) (orth_symm B'.2.1) (orth_symm B'.2.2)
          rw [this, e]; simp
        · subst k
          have := normal_unique hx uv (orth_symm o2) (orth_symm o3) (orth_symm B'.1) B'.2.2
          rw [this, e]; simp
      exact star ⟨w, by simp [this, wb, wc]⟩
    have dj : ∀ {s t : Finset V}, ¬(s ∩ t).Nonempty → Disjoint s t := fun k => Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 k)
    have ne : ∀ {s t : Finset V}, (s ∩ t).card ≠ 0 → (s ∩ t).Nonempty := fun k => Finset.card_pos.1 (Nat.pos_of_ne_zero k)
    have z : ∀ {s t : Finset V}, ¬(s ∩ t).Nonempty → (s ∩ t).card = 0 := fun k => by rw [Finset.card_eq_zero]; exact Finset.not_nonempty_iff_eq_empty.1 k
    by_cases h1 : (a ∩ b).Nonempty
    · by_cases h2 : (a ∩ c).Nonempty
      · -- `a` in the middle
        have h3 : ¬(b ∩ c).Nonempty := fun k => tri ⟨h1, h2, k⟩
        obtain ⟨i, hi⟩ := h1
        obtain ⟨p, hp⟩ := h2
        exact shapePath h bc ab.symm ac.symm (by rw [hT]; ext; simp; tauto) (dj h3) (Finset.mem_inter.1 hi).2 (Finset.mem_inter.1 hi).1 (Finset.mem_inter.1 hp).2 (Finset.mem_inter.1 hp).1
      · have := z h2
        obtain ⟨p, hp⟩ := ne (by omega : (b ∩ c).card ≠ 0)
        obtain ⟨i, hi⟩ := h1
        exact shapePath h ac ab bc.symm (by rw [hT]; ext; simp; tauto) (dj h2) (Finset.mem_inter.1 hi).1 (Finset.mem_inter.1 hi).2 (Finset.mem_inter.1 hp).2 (Finset.mem_inter.1 hp).1
    · have := z h1
      obtain ⟨i, hi⟩ := ne (by omega : (a ∩ c).card ≠ 0)
      obtain ⟨p, hp⟩ := ne (by omega : (b ∩ c).card ≠ 0)
      exact shapePath h ab ac bc hT (dj h1) (Finset.mem_inter.1 hi).1 (Finset.mem_inter.1 hi).2 (Finset.mem_inter.1 hp).1 (Finset.mem_inter.1 hp).2

/-- **Sections 1 to 4 by hand**: a least pair is in the list of the programs, in one of the two orders. -/
theorem freeListed (I : Inputs) (one : OnePattern) (h : LeastFree x A B R T) (ne : T.Nonempty) : FreeListed x A B R T ∨ FreeListed x B A R T := by
  have r18 : R.card ≤ 18 := (Finset.card_le_card h.inA).trans h.fits.left
  have bound := twice_le one h.rays h.bases h.sub ne h.card.le (by omega)
  have pos := Finset.card_pos.2 ne
  have mk : ∀ {A B : Finset V}, LeastFree x A B R T → Shape x A B R T → FreeListed x A B R T := fun {A B} h s => by
    have out : ∀ v ∈ A ∪ B, v ∉ R → v ∈ A ∧ v ∉ B ∨ v ∈ B ∧ v ∉ A := fun v hv n => by
      have : ¬(v ∈ A ∧ v ∈ B) := fun k => n (h.marks ▸ Finset.mem_inter.2 k)
      have := Finset.mem_union.1 hv
      tauto
    refine ⟨h.rays, h.fits, h.marks, h.bases, h.sub, h.card, h.apart, fun v hv n => ?_, fun m hm k => ⟨?_, ?_⟩, fun F K => ⟨h.side I K, h.symm.side I K, ?_, h.noBase I K⟩, s⟩
    · rcases out v hv n with ⟨a, b⟩ | ⟨a, b⟩
      · exact degree_of h.rays h.apart (h.both a b)
      · rintro ⟨p, q, k⟩
        exact degree_of h.rays h.symm.apart (h.symm.both a b) ⟨p, q, fun w hw => k w hw.symm⟩
    · have := unmarked_of h.rays h.apart (h.inA hm) (h.inB hm) (h.markLeft m hm k)
      rwa [h.marks] at this
    · have := unmarked_of h.rays h.symm.apart (h.inB hm) (h.inA hm) (h.symm.markLeft m hm k)
      rwa [h.symm.marks] at this
    · exact noPlane_of I h.rays h.fits.left h.fits.right (K.sub.trans h.inA) (K.sub.trans h.inB) (h.dis_kept K)
  have c := h.card
  have cases : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
  rcases cases with c1 | c2 | c3
  · obtain ⟨t, ht⟩ := Finset.card_eq_one.1 c1
    exact (shapeFive I h ht).imp (fun s => mk h (Or.inl s)) fun s => mk h.symm (Or.inl s)
  · obtain ⟨t, s, ts, hT⟩ := Finset.card_eq_two.1 c2
    by_cases k : (t ∩ s).Nonempty
    · obtain ⟨u, hu⟩ := k
      exact (shapeMeet I h ts hT (Finset.mem_inter.1 hu).1 (Finset.mem_inter.1 hu).2).imp (fun s => mk h (Or.inr (Or.inl s))) fun s => mk h.symm (Or.inr (Or.inl s))
    · exact (shapeApart h ts hT (Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 k))).imp (fun s => mk h (Or.inr (Or.inr (Or.inl s)))) fun s => mk h.symm (Or.inr (Or.inr (Or.inl s)))
  · exact (shapeThree I h c3).imp (fun s => mk h (Or.inr (Or.inr (Or.inr s)))) fun s => mk h.symm (Or.inr (Or.inr (Or.inr s)))

/-! ### The theorem -/

/-- **057zzbl**: at most four more common rays than bases among them: the sides agree. -/
theorem freeMarks (I : Inputs) (one : OnePattern) (S : FreeSearch) : FreeMarks := by
  intro V _ x A B T hx f hT sub n
  induction hn : A.card + B.card using Nat.strong_induction_on generalizing A B T with
  | _ N ih =>
    by_contra h
    by_cases r4 : (A ∩ B).card ≤ 4
    · exact h (atMostFour I x A B hx f r4)
    -- as many bases as needed
    obtain ⟨T', T1, T2⟩ := Finset.exists_subset_card_eq (by omega : (A ∩ B).card - 4 ≤ T.card)
    have hT' : Bases x T' := fun t ht => hT t (T1 ht)
    have sub' : ∀ t ∈ T', t ⊆ A ∩ B := fun t ht => sub t (T1 ht)
    have ea := fun v => Finset.erase_subset v A
    have eb := fun v => Finset.erase_subset v B
    have drop : ∀ v, mult T' v ≤ 1 → T'.card ≤ (T'.filter fun t => v ∉ t).card + 1 := fun v k => by
      have := Finset.card_filter_add_card_filter_not (s := T') (fun t => v ∈ t)
      unfold mult at k; omega
    have mark : ∀ v ∈ A ∩ B, mult T' v ≤ 1 → ∀ A' B' : Finset V, A' ⊆ A → B' ⊆ B → A' ∩ B' = (A ∩ B).erase v → A'.card + B'.card < N → Agree x A' B' := fun v hv k A' B' ha hb e l =>
      ih _ l A' B' (T'.filter fun t => v ∉ t) (f.mono ha hb) (fun t ht => hT' t (Finset.mem_filter.1 ht).1) (fun t ht w hw => by
        rw [e, Finset.mem_erase]
        exact ⟨fun q => (Finset.mem_filter.1 ht).2 (q ▸ hw), sub' t (Finset.mem_filter.1 ht).1 hw⟩) (by
        have := drop v k
        rw [e, Finset.card_erase_of_mem hv]; omega) rfl
    have least : LeastFree x A B (A ∩ B) T' := by
      refine ⟨hx, f, rfl, hT', sub', by omega, h, fun v hv q => ?_, fun v hv q => ?_, fun v hv k => ?_, fun v hv k => ?_⟩
      · have e : A.erase v ∩ B = A ∩ B := by rw [Finset.erase_inter, Finset.erase_eq_of_notMem fun k => q (Finset.mem_inter.1 k).2]
        have := Finset.card_erase_lt_of_mem hv
        exact ih _ (by omega) (A.erase v) B T (f.mono (ea v) subset_rfl) hT (by rwa [e]) (by rwa [e]) rfl
      · have e : A ∩ B.erase v = A ∩ B := by rw [Finset.inter_erase, Finset.erase_eq_of_notMem fun k => q (Finset.mem_inter.1 k).1]
        have := Finset.card_erase_lt_of_mem hv
        exact ih _ (by omega) A (B.erase v) T (f.mono subset_rfl (eb v)) hT (by rwa [e]) (by rwa [e]) rfl
      · have := Finset.card_erase_lt_of_mem (Finset.mem_inter.1 hv).1
        exact mark v hv k _ _ (ea v) subset_rfl (Finset.erase_inter _ _ _) (by omega)
      · have := Finset.card_erase_lt_of_mem (Finset.mem_inter.1 hv).2
        exact mark v hv k _ _ subset_rfl (eb v) (Finset.inter_erase _ _ _) (by omega)
    exact (freeListed I one least (Finset.card_pos.1 (by omega))).elim (S x A B _ T') (S x B A _ T')

/-- **The separator, with the common bases.** -/
theorem freeSeparator (I : Inputs) (one : OnePattern) (S : FreeSearch) : FreeSeparator := by
  intro V _ _ x A B T h n hA hB hU ho hT sub
  have hx : IsRays x := ⟨h.ne_zero, h.not_parallel⟩
  have u : A ∪ B = Finset.univ := Finset.eq_univ_iff_forall.2 fun v => Finset.mem_union.2 (hU v)
  have cu : (A ∪ B).card = Fintype.card V := by rw [u, Finset.card_univ]
  have five : T.card + 5 ≤ (A ∩ B).card := by
    by_contra k
    exact not_agree h hU ho (freeMarks I one S x A B T hx ⟨hA, hB, by omega⟩ hT sub (by omega))
  have := Finset.card_union_add_card_inter A B
  exact ⟨five, fun e => by omega, fun e => by omega⟩

end FiveShared
