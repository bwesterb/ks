import FiveMoreRays.State

/-! # One more ray -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace FiveMoreRays.Machine

variable {Y : Type} {y : Y → E} {S : Sy} {l : ℕ → Y} {H : Geo S y l} {p p' : ℕ → Y}

lemma PsOK.congr {m : ℕ} {L : List Pt} (hL : PsOK S H p m L) (e : ∀ i < S.n + m, p' i = p i) : PsOK S H p' m L := by
  induction m generalizing L with
  | zero => exact hL
  | succ m ih =>
    obtain ⟨q, L', rfl, e1, e2, e3, e4, h'⟩ := hL
    refine ⟨q, L', rfl, e1, by rw [e _ (by omega)]; exact e2, ?_, e4, ih h' fun i hi => e i (by omega)⟩
    intro j hj o
    rw [e _ (by omega), e j (by omega)] at o
    exact e3 j hj o

lemma EnOK.mono {k k' : ℕ} {e : En} {r : Y} (h : EnOK H p k e r) (hk : k ≤ k') (hp : ∀ i < k, p' i = p i) : EnOK H p' k' e r where
  co := h.co
  m := h.m
  mlt := h.mlt
  ik := h.ik.trans_le hk
  jk := h.jk.trans_le hk
  oi := by rw [hp _ h.ik]; exact h.oi
  oj := by rw [hp _ h.jk]; exact h.oj
  ne := by rw [hp _ h.ik, hp _ h.jk]; exact h.ne

/-- An entry describes only one ray. -/
lemma EnOK.unique {k : ℕ} {e : En} {r s : Y} (h : EnOK H p k e r) (h' : EnOK H p k e s) : r = s :=
  FiveMoreRays.perp_eq H.hy h.ne h.oi h.oj h'.oi h'.oj

lemma tb_1 (t : ℕ) : Nat.testBit 1 t = decide (t = 0) := by
  have := Nat.testBit_two_pow (n := 0) (m := t)
  rw [pow_zero] at this; rw [this]; exact decide_eq_decide.2 eq_comm

/-- The world `w` is a colouring of the rays `p 0, ..., p (k-1)`. -/
def Good (S : Sy) (y : Y → E) (p : ℕ → Y) (k w : ℕ) : Prop :=
  (∀ i < k, ∀ j < k, vl S w i = true → vl S w j = true → ¬Orth y (p i) (p j)) ∧
    ∀ i < k, ∀ j < k, ∀ t < k, Orth y (p i) (p j) → Orth y (p i) (p t) → Orth y (p j) (p t) →
      vl S w i = true ∨ vl S w j = true ∨ vl S w t = true

/-- **The state `T` describes the rays `p 0, ..., p (n+m-1)`.** -/
structure Inv (H : Geo S y l) (p : ℕ → Y) (T : St) (m : ℕ) : Prop where
  k : T.k = S.n + m
  m5 : m ≤ 5
  base : ∀ i < S.n, p i = l i
  inj : ∀ i < S.n + m, ∀ j < S.n + m, p i = p j → i = j
  ps : PsOK S H p m T.ps
  ad : ∀ i, S.n ≤ i → i < S.n + m → ∀ j < S.n + m, Orth y (p i) (p j) → (row T.ad i).testBit j = true
  tr : ∀ i j, j < 32 → T.tr.testBit (32 * i + j) = true → i < S.n + m ∧ j < S.n + m ∧ Orth y (p i) (p j)
  cov : ∀ i < S.n + m, ∀ a < S.n + m, ∀ b < S.n + m, S.n ≤ i → Orth y (p i) (p a) → Orth y (p i) (p b) → Orth y (p a) (p b) →
    T.cov.testBit i = true
  g : ∀ w, T.g.testBit w = true → w < S.nc * 2 ^ m ∧ Good S y p (S.n + m) w

/-- The list `L` holds every ray that completes a right angle of the first `k` rays. -/
def Comp (H : Geo S y l) (p : ℕ → Y) (k : ℕ) (L : List En) : Prop :=
  ∀ r, (∀ i < k, p i ≠ r) → ∀ a < k, ∀ b < k, Orth y r (p a) → Orth y r (p b) → Orth y (p a) (p b) → ∃ e ∈ L, EnOK H p k e r

lemma withC_spec {m : ℕ} {L : List Pt} (hb : ∀ i < S.n, p i = l i) (hL : PsOK S H p m L) {i : ℕ} (hi : i < S.n + m) :
    ∃ d, H.CdOK d (p i) ∧ ∀ f, withC S L i f = f d := by
  by_cases h : i < S.n
  · refine ⟨cdS S i, hb i h ▸ Geo.cdOK_cdS h, fun f => ?_⟩
    rw [withC, show Nat.blt i S.n = true from by rw [Nat.blt_eq]; exact h, Bool.cond_true]
  · have : ∃ d, H.CdOK d (p i) ∧ ∀ f, withP i f L = f d := by
      induction m generalizing L with
      | zero => omega
      | succ m ih =>
        obtain ⟨q, L', rfl, e1, e2, -, -, h'⟩ := hL
        by_cases hh : q.k = i
        · refine ⟨q.d, by rw [← hh, e1]; exact e2, fun f => ?_⟩
          change cond (Nat.beq q.k i) (f q.d) (withP i f L') = _
          rw [show Nat.beq q.k i = true from by rw [Nat.beq_eq]; exact hh, Bool.cond_true]
        · obtain ⟨d, h1, h2⟩ := ih h' (by omega)
          refine ⟨d, h1, fun f => ?_⟩
          change cond (Nat.beq q.k i) (f q.d) (withP i f L') = _
          rw [show Nat.beq q.k i = false from by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hh, Bool.cond_false, h2]
    obtain ⟨d, h1, h2⟩ := this
    refine ⟨d, h1, fun f => ?_⟩
    rw [withC, show Nat.blt i S.n = false from by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h, Bool.cond_false, h2]

lemma en_spec {m : ℕ} {L : List Pt} (hb : ∀ i < S.n, p i = l i) (hL : PsOK S H p m L) {i j : ℕ} (hi : i < S.n + m)
    (hj : j < S.n + m) {r : Y} (hne : p i ≠ p j) (oi : Orth y r (p i)) (oj : Orth y r (p j)) :
    EnOK H p (S.n + m) (en S L i j) r := by
  obtain ⟨d, h1, h2⟩ := withC_spec hb hL hi
  obtain ⟨d', h1', h2'⟩ := withC_spec hb hL hj
  obtain ⟨a1, a2, a3⟩ := Geo.enC_cr (i := i) (j := j) h1 h1' hne oi oj
  have e : en S L i j = cr S i j d d' := by rw [en, h2, h2']
  rw [e]
  exact ⟨a1, a2, a3, hi, hj, oi, oj, hne⟩

/-- A pair that is not fresh has a known common perpendicular. -/
lemma fresh_false {T : St} {m : ℕ} (I : Inv H p T m) {i j : ℕ} (hh : fresh T.tr i j = false) :
    ∃ t < S.n + m, Orth y (p i) (p t) ∧ Orth y (p j) (p t) := by
  obtain ⟨t, ht⟩ := beq0'.1 hh
  rw [tb_land, Bool.and_eq_true] at ht
  have t32 := tb_row_lt ht.1
  rw [tb_row _ _ _ t32, tb_row _ _ _ t32] at ht
  exact ⟨t, (I.tr i t t32 ht.1).2.1, (I.tr i t t32 ht.1).2.2, (I.tr j t t32 ht.2).2.2⟩

lemma compl_old (S : Sy) (tr : ℕ) (ps : List Pt) (k : ℕ) (as : List ℕ) (L : List En) {e : En} (he : e ∈ L) :
    e ∈ compl S tr ps k as L := by
  induction as with
  | nil => exact he
  | cons a as ih =>
    change e ∈ cond (fresh tr a k) (force a (fun a => en S ps a k) :: compl S tr ps k as L) (compl S tr ps k as L)
    cases fresh tr a k
    · exact ih
    · exact List.mem_cons_of_mem _ ih

lemma compl_new (S : Sy) (tr : ℕ) (ps : List Pt) (k : ℕ) (as : List ℕ) (L : List En) {a : ℕ} (ha : a ∈ as)
    (hf : fresh tr a k = true) : en S ps a k ∈ compl S tr ps k as L := by
  induction as with
  | nil => simp at ha
  | cons b as ih =>
    change _ ∈ cond (fresh tr b k) (force b (fun a => en S ps a k) :: compl S tr ps k as L) (compl S tr ps k as L)
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [hf, Bool.cond_true, force_eq]; exact List.mem_cons_self
    · cases fresh tr b k
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)

/-- A completion list of the last ray of a state represents what is new. -/
lemma compl_spec {T : St} {m : ℕ} (I : Inv H p T (m + 1)) {as : List ℕ} {L : List En} {r : Y} (hr : ∀ i < S.n + (m + 1), p i ≠ r)
    {a : ℕ} (ha : a < S.n + m) (hai : a ∈ as) (o1 : Orth y r (p a)) (o2 : Orth y r (p (S.n + m))) :
    ∃ e ∈ compl S T.tr T.ps (S.n + m) as L, EnOK H p (S.n + (m + 1)) e r := by
  have hne : p a ≠ p (S.n + m) := fun e => by have := I.inj a (by omega) _ (by omega) e; omega
  have hf : fresh T.tr a (S.n + m) = true := by
    by_contra hh
    rw [Bool.not_eq_true] at hh
    obtain ⟨t, ht, q1, q2⟩ := fresh_false I hh
    exact hr t ht (FiveMoreRays.perp_eq H.hy hne (osy q1) (osy q2) o1 o2)
  exact ⟨_, compl_new _ _ _ _ _ _ hai hf, en_spec I.base I.ps (by omega) (by omega) hne o1 o2⟩

variable {adj : ℕ → ℕ → Bool} (h : SyOK S adj) (ha : ∀ i < S.n, ∀ j < S.n, Orth y (l i) (l j) ↔ adj i j = true)
include h ha

lemma Inv.view {T : St} {m : ℕ} (I : Inv H p T m) {e : En} {r : Y} (he : EnOK H p (S.n + m) e r) :
    ViewOK S y p (S.n + m) r (view S e T.ps) := view_ok h I.base ha he I.m5 I.ps

omit h ha in
lemma w32 {m w : ℕ} (hm : m ≤ 5) (hw : w < S.nc * 2 ^ m) : w < 32 * S.nc := by
  have : 2 ^ m ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) hm
  have := Nat.mul_le_mul_left S.nc this
  omega

omit h ha in
/-- The view of a new ray decides which worlds go on with the value 0, and which with the value 1. -/
lemma Good.zero {m : ℕ} {r : Y} {V : Vw} (hV : ViewOK S y p (S.n + m) r V) {w : ℕ} (hw : w < 32 * S.nc)
    (hF : V.F.testBit w = false) {i j : ℕ} (hi : i < S.n + m) (hj : j < S.n + m) (o1 : Orth y r (p i)) (o2 : Orth y r (p j))
    (o3 : Orth y (p i) (p j)) : vl S w i = true ∨ vl S w j = true := by
  by_contra hh
  push Not at hh
  rw [hV.F w hw i hi j hj o1 o2 o3 (by simpa using hh.1) (by simpa using hh.2)] at hF
  exact absurd hF (by simp)

omit h ha in
lemma Good.one {m : ℕ} {r : Y} {V : Vw} (hV : ViewOK S y p (S.n + m) r V) {w : ℕ} (hw : w < 32 * S.nc)
    (hB : V.B.testBit w = false) {i : ℕ} (hi : i < S.n + m) (o1 : Orth y r (p i)) : vl S w i = false := by
  by_contra hh
  rw [hV.B w hw i hi o1 (by simpa using hh)] at hB
  exact absurd hB (by simp)

/-- **One more ray.** -/
theorem Inv.pushV {T : St} {m : ℕ} (I : Inv H p T m) (hm : m < 5) {e : En} {r : Y} (he : EnOK H p (S.n + m) e r)
    (hr : ∀ i < S.n + m, p i ≠ r) {V : Vw} (hV : ViewOK S y p (S.n + m) r V) :
    Inv H (Function.update p (S.n + m) r) (Machine.pushV S T e V) (m + 1) := by
  set p' := Function.update p (S.n + m) r with hp'
  have old : ∀ i < S.n + m, p' i = p i := fun i hi => Function.update_of_ne (by omega) _ _
  have new : p' (S.n + m) = r := Function.update_self ..
  have cs : ∀ i < S.n + (m + 1), i = S.n + m ∨ i < S.n + m := fun i hi => by omega
  have hn := h.n21
  have hk := I.k
  have nc0 := h.nc0
  have e1 := he.ik
  have e2 := he.jk
  refine ⟨?_, by omega, fun i hi => (old i (by omega)).trans (I.base i hi), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Nat.succ T.k = _; omega
  · intro i hi j hj hij
    rcases cs i hi with rfl | hi <;> rcases cs j hj with rfl | hj
    · rfl
    · rw [new, old j hj] at hij; exact absurd hij.symm (hr j hj)
    · rw [new, old i hi] at hij; exact absurd hij (hr i hi)
    · rw [old i hi, old j hj] at hij; exact I.inj i hi j hj hij
  · refine ⟨_, _, rfl, hk, by rw [new]; exact Geo.cdOK_cdE he.co, ?_, ?_, I.ps.congr old⟩
    · intro j hj o
      rw [new, old j hj] at o
      exact hV.a j hj o
    · change nth (Nat.sub T.k S.n) S.P = _
      rw [nth_eq]; congr 1
      change T.k - S.n = m; omega
  · intro i hi hi' j hj o
    change (row (Nat.lor (Nat.lor T.ad (Nat.shiftLeft V.a (32 * T.k))) (Nat.shiftLeft V.t T.k)) i).testBit j = true
    rw [tb_row _ _ _ (by omega), tb_lor, tb_lor, tb_shl, tb_shl]
    rcases cs i hi' with rfl | hi2 <;> rcases cs j hj with rfl | hj
    · exact absurd rfl (one' H.hy o)
    · rw [new, old j hj] at o
      rw [hk, show 32 * (S.n + m) + j - 32 * (S.n + m) = j by omega, hV.a j hj o]; simp
    · rw [new, old i hi2] at o
      rw [hk, show 32 * i + (S.n + m) - (S.n + m) = 32 * i by omega, hV.t i hi2 hi (osy o)]; simp
    · rw [old i hi2, old j hj] at o
      have := I.ad i hi hi2 j hj o
      rw [tb_row _ _ _ (by omega)] at this
      rw [this]; simp
  · intro i j hj ht
    change (Nat.lor (Nat.lor T.tr (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1 e.i) (Nat.shiftLeft 1 e.j)) (32 * T.k)))
      (Nat.lor (Nat.shiftLeft 1 (32 * e.i + T.k)) (Nat.shiftLeft 1 (32 * e.j + T.k)))).testBit (32 * i + j) = true at ht
    simp only [tb_lor, tb_shl, tb_1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
    have oi : Orth y (p' (S.n + m)) (p' e.i) := by rw [new, old _ e1]; exact he.oi
    have oj : Orth y (p' (S.n + m)) (p' e.j) := by rw [new, old _ e2]; exact he.oj
    rcases ht with (ht | ⟨h1, h2 | h2⟩) | h2 | h2
    · obtain ⟨a1, a2, a3⟩ := I.tr i j hj ht
      exact ⟨by omega, by omega, by rw [old i a1, old j a2]; exact a3⟩
    · obtain ⟨rfl, rfl⟩ : i = S.n + m ∧ j = e.i := by omega
      exact ⟨by omega, by omega, oi⟩
    · obtain ⟨rfl, rfl⟩ : i = S.n + m ∧ j = e.j := by omega
      exact ⟨by omega, by omega, oj⟩
    · obtain ⟨rfl, rfl⟩ : i = e.i ∧ j = S.n + m := by omega
      exact ⟨by omega, by omega, osy oi⟩
    · obtain ⟨rfl, rfl⟩ : i = e.j ∧ j = S.n + m := by omega
      exact ⟨by omega, by omega, osy oj⟩
  · intro i hi a ha' b hb hi' o1 o2 o3
    change (cond (Nat.beq V.v 0) T.cov (Nat.lor (Nat.lor T.cov (Nat.shiftLeft 1 T.k)) V.v)).testBit i = true
    -- a base with the new ray
    have key : ∀ s < S.n + m, ∀ t < S.n + m, Orth y r (p s) → Orth y r (p t) → Orth y (p s) (p t) → i = S.n + m ∨ i = s ∨ i = t →
        (cond (Nat.beq V.v 0) T.cov (Nat.lor (Nat.lor T.cov (Nat.shiftLeft 1 T.k)) V.v)).testBit i = true := by
      intro s hs t ht q1 q2 q3 hh
      have v1 := hV.v s hs t ht q1 q2 q3
      have v2 := hV.v t ht s hs q2 q1 (osy q3)
      rw [show Nat.beq V.v 0 = false from beq0'.2 ⟨s, v1⟩, Bool.cond_false, tb_lor, tb_lor, tb_one_shl]
      rcases hh with rfl | rfl | rfl
      · simp [hk]
      · simp [v1]
      · simp [v2]
    rcases cs i hi with rfl | hi2 <;> rcases cs a ha' with rfl | ha2 <;> rcases cs b hb with rfl | hb2
    · exact absurd rfl (one' H.hy o1)
    · exact absurd rfl (one' H.hy o1)
    · exact absurd rfl (one' H.hy o2)
    · rw [new, old a ha2] at o1; rw [new, old b hb2] at o2; rw [old a ha2, old b hb2] at o3
      exact key a ha2 b hb2 o1 o2 o3 (Or.inl rfl)
    · exact absurd rfl (one' H.hy o3)
    · rw [new, old i hi2] at o1; rw [old i hi2, old b hb2] at o2; rw [new, old b hb2] at o3
      exact key i hi2 b hb2 (osy o1) o3 o2 (Or.inr (Or.inl rfl))
    · rw [old i hi2, old a ha2] at o1; rw [new, old i hi2] at o2; rw [new, old a ha2] at o3
      exact key i hi2 a ha2 (osy o2) (osy o3) o1 (Or.inr (Or.inl rfl))
    · rw [old i hi2, old a ha2] at o1; rw [old i hi2, old b hb2] at o2; rw [old a ha2, old b hb2] at o3
      have := I.cov i hi2 a ha2 b hb2 hi' o1 o2 o3
      cases Nat.beq V.v 0
      · rw [Bool.cond_false, tb_lor, tb_lor, this]; simp
      · exact this
  · intro w hw
    have hkn : Nat.sub T.k S.n = m := by change T.k - S.n = m; omega
    change (Nat.lor (clr T.g V.F) (Nat.shiftLeft (clr T.g V.B) (S.nc * (Nat.shiftLeft 1 (Nat.sub T.k S.n))))).testBit w = true at hw
    have e3 : Nat.shiftLeft 1 (Nat.sub T.k S.n) = 2 ^ m := by rw [hkn]; exact Nat.one_shiftLeft m
    rw [tb_lor, tb_clr, tb_shl, tb_clr, e3] at hw
    have pw : S.nc * 2 ^ (m + 1) = S.nc * 2 ^ m + S.nc * 2 ^ m := by ring
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hw
    rcases hw with ⟨hg, hF⟩ | ⟨hle, hg, hB⟩
    · obtain ⟨hlt, g1, g2⟩ := I.g w hg
      have hw32 := w32 I.m5 hlt
      have vn : vl S w (S.n + m) = false := by
        rw [vl_add]
        exact Nat.testBit_lt_two_pow ((Nat.div_lt_iff_lt_mul nc0).2 (by rwa [mul_comm]))
      have z := fun {i j} => Good.zero (i := i) (j := j) hV hw32 hF
      refine ⟨by omega, ?_, ?_⟩
      · intro i hi j hj v1 v2
        rcases cs i hi with rfl | hi <;> rcases cs j hj with rfl | hj
        · rw [vn] at v1; exact absurd v1 (by simp)
        · rw [vn] at v1; exact absurd v1 (by simp)
        · rw [vn] at v2; exact absurd v2 (by simp)
        · rw [old i hi, old j hj]; exact g1 i hi j hj v1 v2
      · intro i hi j hj t ht o1 o2 o3
        rcases cs i hi with rfl | hi <;> rcases cs j hj with rfl | hj <;> rcases cs t ht with rfl | ht
        · exact absurd rfl (one' H.hy o1)
        · exact absurd rfl (one' H.hy o1)
        · exact absurd rfl (one' H.hy o2)
        · rw [new, old j hj] at o1; rw [new, old t ht] at o2; rw [old j hj, old t ht] at o3
          exact Or.inr (z hj ht o1 o2 o3)
        · exact absurd rfl (one' H.hy o3)
        · rw [new, old i hi] at o1; rw [old i hi, old t ht] at o2; rw [new, old t ht] at o3
          rcases z hi ht (osy o1) o3 o2 with h | h
          exacts [Or.inl h, Or.inr (Or.inr h)]
        · rw [old i hi, old j hj] at o1; rw [new, old i hi] at o2; rw [new, old j hj] at o3
          rcases z hi hj (osy o2) (osy o3) o1 with h | h
          exacts [Or.inl h, Or.inr (Or.inl h)]
        · rw [old i hi, old j hj] at o1; rw [old i hi, old t ht] at o2; rw [old j hj, old t ht] at o3
          exact g2 i hi j hj t ht o1 o2 o3
    · obtain ⟨w0, rfl⟩ : ∃ w0, w = w0 + S.nc * 2 ^ m := ⟨w - S.nc * 2 ^ m, by omega⟩
      rw [Nat.add_sub_cancel] at hg hB
      obtain ⟨hlt, g1, g2⟩ := I.g w0 hg
      have hw32 := w32 I.m5 hlt
      have d1 : (w0 + S.nc * 2 ^ m) / S.nc = 2 ^ m + w0 / S.nc := by rw [Nat.add_mul_div_left _ _ nc0, add_comm]
      have hq : w0 / S.nc < 2 ^ m := (Nat.div_lt_iff_lt_mul nc0).2 (by rwa [mul_comm])
      have vn : vl S (w0 + S.nc * 2 ^ m) (S.n + m) = true := by
        rw [vl_add, d1, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hq]; rfl
      have vo : ∀ i < S.n + m, vl S (w0 + S.nc * 2 ^ m) i = vl S w0 i := by
        intro i hi
        by_cases hin : i < S.n
        · rw [vl_S hin, vl_S hin, Nat.add_mul_mod_self_left]
        · obtain ⟨j, rfl⟩ : ∃ j, i = S.n + j := ⟨i - S.n, by omega⟩
          rw [vl_add, vl_add, d1, Nat.testBit_two_pow_add_gt (by omega)]
      have z := fun {i} => Good.one (i := i) hV hw32 hB
      refine ⟨by omega, ?_, ?_⟩
      · intro i hi j hj v1 v2 o
        rcases cs i hi with rfl | hi <;> rcases cs j hj with rfl | hj
        · exact absurd rfl (one' H.hy o)
        · rw [new, old j hj] at o; rw [vo j hj, z hj o] at v2; exact absurd v2 (by simp)
        · rw [new, old i hi] at o; rw [vo i hi, z hi (osy o)] at v1; exact absurd v1 (by simp)
        · rw [old i hi, old j hj] at o; rw [vo i hi] at v1; rw [vo j hj] at v2; exact g1 i hi j hj v1 v2 o
      · intro i hi j hj t ht o1 o2 o3
        rcases cs i hi with rfl | hi
        · exact Or.inl vn
        rcases cs j hj with rfl | hj
        · exact Or.inr (Or.inl vn)
        rcases cs t ht with rfl | ht
        · exact Or.inr (Or.inr vn)
        rw [old i hi, old j hj] at o1; rw [old i hi, old t ht] at o2; rw [old j hj, old t ht] at o3
        rw [vo i hi, vo j hj, vo t ht]
        exact g2 i hi j hj t ht o1 o2 o3

theorem Inv.push {T : St} {m : ℕ} (I : Inv H p T m) (hm : m < 5) {e : En} {r : Y} (he : EnOK H p (S.n + m) e r)
    (hr : ∀ i < S.n + m, p i ≠ r) : Inv H (Function.update p (S.n + m) r) (Machine.push S T e) (m + 1) :=
  I.pushV h ha hm he hr (I.view h ha he)

/-- The completions after one more ray. -/
theorem Comp.push {T : St} {m : ℕ} (I : Inv H p T m) (hm : m < 5) {e : En} {r : Y} (he : EnOK H p (S.n + m) e r)
    (hr : ∀ i < S.n + m, p i ≠ r) {O : List En} (hc : Comp H p (S.n + m) (app T.qs O)) :
    Comp H (Function.update p (S.n + m) r) (S.n + (m + 1)) (app (Machine.push S T e).qs O) := by
  have I' := I.push h ha hm he hr
  have hV := I.view h ha he
  set p' := Function.update p (S.n + m) r with hp'
  have old : ∀ i < S.n + m, p' i = p i := fun i hi => Function.update_of_ne (by omega) _ _
  have new : p' (S.n + m) = r := Function.update_self ..
  have hn := h.n21
  have V32 : (view S e T.ps).a < 2 ^ 32 := Nat.lt_pow_two_of_testBit _ fun t ht => by
    by_contra hh
    have := hV.alt t (by simpa using hh)
    omega
  intro s hs a ha' b hb o1 o2 o3
  have key : ∀ a < S.n + m, Orth y s (p' a) → Orth y s (p' (S.n + m)) → Orth y (p' a) (p' (S.n + m)) →
      ∃ e' ∈ app (Machine.push S T e).qs O, EnOK H p' (S.n + (m + 1)) e' s := by
    intro a hal q1 q2 q3
    have hab : a ∈ bits 32 (view S e T.ps).a := (mem_bits V32).2 (hV.a a hal (by rw [new, old a hal] at q3; exact osy q3))
    obtain ⟨e', h1, h2⟩ := compl_spec I' (L := T.qs) hs hal hab q1 q2
    refine ⟨e', (mem_app _ _ _).2 (Or.inl ?_), h2⟩
    change e' ∈ compl S (known T.tr T.k e) (pts S T e (view S e T.ps)) T.k (bits 32 (view S e T.ps).a) T.qs
    rw [show T.k = S.n + m from I.k]
    have h3 : (Machine.push S T e).tr = known T.tr (S.n + m) e := by rw [← I.k]; rfl
    rwa [h3] at h1
  by_cases ha2 : a < S.n + m
  · by_cases hb2 : b < S.n + m
    · rw [old a ha2] at o1 o3; rw [old b hb2] at o2 o3
      obtain ⟨e', h1, h2⟩ := hc s (fun i hi => old i hi ▸ hs i (by omega)) a ha2 b hb2 o1 o2 o3
      refine ⟨e', ?_, h2.mono (by omega) old⟩
      rcases (mem_app _ _ _).1 h1 with h1 | h1
      · exact (mem_app _ _ _).2 (Or.inl (compl_old _ _ _ _ _ _ h1))
      · exact (mem_app _ _ _).2 (Or.inr h1)
    · obtain rfl : b = S.n + m := by omega
      exact key a ha2 o1 o2 o3
  · obtain rfl : a = S.n + m := by omega
    have hb2 : b < S.n + m := by
      by_contra hh
      obtain rfl : b = S.n + m := by omega
      exact absurd rfl (one' H.hy o3)
    exact key b hb2 o2 o1 (osy o3)

omit ha in
/-- The rays that can be constructed with the last ray. -/
theorem news_spec {T : St} {m : ℕ} (I : Inv H p T (m + 1)) {r : Y} (hr : ∀ i < S.n + (m + 1), p i ≠ r) {a : ℕ} (hal : a < S.n + m)
    (o1 : Orth y r (p a)) (o2 : Orth y r (p (S.n + m))) : ∃ e ∈ news S T, EnOK H p (S.n + (m + 1)) e r := by
  have hk : Nat.pred T.k = S.n + m := by rw [I.k]; rfl
  unfold news
  rw [hk]
  exact compl_spec I hr hal ((mem_upto _ _ _).2 ⟨by omega, by omega⟩) o1 o2

end FiveMoreRays.Machine
