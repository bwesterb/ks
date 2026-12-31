import FiveMoreRays.Geo

/-! # The states of the search describe real rays -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace FiveMoreRays.Machine

/-- The finite facts about a starting system: `adj` is its table of right angles. -/
structure SyOK (S : Sy) (adj : ℕ → ℕ → Bool) : Prop where
  n3 : 3 ≤ S.n
  n21 : S.n ≤ 21
  nc0 : 0 < S.nc
  nc32 : S.nc ≤ 32
  colC : ∀ i < S.n, col S.C i < 2 ^ S.nc
  colN2 : ∀ i < S.n, col S.NC i < 2 ^ S.nc
  colNC : ∀ i < S.n, ∀ c < S.nc, (col S.NC i).testBit c = !(col S.C i).testBit c
  NC : S.NC = pack 128 26 (col S.NC)
  K : S.K = pack 128 26 fun i => if i < S.n then 2 ^ 32 else 0
  R : S.R = pack S.nc 32 fun _ => 1
  P : ∀ j < 5, ∀ w < 32 * S.nc, (S.P.getD j 0).testBit w = (w / S.nc).testBit j
  G : ∀ b < S.n, ∀ i < S.n, adj b i = true → (row S.G b).testBit i = true
  ind : ∀ c < S.nc, ∀ i < S.n, ∀ j < S.n, adj i j = true → ((col S.C i).testBit c && (col S.C j).testBit c) = false
  met : ∀ i < S.n, ∀ j < S.n, adj i j = true → ∀ k < S.n, adj i k = true → adj j k = true → ∀ c < S.nc,
    ((col S.C i).testBit c || (col S.C j).testBit c || (col S.C k).testBit c) = true

theorem SyOK.colNClt {S : Sy} {adj : ℕ → ℕ → Bool} (h : SyOK S adj) : ∀ i < S.n, ∀ t, (col S.NC i).testBit t = true → t < S.nc := by
  intro i hi t ht
  by_contra hh
  rw [Nat.testBit_lt_two_pow ((h.colN2 i hi).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at ht
  exact absurd ht (by simp)

/-- The value of the ray number `i` in the world `w`. -/
def vl (S : Sy) (w i : ℕ) : Bool := if i < S.n then (col S.C i).testBit (w % S.nc) else (w / S.nc).testBit (i - S.n)

lemma land_le (a b : ℕ) : Nat.land a b ≤ a := Nat.and_le_left
lemma land_le_right (a b : ℕ) : Nat.land a b ≤ b := Nat.and_le_right
lemma vl_S {S : Sy} {w i : ℕ} (hi : i < S.n) : vl S w i = (col S.C i).testBit (w % S.nc) := by simp [vl, hi]
lemma vl_add (S : Sy) (w m : ℕ) : vl S w (S.n + m) = (w / S.nc).testBit m := by simp [vl]

section
variable {S : Sy} {adj : ℕ → ℕ → Bool} (h : SyOK S adj)

lemma blocked_true {L : List ℕ} {i c : ℕ} (hi : i ∈ L) (hc : (col S.C i).testBit c = true) : (blocked S L).testBit c = true := by
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    change (Nat.lor (col S.C a) (blocked S L)).testBit c = true
    rw [tb_lor]
    rcases List.mem_cons.1 hi with rfl | hi
    · simp [hc]
    · simp [ih hi]

include h

lemma tb_R {x w : ℕ} (hx : x < 2 ^ S.nc) (hw : w < 32 * S.nc) : (Nat.mul S.R x).testBit w = x.testBit (w % S.nc) := by
  have e : Nat.mul S.R x = pack S.nc 32 fun _ => x := by
    change S.R * x = _
    rw [h.R, mul_comm, mul_pack]; simp
  rw [e, testBit_pack h.nc0 fun _ _ => hx]
  simp [(Nat.div_lt_iff_lt_mul h.nc0).2 hw]

lemma tb_colC {i c : ℕ} (hi : i < S.n) (hc : (col S.C i).testBit c = true) : c < S.nc := by
  by_contra hh
  rw [Nat.testBit_lt_two_pow ((h.colC i hi).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hc
  exact absurd hc (by simp)

lemma blocked_lt {L : List ℕ} (hL : ∀ i ∈ L, i < S.n) : blocked S L < 2 ^ S.nc := by
  induction L with
  | nil => exact Nat.two_pow_pos _
  | cons a L ih => exact Nat.or_lt_two_pow (h.colC a (hL a (by simp))) (ih fun i hi => hL i (by simp [hi]))

/-- The part of a set of colourings below `nc` is all that counts; a superset may be larger. -/
lemma tb_R' {x w : ℕ} (hw : w < 32 * S.nc) (hb : x.testBit (w % S.nc) = true) :
    ∀ (_ : ∀ t, x.testBit t = true → t < S.nc), (Nat.mul S.R x).testBit w = true := by
  intro ht
  have : x < 2 ^ S.nc := Nat.lt_pow_two_of_testBit x fun i hi => by
    by_contra hh
    exact absurd (ht i (by simpa using hh)) (by omega)
  rw [tb_R h this hw, hb]

end

variable {Y : Type} {y : Y → E}

/-- The added rays of a state, the last one first. -/
def PsOK (S : Sy) {l : ℕ → Y} (H : Geo S y l) (p : ℕ → Y) : ℕ → List Pt → Prop
  | 0, L => L = []
  | m + 1, L => ∃ q L', L = q :: L' ∧ q.k = S.n + m ∧ H.CdOK q.d (p (S.n + m)) ∧
      (∀ j < S.n + m, Orth y (p (S.n + m)) (p j) → q.lo.testBit j = true) ∧ q.c = S.P.getD m 0 ∧ PsOK S H p m L'

/-- What a view must tell about the ray `r`; the rays `p 0, ..., p (k-1)` are present. -/
structure ViewOK (S : Sy) (y : Y → E) (p : ℕ → Y) (k : ℕ) (r : Y) (V : Vw) : Prop where
  a : ∀ i < k, Orth y r (p i) → V.a.testBit i = true
  alt : ∀ t, V.a.testBit t = true → t < k
  t : ∀ i < k, S.n ≤ i → Orth y r (p i) → V.t.testBit (32 * i) = true
  B : ∀ w < 32 * S.nc, ∀ i < k, Orth y r (p i) → vl S w i = true → V.B.testBit w = true
  F : ∀ w < 32 * S.nc, ∀ i < k, ∀ j < k, Orth y r (p i) → Orth y r (p j) → Orth y (p i) (p j) → vl S w i = false →
    vl S w j = false → V.F.testBit w = true
  v : ∀ i < k, ∀ j < k, Orth y r (p i) → Orth y r (p j) → Orth y (p i) (p j) → V.v.testBit i = true

section
variable {S : Sy} {adj : ℕ → ℕ → Bool} (h : SyOK S adj) {l : ℕ → Y} {H : Geo S y l} {p : ℕ → Y}
  (hp : ∀ i < S.n, p i = l i) (ha : ∀ i < S.n, ∀ j < S.n, Orth y (l i) (l j) ↔ adj i j = true)

include h in
lemma wd_spec {m : ℕ} (hm : m ≤ 5) {L : List Pt} (hL : PsOK S H p m L) {i : ℕ} (hi : i < S.n + m) {w : ℕ} (hw : w < 32 * S.nc) :
    (wd S i L).testBit w = vl S w i := by
  induction m generalizing L with
  | zero =>
    obtain rfl : L = [] := hL
    change (Nat.mul S.R (col S.C i)).testBit w = _
    rw [tb_R h (h.colC i (by omega)) hw, vl_S (by omega)]
  | succ m ih =>
    obtain ⟨q, L', rfl, e1, -, -, e2, h'⟩ := hL
    change (cond (Nat.beq q.k i) q.c (wd S i L')).testBit w = _
    by_cases hh : q.k = i
    · rw [(by rw [Nat.beq_eq]; exact hh : Nat.beq q.k i = true), Bool.cond_true, e2, h.P m (by omega) w hw, ← hh, e1, vl_add]
    · rw [show Nat.beq q.k i = false from by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hh, Bool.cond_false]
      exact ih (by omega) h' (by omega)

include h hp ha in
lemma view0_ok {r : Y} {m : ℕ} (hm : ∀ i < S.n, Orth y r (l i) → m.testBit i = true) (hlt : ∀ t, m.testBit t = true → t < S.n) :
    ViewOK S y p S.n r (view0 S m) := by
  have m32 : m < 2 ^ 32 := (Nat.lt_pow_two_of_testBit m fun i hi => by
    by_contra hh
    exact absurd (hlt i (by simpa using hh)) (by omega) : m < 2 ^ S.n).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by have := h.n21; omega))
  have mb : ∀ {i}, i ∈ bits 32 m ↔ m.testBit i = true := mem_bits m32
  have hmod : ∀ w, w % S.nc < S.nc := fun w => Nat.mod_lt _ h.nc0
  have key : ∀ i < S.n, ∀ j < S.n, Orth y r (p i) → Orth y r (p j) → Orth y (p i) (p j) →
      i ∈ bits 32 m ∧ j ∈ bits 32 (Nat.land m (row S.G i)) := by
    intro i hi j hj o1 o2 o3
    rw [hp i hi] at o1 o3; rw [hp j hj] at o2 o3
    refine ⟨mb.2 (hm i hi o1), (mem_bits (Nat.lt_of_le_of_lt (land_le _ _) m32)).2 ?_⟩
    rw [tb_land, hm j hj o2, h.G i hi j hj ((ha i hi j hj).1 o3)]; rfl
  have nz : ∀ {i j}, j ∈ bits 32 (Nat.land m (row S.G i)) → Nat.beq (Nat.land m (row S.G i)) 0 = false := by
    intro i j hj
    exact beq0'.2 ⟨j, (mem_bits (Nat.lt_of_le_of_lt (land_le _ _) m32)).1 hj⟩
  refine ⟨fun i hi o => hm i hi (hp i hi ▸ o), hlt, fun i hi hi' => by omega, ?_, ?_, ?_⟩
  · intro w hw i hi o hv
    rw [hp i hi] at o
    rw [vl_S hi] at hv
    change (Nat.mul S.R (blocked S (bits 32 m))).testBit w = true
    rw [tb_R h (blocked_lt h fun i hi => hlt i (mb.1 hi)) hw]
    exact blocked_true (mb.2 (hm i hi o)) hv
  · intro w hw i hi j hj o1 o2 o3 v1 v2
    obtain ⟨k1, k2⟩ := key i hi j hj o1 o2 o3
    rw [vl_S hi] at v1
    rw [vl_S hj] at v2
    change (Nat.mul S.R (forced S m (bits 32 m))).testBit w = true
    have bz : ∀ (b : ℕ) (L : List ℕ), b < S.n → (∀ i ∈ L, i < S.n) → ∀ t, (bothZero S b L).testBit t = true ↔
        ∃ i ∈ L, (col S.NC i).testBit t = true ∧ (col S.NC b).testBit t = true := by
      intro b L hb hL t
      induction L with
      | nil => simp [bothZero]
      | cons a L ih =>
        change (Nat.lor (Nat.land (col S.NC a) (col S.NC b)) (bothZero S b L)).testBit t = true ↔ _
        rw [tb_lor, tb_land, Bool.or_eq_true, ih fun i hi => hL i (by simp [hi])]
        simp
    have fz : ∀ (L : List ℕ), (∀ i ∈ L, i < S.n) → ∀ t, (forced S m L).testBit t = true ↔
        ∃ b ∈ L, ∃ i ∈ bits 32 (Nat.land m (row S.G b)), (col S.NC i).testBit t = true ∧ (col S.NC b).testBit t = true := by
      intro L hL t
      induction L with
      | nil => simp [forced]
      | cons b L ih =>
        change (cond (Nat.beq (Nat.land m (row S.G b)) 0) (forced S m L)
          (Nat.lor (bothZero S b (bits 32 (Nat.land m (row S.G b)))) (forced S m L))).testBit t = true ↔ _
        have ih := ih fun i hi => hL i (by simp [hi])
        cases e : Nat.beq (Nat.land m (row S.G b)) 0 with
        | true =>
          have : ∀ i, i ∉ bits 32 (Nat.land m (row S.G b)) := fun i hi => by rw [nz hi] at e; exact Bool.noConfusion e
          rw [Bool.cond_true, ih]
          constructor
          · rintro ⟨b', hb', hh⟩; exact ⟨b', by simp [hb'], hh⟩
          · rintro ⟨b', hb', i, hi, hh⟩
            rcases List.mem_cons.1 hb' with rfl | hb'
            · exact absurd hi (this i)
            · exact ⟨b', hb', i, hi, hh⟩
        | false =>
          rw [Bool.cond_false, tb_lor, Bool.or_eq_true, ih, bz b _ (hL b (by simp)) ?_ t]
          · simp
          · intro i hi
            have := (mem_bits (Nat.lt_of_le_of_lt (land_le _ _) m32)).1 hi
            rw [tb_land, Bool.and_eq_true] at this
            exact hlt i this.1
    have hlt' : ∀ i ∈ bits 32 m, i < S.n := fun i hi => hlt i (mb.1 hi)
    have e : (Nat.mul S.R (forced S m (bits 32 m))).testBit w = true := by
      -- only the colourings below `nc` count
      have hx : (forced S m (bits 32 m)).testBit (w % S.nc) = true :=
        (fz _ hlt' _).2 ⟨i, k1, j, k2, by rw [h.colNC j hj _ (hmod w), v2]; rfl, by rw [h.colNC i hi _ (hmod w), v1]; rfl⟩
      have hNC : ∀ i < S.n, ∀ t, (col S.NC i).testBit t = true → t < S.nc := h.colNClt
      refine tb_R' h hw hx ?_
      intro t ht
      obtain ⟨b, hb, -, -, -, q⟩ := (fz _ hlt' t).1 ht
      exact hNC b (hlt' b hb) t q
    exact e
  · intro i hi j hj o1 o2 o3
    obtain ⟨k1, k2⟩ := key i hi j hj o1 o2 o3
    have : ∀ (L : List ℕ), i ∈ L → (inner S m L).testBit i = true := by
      intro L hL
      induction L with
      | nil => simp at hL
      | cons b L ih =>
        change (cond (Nat.beq (Nat.land m (row S.G b)) 0) (inner S m L) (Nat.lor (Nat.shiftLeft 1 b) (inner S m L))).testBit i = true
        rcases List.mem_cons.1 hL with rfl | hL
        · rw [nz k2, Bool.cond_false, tb_lor, tb_one_shl]; simp
        · cases Nat.beq (Nat.land m (row S.G b)) 0
          · rw [Bool.cond_false, tb_lor, ih hL]; simp
          · exact ih hL
    exact this _ k1

/-- What an entry must tell about the ray `r`: `r` is the common perpendicular of the rays number `e.i` and `e.j`. -/
structure EnOK (H : Geo S y l) (p : ℕ → Y) (k : ℕ) (e : En) (r : Y) : Prop where
  co : H.EnC e r
  m : ∀ i < S.n, Orth y r (l i) → e.m.testBit i = true
  mlt : ∀ t, e.m.testBit t = true → t < S.n
  ik : e.i < k
  jk : e.j < k
  oi : Orth y r (p e.i)
  oj : Orth y r (p e.j)
  ne : p e.i ≠ p e.j

include h hp ha in
/-- **The view of a real ray is right.** -/
theorem view_ok {k : ℕ} {e : En} {r : Y} (he : EnOK H p k e r) {m : ℕ} (hm : m ≤ 5) {L : List Pt} (hL : PsOK S H p m L) :
    ViewOK S y p (S.n + m) r (view S e L) := by
  induction m generalizing L with
  | zero =>
    obtain rfl : L = [] := hL
    exact view0_ok h hp ha he.m he.mlt
  | succ m ih =>
    obtain ⟨q, L', rfl, e1, e2, e3, e4, h'⟩ := hL
    have ih := ih (by omega) h'
    have hn := h.n21
    set V := view S e L' with hV
    change ViewOK S y p (S.n + (m + 1)) r (cond (perp e q.d) (meet S L' q V (Nat.land q.lo V.a)) V)
    have vq : ∀ w < 32 * S.nc, q.c.testBit w = vl S w (S.n + m) := by
      intro w hw
      rw [e4, h.P m (by omega) w hw, vl_add]
    -- old rays
    have V32 : V.a < 2 ^ 32 := Nat.lt_pow_two_of_testBit _ fun t ht => by
      by_contra hh
      have := ih.alt t (by simpa using hh)
      omega
    cases hpe : perp e q.d with
    | false =>
      rw [Bool.cond_false]
      have no : ¬Orth y r (p (S.n + m)) := fun o => by rw [Geo.perp_true he.co e2 o] at hpe; exact absurd hpe (by simp)
      have old : ∀ i < S.n + (m + 1), Orth y r (p i) → i < S.n + m := by
        intro i hi o
        by_contra hh
        obtain rfl : i = S.n + m := by omega
        exact no o
      exact ⟨fun i hi o => ih.a i (old i hi o) o, fun t ht => by have := ih.alt t ht; omega,
        fun i hi hi' o => ih.t i (old i hi o) hi' o, fun w hw i hi o => ih.B w hw i (old i hi o) o,
        fun w hw i hi j hj o1 o2 => ih.F w hw i (old i hi o1) j (old j hj o2) o1 o2,
        fun i hi j hj o1 o2 => ih.v i (old i hi o1) j (old j hj o2) o1 o2⟩
    | true =>
      rw [Bool.cond_true]
      set z := Nat.land q.lo V.a with hz
      have z32 : z < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_right V32
      have zt : ∀ i < S.n + m, Orth y r (p i) → Orth y (p (S.n + m)) (p i) → z.testBit i = true := by
        intro i hi o1 o2
        rw [hz, tb_land, e3 i hi o2, ih.a i hi o1]; rfl
      have ff : ∀ (is : List ℕ), (∀ i ∈ is, i < S.n + m) → ∀ i ∈ is, ∀ w < 32 * S.nc, vl S w i = false →
          vl S w (S.n + m) = false → (forcedAt S L' q is).testBit w = true := by
        intro is
        induction is with
        | nil => simp
        | cons a is ih2 =>
          intro hall i hi w hw v1 v2
          change (Nat.lor (clr (Nat.mul S.R (low S.nc)) (Nat.lor q.c (wd S a L'))) (forcedAt S L' q is)).testBit w = true
          rw [tb_lor]
          rcases List.mem_cons.1 hi with rfl | hi
          · have hl : low S.nc < 2 ^ S.nc := Nat.lt_pow_two_of_testBit _ fun t ht => by simpa using ht
            rw [tb_clr, tb_lor, vq w hw, v2, wd_spec h (by omega) h' (hall _ (by simp)) hw, v1, tb_R h hl hw, tb_low]
            simp [Nat.mod_lt _ h.nc0]
          · rw [ih2 (fun i hi => hall i (by simp [hi])) i hi w hw v1 v2]; simp
      -- the five parts, for both forms of the result
      have W : ∃ F v, meet S L' q V z = ⟨Nat.lor V.a (Nat.shiftLeft 1 q.k), Nat.lor V.t (Nat.shiftLeft 1 (Nat.mul 32 q.k)),
          Nat.lor V.B q.c, F, v⟩ ∧ (∀ t, V.F.testBit t = true → F.testBit t = true) ∧ (∀ t, V.v.testBit t = true → v.testBit t = true) ∧
          ∀ i < S.n + m, z.testBit i = true → (∀ w < 32 * S.nc, vl S w i = false → vl S w (S.n + m) = false → F.testBit w = true) ∧
            v.testBit i = true ∧ v.testBit (S.n + m) = true := by
        cases hb : Nat.beq z 0 with
        | true =>
          refine ⟨V.F, V.v, by rw [meet, hb, Bool.cond_true], fun _ => id, fun _ => id, fun i _ hi => ?_⟩
          rw [beq0] at hb
          simp [hb i] at hi
        | false =>
          refine ⟨Nat.lor V.F (forcedAt S L' q (bits 32 z)), Nat.lor V.v (Nat.lor (Nat.shiftLeft 1 q.k) z),
            by rw [meet, hb, Bool.cond_false], fun t ht => by simp [ht], fun t ht => by simp [ht], fun i hi hzi => ⟨?_, ?_, ?_⟩⟩
          · intro w hw v1 v2
            rw [tb_lor, ff (bits 32 z) (fun i hi => ?_) i ((mem_bits z32).2 hzi) w hw v1 v2]
            · simp
            · have := (mem_bits z32).1 hi
              rw [hz, tb_land, Bool.and_eq_true] at this
              exact ih.alt i this.2
          · simp [hzi]
          · simp [e1]
      obtain ⟨F, v, e5, f1, f2, f3⟩ := W
      rw [e5]
      have cs : ∀ i < S.n + (m + 1), i = S.n + m ∨ i < S.n + m := fun i hi => by omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi o
        change (Nat.lor V.a (Nat.shiftLeft 1 q.k)).testBit i = true
        rcases cs i hi with rfl | hi
        · simp [e1]
        · simp [ih.a i hi o]
      · intro t ht
        change (Nat.lor V.a (Nat.shiftLeft 1 q.k)).testBit t = true at ht
        rw [tb_lor, tb_one_shl, Bool.or_eq_true, decide_eq_true_eq] at ht
        rcases ht with ht | ht
        · have := ih.alt t ht; omega
        · omega
      · intro i hi hi' o
        change (Nat.lor V.t (Nat.shiftLeft 1 (32 * q.k))).testBit (32 * i) = true
        rcases cs i hi with rfl | hi
        · simp [e1]
        · simp [ih.t i hi hi' o]
      · intro w hw i hi o hv
        change (Nat.lor V.B q.c).testBit w = true
        rcases cs i hi with rfl | hi
        · simp [vq w hw, hv]
        · simp [ih.B w hw i hi o hv]
      · intro w hw i hi j hj o1 o2 o3 v1 v2
        change F.testBit w = true
        rcases cs i hi with rfl | hi <;> rcases cs j hj with rfl | hj
        · exact absurd rfl (one' H.hy o3)
        · exact (f3 j hj (zt j hj o2 o3)).1 w hw v2 v1
        · exact (f3 i hi (zt i hi o1 (osy o3))).1 w hw v1 v2
        · exact f1 w (ih.F w hw i hi j hj o1 o2 o3 v1 v2)
      · intro i hi j hj o1 o2 o3
        change v.testBit i = true
        rcases cs i hi with rfl | hi <;> rcases cs j hj with rfl | hj
        · exact absurd rfl (one' H.hy o3)
        · exact (f3 j hj (zt j hj o2 o3)).2.2
        · exact (f3 i hi (zt i hi o1 (osy o3))).2.1
        · exact f2 i (ih.v i hi j hj o1 o2 o3)

lemma pm_true {k : ℕ} {e : En} {r : Y} (he : EnOK H p k e r) {m : ℕ} {L : List Pt} (hL : PsOK S H p m L) {i : ℕ} (hi : i < S.n + m)
    (hi' : S.n ≤ i) (o : Orth y r (p i)) : (pm e L).testBit i = true := by
  induction m generalizing L with
  | zero => omega
  | succ m ih =>
    obtain ⟨q, L', rfl, e1, e2, -, -, h'⟩ := hL
    change (cond (perp e q.d) (Nat.lor (Nat.shiftLeft 1 q.k) (pm e L')) (pm e L')).testBit i = true
    by_cases hh : i = S.n + m
    · subst hh
      rw [Geo.perp_true he.co e2 o, Bool.cond_true, tb_lor, tb_one_shl]; simp [e1]
    · have := ih h' (by omega)
      cases perp e q.d <;> simp [this]

end

end FiveMoreRays.Machine
