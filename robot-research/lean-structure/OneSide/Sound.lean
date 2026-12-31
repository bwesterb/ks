import OneSide.Machine

/-! # Soundness of the stack machine -/

namespace OneSide.Machine

theorem tb_eq (m i : ℕ) : tb m i = Nat.testBit m i := by
  have h : tb m i = Nat.beq ((m >>> i) &&& 1) 1 := rfl
  rw [h, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod, Bool.eq_iff_iff, Nat.beq_eq, bne_iff_ne]
  have := Nat.mod_two_eq_zero_or_one (m >>> i)
  omega

theorem tb_and (a b i : ℕ) : tb (Nat.land a b) i = (tb a i && tb b i) := by
  simp only [tb_eq]; exact Nat.testBit_and a b i
theorem tb_xor (a b i : ℕ) : tb (Nat.xor a b) i = (tb a i ^^ tb b i) := by
  simp only [tb_eq]; exact Nat.testBit_xor a b i
theorem tb_or (a b i : ℕ) : tb (Nat.lor a b) i = (tb a i || tb b i) := by
  simp only [tb_eq]; exact Nat.testBit_or a b i
theorem tb_shl (a k i : ℕ) : tb (Nat.shiftLeft a k) i = (decide (k ≤ i) && tb a (i - k)) := by
  simp only [tb_eq]; exact Nat.testBit_shiftLeft a
theorem tb_shr (a k i : ℕ) : tb (Nat.shiftRight a k) i = tb a (k + i) := by
  simp only [tb_eq]; exact Nat.testBit_shiftRight a
theorem tb_clr (a b i : ℕ) : tb (clr a b) i = (tb a i && !tb b i) := by
  rw [clr, tb_xor, tb_and]; cases tb a i <;> cases tb b i <;> rfl
theorem tb_zero (i : ℕ) : tb 0 i = false := by rw [tb_eq]; exact Nat.zero_testBit i
theorem tb_one (k i : ℕ) : tb (Nat.shiftLeft 1 k) i = decide (i = k) := by
  rw [tb_shl, tb_eq, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    have : i - k ≠ 0 := by omega
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero this
    rw [hj, Nat.testBit_succ] at h2; simp at h2
  · rintro rfl; simp
theorem tb_full (i : ℕ) : tb full i = decide (i < 70) := by
  rw [tb_eq, show full = 2 ^ 70 - 1 by decide +kernel, Nat.testBit_two_pow_sub_one]
theorem full_lt (z : ℕ) : Nat.land full z < 2 ^ 70 := by
  have h1 : full &&& z ≤ full := Nat.and_le_left
  have : full < 2 ^ 70 := by decide +kernel
  exact lt_of_le_of_lt h1 this
theorem land_lt {m z : ℕ} (h : z < 2 ^ 70) : Nat.land m z < 2 ^ 70 :=
  lt_of_le_of_lt (Nat.and_le_right : m &&& z ≤ z) h

theorem mem_bits : ∀ {f z : ℕ}, z < 2 ^ f → ∀ {i}, tb z i = true → i ∈ bits f z := by
  intro f
  induction f with
  | zero => intro z hz i hi; rw [show z = 0 by simpa using hz, tb_zero] at hi; exact absurd hi (by decide)
  | succ f ih =>
    intro z hz i hi
    have h0 : z ≠ 0 := by rintro rfl; rw [tb_zero] at hi; exact absurd hi (by decide)
    have hb : Nat.beq z 0 = false := by
      rw [Bool.eq_false_iff]; intro h; exact h0 (Nat.eq_of_beq_eq_true h)
    rw [bits, hb, Bool.cond_false]
    by_cases hi' : i = Nat.log2 z
    · exact hi' ▸ List.mem_cons_self
    · refine List.mem_cons_of_mem _ (ih ?_ ?_)
      · refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
        rw [← tb_eq, tb_xor, tb_one]
        have hl : Nat.log2 z < f + 1 := (Nat.log2_lt h0).2 hz
        by_cases e : j = Nat.log2 z
        · have : tb z j = true := by rw [tb_eq, e]; exact Nat.testBit_log2 h0
          rw [this, decide_eq_true e]; rfl
        · have : tb z j = false := by
            rw [tb_eq]
            refine Nat.testBit_lt_two_pow (lt_of_lt_of_le ((Nat.log2_lt h0).1 (?_ : Nat.log2 z < j)) le_rfl)
            omega
          simp [this, e]
      · rw [tb_xor, tb_one, hi]; simp [hi']

/-- The graph has its bits at the right places. -/
def Shape (A : ℕ) : Prop := ∀ p, tb A p = true → ∃ i < 10, ∃ j < 10, p = 70 * i + 7 * j

/-- `i`, `j` are joined. -/
def Ad (A i j : ℕ) : Prop := i < 10 ∧ j < 10 ∧ tb A (70 * i + 7 * j) = true

theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by rw [Nat.blt_eq]
theorem adj_iff {A i j : ℕ} : adj A i j = true ↔ Ad A i j := by
  rw [adj, Bool.and_eq_true, Bool.and_eq_true, blt_iff, blt_iff, and_assoc]; rfl

theorem tb_row {A : ℕ} (hA : Shape A) {x b : ℕ} (hx : x < 10) : tb (row A x) b = true ↔ ∃ y, b = 7 * y ∧ Ad A x y := by
  have : tb (row A x) b = (tb A (70 * x + b) && tb full b) := by rw [row, tb_and, tb_shr]; rfl
  rw [this, tb_full, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi, j, hj, e⟩ := hA _ h1
    have : i = x := by omega
    subst this
    exact ⟨j, by omega, hi, hj, by rw [← e]; exact h1⟩
  · rintro ⟨y, rfl, h⟩; exact ⟨h.2.2, by have := h.2.1; omega⟩

theorem row_bit {A : ℕ} (hA : Shape A) {x y : ℕ} (hx : x < 10) : tb (row A x) (7 * y) = true ↔ Ad A x y := by
  rw [tb_row hA hx]
  exact ⟨fun ⟨z, e, h⟩ => by rwa [show y = z by omega], fun h => ⟨y, rfl, h⟩⟩

theorem zero_bits {z : ℕ} (h : Nat.beq z 0 = true) (i : ℕ) : tb z i = false := by
  rw [Nat.eq_of_beq_eq_true h, tb_zero]

theorem row_lt (A x : ℕ) : row A x < 2 ^ 70 := land_lt (by decide +kernel)

theorem mem_pts {x : ℕ} (h : x < 10) : x ∈ pts := by revert x; decide

/-! ### Labellings -/

/-- A bad board, on ten points; the points that are not used have no neighbours and the label 1. -/
structure Lab (A : ℕ) (P : Par) (l : ℕ → ℕ) : Prop where
  shape : Shape A
  symm : ∀ i j, Ad A i j → Ad A j i
  le : ∀ x < 10, l x ≤ 6
  ini : ∀ x < 10, tb P.init (7 * x + l x) = true
  mt6 : ∀ h ≤ 6, digit P.mt h ≤ 6
  same : ∀ x y d, x ≠ y → x < 10 → y < 10 → l x = l y → l x ≠ 0 → Ad A x d → ¬Ad A y d
  mate : ∀ x y, Ad A x y → digit P.mt (l x) ≠ 0 → l y ≠ digit P.mt (l x)
  deg0 : ∀ x < 10, l x = 0 → ∃ b d e, b ≠ d ∧ b ≠ e ∧ d ≠ e ∧ Ad A x b ∧ Ad A x d ∧ Ad A x e
  cov : ∀ x, (∃ y, Ad A x y) → (∃ b d, Ad A x b ∧ Ad A b d ∧ Ad A x d) ∨ ∃ y, Ad A x y ∧ l x = l y ∧ l x ∈ P.labs
  fail : ∀ S ∈ P.fam, ∀ I : ℕ → Prop, (∀ x y, I x → I y → ¬Ad A x y) →
    (∀ x y z, Ad A x y → Ad A y z → Ad A x z → I x ∨ I y ∨ I z) →
    (∃ x < 10, I x ∧ l x ∈ S.1) ∨ ∃ x y, Ad A x y ∧ l x = l y ∧ l x ∈ S.2 ∧ ¬I x ∧ ¬I y
  pos : (∀ S ∈ P.fam, (∀ h ∈ S.1, h ≠ 0) ∧ ∀ h ∈ S.2, h ≠ 0) ∧ ∀ h ∈ P.labs, h ≠ 0
  tri : P.geo = true → ¬∃ a b c d e f, Ad A a b ∧ Ad A b c ∧ Ad A a c ∧ Ad A d e ∧ Ad A e f ∧ Ad A d f ∧ l a = 1 ∧
    l b = 3 ∧ l c = 4 ∧ l d = 2 ∧ l e = 3 ∧ l f = 4
  ring : P.geo = true → ¬∃ a a' b b' c c', Ad A a a' ∧ Ad A b b' ∧ Ad A c c' ∧ Ad A a' b ∧ Ad A b' c ∧ Ad A c' a ∧
    l a = l a' ∧ l b = l b' ∧ l c = l c' ∧ b ≠ a ∧ c ≠ b ∧ a ≠ c ∧ l a ≠ 0 ∧ l b ≠ 0 ∧ l c ≠ 0
  last : P.geo = true → ∀ i j, i = 3 ∧ j = 4 ∨ i = 4 ∧ j = 3 → ¬∃ p0 p1 p2 p3 p4 p6 p7 p8, Ad A p0 p3 ∧ Ad A p0 p7 ∧
    Ad A p3 p7 ∧ Ad A p1 p4 ∧ Ad A p1 p8 ∧ Ad A p4 p8 ∧ Ad A p1 p7 ∧ Ad A p2 p6 ∧ Ad A p3 p6 ∧ Ad A p2 p8 ∧ l p0 = 1 ∧
    l p4 = 1 ∧ l p2 = 2 ∧ l p6 = 2 ∧ l p1 = i ∧ l p7 = i ∧ l p3 = j ∧ l p8 = j ∧ p0 ≠ p4

/-- The labelling belongs to the state. -/
def In (l : ℕ → ℕ) (m : ℕ) : Prop := ∀ x < 10, tb m (7 * x + l x) = true

section
variable {A : ℕ} {P : Par} {l : ℕ → ℕ} {K : Cert} {m : ℕ}

/-- `C` holds only points with a common neighbour. -/
def IsC (A C : ℕ) : Prop := ∀ x < 10, ∀ b, tb (row C x) b = true → ∃ y d, b = 7 * y ∧ y ≠ x ∧ Ad A x d ∧ Ad A d y

theorem tb_comm (hA : Shape A) {x : ℕ} (hx : x < 10) {b : ℕ} : ∀ {ds : List ℕ}, (∀ d ∈ ds, d < 10) →
    tb (comm A x ds) b = true → ∃ y d, b = 7 * y ∧ Ad A x d ∧ Ad A d y
  | [], _, h => by rw [comm, tb_zero] at h; exact absurd h (by decide)
  | d :: ds, hd, h => by
    rw [comm, tb_or, Bool.or_eq_true] at h
    have h10 := hd d List.mem_cons_self
    rcases h with h | h
    · cases e : adj A x d
      · rw [e, Bool.cond_false, tb_zero] at h; exact absurd h (by decide)
      · rw [e, Bool.cond_true] at h
        obtain ⟨y, rfl, h2⟩ := (tb_row hA h10).1 h
        exact ⟨y, d, rfl, adj_iff.1 e, h2⟩
    · exact tb_comm hA hx (fun d h => hd d (List.mem_cons_of_mem _ h)) h

theorem isC_of (hA : Shape A) {C : ℕ} (h : okC A C = true) : IsC A C := by
  intro x hx b hb
  have h1 := zero_bits (List.all_eq_true.1 h x (mem_pts hx)) b
  rw [tb_clr, hb, tb_clr, tb_one, Bool.true_and, Bool.not_eq_false', Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h1
  obtain ⟨y, d, rfl, h2, h3⟩ := tb_comm hA hx (by decide) h1.1
  exact ⟨y, d, rfl, fun e => h1.2 (by rw [e]; rfl), h2, h3⟩

theorem tb_127 (i : ℕ) (h : tb 127 i = true) : i < 7 := by
  rw [tb_eq, show 127 = 2 ^ 7 - 1 by norm_num, Nat.testBit_two_pow_sub_one] at h; simpa using h

/-- **A true label keeps the labelling in the state.** -/
theorem in_asg (L : Lab A P l) {C : ℕ} (hC : IsC A C) (hm : In l m) {x h : ℕ} (hx : x < 10) (hh : l x = h) (h0 : h ≠ 0) :
    In l (asg A C P.mt m x h) := by
  have one : In l (clr (clr m (Nat.shiftLeft (Nat.xor 127 (Nat.shiftLeft 1 h)) (Nat.mul 7 x)))
      (Nat.shiftLeft (row C x) h)) := by
    intro y hy
    rw [tb_clr, tb_clr, hm y hy, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
    have ly := L.le y hy
    constructor
    · rw [Bool.eq_false_iff]
      intro k
      rw [tb_shl, Bool.and_eq_true, decide_eq_true_eq, tb_xor, tb_one] at k
      obtain ⟨k1, k2⟩ := k
      have k1 : 7 * x ≤ 7 * y + l y := k1
      have k2 : (tb 127 (7 * y + l y - 7 * x) ^^ decide (7 * y + l y - 7 * x = h)) = true := k2
      by_cases e : 7 * y + l y - 7 * x = h
      · have := L.le x hx
        have : tb 127 (7 * y + l y - 7 * x) = true := by
          rw [tb_eq, show 127 = 2 ^ 7 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simp; omega
        rw [this] at k2; simp [e] at k2
      · have k3 : tb 127 (7 * y + l y - 7 * x) = true := by simpa [e] using k2
        have := tb_127 _ k3
        have : y = x := by omega
        subst this; omega
    · rw [Bool.eq_false_iff]
      intro k
      rw [tb_shl, Bool.and_eq_true, decide_eq_true_eq] at k
      obtain ⟨z, d, e, zx, a1, a2⟩ := hC x hx _ k.2
      have := L.le x hx
      have : z = y := by omega
      subst this
      exact L.same x z d zx.symm hx hy (by omega) (by omega) a1 (L.symm _ _ a2)
  unfold asg
  simp only
  cases e : Nat.beq (digit P.mt h) 0
  · rw [Bool.cond_false]
    intro y hy
    rw [tb_clr, one y hy, Bool.true_and, Bool.not_eq_true', Bool.eq_false_iff]
    intro k
    rw [tb_shl, Bool.and_eq_true, decide_eq_true_eq] at k
    obtain ⟨z, e2, a⟩ := (tb_row L.shape hx).1 k.2
    have hd : digit P.mt h ≠ 0 := fun h => by rw [h] at e; exact absurd e (by decide)
    have h15 : digit P.mt h ≤ 6 := L.mt6 h (hh ▸ L.le x hx)
    have := L.le y hy
    have : z = y := by omega
    subst this
    subst hh
    exact L.mate x z a hd (by omega)
  · exact one

theorem in_sing (L : Lab A P l) {C : ℕ} (hC : IsC A C) (hm : In l m) {i x : ℕ} (hx : x < 10)
    (hi : tb i (7 * x) = true) : ∀ {hs : List ℕ}, (∀ h ∈ hs, h ≠ 0) → l x ∈ hs → ∃ m' ∈ sing A C P.mt m i hs, In l m'
  | h :: hs, h0, hl => by
    rw [sing]
    by_cases e : l x = h
    · refine ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨7 * x + h, mem_bits (land_lt (full_lt _)) ?_, rfl⟩), ?_⟩
      · have := L.le x hx
        have h1 := hm x hx
        rw [e] at h1
        rw [tb_and, h1, tb_and, tb_full, tb_shl, Nat.add_sub_cancel, hi]
        simp; omega
      · have := L.le x hx
        have : Nat.div (7 * x + h) 7 = x := by change (7 * x + h) / 7 = x; omega
        rw [this]
        exact in_asg L hC hm hx e (h0 h List.mem_cons_self)
    · obtain ⟨m', h1, h2⟩ := in_sing L hC hm hx hi (fun k hk => h0 k (List.mem_cons_of_mem _ hk))
        ((List.mem_cons.1 hl).resolve_left e)
      exact ⟨m', List.mem_append_right _ h1, h2⟩
  | [], _, hl => absurd hl List.not_mem_nil

theorem in_pr (L : Lab A P l) {C : ℕ} (hC : IsC A C) (hm : In l m) {w x y : ℕ} (hx : x < 10) (hy : y < 10)
    (hw : tb w (7 * y) = true) (exy : l x = l y) :
    ∀ {hs : List ℕ}, (∀ h ∈ hs, h ≠ 0) → l x ∈ hs → ∃ m' ∈ pr A C P.mt m x w hs, In l m'
  | h :: hs, h0, hl => by
    rw [pr]
    by_cases e : l x = h
    · have h1 : tb m (Nat.add (Nat.mul 7 x) h) = true := e ▸ hm x hx
      have hz := h0 h List.mem_cons_self
      have hm1 := in_asg L hC hm hx e hz
      have e' : l y = h := exy ▸ e
      rw [h1, Bool.cond_true]
      have := L.le y hy
      refine ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨7 * y + h, mem_bits (land_lt (full_lt _)) ?_, rfl⟩), ?_⟩
      · have h2 := hm1 y hy
        rw [e'] at h2
        rw [tb_and, h2, tb_and, tb_full, tb_shl, Nat.add_sub_cancel, hw]
        simp; omega
      · have : Nat.div (7 * y + h) 7 = y := by change (7 * y + h) / 7 = y; omega
        rw [this]
        exact in_asg L hC hm1 hy e' hz
    · obtain ⟨m', h1, h2⟩ := in_pr L hC hm hx hy hw exy (fun k hk => h0 k (List.mem_cons_of_mem _ hk))
        ((List.mem_cons.1 hl).resolve_left e)
      exact ⟨m', List.mem_append_right _ h1, h2⟩
  | [], _, hl => absurd hl List.not_mem_nil

theorem in_cutAt (L : Lab A P l) {C : ℕ} (hC : IsC A C) (hm : In l m) {i x y : ℕ} (hxy : x < y)
    (a : Ad A x y) (exy : l x = l y) (ix : tb i (7 * x) = false) (iy : tb i (7 * y) = false) {sb : List ℕ}
    (h0 : ∀ h ∈ sb, h ≠ 0) (hl : l x ∈ sb) : ∀ {xs : List ℕ}, x ∈ xs → ∃ m' ∈ cutAt A C P.mt m i sb xs, In l m'
  | z :: zs, hz => by
    rw [cutAt]
    by_cases e : x = z
    · subst e
      have : tb i (Nat.mul 7 x) = false := ix
      rw [this, Bool.cond_false]
      obtain ⟨m', h1, h2⟩ := in_pr L hC hm (w := above x (clr (row A x) i)) a.1 a.2.1 (by
        rw [above, tb_shl, tb_shr, tb_clr]
        have e1 : Nat.mul 7 (Nat.succ x) = 7 * (x + 1) := rfl
        rw [e1, show 7 * (x + 1) + (7 * y - 7 * (x + 1)) = 7 * y by omega, iy, (row_bit L.shape a.1).2 a]
        simp; omega) exy h0 hl
      exact ⟨m', List.mem_append_left _ h1, h2⟩
    · obtain ⟨m', h1, h2⟩ := in_cutAt L hC hm hxy a exy ix iy h0 hl ((List.mem_cons.1 hz).resolve_left e)
      exact ⟨m', List.mem_append_right _ h1, h2⟩
  | [], hz => absurd hz List.not_mem_nil

theorem div7 (y : ℕ) : Nat.div (7 * y) 7 = y := by change (7 * y) / 7 = y; omega

/-- The points of `i` are independent and meet all triangles. -/
theorem okI_spec (L : Lab A P l) {i : ℕ} (h : okI A i = true) :
    (∀ x y, tb i (7 * x) = true → tb i (7 * y) = true → ¬Ad A x y) ∧
      ∀ x y z, Ad A x y → Ad A y z → Ad A x z → tb i (7 * x) = true ∨ tb i (7 * y) = true ∨ tb i (7 * z) = true := by
  have hA := L.shape
  refine ⟨fun x y ix iy a => ?_, fun x y z xy yz xz => ?_⟩
  · have h1 := List.all_eq_true.1 h x (mem_pts a.1)
    have : tb i (Nat.mul 7 x) = true := ix
    rw [this, Bool.cond_true] at h1
    have := zero_bits h1 (7 * y)
    rw [tb_and, (row_bit hA a.1).2 a, iy] at this
    exact absurd this (by decide)
  · by_contra hn
    push Not at hn
    obtain ⟨ix, iy, iz⟩ := hn
    have h1 := List.all_eq_true.1 h x (mem_pts xy.1)
    have : tb i (Nat.mul 7 x) = false := Bool.eq_false_iff.2 ix
    rw [this, Bool.cond_false] at h1
    have hz : ∀ {y}, Ad A x y → tb i (7 * y) ≠ true → tb (clr (row A x) i) (7 * y) = true := by
      intro y a k
      rw [tb_clr, (row_bit hA a.1).2 a, Bool.eq_false_iff.2 k]; rfl
    have hlt : clr (row A x) i < 2 ^ 70 := by
      refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
      have e : tb (row A x) j = false := by
        rw [tb_eq]; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (row_lt A x) (Nat.pow_le_pow_right (by norm_num) hj))
      rw [← tb_eq, tb_clr, e]; rfl
    have h2 := zero_bits (List.all_eq_true.1 h1 (7 * y) (mem_bits hlt (hz xy iy))) (7 * z)
    rw [tb_and, hz xz iz, div7, (row_bit hA yz.1).2 yz] at h2
    exact absurd h2 (by decide)

theorem noTri_spec (L : Lab A P l) {x : ℕ} (h : noTri A x = true) {y z : ℕ} (xy : Ad A x y) (yz : Ad A y z)
    (xz : Ad A x z) : False := by
  have hA := L.shape
  have h2 := zero_bits (List.all_eq_true.1 h (7 * y) (mem_bits (row_lt A x) ((row_bit hA xy.1).2 xy))) (7 * z)
  rw [tb_and, (row_bit hA xy.1).2 xz, div7, (row_bit hA yz.1).2 yz] at h2
  exact absurd h2 (by decide)

theorem nth?_mem {α : Type} {a : α} : ∀ {n : ℕ} {l : List α}, nth? n l = some a → a ∈ l
  | 0, [], h => absurd h (by simp [nth?])
  | _ + 1, [], h => absurd h (by simp [nth?])
  | 0, b :: _, h => by rw [show b = a from Option.some.inj h]; exact List.mem_cons_self
  | n + 1, _ :: l, h => List.mem_cons_of_mem _ (nth?_mem (n := n) (l := l) h)

/-! ### Geometry -/

theorem has_spec (hm : In l m) (L : Lab A P l) {x h : ℕ} (hx : x < 10) (k : has m x h = true) : l x = h := by
  have h1 := hm x hx
  have h2 : tb (Nat.land (Nat.shiftRight m (Nat.mul 7 x)) 127) (l x) = true := by
    rw [tb_and, tb_shr, show tb 127 (l x) = true by
      rw [tb_eq, show 127 = 2 ^ 7 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; have := L.le x hx; simp; omega]
    rw [Bool.and_true]; exact h1
  rw [Nat.eq_of_beq_eq_true k, tb_one, decide_eq_true_eq] at h2
  exact h2

theorem adjs_mem {g : ℕ} : ∀ {es : List (ℕ × ℕ)}, adjs A g es = true → ∀ e ∈ es, Ad A (digit g e.1) (digit g e.2)
  | [], _, _, he => absurd he List.not_mem_nil
  | e :: es, h, e', he => by
    rw [adjs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 he with rfl | he
    exacts [adj_iff.1 h.1, adjs_mem h.2 e' he]

theorem hass_mem {g : ℕ} : ∀ {es : List (ℕ × ℕ)}, hass m g es = true → ∀ e ∈ es, has m (digit g e.1) e.2 = true
  | [], _, _, he => absurd he List.not_mem_nil
  | e :: es, h, e', he => by
    rw [hass, Bool.and_eq_true] at h
    rcases List.mem_cons.1 he with rfl | he
    exacts [h.1, hass_mem h.2 e' he]

theorem ne'_spec {g i j : ℕ} (h : ne' g i j = true) : digit g i ≠ digit g j := by
  intro e; rw [ne', e, Nat.beq_refl] at h; exact absurd h (by decide)

theorem beq0 {a : ℕ} (h : (!Nat.beq a 0) = true) : a ≠ 0 := by rintro rfl; exact absurd h (by decide)

theorem geoTri_false (L : Lab A P l) (hg : P.geo = true) (hm : In l m) {g : ℕ} (h : geoTri A m g = true) : False := by
  rw [geoTri, Bool.and_eq_true] at h
  have a := adjs_mem h.1
  have b := hass_mem h.2
  have e1 := a (0, 1) (by simp); have e2 := a (1, 2) (by simp); have e3 := a (0, 2) (by simp)
  have e4 := a (3, 4) (by simp); have e5 := a (4, 5) (by simp); have e6 := a (3, 5) (by simp)
  exact L.tri hg ⟨_, _, _, _, _, _, e1, e2, e3, e4, e5, e6, has_spec hm L e1.1 (b (0, 1) (by simp)),
    has_spec hm L e2.1 (b (1, 3) (by simp)), has_spec hm L e2.2.1 (b (2, 4) (by simp)),
    has_spec hm L e4.1 (b (3, 2) (by simp)), has_spec hm L e5.1 (b (4, 3) (by simp)),
    has_spec hm L e5.2.1 (b (5, 4) (by simp))⟩

theorem geoRing_false (L : Lab A P l) (hg : P.geo = true) (hm : In l m) {g : ℕ} (h : geoRing A m g = true) : False := by
  simp only [geoRing, Bool.and_eq_true] at h
  obtain ⟨h1, h2, ⟨n1, n2, n3⟩, z1, z2, z3⟩ := h
  have a := adjs_mem h1
  have b := hass_mem h2
  have e1 := a (0, 1) (by simp); have e2 := a (2, 3) (by simp); have e3 := a (4, 5) (by simp)
  have e4 := a (1, 2) (by simp); have e5 := a (3, 4) (by simp); have e6 := a (5, 0) (by simp)
  have l0 := has_spec hm L e1.1 (b (0, digit g 6) (by simp)); have l1 := has_spec hm L e1.2.1 (b (1, digit g 6) (by simp))
  have l2 := has_spec hm L e2.1 (b (2, digit g 7) (by simp)); have l3 := has_spec hm L e2.2.1 (b (3, digit g 7) (by simp))
  have l4 := has_spec hm L e3.1 (b (4, digit g 8) (by simp)); have l5 := has_spec hm L e3.2.1 (b (5, digit g 8) (by simp))
  exact L.ring hg ⟨_, _, _, _, _, _, e1, e2, e3, e4, e5, e6, l0.trans l1.symm, l2.trans l3.symm, l4.trans l5.symm,
    ne'_spec n1, ne'_spec n2, ne'_spec n3, by rw [l0]; exact beq0 z1, by rw [l2]; exact beq0 z2, by rw [l4]; exact beq0 z3⟩

theorem geoLast_false (L : Lab A P l) (hg : P.geo = true) (hm : In l m) {g i j : ℕ}
    (hij : i = 3 ∧ j = 4 ∨ i = 4 ∧ j = 3) (h : geoLast A m g i j = true) : False := by
  simp only [geoLast, Bool.and_eq_true] at h
  obtain ⟨h1, h2, n⟩ := h
  have a := adjs_mem h1
  have b := hass_mem h2
  have e1 := a (0, 3) (by simp); have e2 := a (0, 6) (by simp); have e3 := a (3, 6) (by simp)
  have e4 := a (1, 4) (by simp); have e5 := a (1, 7) (by simp); have e6 := a (4, 7) (by simp)
  have e7 := a (1, 6) (by simp); have e8 := a (2, 5) (by simp); have e9 := a (3, 5) (by simp)
  have e10 := a (2, 7) (by simp)
  exact L.last hg i j hij ⟨_, _, _, _, _, _, _, _, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
    has_spec hm L e1.1 (b (0, 1) (by simp)), has_spec hm L e4.2.1 (b (4, 1) (by simp)),
    has_spec hm L e8.1 (b (2, 2) (by simp)), has_spec hm L e8.2.1 (b (5, 2) (by simp)),
    has_spec hm L e4.1 (b (1, i) (by simp)), has_spec hm L e2.2.1 (b (6, i) (by simp)),
    has_spec hm L e1.2.1 (b (3, j) (by simp)), has_spec hm L e5.2.1 (b (7, j) (by simp)), ne'_spec n⟩

/-! ### Commands -/

theorem cond_none {α : Type} {b : Bool} {o : Option α} {a : α} (h : cond b o none = some a) : b = true ∧ o = some a := by
  cases b
  · exact absurd h (by simp)
  · exact ⟨rfl, h⟩

theorem step_sound (L : Lab A P l) (hC : IsC A K.C) (hT : ∀ i ∈ K.T, okI A i = true) (hm : In l m) {c : ℕ}
    {st : List ℕ} (h : step P A K c m = some st) : ∃ m' ∈ st, In l m' := by
  unfold step at h
  simp only at h
  generalize Nat.shiftRight c 3 = a at h
  cases k0 : Nat.beq (Nat.land c 7) 0
  · rw [k0, Bool.cond_false] at h
    cases k1 : Nat.beq (Nat.land c 7) 1
    · rw [k1, Bool.cond_false] at h
      cases k2 : Nat.beq (Nat.land c 7) 2
      · rw [k2, Bool.cond_false] at h
        obtain ⟨hg, h⟩ := cond_none h
        obtain ⟨h, -⟩ := cond_none h
        simp only [Bool.or_eq_true] at h
        rcases h with h | h | h | h
        exacts [(geoTri_false L hg hm h).elim, (geoRing_false L hg hm h).elim,
          (geoLast_false L hg hm (Or.inl ⟨rfl, rfl⟩) h).elim, (geoLast_false L hg hm (Or.inr ⟨rfl, rfl⟩) h).elim]
      · rw [k2, Bool.cond_true] at h
        obtain ⟨h1, h2⟩ := cond_none h
        rw [Bool.and_eq_true, Bool.and_eq_true, blt_iff] at h1
        obtain ⟨a10, r0, nt⟩ := h1
        obtain rfl := Option.some.inj h2
        have hr : row A a ≠ 0 := beq0 r0
        obtain ⟨b, hb⟩ : ∃ y, Ad A a y := by
          have : tb (row A a) (Nat.log2 (row A a)) = true := by rw [tb_eq]; exact Nat.testBit_log2 hr
          obtain ⟨y, -, h⟩ := (tb_row L.shape a10).1 this
          exact ⟨y, h⟩
        rcases L.cov a ⟨b, hb⟩ with ⟨y, z, h1, h2, h3⟩ | ⟨y, h1, h2, h3⟩
        · exact (noTri_spec L nt h1 h2 h3).elim
        · exact in_pr L hC hm a10 h1.2.1 ((row_bit L.shape a10).2 h1) h2 L.pos.2 h3
    · rw [k1, Bool.cond_true] at h
      split at h
      swap
      · exact absurd h (by simp)
      rename_i i S hi hS
      obtain rfl := Option.some.inj h
      have hI := okI_spec L (hT i (nth?_mem hi))
      have hSm := nth?_mem hS
      obtain ⟨p1, p2⟩ := L.pos.1 S hSm
      rcases L.fail S hSm (fun x => tb i (7 * x) = true) hI.1 hI.2 with ⟨x, hx, ix, hl⟩ | ⟨x, y, a, e, hl, ix, iy⟩
      · obtain ⟨m', h1, h2⟩ := in_sing L hC hm hx ix p1 hl
        exact ⟨m', List.mem_append_left _ h1, h2⟩
      · have ix := Bool.eq_false_iff.2 ix
        have iy := Bool.eq_false_iff.2 iy
        have key : ∃ m' ∈ cutAt A K.C P.mt m i S.2 pts, In l m' := by
          rcases lt_trichotomy x y with h | h | h
          · exact in_cutAt L hC hm h a e ix iy p2 hl (mem_pts a.1)
          · subst h
            obtain ⟨b, hb⟩ : ∃ b, Ad A x b := ⟨x, a⟩
            exact absurd a (fun _ => by
              rcases hI.2 x x x a a a with h | h | h <;> exact absurd (h.symm.trans ix) (by decide))
          · exact in_cutAt L hC hm h (L.symm _ _ a) e.symm iy ix p2 (e ▸ hl) (mem_pts a.2.1)
        obtain ⟨m', h1, h2⟩ := key
        exact ⟨m', List.mem_append_right _ h1, h2⟩
  · rw [k0, Bool.cond_true] at h
    obtain ⟨h1, h⟩ := cond_none h
    obtain ⟨h2, -⟩ := cond_none h
    rw [blt_iff] at h2
    have h3 := hm _ h2
    have h2' := L.le _ h2
    have h4 := zero_bits h1 (l (Nat.land a 15))
    generalize Nat.land a 15 = x at h2 h2' h3 h4
    rw [tb_and, tb_shr, show tb 127 (l x) = true by
      rw [tb_eq, show 127 = 2 ^ 7 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simp; omega,
      Bool.and_true] at h4
    exact absurd (h3.symm.trans h4) (by decide)

theorem run_sound (L : Lab A P l) (hC : IsC A K.C) (hT : ∀ i ∈ K.T, okI A i = true) :
    ∀ {f p : ℕ} {st : List ℕ}, run P A K f p st = true → ∀ m ∈ st, ¬In l m
  | _, _, [], _, _, hm => absurd hm List.not_mem_nil
  | 0, _, _ :: _, h, _, _ => absurd h (by simp [run])
  | f + 1, p, m :: st, h, m', hm => by
    rw [run] at h
    split at h
    · exact absurd h (by simp)
    · rename_i l' hs
      have ih := run_sound L hC hT h
      rcases List.mem_cons.1 hm with rfl | hm
      · intro hi
        obtain ⟨m1, h1, h2⟩ := step_sound L hC hT hi hs
        exact ih m1 (List.mem_append_left _ h1) h2
      · exact ih m' (List.mem_append_right _ hm)

theorem log_bit {r : ℕ} (h : r ≠ 0) : tb r (Nat.log2 r) = true := by rw [tb_eq]; exact Nat.testBit_log2 h

/-- One point less. -/
theorem drop_bit {r b : ℕ} (hb : tb r b = true) (h : b ≠ Nat.log2 r) :
    tb (Nat.xor r (Nat.shiftLeft 1 (Nat.log2 r))) b = true := by
  rw [tb_xor, tb_one, hb]; simp [h]

theorem one_spec {r : ℕ} (h : one r = true) {b d : ℕ} (hb : tb r b = true) (hd : tb r d = true) : b = d := by
  rw [one, Bool.or_eq_true] at h
  have key : ∀ {b}, tb r b = true → b = Nat.log2 r := by
    intro b hb
    rcases h with h | h
    · rw [zero_bits h] at hb; exact absurd hb (by decide)
    · by_contra hne
      have := drop_bit hb hne
      rw [zero_bits h] at this; exact absurd this (by decide)
  rw [key hb, key hd]

theorem two_spec {r : ℕ} (h : two r = true) {b d e : ℕ} (hb : tb r b = true) (hd : tb r d = true) (he : tb r e = true)
    (h1 : b ≠ d) (h2 : b ≠ e) (h3 : d ≠ e) : False := by
  simp only [two, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [zero_bits h] at hb; exact absurd hb (by decide)
  have h' : one (Nat.xor r (Nat.shiftLeft 1 (Nat.log2 r))) = true := by rw [one, Bool.or_eq_true]; exact h
  by_cases eb : b = Nat.log2 r
  · exact h3 (one_spec h' (drop_bit hd fun k => h1 (eb.trans k.symm)) (drop_bit he fun k => h2 (eb.trans k.symm)))
  by_cases ed : d = Nat.log2 r
  · exact h2 (one_spec h' (drop_bit hb eb) (drop_bit he fun k => h3 (ed.trans k.symm)))
  exact h1 (one_spec h' (drop_bit hb eb) (drop_bit hd ed))

theorem in_start (L : Lab A P l) : ∀ {xs : List ℕ} {m : ℕ}, (∀ x ∈ xs, x < 10) → In l m → In l (start A xs m)
  | [], _, _, hm => hm
  | x :: xs, m, hx, hm => by
    rw [start]
    refine in_start L (fun y hy => hx y (List.mem_cons_of_mem _ hy)) ?_
    have h10 := hx x List.mem_cons_self
    cases e : two (row A x)
    · exact hm
    · rw [Bool.cond_true]
      intro y hy
      rw [tb_clr, hm y hy, tb_one, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]
      intro k
      have k : 7 * y + l y = 7 * x := k
      have := L.le y hy
      have : y = x := by omega
      subst this
      obtain ⟨b, d, e', n1, n2, n3, a1, a2, a3⟩ := L.deg0 y hy (by omega)
      exact two_spec e ((row_bit L.shape hy).2 a1) ((row_bit L.shape hy).2 a2) ((row_bit L.shape hy).2 a3)
        (by omega) (by omega) (by omega)

/-- **A graph that passes the check has no bad board.** -/
theorem okG_sound (h : okG P A K = true) (L : Lab A P l) : False := by
  rw [okG, Bool.and_eq_true, Bool.and_eq_true] at h
  exact run_sound L (isC_of L.shape h.1) (List.all_eq_true.1 h.2.1) h.2.2 _ List.mem_cons_self
    (in_start L (by decide) L.ini)

end

end OneSide.Machine
