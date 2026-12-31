import FourLoose.GenData

/-!
# Which rows are impossible when no base is over-determined

`refG`: for `u³ - u - 1 ≠ 0`, by exact polynomials.  `refB datP.P banP`: for the root of `u³ - u - 1`, by approximate values.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FourLoose

/-- `q` for the three numbers in increasing order. -/
def srt (q : ℕ → ℕ → ℕ → Bool) (i a b : ℕ) : Bool :=
  if Nat.ble i a then (if Nat.ble a b then q i a b else if Nat.ble i b then q i b a else q b i a)
  else (if Nat.ble i b then q a i b else if Nat.ble a b then q a b i else q b a i)

/-- `(x, y, z)` is a permutation of `(i, a, b)`. -/
def P6 (x y z i a b : ℕ) : Prop := (x = i ∧ y = a ∧ z = b) ∨ (x = i ∧ y = b ∧ z = a) ∨ (x = b ∧ y = i ∧ z = a) ∨ (x = a ∧ y = i ∧ z = b) ∨ (x = a ∧ y = b ∧ z = i) ∨
  (x = b ∧ y = a ∧ z = i)

lemma srt_eq (q : ℕ → ℕ → ℕ → Bool) (i a b : ℕ) : ∃ x y z, x ≤ y ∧ y ≤ z ∧ srt q i a b = q x y z ∧ P6 x y z i a b := by
  unfold srt P6
  split_ifs with h1 h2 h3 h4 h5 <;> simp only [Nat.ble_eq] at *
  · exact ⟨i, a, b, h1, h2, rfl, by simp⟩
  · exact ⟨i, b, a, h3, by omega, rfl, by simp⟩
  · exact ⟨b, i, a, by omega, h1, rfl, by simp⟩
  · exact ⟨a, i, b, by omega, h4, rfl, by simp⟩
  · exact ⟨a, b, i, h5, by omega, rfl, by simp⟩
  · exact ⟨b, a, i, by omega, by omega, rfl, by simp⟩

/-- The bit `z` in the table `M` at `x`, `y`. -/
def bt (M : List (List ℕ)) (x y z : ℕ) : Bool := Nat.testBit ((M.getD x []).getD y 0) z

/-! ### Certificates -/

/-- Three rays that are not in `triM` are never in one plane. -/
def triB (q : ℕ × ℕ) : CR → Bool
  | .mk t₃ _ _ => zipC (fun c p => bt triM q.1 q.2 c || pcB false (fun _ _ => false) (p3 q.1 q.2 c) p) (cases3 q.1 q.2) t₃

theorem tri_ok : zipC triB sprs certs = true := by decide +kernel

/-- `T V det² - 4 ⟨a, b⟩ ⟨b, c⟩ ⟨a, c⟩`. -/
def pl (a b c : ℕ) : List ℤ := psub (pmul (pmul pT pV) (pmul (p3 a b c) (p3 a b c))) (psc 4 (pmul (gp a b) (pmul (gp b c) (gp a c))))

theorem low_ok : ((List.range 17).all fun a => (List.range 17).all fun b => (List.range 17).all fun c => !bt lowM a b c ||
    (Nat.blt a b && Nat.blt b c && isPos 10000 16181 10000 (psc (-1) (pl a b c)))) = true := by decide +kernel

/-- The pairs that are not joined in the ten bases. -/
def npr : List (ℕ × ℕ) := prs.filter fun q => !Nat.testBit (am q.1) q.2

theorem nz_ok : zipC (fun q p => pcB false (fun _ _ => false) (gp q.1 q.2) p) npr nzC = true := by decide +kernel

variable {X : ℕ → E} {y : Fin 4 → Fin 3 → E} {u : ℝ} {L : E ≃ₗ[ℝ] V3}

lemma gr_comm (u : ℝ) (i j : ℕ) : gr u i j = gr u j i := form_comm _ _ _

section
variable (h : Config X y u L) (hP : u ^ 3 - u - 1 ≠ 0)
include h hP

/-- Rays that are not joined in the ten bases are not at a right angle. -/
lemma Config.nonorth {i j : ℕ} (ij : i < j) (hj : j < 17) (n : Nat.testBit (am i) j = false) : ⟪X i, X j⟫_ℝ ≠ 0 := by
  obtain ⟨p, -, hp⟩ := zipC_mem nz_ok (i, j) (List.mem_filter.2 ⟨prs_mem ij hj, by simp [n]⟩)
  obtain ⟨c, c0, e⟩ := h.inner_gr (show i < 17 by omega) hj
  rw [e]
  refine mul_ne_zero c0 fun g => ?_
  rcases pcB_ev hp h.h1 h.h2 hP (by rw [gp_ev u (by omega) hj]; exact g) with h | ⟨A, n, h, -, -⟩ <;> simp at h

/-- Three rays in one slot are in `triM`. -/
lemma Config.tri {a : Fin 4} {p : Fin 3} {i j m : ℕ} (hi : i < 17) (hj : j < 17) (hm : m < 17) (ij : i ≠ j) (im : i ≠ m) (jm : j ≠ m) (c1 : con X (y a) p i)
    (c2 : con X (y a) p j) (c3 : con X (y a) p m) : srt (bt triM) i j m = true := by
  obtain ⟨x, v, z, xv, vz, e, per⟩ := srt_eq (bt triM) i j m
  rw [e]
  have all : (x < 17 ∧ v < 17 ∧ z < 17) ∧ (x ≠ v ∧ x ≠ z ∧ v ≠ z) ∧ con X (y a) p x ∧ con X (y a) p v ∧ con X (y a) p z := by
    rcases per with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      exact ⟨⟨by assumption, by assumption, by assumption⟩, ⟨by omega, by omega, by omega⟩, by assumption, by assumption, by assumption⟩
  obtain ⟨⟨hx, hv, hz⟩, ⟨n1, n2, n3⟩, d1, d2, d3⟩ := all
  have s1 := h.same hx hv n1 d1 d2; have s2 := h.same hx hz n2 d1 d3; have s3 := h.same hv hz n3 d2 d3
  obtain ⟨⟨t₃, t₂, t₁⟩, -, hc⟩ := zipC_mem tri_ok (x, v) (sprs_mem (by omega) hv s1)
  obtain ⟨p', -, hp⟩ := zipC_mem hc z (by simp [cases3, hz, show v < z by omega, s2, s3])
  rcases Bool.or_eq_true _ _ ▸ hp with hp | hp
  · exact hp
  · exfalso
    have g := three_one (h.off a).ne (h.off a).orth ((h.con_bas hx a _).2 d1) ((h.con_bas hv a _).2 d2) ((h.con_bas hz a _).2 d3)
    simp only [h.bas_inner] at g
    rw [p3_ev] at g
    have T : u ^ 2 - 1 ≠ 0 := by nlinarith [h.h1]
    have V : 1 + u - u ^ 2 ≠ 0 := by linarith [h.h2]
    rcases pcB_ev hp h.h1 h.h2 hP (by simpa [T, V] using g) with h | ⟨A, n, h, -, -⟩ <;> simp at h
end

/-- The inequality for one contact in each slot. -/
lemma Config.low (h : Config X y u L) {a : Fin 4} {p q r : Fin 3} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) {i j m : ℕ} (hi : i < 17) (hj : j < 17) (hm : m < 17)
    (c1 : con X (y a) p i) (c2 : con X (y a) q j) (c3 : con X (y a) r m) : srt (bt lowM) i j m = false := by
  rw [← Bool.not_eq_true]
  intro e
  obtain ⟨x, v, z, xv, vz, e', per⟩ := srt_eq (bt lowM) i j m
  rw [e'] at e
  have i1 := one_one_one (h.off a).ne (h.off a).orth pq pr qr ((h.con_bas hi a _).2 c1) ((h.con_bas hj a _).2 c2) ((h.con_bas hm a _).2 c3)
  simp only [h.bas_inner] at i1
  have hx : x < 17 ∧ v < 17 ∧ z < 17 := by
    rcases per with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨by assumption, by assumption, by assumption⟩
  have c := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 low_ok x (List.mem_range.2 hx.1)) v (List.mem_range.2 hx.2.1)) z (List.mem_range.2 hx.2.2)
  rw [e] at c
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at c
  have k := isPos_ev (by norm_num) c.2 (u := u) (by push_cast; linarith [h.h1]) (by push_cast; nlinarith [h.h1, h.h2])
  have g := p3_ev u x v z
  rw [pev_sc, pl, pev_sub, pev_mul, pev_mul, pev_mul, pev_sc, pev_mul, pev_mul, gp_ev u hx.1 hx.2.1, gp_ev u hx.2.1 hx.2.2, gp_ev u hx.1 hx.2.2] at k
  have eT : pev pT u = u ^ 2 - 1 := by simp only [pT, pev]; push_cast; ring
  have eV : pev pV u = 1 + u - u ^ 2 := by simp only [pV, pev]; push_cast; ring
  rw [eT, eV] at k
  have sy : gram (gr u x x) (gr u v v) (gr u z z) (gr u x v) (gr u v z) (gr u x z) - 4 * gr u x v * gr u v z * gr u x z =
      gram (gr u i i) (gr u j j) (gr u m m) (gr u i j) (gr u j m) (gr u i m) - 4 * gr u i j * gr u j m * gr u i m := by
    rcases per with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rfl
    · rw [gr_comm u v z]; unfold gram; ring
    · rw [gr_comm u x v, gr_comm u x z]; unfold gram; ring
    · rw [gr_comm u x v]; unfold gram; ring
    · rw [gr_comm u v z, gr_comm u x z]; unfold gram; ring
    · rw [gr_comm u x v, gr_comm u v z, gr_comm u x z]; unfold gram; ring
  rw [← sy, g] at i1
  have e4 : pev [] u = 0 := rfl
  change 0 < ((-1 : ℤ) : ℝ) * ((u ^ 2 - 1) * (1 + u - u ^ 2) * (pev (p3 x v z) u * pev (p3 x v z) u) - ((4 : ℤ) : ℝ) * (gr u x v * (gr u v z * gr u x z))) at k
  push_cast at k
  nlinarith [i1, k]

/-! ### The test -/

/-- One of the four types for all `u`, in any order. -/
def zz4 (i a c d : ℕ) : Bool := let p := Nat.min i a; let q := Nat.max i a; let r := Nat.min c d; let s := Nat.max c d; z22 p q r s || z22 r s p q

def ne (a b : ℕ) : Bool := !Nat.beq a b

/-- Three different members. -/
def tr3 (l : List ℕ) : Bool := l.any fun a => anyPair (fun b c => ne a b && ne a c && ne b c) l

/-- **Impossible rows for `u³ - u - 1 ≠ 0`**, if no base is over-determined. -/
def refG (i : ℕ) (A B C : List ℕ) : Bool :=
  anyPair (fun a b => ne i a && ne i b && ne a b && (!srt (bt triM) i a b || !B.isEmpty || !C.isEmpty)) A || tr3 B || tr3 C ||
  A.any (fun a => ne i a && (anyPair (fun c d => ne c d && !zz4 i a c d) B || anyPair (fun c d => ne c d && !zz4 i a c d) C || (!B.isEmpty && !C.isEmpty))) ||
  (!C.isEmpty && anyPair ne B) || (!B.isEmpty && anyPair ne C) || B.any fun a => C.any fun b => srt (bt lowM) i a b

lemma ne_iff {a b : ℕ} : ne a b = true ↔ a ≠ b := by simp [ne, beqF]

lemma nonempty {l : List ℕ} (h : l.isEmpty = false) : ∃ a, a ∈ l := by cases l with
  | nil => simp at h
  | cons a l => exact ⟨a, by simp⟩

/-- **`refG` only rejects impossible rows.** -/
theorem refG_sound (h : Config X y u L) (hP : u ^ 3 - u - 1 ≠ 0) {a : Fin 4} (no : ∀ k a' b c d, ¬Hit X y u a k a' b c d) (p q r : Fin 3) (pq : p ≠ q) (pr : p ≠ r)
    (qr : q ≠ r) (i : ℕ) (A B C : List ℕ) (hr : refG i A B C = true) (hi : i < 17 ∧ con X (y a) p i) (hA : ∀ m ∈ A, m < 17 ∧ con X (y a) p m)
    (hB : ∀ m ∈ B, m < 17 ∧ con X (y a) q m) (hC : ∀ m ∈ C, m < 17 ∧ con X (y a) r m) : False := by
  -- three in one slot and one in another
  have T3 : ∀ {p q : Fin 3} {i j m n : ℕ}, p ≠ q → i ≠ j → i ≠ m → j ≠ m → (i < 17 ∧ con X (y a) p i) → (j < 17 ∧ con X (y a) p j) → (m < 17 ∧ con X (y a) p m) →
      (n < 17 ∧ con X (y a) q n) → False := fun {p q i j m n} pq ij im jm hi hj hm hn => by
    have go : ∀ {i j m : ℕ}, i < j → j < m → (i < 17 ∧ con X (y a) p i) → (j < 17 ∧ con X (y a) p j) → (m < 17 ∧ con X (y a) p m) → False := fun ij jm hi hj hm =>
      h.three hP no pq hi.1 hj.1 hm.1 hn.1 ij jm hi.2 hj.2 hm.2 hn.2
    rcases lt_or_gt_of_ne ij with l1 | l1 <;> rcases lt_or_gt_of_ne im with l2 | l2 <;> rcases lt_or_gt_of_ne jm with l3 | l3 <;>
      first
      | exact go l1 l3 hi hj hm
      | exact go l2 l3 hi hm hj
      | exact go l2 l1 hm hi hj
      | exact go l1 l2 hj hi hm
      | exact go l3 l2 hj hm hi
      | exact go l3 l1 hm hj hi
      | omega
  have T1 : ∀ {p q r : Fin 3} {i j m n : ℕ}, p ≠ q → p ≠ r → q ≠ r → i ≠ j → (i < 17 ∧ con X (y a) p i) → (j < 17 ∧ con X (y a) p j) → (m < 17 ∧ con X (y a) q m) →
      (n < 17 ∧ con X (y a) r n) → False := fun pq pr qr ij hi hj hm hn => by
    rcases lt_or_gt_of_ne ij with l | l
    · exact h.one hP no pq pr qr hi.1 hj.1 hm.1 hn.1 l hi.2 hj.2 hm.2 hn.2
    · exact h.one hP no pq pr qr hj.1 hi.1 hm.1 hn.1 l hj.2 hi.2 hm.2 hn.2
  have T2 : ∀ {q : Fin 3} {j m n : ℕ}, p ≠ q → i ≠ j → m ≠ n → (j < 17 ∧ con X (y a) p j) → (m < 17 ∧ con X (y a) q m) → (n < 17 ∧ con X (y a) q n) → zz4 i j m n = true :=
      fun {q j m n} pq ij mn hj hm hn => by
    have mm : ∀ {p : Fin 3} {i j : ℕ}, i ≠ j → (i < 17 ∧ con X (y a) p i) → (j < 17 ∧ con X (y a) p j) → Nat.min i j < Nat.max i j ∧ (Nat.min i j < 17 ∧ con X (y a) p (Nat.min i j)) ∧
        (Nat.max i j < 17 ∧ con X (y a) p (Nat.max i j)) := fun {p i j} ij hi hj => by
      rcases lt_or_gt_of_ne ij with l | l
      · rw [show Nat.min i j = i from min_eq_left l.le, show Nat.max i j = j from max_eq_right l.le]; exact ⟨l, hi, hj⟩
      · rw [show Nat.min i j = j from min_eq_right l.le, show Nat.max i j = i from max_eq_left l.le]; exact ⟨l, hj, hi⟩
    obtain ⟨l1, a1, a2⟩ := mm ij hi hj
    obtain ⟨l2, b1, b2⟩ := mm mn hm hn
    simp only [zz4, Bool.or_eq_true]
    exact h.two hP no pq a1.1 a2.1 b1.1 b2.1 l1 l2 a1.2 a2.2 b1.2 b2.2
  have three : ∀ {q : Fin 3} {B : List ℕ}, p ≠ q → (∀ m ∈ B, m < 17 ∧ con X (y a) q m) → tr3 B = true → False := fun pq hB e => by
    simp only [tr3, List.any_eq_true] at e
    obtain ⟨m, hm, e⟩ := e
    obtain ⟨n, hn, k, hk, e⟩ := anyPair_spec e
    simp only [Bool.and_eq_true, ne_iff] at e
    exact T3 pq.symm e.1.1 e.1.2 e.2 (hB m hm) (hB n hn) (hB k hk) hi
  simp only [refG, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hr
  rcases hr with (((((hr | hr) | hr) | ⟨m, hm, n, hr⟩) | ⟨hc, hr⟩) | ⟨hb, hr⟩) | ⟨m, hm, n, hn, hr⟩
  · obtain ⟨m, hm, n, hn, e⟩ := anyPair_spec hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ne_iff] at e
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, (e | e) | e⟩ := e
    · have := h.tri hP hi.1 (hA m hm).1 (hA n hn).1 e1 e2 e3 hi.2 (hA m hm).2 (hA n hn).2
      rw [e] at this; simp at this
    · obtain ⟨k, hk⟩ := nonempty e; exact T3 pq e1 e2 e3 hi (hA m hm) (hA n hn) (hB k hk)
    · obtain ⟨k, hk⟩ := nonempty e; exact T3 pr e1 e2 e3 hi (hA m hm) (hA n hn) (hC k hk)
  · exact three pq hB hr
  · exact three pr hC hr
  · rw [ne_iff] at n
    rcases hr with (hr | hr) | ⟨h1, h2⟩
    · obtain ⟨c, hc, d, hd, e⟩ := anyPair_spec hr
      simp only [Bool.and_eq_true, Bool.not_eq_true', ne_iff] at e
      have := T2 pq n e.1 (hA m hm) (hB c hc) (hB d hd)
      rw [e.2] at this; simp at this
    · obtain ⟨c, hc, d, hd, e⟩ := anyPair_spec hr
      simp only [Bool.and_eq_true, Bool.not_eq_true', ne_iff] at e
      have := T2 pr n e.1 (hA m hm) (hC c hc) (hC d hd)
      rw [e.2] at this; simp at this
    · obtain ⟨b, hb⟩ := nonempty h1; obtain ⟨c, hc⟩ := nonempty h2
      exact T1 pq pr qr n hi (hA m hm) (hB b hb) (hC c hc)
  · obtain ⟨c, hc⟩ := nonempty hc
    obtain ⟨m, hm, n, hn, e⟩ := anyPair_spec hr
    exact T1 pq.symm qr pr (ne_iff.1 e) (hB m hm) (hB n hn) hi (hC c hc)
  · obtain ⟨b, hb⟩ := nonempty hb
    obtain ⟨m, hm, n, hn, e⟩ := anyPair_spec hr
    exact T1 pr.symm qr.symm pq (ne_iff.1 e) (hC m hm) (hC n hn) hi (hB b hb)
  · have := h.low pq pr qr hi.1 (hB m hm).1 (hC n hn).1 hi.2 (hB m hm).2 (hC n hn).2
    rw [hr] at this; simp at this

end FourLoose
