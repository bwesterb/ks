import FourLoose.Canon
import FourLoose.Statement

/-!
# Polynomials in the parameter and the sign test

Polynomials are lists of whole numbers, lowest degree first.  `sgn A B C p`: `p` has no zero between `A / C` and `B / C`, since all coefficients of
`(C + C s) ^ n p((A + B s) / (C + C s))` have one sign.
-/

namespace FourLoose

/-- The value of a polynomial. -/
def pev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: p, u => a + u * pev p u

def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

def psc (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => c * a :: psc c p

def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => padd (psc a q) (0 :: pmul p q)

def psub (p q : List ℤ) : List ℤ := padd p (psc (-1) q)

lemma pev_add (u : ℝ) : ∀ p q, pev (padd p q) u = pev p u + pev q u
  | [], q => by simp [padd, pev]
  | a :: p, [] => by simp [padd, pev]
  | a :: p, b :: q => by simp only [padd, pev, pev_add u p q]; push_cast; ring

lemma pev_sc (u : ℝ) (c : ℤ) : ∀ p, pev (psc c p) u = c * pev p u
  | [] => by simp [psc, pev]
  | a :: p => by simp only [psc, pev, pev_sc u c p]; push_cast; ring

lemma pev_mul (u : ℝ) : ∀ p q, pev (pmul p q) u = pev p u * pev q u
  | [], q => by simp [pmul, pev]
  | a :: p, q => by simp only [pmul, pev_add, pev_sc, pev, pev_mul u p q]; push_cast; ring

lemma pev_sub (u : ℝ) (p q : List ℤ) : pev (psub p q) u = pev p u - pev q u := by
  rw [psub, pev_add, pev_sc]; push_cast; ring

/-- The two polynomials agree (up to zeros at the end). -/
def isZ : List ℤ → Bool
  | [] => true
  | a :: p => decide (a = 0) && isZ p

lemma isZ_ev (u : ℝ) : ∀ {p}, isZ p = true → pev p u = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [isZ, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [pev, h.1, isZ_ev u h.2]; simp

/-- `C ^ n (1 + s) ^ n p((A + B s) / (C + C s))` and `C ^ n (1 + s) ^ n`, `n` the length of `p`. -/
def hom (A B C : ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | a :: p =>
    match hom A B C p with
    | (h, d) => match padd (psc C d) (0 :: psc C d) with
      | d' => (padd (psc a d') (padd (psc A h) (0 :: psc B h)), d')

lemma hom_ev {A B C : ℤ} {s u : ℝ} (h : C * (1 + s) * u = A + B * s) :
    ∀ p, pev (hom A B C p).2 s = (C * (1 + s)) ^ p.length ∧ pev (hom A B C p).1 s = (C * (1 + s)) ^ p.length * pev p u
  | [] => by simp [hom, pev]
  | a :: p => by
    obtain ⟨h1, h2⟩ := hom_ev h p
    simp only [hom, pev_add, pev_sc, pev, h1, h2, List.length_cons, pow_succ]
    constructor
    · push_cast; ring
    · have : (A : ℝ) * ((C * (1 + s)) ^ p.length * pev p u) + ((0 : ℤ) + s * (B * ((C * (1 + s)) ^ p.length * pev p u))) =
          (C * (1 + s)) ^ p.length * pev p u * (A + B * s) := by push_cast; ring
      rw [this, ← h]; push_cast; ring

/-- All coefficients are `≥ 0`, one is not `0`. -/
def pos : List ℤ → Bool
  | [] => false
  | a :: p => (decide (0 < a) && nn p) || (decide (a = 0) && pos p)
where nn : List ℤ → Bool
  | [] => true
  | a :: p => decide (0 ≤ a) && nn p

lemma nn_ev {s : ℝ} (hs : 0 < s) : ∀ {p}, pos.nn p = true → 0 ≤ pev p s
  | [], _ => le_rfl
  | a :: p, h => by
    simp only [pos.nn, Bool.and_eq_true, decide_eq_true_eq] at h
    have := nn_ev hs h.2
    have h1 : (0 : ℝ) ≤ a := by exact_mod_cast h.1
    rw [pev]; positivity

lemma pos_ev {s : ℝ} (hs : 0 < s) : ∀ {p}, pos p = true → 0 < pev p s
  | [], h => by simp [pos] at h
  | a :: p, h => by
    simp only [pos, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := nn_ev hs h2
      have h1' : (0 : ℝ) < a := by exact_mod_cast h1
      rw [pev]; positivity
    · have := pos_ev hs h2
      rw [pev, h1]; simp; positivity

/-- **The sign test**: `p > 0` between `A / C` and `B / C`. -/
def isPos (A B C : ℤ) (p : List ℤ) : Bool := pos (hom A B C p).1

lemma isPos_ev {A B C : ℤ} (hC : 0 < C) {p : List ℤ} (h : isPos A B C p = true) {u : ℝ} (h1 : (A : ℝ) < C * u) (h2 : C * u < B) : 0 < pev p u := by
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have hb : (0 : ℝ) < B - C * u := by linarith
  let s : ℝ := (C * u - A) / (B - C * u)
  have hs : 0 < s := div_pos (by linarith) hb
  have e : C * (1 + s) * u = A + B * s := by simp only [s]; field_simp; ring
  have k := (hom_ev e p).2
  have := pos_ev hs h
  rw [k] at this
  exact (mul_pos_iff_of_pos_left (by positivity)).1 this

/-- `p` has no zero between `A / C` and `B / C`. -/
def sgn (A B C : ℤ) (p : List ℤ) : Bool := isPos A B C p || isPos A B C (psc (-1) p)

lemma sgn_ev {A B C : ℤ} (hC : 0 < C) {p : List ℤ} (h : sgn A B C p = true) {u : ℝ} (h1 : (A : ℝ) < C * u) (h2 : C * u < B) : pev p u ≠ 0 := by
  rw [sgn, Bool.or_eq_true] at h
  rcases h with h | h
  · exact (isPos_ev hC h h1 h2).ne'
  · have := isPos_ev hC h h1 h2
    rw [pev_sc] at this
    intro e; rw [e] at this; simp at this

/-! ### Certificates -/

/-- `1 + u - u²`. -/
def pV : List ℤ := [1, 1, -1]
/-- `u³ - u - 1`. -/
def pP : List ℤ := [-1, -1, 0, 1]
/-- `u² - 1`. -/
def pT : List ℤ := [-1, 0, 1]

def ppow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => pmul p (ppow p n)

lemma pev_pow (u : ℝ) (p : List ℤ) : ∀ n, pev (ppow p n) u = pev p u ^ n
  | 0 => by simp [ppow, pev]
  | n + 1 => by rw [ppow, pev_mul, pev_pow u p n, pow_succ]; ring

/-- Why a polynomial `p` vanishes nowhere, or where: `p = V ^ i P ^ j q`; `q` has no zero (tested in one or two parts), or only between `a / 2 ^ 120` and
`(a + 1) / 2 ^ 120`; then `n` is the number of the case. -/
inductive PC
  | zero
  | pos (i j : ℕ) (q : List ℤ)
  | two (i j : ℕ) (q : List ℤ) (m : ℤ)
  | root (i j : ℕ) (q : List ℤ) (a : ℤ) (n : ℕ)

/-- `2 ^ 120`. -/
abbrev C120 : ℤ := 1329227995784915872903807060280344576
/-- A bound for `u`: `1.6181 * 2 ^ 120`, rounded up. -/
abbrev top120 : ℤ := 2150823819979572373945650204239625559

/-- `p = V ^ i P ^ j q`. -/
def fac (p : List ℤ) (i j : ℕ) (q : List ℤ) : Bool := isZ (psub p (pmul (pmul (ppow pV i) (ppow pP j)) q))

/-- The certificate is right.  `z`: `p` may vanish identically; `hd n a`: the case `n` belongs to the root near `a / 2 ^ 120`. -/
def pcB (z : Bool) (hd : ℕ → ℤ → Bool) (p : List ℤ) : PC → Bool
  | .zero => isZ p && z
  | .pos i j q => fac p i j q && sgn 10000 16181 10000 q
  | .two i j q m => fac p i j q && sgn 10000 (m + 1) 10000 q && sgn m 16181 10000 q
  | .root i j q a n => fac p i j q && sgn C120 a C120 q && sgn (a + 1) top120 C120 q && hd n a

/-- **What the certificates show**, if `P` is not zero. -/
lemma pcB_ev {z : Bool} {hd : ℕ → ℤ → Bool} {p : List ℤ} {c : PC} (h : pcB z hd p c = true) {u : ℝ} (h1 : 1 < u) (h2 : u ^ 2 < 1 + u) (hP : u ^ 3 - u - 1 ≠ 0)
    (hp : pev p u = 0) : z = true ∨ ∃ a n, hd n a = true ∧ (a : ℝ) ≤ 2 ^ 120 * u ∧ 2 ^ 120 * u ≤ a + 1 := by
  have h3 : u < 16181 / 10000 := by nlinarith
  have f : ∀ {i j q}, fac p i j q = true → pev q u = 0 := fun {i j q} hf => by
    have := isZ_ev u hf
    rw [pev_sub, pev_mul, pev_mul, pev_pow, pev_pow, hp, zero_sub, neg_eq_zero] at this
    have hV : pev pV u ≠ 0 := by simp only [pV, pev]; push_cast; nlinarith
    have hP' : pev pP u ≠ 0 := by simp only [pP, pev]; push_cast; intro e; exact hP (by linarith)
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (pow_ne_zero _ hV) (pow_ne_zero _ hP'))
  cases c with
  | zero => exact Or.inl (Bool.and_eq_true _ _ ▸ h).2
  | pos i j q =>
    simp only [pcB, Bool.and_eq_true] at h
    exact absurd (f h.1) (sgn_ev (by norm_num) h.2 (by push_cast; linarith) (by push_cast; linarith))
  | two i j q m =>
    simp only [pcB, Bool.and_eq_true] at h
    rcases lt_or_ge ((10000 : ℤ) * u) ((m + 1 : ℤ) : ℝ) with k | k
    · exact absurd (f h.1.1) (sgn_ev (by norm_num) h.1.2 (by push_cast; linarith) k)
    · exact absurd (f h.1.1) (sgn_ev (by norm_num) h.2 (by push_cast at *; linarith) (by push_cast; linarith))
  | root i j q a n =>
    simp only [pcB, Bool.and_eq_true] at h
    refine Or.inr ⟨a, n, h.2, ?_, ?_⟩ <;> by_contra k <;> push Not at k
    · exact sgn_ev (by norm_num) h.1.1.2 (u := u) (by push_cast; linarith) (by push_cast; linarith) (f h.1.1.1)
    · exact sgn_ev (by norm_num) h.1.2 (u := u) (by push_cast; linarith) (by push_cast; linarith) (f h.1.1.1)

/-! ### The active rays -/

/-- The table of the active rays as polynomials. -/
def rayP : List (List ℤ × List ℤ × List ℤ) := [
  ([], [0, 1], [1]), ([1], [], []), ([], [], [1]), ([1], [-1, 0, 1], []), ([-1], [1], [-1]),
  ([-1, -1, 1], [1, 1, -2, -1, 1], [0, -1, 0, 1]), ([-1], [1], []), ([], [1], []), ([1, 1, -1], [], [1, 0, -1]),
  ([1, 1], [-1, -1, 1], [0, 1]), ([-1, -1, 1], [1, 1, -1], [0, 0, 1]), ([], [-1, -1, 1], [0, 1]), ([-1], [0, -1], [-1]),
  ([1], [-1, 0, 1], [0, 1]), ([1], [], [1]), ([1, 1, -1], [-1, -1, 2], [0, 1, -1]), ([-1], [0, -1, 1], [-1, 1])]

/-- The ray `i` as polynomials. -/
def rp (i : ℕ) : List ℤ × List ℤ × List ℤ := rayP.getD i ([], [], [])

/-- The ray `i` for the parameter `u`. -/
def rv (u : ℝ) (i : ℕ) : V3 := (pev (rp i).1 u, pev (rp i).2.1 u, pev (rp i).2.2 u)

lemma ray_rv (u : ℝ) (i : Fin 17) : ray u i = rv u i := by
  fin_cases i <;> simp [ray, rv, rp, rayP, pev] <;> (try constructor) <;> (try constructor) <;> (try constructor) <;> ring

/-- The inner product of two rays as a polynomial. -/
def gpc (p q : List ℤ × List ℤ × List ℤ) : List ℤ := padd (pmul pT (pmul p.1 q.1)) (padd (pmul p.2.1 q.2.1) (pmul pV (pmul p.2.2 q.2.2)))

lemma gpc_ev (u : ℝ) (i j : ℕ) : pev (gpc (rp i) (rp j)) u = form u (rv u i) (rv u j) := by
  simp only [gpc, pev_add, pev_mul, form, rv, pT, pV, pev]; push_cast; ring

end FourLoose
