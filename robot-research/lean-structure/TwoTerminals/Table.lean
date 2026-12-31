import TwoTerminals.TableData

/-!
# Every blocked configuration contains one of the representatives (computation)
-/

open scoped InnerProductSpace
open TriangleRules

namespace TwoTerminals

/-- Number of bases of the representative `c`. -/
def mcls (c : ℕ) : ℕ := bif Nat.beq c 0 then 2 else bif Nat.blt c 4 then 3 else bif Nat.blt c 20 then 4 else 5

def cls (c : ℕ) : ℕ := classes.getD c 0

/-- The entry `e` of the table is right for the list `L`, with a class below `cb`. -/
def entOK (cb m L e : ℕ) : Bool :=
  Nat.blt (e % 256) cb && homOK (mcls (e % 256)) (cls (e % 256)) m L (e / 512) (e / 256 % 2)

def allP (g : ℕ → ℕ → Bool) (n : ℕ) : Bool := allN (fun j => allN (fun i => g i j) j) n
def allT (g : ℕ → ℕ → ℕ → Bool) (n : ℕ) : Bool := allN (fun k => allN (fun j => allN (fun i => g i j k) j) k) n

theorem allP_sound {g : ℕ → ℕ → Bool} {n : ℕ} (h : allP g n = true) {i j : ℕ} (hij : i < j) (hj : j < n) : g i j = true :=
  allN_sound (allN_sound h j hj) i hij

theorem allT_sound {g : ℕ → ℕ → ℕ → Bool} {n : ℕ} (h : allT g n = true) {i j k : ℕ} (hij : i < j) (hj : j < k) (hk : k < n) :
    g i j k = true := allN_sound (allN_sound (allN_sound h k hk) j hj) i hij

def ip (i j : ℕ) : ℕ := j * (j - 1) / 2 + i
def it (i j k : ℕ) : ℕ := k * (k - 1) * (k - 2) / 6 + ip i j

def chk1 (T : List ℕ) : Bool := allT (fun a b c => entOK 1 2 (enc [0, 1, 15, a, b, c]) (T.getD (it a b c) 0)) 3

def chk2 (T : List (List ℕ)) : Bool := allP (fun p q => allT (fun a b c =>
  entOK 4 3 (enc [0, 1, 15, p, q, 15, a, b, c]) ((T.getD (ip p q) []).getD (it a b c) 0)) 4) 3

def chk3 (T : List (List (List ℕ))) : Bool := allP (fun p q => allP (fun p' q' => allT (fun a b c =>
  entOK 20 4 (enc [0, 1, 15, p, q, 15, p', q', 15, a, b, c]) (((T.getD (ip p q) []).getD (ip p' q') []).getD (it a b c) 0)) 5) 4) 3

def chk4 (p q : ℕ) (T : List (List (List ℕ))) : Bool := allP (fun p' q' => allP (fun p'' q'' => allT (fun a b c =>
  entOK 120 5 (enc [0, 1, 15, p, q, 15, p', q', 15, p'', q'', 15, a, b, c])
    (((T.getD (ip p' q') []).getD (ip p'' q'') []).getD (it a b c) 0)) 6) 5) 4

theorem chk1_ok : chk1 tab1 = true := by decide +kernel
theorem chk2_ok : chk2 tab2 = true := by decide +kernel
theorem chk3_ok : chk3 tab3 = true := by decide +kernel
theorem chk4_0 : chk4 0 1 tab4_0 = true := by decide +kernel
theorem chk4_1 : chk4 0 2 tab4_1 = true := by decide +kernel
theorem chk4_2 : chk4 1 2 tab4_2 = true := by decide +kernel

/-- The unit vectors `z`, `u` contain a copy of a representative with number below `cb`, for the same two rays. -/
def Copy (cb : ℕ) (u : ℕ → E) : Prop :=
  ∃ c < cb, ∃ z u', OK (mcls c) (cls c) z u' ∧ ⟪u' 0, u' 1⟫_ℝ = ⟪u 0, u 1⟫_ℝ

theorem entOK_sound {cb m L e : ℕ} (h : entOK cb m L e = true) {z u : ℕ → E} (hz : OK m L z u) : Copy cb u := by
  rw [entOK, Bool.and_eq_true] at h
  exact ⟨_, Eq.mp Nat.blt_eq h.1, _, _, homOK_sound hz h.2, inner_swp u _⟩

variable {C : ℕ → ℕ → ℕ} {z : ℕ → ℕ → E} {u : ℕ → E}

theorem Blk.row0 {k : ℕ} (h : Blk k C z u) : C 0 0 = 0 ∧ C 0 1 = 1 := by
  have := (h.cause 0 (by omega) 1 (by omega)).1
  have := h.sorted 0 (by omega)
  omega

theorem Blk.no_zero (h : Blk 0 C z u) : False := by
  have := h.row0
  have := h.third.1
  have := h.sorted'
  omega

theorem Blk.copy1 (h : Blk 1 C z u) : Copy 1 u := by
  have k := h.ok (by norm_num)
  rw [show code 1 C = enc [C 0 0, C 0 1, 15, C 1 0, C 1 1, C 1 2] from rfl, h.row0.1, h.row0.2] at k
  exact entOK_sound (allT_sound chk1_ok (h.sorted 1 le_rfl) h.sorted' h.third.1) k

theorem Blk.copy2 (h : Blk 2 C z u) : Copy 4 u := by
  have k := h.ok (by norm_num)
  rw [show code 2 C = enc [C 0 0, C 0 1, 15, C 1 0, C 1 1, 15, C 2 0, C 2 1, C 2 2] from rfl, h.row0.1, h.row0.2] at k
  exact entOK_sound (allT_sound (allP_sound chk2_ok (h.sorted 1 (by norm_num)) (h.cause 1 (by norm_num) 1 (by norm_num)).1)
    (h.sorted 2 le_rfl) h.sorted' h.third.1) k

theorem Blk.copy3 (h : Blk 3 C z u) : Copy 20 u := by
  have k := h.ok (by norm_num)
  rw [show code 3 C = enc [C 0 0, C 0 1, 15, C 1 0, C 1 1, 15, C 2 0, C 2 1, 15, C 3 0, C 3 1, C 3 2] from rfl, h.row0.1, h.row0.2] at k
  exact entOK_sound (allT_sound (allP_sound (allP_sound chk3_ok (h.sorted 1 (by norm_num)) (h.cause 1 (by norm_num) 1 (by norm_num)).1)
    (h.sorted 2 (by norm_num)) (h.cause 2 (by norm_num) 1 (by norm_num)).1) (h.sorted 3 le_rfl) h.sorted' h.third.1) k

theorem Blk.copy4 (h : Blk 4 C z u) : Copy 120 u := by
  have k := h.ok (by norm_num)
  rw [show code 4 C = enc [C 0 0, C 0 1, 15, C 1 0, C 1 1, 15, C 2 0, C 2 1, 15, C 3 0, C 3 1, 15, C 4 0, C 4 1, C 4 2] from rfl,
    h.row0.1, h.row0.2] at k
  have s1 := h.sorted 1 (by norm_num)
  have c1 := (h.cause 1 (by norm_num) 1 (by norm_num)).1
  have fin : ∀ {T}, chk4 (C 1 0) (C 1 1) T = true → Copy 120 u := fun hT =>
    entOK_sound (allT_sound (allP_sound (allP_sound hT (h.sorted 2 (by norm_num)) (h.cause 2 (by norm_num) 1 (by norm_num)).1)
      (h.sorted 3 (by norm_num)) (h.cause 3 (by norm_num) 1 (by norm_num)).1) (h.sorted 4 le_rfl) h.sorted' h.third.1) k
  rcases (by omega : C 1 0 = 0 ∧ C 1 1 = 1 ∨ C 1 0 = 0 ∧ C 1 1 = 2 ∨ C 1 0 = 1 ∧ C 1 1 = 2) with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
    rw [e0, e1] at fin
  · exact fin chk4_0
  · exact fin chk4_1
  · exact fin chk4_2

end TwoTerminals
