import ExcludedRows.Line

/-!
# The check of the rows in two steps

First a test that does not look at the choice of the rays with `m = 1` (`m1`, `m2` are lower bounds of `S`, `S'`), then `left`.
-/

namespace ExcludedRows

open BlockedCandidates ElevenThrough28

/-- The slice `k` (of length `c`) of the list of all `m` with sum `M`. -/
def rowPart (es ps : List ℕ) (rs : List Rw) (M H : ℕ) (exc : List ℕ → ℕ × ℕ × List ℕ → Bool) (m1 m2 : ℕ) (os : List (ℕ × ℕ × List ℕ)) (c k : ℕ) : Bool :=
  (((spl (es.map fun _ => M) M).drop (c * k)).take c).all fun ms =>
    (Nat.blt (rh1 es ms M) (10 ^ 7 + 129284 * H + m1) || Nat.blt (rh2 es ms M) (25 * 10 ^ 7 + 63500 * H + 17 * m2 + 8 * 57000 * caps es ms)) ||
      os.all fun o => left es ps H rs ms (rh1 es ms M) (rh2 es ms M) o || exc ms o

def rowSide (es : List ℕ) (M m1 m2 : ℕ) (os : List (ℕ × ℕ × List ℕ)) (c n : ℕ) : Bool :=
  (os.all fun o => Nat.ble m1 o.1 && Nat.ble m2 o.2.1) && Nat.ble (spl (es.map fun _ => M) M).length (c * n)

theorem row_of {es ps : List ℕ} {rs : List Rw} {M H : ℕ} {exc : List ℕ → ℕ × ℕ × List ℕ → Bool} {m1 m2 : ℕ} {os : List (ℕ × ℕ × List ℕ)} (c n : ℕ)
    (h : rowSide es M m1 m2 os c n = true) (p : ∀ k < n, rowPart es ps rs M H exc m1 m2 os c k = true) : rowOk es ps rs M H exc os = true := by
  unfold rowSide at h
  rw [Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  unfold rowOk
  rw [List.all_eq_true]
  intro ms hms
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hms
  have c0 : 0 < c := by rcases Nat.eq_zero_or_pos c with rfl | h; · omega
                        exact h
  have hk : i / c < n := Nat.div_lt_of_lt_mul (by omega)
  have q := p _ hk
  unfold rowPart at q
  rw [List.all_eq_true] at q
  have dm := Nat.div_add_mod i c
  have ml := Nat.mod_lt i c0
  have q := q (spl (es.map fun _ => M) M)[i] (List.mem_iff_getElem?.2 ⟨i % c, by
    rw [List.getElem?_take, if_pos ml, List.getElem?_drop, dm, List.getElem?_eq_getElem hi]⟩)
  rw [Bool.or_eq_true, Bool.or_eq_true] at q
  rcases q with q | q
  swap
  · exact q
  rw [List.all_eq_true]
  intro o ho
  have a := h1 o ho
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at a
  rw [Bool.or_eq_true]; left
  unfold left
  rw [Bool.or_eq_true, Bool.or_eq_true]; left
  rcases q with q | q
  · left; rw [Nat.blt_eq] at q ⊢; refine q.trans_le ?_; omega
  · right; rw [Nat.blt_eq] at q ⊢; refine q.trans_le ?_; omega

end ExcludedRows
