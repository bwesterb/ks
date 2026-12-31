import TwentySevenExtra.Price
import BlockedCandidates.Full

/-!
# The arithmetic of the tree (section 2), by the kernel

`eT`: the tree as a graph on the bases (codes `11 i + j`): `52 = t`, `64 = d`, `75 = e`, `87 = a`, `98 = b`, `109 = x`.  `tree_rows`: at 26 extra pairs `H = 0` and `M ≤ 8`.
`splitAll f`: `f` holds for all ways to give `M` ends to the six centres.  `last`: one of the inequalities (1), (2), (5) fails; in (2) the saving `3 * 57000` is used if `m(x) = 0`.
-/

namespace TwentySevenExtra

open BlockedCandidates ElevenThrough28

def eT : List ℕ := [52, 64, 75, 87, 98, 109]

theorem eT_eq : dec 6 (gr lv6 0) = eT := by decide +kernel

theorem tree_index : ∀ i < 27, codesOf (dec 6 (gr lv6 i)) = [0, 1, 0, 3, 1, 1] → i = 0 := by
  have h : ((List.range 27).all fun i => !(codesOf (dec 6 (gr lv6 i)) == [0, 1, 0, 3, 1, 1]) || i == 0) = true := by decide +kernel
  intro i hi g
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [g] at this; simpa using this

/-- What 056r leaves for `(M, H)`. -/
def skT (M H : ℕ) : Bool := Nat.beq H 0 && Nat.ble 4 M && Nat.ble M 8

theorem tree_rows : chkS skT full 30 26 eT = true := by decide +kernel

/-- Sums over all splits: old price, new price, rebate, price in (5), and whether `m(x) = 0`. -/
def splitAll (f : ℕ → ℕ → ℕ → ℕ → Bool → Bool) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | [], M, u, w, r, v, z => !(Nat.beq M 0) || f u w r v z
  | c :: cs, M, u, w, r, v, z => (List.range (M + 1)).all fun m => Nat.blt m (lo eT c) || splitAll f cs (M - m) (u + price (ca eT c) (cb eT c) m)
      (w + price10 (ca eT c) (cb eT c) m) (r + if ca eT c = 2 then min m 2 else 0) (v + v3 full eT c m) (z || (Nat.beq c 109 && Nat.beq m 0))

theorem splitAll_sound {f : ℕ → ℕ → ℕ → ℕ → Bool → Bool} (m : ℕ → ℕ) : ∀ (cs : List ℕ) (M u w r v : ℕ) (z : Bool), splitAll f cs M u w r v z = true →
    (∀ c ∈ cs, lo eT c ≤ m c) → (cs.map m).sum = M → f (u + (cs.map fun c => price (ca eT c) (cb eT c) (m c)).sum) (w + (cs.map fun c => price10 (ca eT c) (cb eT c) (m c)).sum)
      (r + (cs.map fun c => if ca eT c = 2 then min (m c) 2 else 0).sum) (v + (cs.map fun c => v3 full eT c (m c)).sum) (z || cs.any fun c => Nat.beq c 109 && Nat.beq (m c) 0) = true
  | [], M, u, w, r, v, z, h, _, e => by
    simp only [List.map_nil, List.sum_nil] at e
    subst e
    simpa [splitAll] using h
  | c :: cs, M, u, w, r, v, z, h, hl, e => by
    simp only [List.map_cons, List.sum_cons] at e
    unfold splitAll at h
    have h := List.all_eq_true.1 h (m c) (List.mem_range.2 (by omega))
    have lc := hl c (by simp)
    rw [Bool.or_eq_true, Nat.blt_eq] at h
    have := splitAll_sound m cs _ _ _ _ _ _ (h.resolve_left (by omega)) (fun a ha => hl a (List.mem_cons_of_mem _ ha)) (by omega)
    simpa only [List.map_cons, List.sum_cons, List.any_cons, add_assoc, Bool.or_assoc] using this

/-- `s1`, `s2` the least savings in (1), (2); `t1`, `t2` the same with at most two private rays with `m = 1` in a base. -/
def last (M s1 s2 t1 t2 u w r v : ℕ) (z : Bool) : Bool :=
  let l1 := 155524 * (52 - M) + u
  let k := 25 * 145450 * (52 - M) + 8 * (446582 * M + 122963 * 14)
  let l2 := k + 17 * if z then w else u
  let q := 25 * 10 ^ 7 + 8 * 57000 * if z then r + 3 else r
  (Nat.blt l1 (10 ^ 7 + t1) || Nat.blt l2 (q + 17 * t2)) &&
    (Nat.blt l1 (10 ^ 7 + s1) || Nat.blt l2 (q + 17 * s2) || Nat.blt (v + 155524 * (52 - M) + 490000) (10 ^ 7 + 155524 * 6))

def least (b : Bool) (k n : ℕ) : ℕ := (minT 24 ((List.range 12).map (sl full eT b k))).getD n 0

/-- **The table of section 2.** -/
theorem tree_table : ((List.range 9).all fun M => Nat.blt M 4 ||
    splitAll (last M (least false 3 (M - 4)) (least true 3 (M - 4)) (least false 2 (M - 4)) (least true 2 (M - 4))) eT M 0 0 0 0 false) = true := by decide +kernel

end TwentySevenExtra
