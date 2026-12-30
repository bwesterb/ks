import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# The finite count of math-model 024: patterns, rows, prices

A pattern (`Dat`) fixes how the three centres `v = 0`, `x = 1`, `y = 2` (in 3, 2, 2 bases) meet: `x`, `y` in one
base or not (`j`), which pairs of centres are extra right angles (`vx`, `vy`, `xy`), and the numbers `m c` of private
extra neighbours of the centres.  A private ray has a type `(h, u, d)`: `h` the set of centres in its base, `u` the
set of its extra centre neighbours (both as bit masks), `d` the number of its private extra neighbours.  `Abs` lists
the linear inequalities that hold for the types of the 26 private rays; `bound` : prices for these inequalities
give an upper bound (`score`) for the total charge, in units of `10⁻⁸`.
-/

namespace SharedMate

/-- The way the three centres meet. -/
structure Dat where
  j : Bool
  vx : Bool
  vy : Bool
  xy : Bool
  mv : ℕ
  mx : ℕ
  my : ℕ

def bit (g c : ℕ) : Bool := g.testBit c
def size (g : ℕ) : ℕ := (bit g 0).toNat + (bit g 1).toNat + (bit g 2).toNat
/-- The number of bases through a centre. -/
def mul (c : ℕ) : ℕ := if c = 0 then 3 else 2
/-- The possible sets of centres in a base. -/
def grps : List ℕ := [0, 1, 2, 4, 6]

namespace Dat
variable (D : Dat)

def m (c : ℕ) : ℕ := if c = 0 then D.mv else if c = 1 then D.mx else D.my
/-- `a b` is an extra right angle. -/
def ex (a b : ℕ) : Bool := match a, b with
  | 0, 1 | 1, 0 => D.vx
  | 0, 2 | 2, 0 => D.vy
  | 1, 2 | 2, 1 => D.xy
  | _, _ => false
/-- `a b` is a right angle. -/
def adj (a b : ℕ) : Bool := D.ex a b || (D.j && ((a == 1 && b == 2) || (a == 2 && b == 1)))
/-- The number of bases with exactly the centres `g`. -/
def N (g : ℕ) : ℕ := match g with
  | 0 => if D.j then 5 else 4
  | 1 => 3
  | 2 | 4 => if D.j then 1 else 2
  | 6 => if D.j then 1 else 0
  | _ => 0
/-- `k` of a centre. -/
def kc (c : ℕ) : ℕ := D.m c + ((if D.ex c 0 then 3 else 0) + (if D.ex c 1 then 2 else 0) + (if D.ex c 2 then 2 else 0))
  + if D.j && c != 0 then 1 else 0
/-- The number of extra neighbours of a centre. -/
def nc (c : ℕ) : ℕ := D.m c + ((D.ex c 0).toNat + (D.ex c 1).toNat + (D.ex c 2).toNat)

/-- `k` of a private ray without its private extra neighbours. -/
def base (h u : ℕ) : ℕ := ((if bit h 0 then 2 else 0) + (if bit h 1 then 1 else 0) + if bit h 2 then 1 else 0) +
  ((if bit u 0 then 3 else 0) + (if bit u 1 then 2 else 0) + if bit u 2 then 2 else 0)

/-- What a centre `c` in `u` excludes. -/
def okc (h u d c : ℕ) : Bool := !(bit u c) || (!(bit h c) && Nat.ble (base h u + d + D.kc c) 7 &&
  !(D.adj c 0 && (bit h 0 || bit u 0)) && !(D.adj c 1 && (bit h 1 || bit u 1)) && !(D.adj c 2 && (bit h 2 || bit u 2)))
/-- The possible types. -/
def okT (h u d : ℕ) : Bool := Nat.ble (base h u + d) 5 && D.okc h u d 0 && D.okc h u d 1 && D.okc h u d 2

def valid : Bool := Nat.ble (D.kc 0) 4 && Nat.ble (D.kc 1) 4 && Nat.ble (D.kc 2) 4 &&
  (!D.vx || Nat.ble (D.kc 0 + D.kc 1) 7) && (!D.vy || Nat.ble (D.kc 0 + D.kc 2) 7) &&
  (!D.xy || Nat.ble (D.kc 1 + D.kc 2) 7) && !(D.vx && D.vy && D.adj 1 2) && !(D.j && D.xy)

/-- The angular estimate of the text is used: `x`, `y` in one base, and `v` has two extra neighbours. -/
def wing : Bool := D.j && D.nc 0 == 2

end Dat

/-- The charge of a private ray with `n` extra neighbours. -/
def J (n : ℕ) : ℤ := if Nat.ble n 2 then 1555240 * n else 2585680 + 262400 * n
/-- The charge of a centre in two bases with `n` extra neighbours, not in one base with the other one. -/
def two (n : ℕ) : ℤ := match n with
  | 0 => 0 | 1 => 2349371 | 2 => 4698750 | 3 => 5559416 | 4 => 6220960 | _ => 10 ^ 8
/-- The same, the two in one base. -/
def twoJ (n : ℕ) : ℤ := match n with
  | 0 => 1555240 | 1 => 3904611 | 2 => 5559416 | 3 => 6220960 | _ => 10 ^ 8
/-- The charge of `v`. -/
def three (n : ℕ) : ℤ := match n with
  | 0 => 0 | 1 => 2807979 | 2 => 5615950 | 3 => 7048111 | 4 => 8051188 | _ => 10 ^ 8

namespace Dat
variable (D : Dat)
/-- The charge of the three centres, less `0.0055` if the angular estimate is used. -/
def const : ℤ := three (D.nc 0) + (if D.j then twoJ (D.nc 1) + twoJ (D.nc 2) else two (D.nc 1) + two (D.nc 2)) -
  if D.wing then 550000 else 0
/-- The charge of a private ray. -/
def cost (h u d : ℕ) : ℤ := J (d + size u) + if D.wing && h == 1 then 170000 * ((2 - (d + size u) : ℕ) : ℤ) else 0

/-! ### The rows -/

def common (a b : ℕ) : ℤ := ((D.adj 0 a && D.adj 0 b).toNat + (D.adj 1 a && D.adj 1 b).toNat +
  (D.adj 2 a && D.adj 2 b).toNat : ℕ)
end Dat

def ind (b : Bool) : ℤ := if b then 1 else 0

def wco (a b h u : ℕ) : ℤ := ind ((bit h a || bit u a) && (bit h b || bit u b))
def wk (h u d : ℕ) : ℤ := (if Nat.ble 5 (Dat.base h u + d) then (d : ℤ) else 0) -
  if Nat.ble (Dat.base h u + d) 2 then (d : ℤ) else 0

namespace Dat
variable (D : Dat)
/-- The bases with centres `h` contain neither `c` nor a neighbour of `c` among the centres. -/
def far (c h : ℕ) : Bool := !(bit h c) && !(D.adj c 0 && bit h 0) && !(D.adj c 1 && bit h 1) && !(D.adj c 2 && bit h 2)
/-- The row for the distinct partners of the neighbours of `c`; `S` a set of groups. -/
def wc (c t S h u d : ℕ) : ℤ :=
  (if (bit h c || bit u c) && Nat.ble t (base h u + d) then (d : ℤ) else 0) +
  if D.far c h then (if bit S h then (if bit u c then ((3 - size h : ℕ) : ℤ) else 0)
    else if !(bit u c) && Nat.ble 1 d && Nat.ble (base h u + d) (7 - t) then -1 else 0) else 0
def bc1 (c S h : ℕ) : ℤ := if D.far c h && bit S h then (((3 - size h) * D.N h : ℕ) : ℤ) else 0
def bc (c S : ℕ) : ℤ := D.bc1 c S 0 + D.bc1 c S 1 + D.bc1 c S 2 + D.bc1 c S 4 + D.bc1 c S 6

/-- No right angle between private rays of these groups (or no such rays). -/
def zero (h u : ℕ) : Bool := D.N h == 0 || D.N u == 0 || (h == u && h != 0) || (bit h 0 && bit u 0) || (bit h 1 && bit u 1) || (bit h 2 && bit u 2) ||
  (D.adj 0 1 && ((bit h 0 && bit u 1) || (bit h 1 && bit u 0))) ||
  (D.adj 0 2 && ((bit h 0 && bit u 2) || (bit h 2 && bit u 0))) ||
  (D.adj 1 2 && ((bit h 1 && bit u 2) || (bit h 2 && bit u 1)))
def cnt3 (h u : ℕ) : ℤ := ind (bit h 0 && bit u 0) + ind (bit h 1 && bit u 1) + ind (bit h 2 && bit u 2)
/-- Contacts of a private ray of a base in the group `a` or `b` with centres of the other group. -/
def wQ (a b h u : ℕ) : ℤ := (if h == a then D.N b * cnt3 b u else 0) + if h == b then D.N a * cnt3 a u else 0
def bQ (a b : ℕ) : ℤ := if a == b then D.N a * (D.N a - 1) else D.N a * D.N b
end Dat
/-- The centre of a group with one centre. -/
def cen (a : ℕ) : ℕ := if a == 1 then 0 else if a == 2 then 1 else 2
def single (a : ℕ) : Bool := a == 1 || a == 2 || a == 4
def wS (a b h u : ℕ) : ℤ := ind (h == b && bit u (cen a))
def Dat.bS (D : Dat) (b : ℕ) : ℤ := ((3 - size b) * D.N b : ℕ)

/-! ### What is used of a system -/

section
open Finset
variable {ι : Type*}

/-- The linear facts about the types of the private rays `P`; `q a b`: the number of (ordered) extra pairs of private rays
of bases of the groups `a`, `b`; `ev g`: the number of private neighbours of `v` in group `g`. -/
structure Abs (D : Dat) (ev : ℕ → ℕ) (P : Finset ι) (h u d : ι → ℕ) (q : ℕ → ℕ → ℕ) : Prop where
  typ : ∀ p ∈ P, h p ∈ grps ∧ u p < 8 ∧ D.okT (h p) (u p) (d p) = true
  card : ∀ g ∈ grps, (P.filter fun p => h p = g).card = (3 - size g) * D.N g
  symm : ∀ a ∈ grps, ∀ b ∈ grps, q a b = q b a
  deg : ∀ g ∈ grps, ∑ p ∈ P.filter (fun p => h p = g), d p = q g 0 + q g 1 + q g 2 + q g 4 + q g 6
  con : ∀ c < 3, ∑ p ∈ P, ind (bit (u p) c) = D.m c
  evr : ∀ g ∈ grps, ∑ p ∈ P, ind (h p == g && bit (u p) 0) = ev g
  com : ∀ a b, a < b → b < 3 → ∑ p ∈ P, wco a b (h p) (u p) ≤ 1 - D.common a b
  k5 : ∑ p ∈ P, wk (h p) (u p) (d p) ≤ 0
  star : ∀ c < 3, ∀ t, t = 4 ∨ t = 5 → ∀ S, ∑ p ∈ P, D.wc c t S (h p) (u p) (d p) ≤ D.bc c S
  zero : ∀ a ∈ grps, ∀ b ∈ grps, D.zero a b = true → q a b = 0
  Q : ∀ a ∈ grps, ∀ b ∈ grps, D.zero a b = false → (q a b : ℤ) + (if a = b then 0 else ∑ p ∈ P, D.wQ a b (h p) (u p)) ≤ D.bQ a b
  S : ∀ a ∈ grps, ∀ b ∈ grps, single a = true → (q a b : ℤ) + ∑ p ∈ P, wS a b (h p) (u p) ≤ D.bS b
  pm : D.j = false → q 2 4 ≤ 3
end

/-! ### Prices -/

structure Cert where
  /-- price of an extra pair end in each group (order of `grps`) -/
  g : List ℤ
  m0 : ℤ
  m1 : ℤ
  m2 : ℤ
  co01 : ℕ
  co02 : ℕ
  co12 : ℕ
  k5 : ℕ
  /-- `(c, t, S, price)` -/
  star : List (ℕ × ℕ × ℕ × ℕ)
  ev : List ℤ
  /-- prices of `Q`, `S`, `S` in the other order, `pm`, for each pair of `prs` -/
  q : List (ℕ × ℕ × ℕ × ℕ)

def prs : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 4), (0, 6), (1, 1), (1, 2), (1, 4), (1, 6), (2, 2), (2, 4), (2, 6),
  (4, 4), (4, 6), (6, 6)]

/-- The entry of a list for the group `g`. -/
def at' (l : List ℤ) (g : ℕ) : ℤ := l.getD (if g == 6 then 4 else if g == 4 then 3 else g) 0

namespace Cert
variable (C : Cert) (D : Dat)

def star1 (h u d : ℕ) (r : ℕ × ℕ × ℕ × ℕ) : ℤ := r.2.2.2 * D.wc r.1 r.2.1 r.2.2.1 h u d
def starb (r : ℕ × ℕ × ℕ × ℕ) : ℤ := r.2.2.2 * D.bc r.1 r.2.2.1
def starok (r : ℕ × ℕ × ℕ × ℕ) : Bool := Nat.blt r.1 3 && (r.2.1 == 4 || r.2.1 == 5)

abbrev Ent := (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)
def q1 (h u : ℕ) (r : Ent) : ℤ := (if r.1.1 == r.1.2 then 0 else r.2.1 * D.wQ r.1.1 r.1.2 h u) + r.2.2.1 * wS r.1.1 r.1.2 h u +
  r.2.2.2.1 * wS r.1.2 r.1.1 h u
def qb (r : Ent) : ℤ := r.2.1 * D.bQ r.1.1 r.1.2 + r.2.2.1 * D.bS r.1.2 + r.2.2.2.1 * D.bS r.1.1 + r.2.2.2.2 * 3
def qok (r : Ent) : Bool := (r.2.2.1 == 0 || single r.1.1) && (r.2.2.2.1 == 0 || single r.1.2) &&
  (r.2.2.2.2 == 0 || (r.1.1 == 2 && r.1.2 == 4 && !D.j)) &&
  if D.zero r.1.1 r.1.2 then r.2.1 == 0 else
    decide (at' C.g r.1.1 + (if r.1.1 == r.1.2 then 0 else at' C.g r.1.2) ≤ ((r.2.1 + r.2.2.1 + r.2.2.2.1 + r.2.2.2.2 : ℕ) : ℤ))

def W (h u d : ℕ) : ℤ := at' C.g h * d + (C.m0 * ind (bit u 0) + C.m1 * ind (bit u 1) + C.m2 * ind (bit u 2)) +
  (C.co01 * wco 0 1 h u + C.co02 * wco 0 2 h u + C.co12 * wco 1 2 h u) + C.k5 * wk h u d +
  (C.star.map (star1 D h u d)).sum + (if bit u 0 then at' C.ev h else 0) + ((prs.zip C.q).map (q1 D h u)).sum

def maxOn (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => -10 ^ 15
  | n + 1 => max (maxOn f n) (f n)
/-- The largest remainder of a type in group `h`. -/
def top (h : ℕ) : ℤ := maxOn (fun u => maxOn (fun d => if D.okT h u d then D.cost h u d - C.W D h u d else -10 ^ 15) 6) 8

def part (h : ℕ) : ℤ := match (3 - size h) * D.N h with
  | 0 => 0
  | n + 1 => ((n + 1 : ℕ) : ℤ) * C.top D h

/-- The bound, without the prices of the numbers `ev`. -/
def score : ℤ := D.const + (C.m0 * D.m 0 + C.m1 * D.m 1 + C.m2 * D.m 2) +
  (C.co01 * (1 - D.common 0 1) + C.co02 * (1 - D.common 0 2) + C.co12 * (1 - D.common 1 2)) +
  (C.star.map (starb D)).sum + ((prs.zip C.q).map (qb D)).sum +
  (C.part D 0 + C.part D 1 + C.part D 2 + C.part D 4 + C.part D 6)
def evs (ev : ℕ → ℕ) : ℤ := at' C.ev 0 * ev 0 + at' C.ev 1 * ev 1 + at' C.ev 2 * ev 2 + at' C.ev 4 * ev 4 + at' C.ev 6 * ev 6
def ok : Bool := C.star.all starok && (prs.zip C.q).all (C.qok D) && C.q.length == 15
end Cert

/-! ### Soundness -/

section
open Finset
variable {ι : Type*} {D : Dat} {ev : ℕ → ℕ} {P : Finset ι} {h u d : ι → ℕ} {q : ℕ → ℕ → ℕ}

lemma le_maxOn (f : ℕ → ℤ) {n i : ℕ} (hi : i < n) : f i ≤ Cert.maxOn f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with k | rfl
    · exact (ih k).trans (le_max_left _ _)
    · exact le_max_right _ _

lemma list_le {α : Type*} (L : List α) (w : α → ι → ℤ) (b : α → ℤ) (hL : ∀ r ∈ L, ∑ p ∈ P, w r p ≤ b r) :
    ∑ p ∈ P, (L.map fun r => w r p).sum ≤ (L.map b).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    exact add_le_add (hL a (by simp)) (ih fun r hr => hL r (by simp [hr]))

/-- The part of the pair rows. -/
lemma pairs_le (H : Abs D ev P h u d q) (C : Cert) (L : List Cert.Ent)
    (mem : ∀ r ∈ L, r.1.1 ∈ grps ∧ r.1.2 ∈ grps) (ok : ∀ r ∈ L, C.qok D r = true) :
    (L.map fun r => (at' C.g r.1.1 + (if r.1.1 = r.1.2 then 0 else at' C.g r.1.2)) * (q r.1.1 r.1.2 : ℤ)).sum +
      ∑ p ∈ P, (L.map (Cert.q1 D (h p) (u p))).sum ≤ (L.map (Cert.qb D)).sum := by
  induction L with
  | nil => simp
  | cons r L ih =>
    have ih := ih (fun r hr => mem r (by simp [hr])) fun r hr => ok r (by simp [hr])
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    obtain ⟨⟨a, b⟩, l1, l2, l3, l4⟩ := r
    obtain ⟨ha, hb⟩ := mem _ List.mem_cons_self
    have o := ok _ List.mem_cons_self
    simp only at ha hb
    simp only [Cert.qok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at o
    obtain ⟨⟨⟨o2, o3⟩, o4⟩, o1⟩ := o
    have e1 : ∑ p ∈ P, Cert.q1 D (h p) (u p) ((a, b), l1, l2, l3, l4) =
        (if a = b then 0 else l1 * ∑ p ∈ P, D.wQ a b (h p) (u p)) + l2 * ∑ p ∈ P, wS a b (h p) (u p) +
          l3 * ∑ p ∈ P, wS b a (h p) (u p) := by
      simp only [Cert.q1, Finset.sum_add_distrib, Finset.mul_sum, beq_iff_eq]
      congr 2
      split_ifs <;> simp
    have r2 : (l2:ℤ) * (q a b + ∑ p ∈ P, wS a b (h p) (u p)) ≤ l2 * D.bS b := by
      rcases o2 with rfl | o2
      · simp
      · exact mul_le_mul_of_nonneg_left (H.S a ha b hb o2) (by positivity)
    have r3 : (l3:ℤ) * (q a b + ∑ p ∈ P, wS b a (h p) (u p)) ≤ l3 * D.bS a := by
      rcases o3 with rfl | o3
      · simp
      · rw [H.symm a ha b hb]; exact mul_le_mul_of_nonneg_left (H.S b hb a ha o3) (by positivity)
    have r4 : (l4:ℤ) * q a b ≤ l4 * 3 := by
      rcases o4 with rfl | ⟨⟨rfl, rfl⟩, o4⟩
      · simp
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast H.pm o4) (by positivity)
    have q0 : (0:ℤ) ≤ q a b := by positivity
    have r1 : (l1:ℤ) * q a b + (if a = b then 0 else l1 * ∑ p ∈ P, D.wQ a b (h p) (u p)) ≤ l1 * D.bQ a b ∧
        (at' C.g a + (if a = b then 0 else at' C.g b)) * (q a b : ℤ) ≤ (l1 + l2 + l3 + l4) * q a b := by
      by_cases z : D.zero a b = true
      · rw [ite_eq_left z] at o1
        have : l1 = 0 := by simpa using o1
        subst this
        rw [H.zero a ha b hb z]; simp
      · rw [ite_eq_right z] at o1
        have := H.Q a ha b hb (Bool.eq_false_iff.2 z)
        constructor
        · have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℤ) ≤ l1)
          rw [mul_add] at this
          split_ifs at this ⊢ <;> simpa using this
        · refine mul_le_mul_of_nonneg_right ?_ q0
          have := of_decide_eq_true o1
          push_cast at this
          simpa using this
    rw [e1]
    simp only [Cert.qb]
    beta_reduce at ih ⊢
    linarith [r1.1, r1.2]

/-- **Soundness of prices.** -/
theorem bound (H : Abs D ev P h u d q) (C : Cert) (ok : C.ok D = true) :
    D.const + ∑ p ∈ P, D.cost (h p) (u p) (d p) ≤ C.score D + C.evs ev := by
  simp only [Cert.ok, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨o1, o2⟩, o3⟩ := ok
  -- the sum over the groups
  have split : ∀ f : ι → ℤ, ∑ p ∈ P, f p = ∑ p ∈ P.filter (fun p => h p = 0), f p + ∑ p ∈ P.filter (fun p => h p = 1), f p +
      ∑ p ∈ P.filter (fun p => h p = 2), f p + ∑ p ∈ P.filter (fun p => h p = 4), f p + ∑ p ∈ P.filter (fun p => h p = 6), f p := by
    intro f
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := (H.typ p hp).1
    simp only [grps, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e | e | e | e <;> simp [e]
  -- the remainder
  have rem : ∑ p ∈ P, (D.cost (h p) (u p) (d p) - C.W D (h p) (u p) (d p)) ≤
      C.part D 0 + C.part D 1 + C.part D 2 + C.part D 4 + C.part D 6 := by
    have one : ∀ g ∈ grps, ∑ p ∈ P.filter (fun p => h p = g), (D.cost (h p) (u p) (d p) - C.W D (h p) (u p) (d p)) ≤ C.part D g := by
      intro g hg
      have := Finset.sum_le_card_nsmul (P.filter fun p => h p = g)
        (fun p => D.cost (h p) (u p) (d p) - C.W D (h p) (u p) (d p)) (C.top D g) fun p hp => by
          obtain ⟨hp', e⟩ := Finset.mem_filter.1 hp
          obtain ⟨-, u8, ok⟩ := H.typ p hp'
          rw [e] at ok ⊢
          have d6 : d p < 6 := by
            simp only [Dat.okT, Bool.and_eq_true] at ok
            have := Nat.le_of_ble_eq_true ok.1.1.1; omega
          refine le_trans ?_ (le_maxOn _ u8)
          refine le_trans ?_ (le_maxOn _ d6)
          rw [ite_eq_left ok]
      refine this.trans (le_of_eq ?_)
      rw [H.card g hg, nsmul_eq_mul]
      unfold Cert.part
      split <;> rename_i e <;> rw [e]
      simp
    rw [split]
    have := one 0 (by simp [grps]); have := one 1 (by simp [grps]); have := one 2 (by simp [grps])
    have := one 4 (by simp [grps]); have := one 6 (by simp [grps])
    linarith
  rw [Finset.sum_sub_distrib] at rem
  -- the rows
  have rW : ∑ p ∈ P, C.W D (h p) (u p) (d p) = ∑ p ∈ P, at' C.g (h p) * d p +
      (C.m0 * ∑ p ∈ P, ind (bit (u p) 0) + C.m1 * ∑ p ∈ P, ind (bit (u p) 1) + C.m2 * ∑ p ∈ P, ind (bit (u p) 2)) +
      (C.co01 * ∑ p ∈ P, wco 0 1 (h p) (u p) + C.co02 * ∑ p ∈ P, wco 0 2 (h p) (u p) + C.co12 * ∑ p ∈ P, wco 1 2 (h p) (u p)) +
      C.k5 * ∑ p ∈ P, wk (h p) (u p) (d p) + ∑ p ∈ P, (C.star.map (Cert.star1 D (h p) (u p) (d p))).sum +
      ∑ p ∈ P, (if bit (u p) 0 then at' C.ev (h p) else 0) + ∑ p ∈ P, ((prs.zip C.q).map (Cert.q1 D (h p) (u p))).sum := by
    simp only [Cert.W, Finset.sum_add_distrib, Finset.mul_sum]
  have r1 : ∑ p ∈ P, at' C.g (h p) * (d p : ℤ) = ((prs.zip C.q).map fun r =>
      (at' C.g r.1.1 + (if r.1.1 = r.1.2 then 0 else at' C.g r.1.2)) * (q r.1.1 r.1.2 : ℤ)).sum := by
    have e : ((prs.zip C.q).map fun r => (at' C.g r.1.1 + (if r.1.1 = r.1.2 then 0 else at' C.g r.1.2)) * (q r.1.1 r.1.2 : ℤ)) =
        prs.map fun r => (at' C.g r.1 + (if r.1 = r.2 then 0 else at' C.g r.2)) * (q r.1 r.2 : ℤ) := by
      conv_rhs => rw [← List.map_fst_zip (l₁ := prs) (l₂ := C.q) (by rw [o3]; decide)]
      rw [List.map_map]; rfl
    rw [e, split]
    have one : ∀ g ∈ grps, ∑ p ∈ P.filter (fun p => h p = g), at' C.g (h p) * (d p : ℤ) =
        at' C.g g * (q g 0 + q g 1 + q g 2 + q g 4 + q g 6) := by
      intro g hg
      have := H.deg g hg
      rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2], ← Finset.mul_sum]
      congr 1; exact_mod_cast this
    have m0 : 0 ∈ grps := by simp [grps]
    have m1 : 1 ∈ grps := by simp [grps]
    have m2 : 2 ∈ grps := by simp [grps]
    have m4 : 4 ∈ grps := by simp [grps]
    have m6 : 6 ∈ grps := by simp [grps]
    rw [one 0 m0, one 1 m1, one 2 m2, one 4 m4, one 6 m6, H.symm 1 m1 0 m0, H.symm 2 m2 0 m0, H.symm 4 m4 0 m0, H.symm 6 m6 0 m0,
      H.symm 2 m2 1 m1, H.symm 4 m4 1 m1, H.symm 6 m6 1 m1, H.symm 4 m4 2 m2, H.symm 6 m6 2 m2, H.symm 6 m6 4 m4]
    simp [prs]; ring
  have r2 := pairs_le H C (prs.zip C.q) (fun r hr => by
    have := (List.of_mem_zip hr).1
    revert this; generalize r.1 = s; revert s; decide) o2
  have r3 : ∑ p ∈ P, (C.star.map (Cert.star1 D (h p) (u p) (d p))).sum ≤ (C.star.map (Cert.starb D)).sum :=
    list_le C.star (fun r p => Cert.star1 D (h p) (u p) (d p) r) _ fun r hr => by
      have o := o1 r hr
      simp only [Cert.starok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at o
      have := H.star r.1 (Nat.le_of_ble_eq_true o.1) r.2.1 o.2 r.2.2.1
      simp only [Cert.star1, Cert.starb, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left this (by positivity)
  have r4 : ∑ p ∈ P, (if bit (u p) 0 then at' C.ev (h p) else 0) = C.evs ev := by
    have m : ∀ g ∈ grps, at' C.ev g * (ev g : ℤ) = ∑ p ∈ P, at' C.ev g * ind (h p == g && bit (u p) 0) := fun g hg => by
      rw [← Finset.mul_sum, H.evr g hg]
    unfold Cert.evs
    rw [m 0 (by simp [grps]), m 1 (by simp [grps]), m 2 (by simp [grps]), m 4 (by simp [grps]), m 6 (by simp [grps])]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := (H.typ p hp).1
    simp only [grps, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e | e | e | e <;> cases bit (u p) 0 <;> simp [e, ind]
  have c0 := H.con 0 (by norm_num); have c1 := H.con 1 (by norm_num); have c2 := H.con 2 (by norm_num)
  have d1 := mul_le_mul_of_nonneg_left (H.com 0 1 (by norm_num) (by norm_num)) (by positivity : (0:ℤ) ≤ C.co01)
  have d2 := mul_le_mul_of_nonneg_left (H.com 0 2 (by norm_num) (by norm_num)) (by positivity : (0:ℤ) ≤ C.co02)
  have d3 := mul_le_mul_of_nonneg_left (H.com 1 2 (by norm_num) (by norm_num)) (by positivity : (0:ℤ) ≤ C.co12)
  have d4 := mul_le_mul_of_nonneg_left H.k5 (by positivity : (0:ℤ) ≤ C.k5)
  rw [rW, c0, c1, c2, r4, r1] at rem
  unfold Cert.score
  linarith
end

end SharedMate
