import ReflectedRepairs.CheckC
import ReflectedRepairs.Tables
import ReflectedRepairs.Data3

/-! # The kernel's check of the tables for the reflection estimates -/

namespace ReflectedRepairs

/-- A lower bound for `1/√3`, in units of `10⁻⁸`. -/
def E0 : ℕ := 57735026

/-- At the grid point with the enclosures `e` the height `A · 10⁻⁷` satisfies the two inequalities of `Bad.lean`; `q`, `s` in units of
`10⁻¹⁵`. -/
def kOK (q s : ℕ) (e : ℕ × ℕ × ℕ × ℕ) (A : ℕ) : Bool :=
  Nat.ble ((q * 10 ^ 15 * A) ^ 2) ((e.1 * 10 ^ 15 + s * e.2.2.1) ^ 2 * (10 ^ 14 - A ^ 2)) &&
  Nat.ble (((q * A * 10 ^ 8 - E0 * 10 ^ 22) * 10 ^ 15) ^ 2) ((s * e.2.2.1 * 10 ^ 8) ^ 2 * (10 ^ 14 - A ^ 2))

/-- Every cell has two values for a winning height, or two for a bad one. -/
def cells (q s : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Bool
  | e :: e' :: es, l :: l' :: ls, A :: A' :: As =>
      ((Nat.ble A l && Nat.ble A' l') || (kOK q s e A && kOK q s e' A')) && cells q s (e' :: es) (l' :: ls) (A' :: As)
  | _, _, [_] => true
  | _, _, _ => false

def inside : List ℕ → Bool
  | [] => true
  | A :: l => Nat.ble 5000000 A && Nat.ble A 9999999 && inside l

/-- The table on `n` points, from its half. -/
def unfoldA (A : List ℕ) : List ℕ := A.take 120 ++ (A.drop 1).reverse

/-- `240 · 8` times the bound for the raw event at the end `y` of the row. -/
def lossAt (y i : ℕ) : ℕ := (8 * i + 8 - y) * SS.getD i 0 + (y - 8 * i) * SS.getD (i + 1) 0

/-- The case distinction at the end: `J ≤ d + 25000`, and `d ≥ R` or the two other estimates. -/
def fin3 (J J0 l : ℕ) : Bool :=
  Nat.ble (8 * J + l) (1920 * 180524) &&
    (Nat.ble l (1920 * 84524) || (Nat.ble (8 * J + l) (1920 * 155924) && Nat.ble (8 * J0 + 2 * l) (1920 * 471048)))

def rowB (r : ℕ × ℕ × ℕ × List ℕ) : Bool :=
  (fun o => cells o.2.1 o.2.2.1 fullA (LL.take 121) r.2.2.2) (fullB.getD r.1 (0, 0, 0, 0)) &&
  Nat.beq r.2.2.2.length 121 && inside r.2.2.2 &&
  frc (pk (unfoldA r.2.2.2)) (fun w => rot w 0 r.2.2.1 240) &&
  frc ((unfoldA r.2.2.2).map fun A => 7071068 - A).sum (fun J0 => frc (lossAt r.2.1 (r.1 / 8)) (fin3 r.2.2.1 J0)) &&
  Nat.ble r.2.1 (8 * (r.1 / 8) + 8)

def rowsB : List (ℕ × ℕ × ℕ × List ℕ) := rowsB0 ++ rowsB1 ++ rowsB2 ++ rowsB3 ++ rowsB4 ++ rowsB5

/-- The rows follow each other from `a` to `b`. -/
def chain : ℕ → ℕ → List (ℕ × ℕ × ℕ × List ℕ) → Bool
  | a, b, [] => Nat.ble b a
  | a, b, r :: l => Nat.ble r.1 a && chain r.2.1 b l

def ssOK : ℕ → Bool
  | 0 => true
  | i + 1 => Nat.ble (ps MP ((TP >>> (40 * (240 - i))) % 2 ^ 9600) (pk (LL.take 240))) (SS.getD i 0) &&
      Nat.ble (SS.getD (i - 1) 0) (SS.getD i 0) && ssOK i

theorem ss_checked : ssOK 61 = true := by decide +kernel
theorem chain_checked : chain 0 480 rowsB = true := by decide +kernel
theorem b0 : rowsB0.all rowB = true := by decide +kernel
theorem b1 : rowsB1.all rowB = true := by decide +kernel
theorem b2 : rowsB2.all rowB = true := by decide +kernel
theorem b3 : rowsB3.all rowB = true := by decide +kernel
theorem b4 : rowsB4.all rowB = true := by decide +kernel
theorem b5 : rowsB5.all rowB = true := by decide +kernel

theorem rows_checked : ∀ r ∈ rowsB, rowB r = true := by
  intro r hr
  simp only [rowsB, List.mem_append] at hr
  rcases hr with ((((h | h) | h) | h) | h) | h
  exacts [List.all_eq_true.1 b0 r h, List.all_eq_true.1 b1 r h, List.all_eq_true.1 b2 r h, List.all_eq_true.1 b3 r h,
    List.all_eq_true.1 b4 r h, List.all_eq_true.1 b5 r h]

end ReflectedRepairs
