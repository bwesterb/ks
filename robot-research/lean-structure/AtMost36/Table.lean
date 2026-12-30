import AtMost36.Search
import EndpointCaps.Certificate

/-!
# Certificates with whole bases: the data and the kernel checks

Used in `Cap.lean` (soundness) and `Lines38.lean` (the certificates).
-/

namespace AtMost36

open EndpointCaps (Cert)

/-! ### The data -/

/-- One line of a table: the numbers `q, r, s` of extra neighbours of the classes 0, 1, 2 of a ray, `k`, the number
of side rays in the base, and the share of the value of the ray that is counted in this base. -/
structure Entry where
  (q r s k e : ℕ)
  (val : ℤ)
  deriving DecidableEq

/-- A certificate for one line, the bases numbered as in the list.  `cl j`: the type of the base `j` (all loose bases
have one type); for a type `c`: `tab c p` the table of its `p`-th ray, `W c` the bound, `fN c`, `fL c`: how many other
bases with a shared ray, and how many loose bases, can have an extra pair with it; `d c` its number of shared rays. -/
structure Data where
  R : Cert
  cl : List ℕ
  tab : List (List (List Entry))
  W : List ℤ
  fN : List ℕ
  fL : List ℕ
  d : List ℕ

def Data.t (X : Data) (c p : ℕ) : List Entry := (X.tab.getD c []).getD p []

/-- Ray `p` of base `j` of line `i`. -/
def ray (i j p : ℕ) : Fin 29 :=
  let s := (EndpointCaps.lines.getD i []).getD j (0, 0, 0)
  Fin.ofNat 29 (if p = 0 then s.1 else if p = 1 then s.2.1 else s.2.2)

/-- The bases of line `i` that contain `v`, with the place of `v`. -/
def places (i : ℕ) (v : Fin 29) : List (ℕ × ℕ) :=
  ((List.range 11).product (List.range 3)).filter fun a => ray i a.1 a.2 = v

/-- The number of shared rays in base `j`. -/
def dn (i j : ℕ) : ℕ := ((List.range 3).filter fun p => (places i (ray i j p)).length = 2).length

/-- The number of shared mates of `v`. -/
def zn (i : ℕ) (v : Fin 29) : ℕ :=
  ((places i v).map fun a => dn i a.1).sum - if (places i v).length = 2 then 2 else 0

/-- The class of `v`. -/
def kn (i : ℕ) (v : Fin 29) : ℕ := if (places i v).length = 2 then 0 else if zn i v = 0 then 2 else 1

/-- Bases `j` and `j'` are equal, share a ray, or both meet a third base. -/
def near (i j j' : ℕ) : Bool :=
  (List.range 11).any fun u => (List.range 3).any (fun p => (List.range 3).any fun p' => ray i j p = ray i u p') &&
    (List.range 3).any fun p => (List.range 3).any fun p' => ray i j' p = ray i u p'

/-- `need` from the three numbers of side rays. -/
def need3 (a b c : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 ∨ c = 0 then 4
  else if (a ≤ 1 ∧ b ≤ 1) ∨ (a ≤ 1 ∧ c ≤ 1) ∨ (b ≤ 1 ∧ c ≤ 1) then 3
  else if a ≤ 1 ∨ b ≤ 1 ∨ c ≤ 1 then 2 else 0

/-- An extra condition on the three rays of a base, for a case distinction. -/
abbrev Extra := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

/-- The entry for the state `q, r, s` of the ray `v` in base `j` with the share `w`. -/
def entry (i j : ℕ) (v : Fin 29) (q r s : ℕ) (w : ℤ) : Entry :=
  ⟨q, r, s, zn i v + (q + r + s) + q, (q + r + s) + zn i v + (if (places i v).length = 2 then 1 else 0) - dn i j, w⟩

/-- One state of one ray is in the tables, with shares that add up to the value. -/
def Data.fullAt (X : Data) (i : ℕ) (v : Fin 29) (q r s : ℕ) : Bool :=
  match places i v with
  | [a] => decide (entry i a.1 v q r s (X.R.value (kn i v) (zn i v) q r s) ∈ X.t (X.cl.getD a.1 0) a.2)
  | [a, b] => (X.t (X.cl.getD a.1 0) a.2).any fun x => decide (entry i a.1 v q r s x.val ∈ X.t (X.cl.getD a.1 0) a.2) &&
      decide (entry i b.1 v q r s (X.R.value (kn i v) (zn i v) q r s - x.val) ∈ X.t (X.cl.getD b.1 0) b.2)
  | _ => false

/-- **The tables contain every possible state** of every ray (`one`: an extra condition on `q`). -/
def Data.Full (X : Data) (i : ℕ) (one : Fin 29 → ℕ → Bool) : Prop :=
  ∀ v : Fin 29, ∀ q < 5, ∀ r < 6, ∀ s < 6, zn i v + (q + r + s) + q ≤ (if (places i v).length = 2 then 4 else 5) →
    one v q = true → X.fullAt i v q r s = true

/-- **The three shares in a base add up to at most `W`** for all states that are possible together. -/
def Data.checkBase (X : Data) (ex : Extra) (c : ℕ) : Bool :=
  (X.t c 0).all fun x => (X.t c 1).all fun y =>
    !(Nat.ble (x.s + y.s) (X.fL.getD c 0) && Nat.ble (2 * x.q + x.r + (2 * y.q + y.r)) (X.fN.getD c 0)) ||
    (X.t c 2).all fun z =>
      !(Nat.ble (x.s + y.s + z.s) (X.fL.getD c 0) &&
        Nat.ble (2 * x.q + x.r + (2 * y.q + y.r) + (2 * z.q + z.r)) (X.fN.getD c 0) &&
        Nat.ble (x.k + y.k + z.k + need3 x.e y.e z.e) (10 + X.d.getD c 0) &&
        ex c x.q y.q z.q (x.q + x.r + x.s) (y.q + y.r + y.s) (z.q + z.r + z.s)) ||
      decide (x.val + y.val + z.val ≤ X.W.getD c 0)

/-- The numbers that depend on the line. -/
def Data.Fits (X : Data) (i : ℕ) : Prop :=
  X.R.Ok 11 ∧ X.R.β = 0 ∧ X.R.δ = 0 ∧
  ∀ j < 11, X.d.getD (X.cl.getD j 0) 0 = dn i j ∧
    ((List.range 11).filter fun j' => dn i j' = 0 ∧ near i j j' = false).length ≤ X.fL.getD (X.cl.getD j 0) 0 ∧
    ((List.range 11).filter fun j' => dn i j' ≠ 0 ∧ near i j j' = false).length ≤ X.fN.getD (X.cl.getD j 0) 0

/-- The bound for `2 h E`. -/
def Data.total (X : Data) (i : ℕ) : ℤ :=
  ((List.range 11).map fun j => X.W.getD (X.cl.getD j 0) 0).sum + 12 * X.R.α +
    X.R.γ * (((List.range 11).filter fun j => dn i j = 0).length * (((List.range 11).filter fun j => dn i j = 0).length - 1))

/-! ### The bases by number -/

/-- Base `j` of line `i`. -/
def bs (i j : ℕ) : Finset (Fin 29) := {ray i j 0, ray i j 1, ray i j 2}

theorem lines_len : ∀ i < 7, (EndpointCaps.lines.getD i []).length = 11 := by decide

theorem rays_ne : ∀ i < 7, ∀ j < 11, ray i j 0 ≠ ray i j 1 ∧ ray i j 0 ≠ ray i j 2 ∧ ray i j 1 ≠ ray i j 2 := by
  decide +kernel

theorem bs_ne : ∀ i < 7, ∀ j < 11, ∀ j' < 11, j ≠ j' →
    ((List.range 3).any fun p => decide (ray i j p ≠ ray i j' 0 ∧ ray i j p ≠ ray i j' 1 ∧ ray i j p ≠ ray i j' 2)) = true := by
  decide +kernel

theorem places_len : ∀ i < 7, ∀ v, (∃ a ∈ places i v, places i v = [a]) ∨
    ∃ a ∈ places i v, ∃ b ∈ places i v, places i v = [a, b] := by
  decide +kernel

end AtMost36
