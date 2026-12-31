import SevenApart.CertData

/-!
# The search through all lists of causes (027e, section 2)

A state is the list of the rows so far, newest first.  Costs are in units of `d / 10⁶`.
-/

namespace SevenApart

/-- One selected ray: its number, the causes of its two unavailable rays (`p < q`, or 0 last), its cost `f`, the bound `sp`
(`sq`) for the ray `p` (`q`) and this one as a pair of linked causes. -/
structure Row where
  idx : ℕ
  p : ℕ
  q : ℕ
  f : ℕ
  sp : ℕ
  sq : ℕ

def UNIT : ℕ := 1000000

def newt (x : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | n + 1, r => newt x n ((r + x / r) / 2)

/-- A number at least `√x`. -/
def root (x : ℕ) : ℕ :=
  let r := newt x 7 (2 ^ (Nat.log2 x / 2 + 1)) + 1
  bif Nat.ble x (r * r) then r else x

/-- `H(F, K)`, rounded up. -/
def hh (F K : ℕ) : ℕ := (12 * F + 5 * K + root (16 * (K * (3 * F + K))) + 8) / 9

/-- The bound for the causes `a`, `b` together, `b` the later one. -/
def pr (a b : Row) : ℕ :=
  bif Nat.beq b.p a.idx then min (a.f + b.f) b.sp else bif Nat.beq b.q a.idx then min (a.f + b.f) b.sq else a.f + b.f

def row0 (j : ℕ) : Row := ⟨j, 0, 0, 2 * UNIT, 0, 0⟩
def row1 (j : ℕ) (a : Row) : Row := ⟨j, a.idx, 0, a.f + UNIT, hh a.f UNIT, 0⟩
def row2 (j : ℕ) (a b : Row) : Row := ⟨j, a.idx, b.idx, pr a b, hh a.f b.f, hh b.f a.f⟩

/-- `g` holds for all pairs (earlier, later). -/
def allP (g : Row → Row → Bool) : List Row → Bool
  | [] => true
  | b :: l => l.all (fun a => g a b) && allP g l

/-- `g` holds for all triples (earliest first). -/
def allT (g : Row → Row → Row → Bool) : List Row → Bool
  | [] => true
  | c :: l => allP (fun a b => g a b c) l && allT g l

/-- All causes in the order of the occurrences. -/
def key : List Row → List ℕ → List ℕ
  | [], L => L
  | r :: l, L => key l (r.p :: r.q :: L)

/-- What is fixed during a search: number of forced rays, threshold `num / den`, certificates. -/
structure Par where
  k : ℕ
  num : ℕ
  den : ℕ
  certs : List (List Rec)

/-- The final list of causes `c₀ c₁ c₂` with cost `val` is impossible. -/
def leaf (P : Par) (st : List Row) (c₀ c₁ c₂ val : ℕ) : Bool :=
  Nat.blt (val * P.num) (UNIT * P.den) ||
    P.certs.any fun l => (l.map Rec.c == key st [c₀, c₁, c₂]) && certOK P.k P.num P.den l

def leaves (P : Par) (st : List Row) : Bool :=
  leaf P st 0 0 0 (3 * UNIT) && st.all (fun a => leaf P st a.idx 0 0 (a.f + 2 * UNIT)) &&
    allP (fun a b => leaf P st a.idx b.idx 0 (pr a b + UNIT)) st &&
    allT (fun a b c => leaf P st a.idx b.idx c.idx (min (pr a b + c.f) (min (pr a c + b.f) (pr b c + a.f)))) st

def go (P : Par) : ℕ → List Row → Bool
  | 0, st => leaves P st
  | n + 1, st => go P n (row0 (st.length + 1) :: st) && st.all (fun a => go P n (row1 (st.length + 1) a :: st)) &&
      allP (fun a b => go P n (row2 (st.length + 1) a b :: st)) st

/-- The thresholds for 1, …, 7 bases. -/
def par : ℕ → Par
  | 0 => ⟨0, 1, 3, []⟩
  | 1 => ⟨1, 1, 4, []⟩
  | 2 => ⟨2, 9, 46, certs2⟩
  | 3 => ⟨3, 149, 1000, certs3⟩
  | 4 => ⟨4, 37, 400, certs4⟩
  | 5 => ⟨5, 1, 20, certs5⟩
  | _ => ⟨6, 1, 33, []⟩

theorem go2 : go (par 2) 2 [] = true := by decide +kernel
theorem go3 : go (par 3) 3 [] = true := by decide +kernel
theorem go4 : go (par 4) 4 [] = true := by decide +kernel
theorem go5 : go (par 5) 5 [] = true := by decide +kernel

end SevenApart
