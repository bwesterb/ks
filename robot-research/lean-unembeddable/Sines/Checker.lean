/-! The checker: definitions only, no Mathlib, natural numbers only.

A certificate is a product of powers of the relations
  `cos²(p,t) = sin²(p,r) sin²(q,t)`   for a path `p-q-r-t`          (exponent > 0 or < 0)
  `cos²(w,a) ≤ sin²(w,b)`             for an edge `a-b`              (exponent > 0)
in which everything cancels except a product of cosines and sines on one side.  That side
(`rest`) is listed too, so that the checker only has to compare two products of powers.
A product `∏ (variable k)^(m k)` is coded as the number `∑ m k * 2^(16 k)`. -/

namespace Sines

/-- Exponent `m > 0`, path `p-q-r-t`. -/
structure PathRow where
  (m p q r t : Nat)

/-- Exponent `m > 0`, edge `a-b`, and a path `w-q-r-a`, which shows `cos(w,a) ≠ 0`. -/
structure EdgeRow where
  (m w a b q r : Nat)

/-- The factor `cos²(u,v)^m` (`c = 1`) or `sin²(u,v)^m` (`c = 0`). -/
structure Factor where
  (m c u v : Nat)

structure Cert where
  /-- path relations with positive exponent -/
  pos : List PathRow
  /-- path relations with negative exponent (`m` is the absolute value) -/
  neg : List PathRow
  /-- edge relations -/
  edge : List EdgeRow
  /-- what is left over -/
  rest : List Factor
  /-- a path whose ends `p, t` occur in `rest`: there cosine and sine are both `< 1` -/
  strict : PathRow

/-- The adjacency matrix as one number: bit `32 u + v`. -/
def mask : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: l => (2 ^ (32 * u + v) ||| 2 ^ (32 * v + u)) ||| mask l

def adj (A u v : Nat) : Bool := Nat.blt v 32 && A.testBit (32 * u + v)

def isPath (A p q r t : Nat) : Bool :=
  adj A p q && (adj A q r && (adj A r t &&
    (!Nat.beq p r && (!Nat.beq q t && !Nat.beq p t))))

/-- Number of the variable `cos²(u,v)` (`c = 1`) or `sin²(u,v)` (`c = 0`). -/
def key (c u v : Nat) : Nat :=
  bif Nat.ble u v then 2 * (32 * v + u) + c else 2 * (32 * u + v) + c

/-- `sin²(u,v)^m`, left out if `u, v` are joined, because it is 1. -/
def sinT (A m u v : Nat) : List (Nat × Nat) :=
  bif adj A u v then [] else [(m, key 0 u v)]

def cosTerms : List PathRow → List (Nat × Nat)
  | [] => []
  | ⟨m, p, _, _, t⟩ :: l => (m, key 1 p t) :: cosTerms l

def sinTerms (A : Nat) : List PathRow → List (Nat × Nat)
  | [] => []
  | ⟨m, p, q, r, t⟩ :: l => sinT A m p r ++ (sinT A m q t ++ sinTerms A l)

def edgeCos : List EdgeRow → List (Nat × Nat)
  | [] => []
  | ⟨m, w, a, _, _, _⟩ :: l => (m, key 1 w a) :: edgeCos l

def edgeSin (A : Nat) : List EdgeRow → List (Nat × Nat)
  | [] => []
  | ⟨m, w, _, b, _, _⟩ :: l => sinT A m w b ++ edgeSin A l

def restTerms : List Factor → List (Nat × Nat)
  | [] => []
  | ⟨m, c, u, v⟩ :: l => (m, key c u v) :: restTerms l

def pack : List (Nat × Nat) → Nat
  | [] => 0
  | (m, k) :: l => m * 2 ^ (16 * k) + pack l

def total : List (Nat × Nat) → Nat
  | [] => 0
  | (m, _) :: l => m + total l

def lhs (A : Nat) (C : Cert) : List (Nat × Nat) :=
  cosTerms C.pos ++ (sinTerms A C.neg ++ (edgeCos C.edge ++ restTerms C.rest))

def rhs (A : Nat) (C : Cert) : List (Nat × Nat) :=
  sinTerms A C.pos ++ (cosTerms C.neg ++ edgeSin A C.edge)

def pathsOK (A : Nat) (l : List PathRow) : Bool :=
  l.all fun ⟨_, p, q, r, t⟩ => isPath A p q r t

def edgesOK (A : Nat) (l : List EdgeRow) : Bool :=
  l.all fun ⟨_, w, a, b, q, r⟩ => adj A a b && (!Nat.beq w b && isPath A w q r a)

/-- some factor of `rest` with positive exponent belongs to the ends of the path `strict` -/
def strictOK (A : Nat) (C : Cert) : Bool :=
  isPath A C.strict.p C.strict.q C.strict.r C.strict.t &&
    C.rest.any fun ⟨m, _, u, v⟩ => Nat.blt 0 m &&
      (Nat.beq u C.strict.p && Nat.beq v C.strict.t)

def restOK (n : Nat) (l : List Factor) : Bool :=
  l.all fun ⟨_, c, u, v⟩ => Nat.blt c 2 && (Nat.blt u n && Nat.blt v n)

def check (n : Nat) (edges : List (Nat × Nat)) (C : Cert) : Bool :=
  Nat.ble n 32 &&
  (edges.all (fun e => Nat.blt e.1 n && Nat.blt e.2 n) &&
  (pathsOK (mask edges) C.pos &&
  (pathsOK (mask edges) C.neg &&
  (edgesOK (mask edges) C.edge &&
  (restOK n C.rest &&
  (strictOK (mask edges) C &&
  (Nat.blt (total (lhs (mask edges) C)) (2 ^ 16) &&
  (Nat.blt (total (rhs (mask edges) C)) (2 ^ 16) &&
  Nat.beq (pack (lhs (mask edges) C)) (pack (rhs (mask edges) C))))))))))

end Sines
