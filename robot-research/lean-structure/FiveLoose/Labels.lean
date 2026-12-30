import FiveLoose.Search

/-!
# The two labelled lists of 30 rays

Four bases through `h` and four loose bases (`par4`, slots from 18), three and five (`par3`, slots from 15).  Label 0 is `h`.
-/

namespace FiveLoose.Search

/-- The graph with the triangles `l` and `K` further triangles from `L0`. -/
def tri (a b c : ℕ) : ℕ := Nat.lor (ed a b) (Nat.lor (ed a c) (ed b c))
def base (K L0 : ℕ) (l : List (ℕ × ℕ × ℕ)) : ℕ :=
  ((List.range K).map fun i => (L0 + 3 * i, L0 + 3 * i + 1, L0 + 3 * i + 2)).foldr (fun t G => Nat.lor (tri t.1 t.2.1 t.2.2) G)
    (l.foldr (fun t G => Nat.lor (tri t.1 t.2.1 t.2.2) G) 0)

def bases4 : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 13), (0, 2, 14), (0, 3, 15), (0, 4, 16), (1, 5, 6), (2, 7, 8), (3, 9, 10), (4, 11, 12), (5, 7, 9), (6, 11, 17)]
def bases3 : List (ℕ × ℕ × ℕ) := [(0, 1, 10), (0, 2, 11), (0, 3, 12), (1, 4, 5), (2, 6, 7), (3, 8, 9), (4, 6, 13), (5, 8, 14)]

/-- Three bases through `0`, `a` is a private ray close to the second private ray. -/
def par4 (a : ℕ) : Par where
  K := 4
  L0 := 18
  prs := [(13, 14), (13, 15), (13, 16), (13, 17), (14, 16), (14, 17), (15, 16), (15, 17)]
  alts := [[(14, a, 3)]]
  cls := []

def par3 : Par where
  K := 5
  L0 := 15
  prs := [(10, 11), (10, 13), (10, 12), (10, 14), (11, 12), (11, 14), (13, 12), (13, 14), (0, 7)]
  alts := [[(0, 7, 4)], [(0, 0, 5)], [(7, 7, 5)], [(10, 10, 5)], [(11, 11, 5)], [(13, 13, 5)], [(12, 12, 5)], [(14, 14, 5)],
    [(11, 10, 4), (11, 12, 3), (11, 14, 3)], [(11, 10, 3), (11, 12, 4), (11, 14, 3)], [(11, 10, 3), (11, 12, 3), (11, 14, 4)],
    [(12, 10, 4), (12, 11, 3), (12, 13, 3)], [(12, 10, 3), (12, 11, 4), (12, 13, 3)], [(12, 10, 3), (12, 11, 3), (12, 13, 4)],
    [(10, 11, 3), (10, 13, 3), (10, 12, 3), (10, 14, 3)]]
  cls := []

/-- The seven ways to block two choices in each of five bases (slots `3 i`, `3 i + 1`). -/
def classes : List (List (ℕ × ℕ)) :=
  [[(0, 9), (1, 12), (3, 9), (4, 13), (6, 10), (7, 12), (10, 13)], [(0, 9), (1, 12), (3, 6), (4, 12), (7, 10), (6, 13), (9, 13)],
    [(0, 9), (1, 12), (3, 6), (4, 13), (7, 13), (10, 12)], [(0, 9), (1, 12), (3, 6), (4, 13), (7, 10), (6, 12), (9, 13)],
    [(0, 9), (1, 12), (3, 6), (3, 9), (4, 13), (7, 10), (6, 12)], [(0, 9), (1, 12), (3, 6), (4, 9), (4, 12), (7, 10), (7, 13), (10, 13)],
    [(0, 6), (0, 9), (1, 12), (3, 7), (4, 10), (3, 13), (6, 9), (7, 13)]]

def par3c : Par := { par3 with alts := [], cls := classes }

/-- The edges of a class in the loose bases. -/
def withClass (G : ℕ) (l : List (ℕ × ℕ)) : ℕ := l.foldr (fun e G => Nat.lor (ed (15 + e.1) (15 + e.2)) G) G

/-- Slots 0 and 1 of the loose bases are not joined to `a`, `b`. -/
def ban (a b : ℕ) : ℕ := ((List.range 5).flatMap fun i => [30 * a + (15 + 3 * i), 30 * b + (15 + 3 * i), 30 * a + (15 + 3 * i + 1), 30 * b + (15 + 3 * i + 1)]).foldr
  (fun i B => Nat.lor (Nat.pow 2 i) B) 0

/-- The graphs of the possible orders: every base but the last keeps one ray, the last none.  `S`: the labels taken so far. -/
def roots (L0 : ℕ) : ℕ → ℕ → List ℕ → ℕ → List ℕ
  | 0, i, S, G => fc (Nat.add L0 (Nat.mul 3 i)) fun n => 
    (tris S).map fun t => Nat.lor (ed t.1 n) (Nat.lor (ed t.2.1 (Nat.add n 1)) (Nat.lor (ed t.2.2 (Nat.add n 2)) G))
  | r + 1, i, S, G => fc (Nat.add L0 (Nat.mul 3 i)) fun n =>  fc (Nat.add n 2) fun m =>
    (pairs S).flatMap fun p => roots L0 r (Nat.succ i) (S ++ [m]) (Nat.lor (ed p.1 n) (Nat.lor (ed p.2 (Nat.add n 1)) G))
where
  tris : List ℕ → List (ℕ × ℕ × ℕ)
    | [] => []
    | a :: l => (pairs l).map (fun p => (a, p.1, p.2)) ++ tris l

end FiveLoose.Search
