import FourBlockers.Graph

/-!
# 057m, section 5: the last table, checked in the kernel

A graph `M` with `w` edges; `cst` bounds the cost of an edge by the degrees of its ends; `jointCap e z` bounds the probability (in units of `10⁻⁷`) of the joint
event; `C` is a set of seven or eight vertices as in section 4 (certificate), for which two or four pairs of bases are not in contact.
-/

namespace FourBlockers

def edges (M : ℕ) : List (ℕ × ℕ) := pairs.filter fun p => adj M p.1 p.2

/-- The cost of an edge between vertices of degrees `d`, `d'`: the row `S` of 057m, with the slightly larger numbers of `ManyMates`. -/
def cst (w d d' : ℕ) : ℕ :=
  if d + d' ≤ 2 then 168280 + 2860 * (w - 1) else if d + d' = 3 then 217560 else if d + d' = 4 then (if d = 2 then 303800 else 244150)
  else if d + d' = 5 then 331380 else 434320

/-- The bounds used for the joint event, by the number `e` of centres among `x₁, x₂` and the number `z` of centres among `y₁, y₂`. -/
def jointCap : ℕ → ℕ → ℕ
  | 0, 0 => 900000 | 0, 1 => 923000 | 0, 2 => 1053000 | 1, 2 => 1066000 | 2, 2 => 1120000 | _, _ => 990000

/-- `C`: no two joined, and no other vertex is joined to three of them. -/
def okClean (M : ℕ) (C : List ℕ) : Bool :=
  decide C.Nodup && C.all (fun i => decide (i < 10)) && C.all (fun i => C.all fun j => !adj M i j) &&
    r10.all fun v => C.contains v || decide ((C.filter fun j => adj M v j).length ≤ 2)

def uu (C : List ℕ) : ℕ := if C.length = 8 then 4 else if C.length = 7 then 2 else 0

def total (w M : ℕ) : ℕ := ((edges M).map fun p => cst w (deg M p.1) (deg M p.2)).sum

/-- The number of edges with two ends of degree one that are not in `Y`. -/
def free (M : ℕ) (Y : List (ℕ × ℕ)) : ℕ := ((edges M).filter fun p => decide (deg M p.1 = 1) && decide (deg M p.2 = 1) && !Y.contains p).length

/-- The inequality (5) fails for all `e` that are possible. -/
def fails (w M u : ℕ) (Y : List (ℕ × ℕ)) : Bool :=
  (List.range 3).all fun e => decide (free M Y < e) || decide (jointCap e Y.length + 98150 + total w M < 488280 * w + 73990 * u)

def meet (p q : ℕ × ℕ) : Bool := p.1 == q.1 || p.1 == q.2 || p.2 == q.1 || p.2 == q.2

/-- The two edges are disjoint and no edge meets both. -/
def far (M : ℕ) (p q : ℕ × ℕ) : Bool := !meet p q && (edges M).all fun r => !(meet r p && meet r q)

/-- The graph with three disjoint edges, where two centres `y₁, y₂` need one more missing contact. -/
def special : ℕ := graphs3.foldr (fun G m => if r10.all fun v => decide (deg G.1 v ≤ 1) then G.1 else m) 0

def okFinal (w : ℕ) (G : ℕ × List ℕ) : Bool :=
  (G.2.isEmpty || okClean G.1 G.2) && fails w G.1 (uu G.2) [] && (edges G.1).all (fun p => fails w G.1 (uu G.2) [p]) &&
    (decide (G.1 = special) || (edges G.1).all fun p => (edges G.1).all fun q => !far G.1 p q || fails w G.1 (uu G.2) [p, q])

/-- For three disjoint edges: whichever end of each edge is chosen, with the four other vertices it is a set as above; three missing contacts are enough. -/
def okSpecial : Bool :=
  (edges special).all (fun p => (edges special).all fun q => p == q || (fails 3 special 3 [p, q] &&
    [p.1, p.2].all fun i => [q.1, q.2].all fun j => (r10.filter fun v => decide (v ≠ i) && decide (v ≠ j)).any fun k => 
      let C := (r10.filter fun v => decide (deg special v = 0)) ++ [i, j, k]
      okClean special C && decide (C.length = 7)))

set_option maxRecDepth 100000
theorem finals3 : graphs3.all (okFinal 3) = true := by decide +kernel
theorem finals4 : graphs4.all (okFinal 4) = true := by decide +kernel
theorem finals5 : graphs5.all (okFinal 5) = true := by decide +kernel
theorem finals6 : graphs6.all (okFinal 6) = true := by decide +kernel
theorem finals7 : graphs7.all (okFinal 7) = true := by decide +kernel
theorem finalSpecial : okSpecial = true := by decide +kernel

theorem finals {w : ℕ} (h3 : 3 ≤ w) (h7 : w ≤ 7) {G : ℕ × List ℕ} (hG : G ∈ graphs w) : okFinal w G = true := by
  interval_cases w
  exacts [List.all_eq_true.1 finals3 G hG, List.all_eq_true.1 finals4 G hG, List.all_eq_true.1 finals5 G hG, List.all_eq_true.1 finals6 G hG,
    List.all_eq_true.1 finals7 G hG]

end FourBlockers
