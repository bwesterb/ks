import Sines.Adversarial
import Sines.Sparse

/-! Controls.  The counts are made with `#eval` (compiled/interpreted code): they test the checker, no
theorem depends on them. -/

namespace Sines

/-- all lists obtained by applying `f` to one element -/
def atEach {α : Type} (f : α → α) : List α → List (List α)
  | [] => []
  | a :: l => (f a :: l) :: (atEach f l).map (a :: ·)

/-- all lists obtained by leaving out one element -/
def dropEach {α : Type} : List α → List (List α)
  | [] => []
  | a :: l => l :: (dropEach l).map (a :: ·)

/-- one exponent of a relation raised by 1 -/
def raised (C : Cert) : List Cert :=
  let f : PathRow → PathRow := fun r => { r with m := r.m + 1 }
  (atEach f C.pos).map (fun l => { C with pos := l }) ++
  (atEach f C.neg).map (fun l => { C with neg := l })

/-- one relation left out -/
def dropped (C : Cert) : List Cert :=
  (dropEach C.pos).map (fun l => { C with pos := l }) ++
  (dropEach C.neg).map (fun l => { C with neg := l })

/-- one relation moved to the other side (exponent negated) -/
def negated (C : Cert) : List Cert :=
  ((List.range C.pos.length).map fun i =>
    { C with pos := C.pos.eraseIdx i, neg := (C.pos[i]?.toList) ++ C.neg }) ++
  ((List.range C.neg.length).map fun i =>
    { C with neg := C.neg.eraseIdx i, pos := (C.neg[i]?.toList) ++ C.pos })

/-- (number tried, number accepted) -/
def count (f : Cert → List Cert) : Nat × Nat :=
  certified.foldl (fun s (G, C) =>
    let l := f C
    (s.1 + l.length, s.2 + (l.filter (check G.n G.edges)).length)) (0, 0)

/-- one edge of the graph left out, certificate unchanged: (tried, accepted) -/
def countEdge : Nat × Nat :=
  certified.foldl (fun s (G, C) =>
    let l := dropEach G.edges
    (s.1 + l.length, s.2 + (l.filter fun e => check G.n e C).length)) (0, 0)

#eval ("unchanged", count fun C => [C])
#eval ("exponent + 1", count raised)
#eval ("relation left out", count dropped)
#eval ("exponent negated", count negated)
#eval ("edge left out (accepted if the certificate does not use it)", countEdge)
#eval ("candidate certificates on the six real sets", 6 * certified.length,
  ([r3, r0, r2, r5, r1, r7].map fun G =>
    (certified.filter fun p => check G.n G.edges p.2).length).sum)
#eval ("false graph = real set + 1 to 4 pairs: number, accepted for the false graph, accepted for the real set",
  adversarial.length, (adversarial.filter fun p => check p.2.1.n p.2.1.edges p.2.2).length,
  (adversarial.filter fun p => check p.1.n p.1.edges p.2.2).length)

/-- The first hand proof with one exponent 2 instead of 1 is rejected, by the kernel. -/
example : check small0.n small0.edges
    ⟨[⟨2,1,6,0,7⟩, ⟨1,5,8,4,7⟩, ⟨1,3,9,2,7⟩], [⟨1,3,6,0,7⟩, ⟨1,1,8,4,7⟩, ⟨1,5,9,2,7⟩], [],
      [⟨1,0,0,1⟩, ⟨1,0,4,5⟩, ⟨1,0,2,3⟩], ⟨1,0,3,6,1⟩⟩ = false := by decide +kernel

/-- info: 'Sines.r3_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms r3_rejects

end Sines
