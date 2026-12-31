import EqualPairs.Field
import ParityBlocks.Colour

/-!
# The finite checks for the eight configurations, by the kernel

READ THIS.  `Checked`: what is computed about a configuration.  `checked`: all eight pass.
-/

namespace EqualPairs

open ParityBlocks

namespace Config

/-- The product of two rays in the form. -/
def dotL (D : Config) (v w : Fin 25) : List ℤ :=
  let p := fun k => mulL (D.form k) (mulL (D.coord v k) (D.coord w k))
  rem D.q (addL (p 0) (addL (p 1) (p 2)))

/-- With `c = A / B` and `m` the length of `l`: the pair `h, p` with `p = B^m` and `B h = p l(c)`. -/
def hom (q A B : List ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | a :: l => let r := hom q A B l; (rem q (addL (smL a r.2) (mulL A r.1)), rem q (mulL B r.2))

/-- Numerator and denominator of the squared cosine of rays 0 and 1. -/
def num (D : Config) : List ℤ := rem D.q (mulL (D.dotL 0 1) (D.dotL 0 1))
def den (D : Config) : List ℤ := rem D.q (mulL (D.dotL 0 0) (D.dotL 1 1))

end Config

structure Checked (D : Config) (g : List (List (Fin 25))) : Prop where
  short : ∀ v w, (rem D.q (D.dotL v w)).length ≤ D.q.length
  dots : ∀ v w, v ≠ w → isZero (rem D.q (D.dotL v w)) = D.right v w
  table : Table D.bases D.right
  loop : ∀ v, D.right v v = false
  zero_one : D.right 0 1 = false
  far : ∀ v, ∃ w, v ≠ w ∧ D.right v w = false
  apart : ∀ v w, v ≠ w → D.right v w = true ∨ ∃ s, v ≠ s ∧ D.right v s = true ∧ w ≠ s ∧ D.right w s = false
  ok : ∀ s ∈ branch D.right D.bases [], (∀ t ∈ D.bases, (s.toFinset ∩ t.toFinset).card = 1) ∧ ∀ v ∈ s, ∀ w ∈ s, D.right v w = false
  zeros : ((found D.bases D.right).filter fun S => 0 ∉ S ∧ 1 ∉ S).card = D.zeros
  ones : ((found D.bases D.right).filter fun S => 0 ∈ S ∧ 1 ∈ S).card = D.ones
  sixteen : (fam D.bases).card = 16
  once : ∀ v, EvenBases.mult (fam D.bases) v = if v = 0 ∨ v = 1 then 1 else 2
  even : ∀ s ∈ g, ∀ t ∈ D.bases, (s.toFinset ∩ t.toFinset).card % 2 = 0
  apart' : ∀ v w, v ≠ w → (v = 0 ∧ w = 1 ∨ v = 1 ∧ w = 0) ∨ ∃ s ∈ g, s.contains v ≠ s.contains w
  hit : ∀ v, ∃ s ∈ g, s.contains v = true
  root : isZero (Config.hom D.q D.num D.den D.angle).1 = true

set_option maxRecDepth 100000

local macro "chk" : tactic => `(tactic| exact ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)

theorem checked5 : Checked list5 (even 0) := by chk
theorem checked6 : Checked list6 (even 1) := by chk
theorem checked7 : Checked list7 (even 2) := by chk
theorem checked8 : Checked list8 (even 3) := by chk
theorem checked9 : Checked list9 (even 4) := by chk
theorem checked10 : Checked list10 (even 5) := by chk
theorem checked11 : Checked list11 (even 6) := by chk
theorem checked16 : Checked list16 (even 7) := by chk

theorem checked : ∀ i, Checked (config i) (even i)
  | 0 => checked5
  | 1 => checked6
  | 2 => checked7
  | 3 => checked8
  | 4 => checked9
  | 5 => checked10
  | 6 => checked11
  | 7 => checked16

end EqualPairs
