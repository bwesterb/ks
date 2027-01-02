import LooseFull.Family
import FewMarksPair.Abstract3
import NoSharedExtra.Statement

/-!
# Two compatible ordinary rays with few marks (math-model 107u): statements

From other libraries: `bases G`: ALL triangles of `G` (the geometric bases of `x` for `G = orthGraph x`); `mul G v`: the number of bases through `v`; `kk G v`: the number `k(v)` of bases without `v` that
contain a neighbour of `v`; `Extra G u v`: joined, in no common base; `Loose`, `Full`.  A ray is *ordinary* if `mul G v = 2`, *private* if `mul G v = 1`.

The theorem is about graphs: the only fact about right angles that is used is that two different rays have at most one common perpendicular. -/

open Classical Finset
open TwoThreefold (bases mul)
open CommonMate (Extra)
open LooseFull (kk Loose Full)

namespace FewMarksPair

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- **The families of 107u.** -/
structure Family : Prop where
  order : Fintype.card V = 29 ∨ Fintype.card V = 30
  unique : ∀ u v a b, u ≠ v → G.Adj u a → G.Adj v a → G.Adj u b → G.Adj v b → a = b
  thirteen : #(bases G) = 13
  once_or_twice : ∀ v, mul G v = 1 ∨ mul G v = 2

/-- `a(v)`: the number of ordinary neighbours. -/
noncomputable def ords (v : V) : ℕ := #{w | mul G w = 2 ∧ G.Adj v w}

/-- `f` and `j`. -/
noncomputable def fulls : ℕ := #{t ∈ bases G | Full G t}
noncomputable def looses : ℕ := #{t ∈ bases G | Loose G t}

/-- Extra pairs of ordinary rays. -/
def extraGraph : SimpleGraph V where
  Adj u v := Extra G u v ∧ mul G u = 2 ∧ mul G v = 2
  symm := ⟨fun _ _ h => ⟨⟨h.1.1.symm, fun ⟨t, a, b, c⟩ => h.1.2 ⟨t, a, c, b⟩⟩, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.1.ne rfl⟩

/-- `e`. -/
noncomputable def extras : ℕ := #(extraGraph G).edgeFinset

/-- **The marks** of `u`, `v`: in the bases that contain neither, the slots at a right angle to at least one of them. -/
noncomputable def marks (u v : V) : ℕ := ∑ t ∈ bases G with u ∉ t ∧ v ∉ t, #{w ∈ t | G.Adj u w ∨ G.Adj v w}

/-- **Compatible** pairs: different ordinary rays, no right angle. -/
def Compatible (u v : V) : Prop := u ≠ v ∧ mul G u = 2 ∧ mul G v = 2 ∧ ¬G.Adj u v

theorem marks_comm (u v : V) : marks G u v = marks G v u := by
  unfold marks; refine sum_congr (filter_congr fun t _ => and_comm) fun t _ => ?_
  congr 1; exact filter_congr fun w _ => or_comm

theorem Compatible.symm {u v : V} (h : Compatible G u v) : Compatible G v u := ⟨h.1.symm, h.2.2.1, h.2.1, fun k => h.2.2.2 k.symm⟩

/-- **The good pairs**: compatible, at most five marks. -/
def goodGraph : SimpleGraph V where
  Adj u v := Compatible G u v ∧ marks G u v ≤ 5
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [marks_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.1 rfl⟩

/-- Compatible pairs without a common perpendicular. -/
def freeGraph : SimpleGraph V where
  Adj u v := Compatible G u v ∧ ∀ z, G.Adj u z → ¬G.Adj v z
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun z a b => h.2 z b a⟩⟩
  loopless := ⟨fun _ h => h.1.1 rfl⟩

/-- Those with `k(u) + k(v) > 6`. -/
def heavyGraph : SimpleGraph V where
  Adj u v := (freeGraph G).Adj u v ∧ 6 < kk G u + kk G v
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- `K`. -/
noncomputable def kSum : ℕ := ∑ v with mul G v = 2, kk G v

/-- The term of `v` in `D`. -/
noncomputable def cost (v : V) : ℤ := if mul G v = 2 then ((ords G v : ℤ) - 1) * ((ords G v : ℤ) - 2) / 2 else ((ords G v : ℤ) - 2) * ((ords G v : ℤ) - 3) / 2

/-- `D`. -/
noncomputable def dSum : ℤ := ∑ v, cost G v

/-- `v` is outside the two ranges: an ordinary ray without exactly one or two ordinary neighbours, or a private ray without exactly two or three. -/
def Outside (v : V) : Prop := mul G v = 2 ∧ ¬(1 ≤ ords G v ∧ ords G v ≤ 2) ∨ mul G v = 1 ∧ ¬(2 ≤ ords G v ∧ ords G v ≤ 3)

/-- **Identity (1).** -/
def Identity : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Family G →
  2 * (kSum G : ℤ) + #(freeGraph G).edgeFinset + dSum G = ((39 - Fintype.card V).choose 2 : ℕ) + Fintype.card V + 6 * fulls G + 6 * looses G + 5 * extras G

/-- **Inequality (2)**, if every compatible pair marks at least six slots. -/
def Inequality : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Family G → (∀ u v, Compatible G u v → 6 ≤ marks G u v) →
  dSum G + #(heavyGraph G).edgeFinset ≤ 6 * fulls G + 6 * looses G + 5 * extras G - if fulls G = 0 then 2 else 0

/-- **The theorem of 107u.** -/
def Theorem107u : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Family G →
  (fulls G = 0 → looses G = 0 → extras G = 0 → 2 ≤ #(goodGraph G).edgeFinset) ∧
  (fulls G + looses G + extras G = 1 → 1 ≤ #(goodGraph G).edgeFinset ∨ #{v | Outside G v} ≤ if looses G = 1 then 4 else if extras G = 1 then 3 else 6)

end FewMarksPair
