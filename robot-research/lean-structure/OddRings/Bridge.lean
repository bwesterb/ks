import OddRings.Statement
import OddCycles.Statement

/-! # The same rings as in the library `OddCycles` (045b, 052c) -/

namespace OddRings

theorem isRing_iff {k : ℕ} {x : ZMod k → TriangleRules.E} : IsRing k x ↔ OddCycles.OddRing k x :=
  ⟨fun h => ⟨h.odd, h.unit, h.orth⟩, fun h => ⟨h.odd, h.unit, h.orth⟩⟩

end OddRings
