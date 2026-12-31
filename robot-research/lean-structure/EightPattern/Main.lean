import EightPattern.Finite
import AlmostAllContacts.Full

/-!
# Eight disjoint bases with 25 contacts have one pattern only (math-model 057i, section 2)

Proved: the whole way from bases in space to finitely many tables of whole numbers.  Left as a hypothesis: `EveryTableClosed`, a statement about
these tables (each of them, except the pattern `shown8`, has a certificate).  Everything else that 057i needs is proved in `AlmostAllContacts`.
-/

open TwoMoreLines (ContactBound)

namespace EightPattern
open AlmostAllContacts

/-- **057i, section 2**: `AlmostAllContacts.EightUnique` from the finite hypothesis. -/
theorem eightUnique (H : EveryTableClosed) : EightUnique := eightUnique_of eightTheorem (excluded_of H)

/-- The same from a checked search tree for the first table (`Load.lean` makes such trees). -/
theorem eightUnique_of_tree (H : Excluded) : EightUnique := eightUnique_of eightTheorem H

/-- **057i**: at most 30 contacts of nine disjoint bases, at most 37 of ten. -/
theorem nineTenTheorem (H : EveryTableClosed) : NineTenTheorem := AlmostAllContacts.nineTenTheorem (eightUnique H)
theorem contactBound_nine_30 (H : EveryTableClosed) : ContactBound 9 30 := AlmostAllContacts.contactBound_nine_30 (eightUnique H)

end EightPattern
