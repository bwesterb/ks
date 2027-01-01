import AcyclicContacts.Hitting
import AcyclicContacts.Sharp
import AcyclicContacts.Weighted

/-! # Acyclic colouring of the contact graph (056bp46): the main theorems.  No hypothesis from a computer. -/

namespace AcyclicContacts

/-- **The graph theorem**, for any representatives and any marks. -/
theorem main_acyclic : AcyclicColouring := acyclic_colouring
/-- **(1)**. -/
theorem main_hitting : HittingBound := hitting_bound
/-- **Section 2**, the capacities. -/
theorem main_capacities : Capacities := capacities
/-- **Section 2**, they are sharp. -/
theorem main_sharp : Sharp := sharp
/-- **(2)**. -/
theorem main_weighted : WeightedBound := weighted_bound

end AcyclicContacts
