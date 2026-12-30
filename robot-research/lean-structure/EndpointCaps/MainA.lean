import EndpointCaps.Rows

/-!
# Main theorems, part A: math-model 031
-/

namespace EndpointCaps

theorem profile_theorem : ProfileTheorem := fun _ _ h => profile h.facts

theorem cap_theorem : CapTheorem := fun _ _ h => cap_graph h.facts

theorem lineSix_theorem : LineSixTheorem := fun _ _ h h2 h3 => six_graph h.facts h2.le h3

theorem lineFourFive_theorem : LineFourFiveTheorem := fun _ _ h h2 h3 hc => by
  have := separate_bound h.facts h3 h2 hc; omega

end EndpointCaps
