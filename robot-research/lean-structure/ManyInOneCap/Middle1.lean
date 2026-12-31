import ManyInOneCap.Minorants

/-! # Kernel computation, about a minute -/

namespace ManyInOneCap

theorem middle_ok1 : mok1 middle.N middle.q0 middle.L = true := by decide +kernel

end ManyInOneCap
