import ManyInOneCap.Minorants

/-! # Kernel computation, about a minute -/

namespace ManyInOneCap

theorem middle_ok2 : mok2 middle.N middle.q0 middle.L = true := by decide +kernel

end ManyInOneCap
