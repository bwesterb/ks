import ManyInOneCap.Minorants

/-! # Kernel computation, about a minute -/

namespace ManyInOneCap

theorem large_ok1 : mok1 large.N large.q0 large.L = true := by decide +kernel

end ManyInOneCap
