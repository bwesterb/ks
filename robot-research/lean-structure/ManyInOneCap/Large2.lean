import ManyInOneCap.Minorants

/-! # Kernel computation, about a minute -/

namespace ManyInOneCap

theorem large_ok2 : mok2 large.N large.q0 large.L = true := by decide +kernel

end ManyInOneCap
