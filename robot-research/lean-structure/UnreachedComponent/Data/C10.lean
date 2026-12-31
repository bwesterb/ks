import UnreachedComponent.Sound

/-! Search tree for m = 5: 1 pairs, 0 of them at axes.  2 states.  Made by num/cert.cpp and num/emit.py; checked here by the kernel. -/

namespace UnreachedComponent.C10

set_option maxRecDepth 100000

def cfg : Cfg := ⟨5, 0x34210, 0x80010000300050006, [], [], false, false, []⟩

def t : Table := .node (.node (.nil) ⟨0, 0, 4, 3, 4, 0x10c409000000000010c805000000000010c841⟩ (.nil)) ⟨3, 0, 4, 4, 3, 0xf000000000000000f00000000000000cf⟩ (.nil)

theorem ok : okCfg cfg = true := by decide +kernel
theorem ok0 : okFrom cfg t 0 2 = true := by decide +kernel

theorem all : ∀ i < 2, okNode cfg t i = true := by
  intro i hi
  exact okFrom_iff ok0 i (by omega) (by omega)

theorem found {V : Type} {G : SimpleGraph V} {O A : Set V} {μ : V → V} {φ : ℕ → V} (H : Hyp cfg G O A μ) (L : Lab cfg O A μ φ) : Found cfg G O A μ :=
  run (n := 2) ok all (by norm_num) (by decide +kernel) H L

end UnreachedComponent.C10
