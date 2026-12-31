import UnreachedComponent.Sound

/-! Search tree for m = 4: 1 pairs, 1 of them at axes.  1 states.  Made by num/cert.cpp and num/emit.py; checked here by the kernel. -/

namespace UnreachedComponent.C11

set_option maxRecDepth 100000

def cfg : Cfg := ⟨4, 0x213, 0x100030005000e, [0], [], false, false, []⟩

def t : Table := .node (.nil) ⟨0, 0, 0, 65536, 1, 0x0⟩ (.nil)

theorem ok : okCfg cfg = true := by decide +kernel
theorem ok0 : okFrom cfg t 0 1 = true := by decide +kernel

theorem all : ∀ i < 1, okNode cfg t i = true := by
  intro i hi
  exact okFrom_iff ok0 i (by omega) (by omega)

theorem found {V : Type} {G : SimpleGraph V} {O A : Set V} {μ : V → V} {φ : ℕ → V} (H : Hyp cfg G O A μ) (L : Lab cfg O A μ φ) : Found cfg G O A μ :=
  run (n := 1) ok all (by norm_num) (by decide +kernel) H L

end UnreachedComponent.C11
