import UnreachedComponent.Sound

/-! Search tree for m = 6: 2 pairs, 1 of them at axes.  2 states.  Made by num/cert.cpp and num/emit.py; checked here by the kernel. -/

namespace UnreachedComponent.C21

set_option maxRecDepth 100000

def cfg : Cfg := ⟨6, 0x450213, 0x100020000100030005000e, [0], [], false, false, []⟩

def t : Table := .node (.node (.nil) ⟨0, 0, 0, 65536, 17, 0x150c841⟩ (.nil)) ⟨4, 0, 0, 65536, 33, 0x113⟩ (.nil)

theorem ok : okCfg cfg = true := by decide +kernel
theorem ok0 : okFrom cfg t 0 2 = true := by decide +kernel

theorem all : ∀ i < 2, okNode cfg t i = true := by
  intro i hi
  exact okFrom_iff ok0 i (by omega) (by omega)

theorem found {V : Type} {G : SimpleGraph V} {O A : Set V} {μ : V → V} {φ : ℕ → V} (H : Hyp cfg G O A μ) (L : Lab cfg O A μ φ) : Found cfg G O A μ :=
  run (n := 2) ok all (by norm_num) (by decide +kernel) H L

end UnreachedComponent.C21
