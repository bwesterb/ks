import UnreachedComponent.Sound

/-! Search tree for m = 7: 3 pairs, 2 of them at axes.  4 states.  Made by num/cert.cpp and num/emit.py; checked here by the kernel. -/

namespace UnreachedComponent.C32

set_option maxRecDepth 100000

def cfg : Cfg := ⟨7, 0x5610243, 0x2000400002000100030015000e, [0, 1], [], false, false, []⟩

def t : Table := .node (.node (.node (.nil) ⟨0, 0, 0, 65536, 49, 0x80000194d0805000000001950c8410000000000000047⟩ (.nil)) ⟨17717, 0, 0, 65536, 81, 0x157000000000000014f0000000000000047⟩ (.nil)) ⟨5, 0, 0, 131072, 42, 0x300000000000000030000000000000003⟩ (.node (.nil) ⟨53, 0, 0, 65536, 49, 0x400001950c84100000000000000cf0000000000000047⟩ (.nil))

theorem ok : okCfg cfg = true := by decide +kernel
theorem ok0 : okFrom cfg t 0 4 = true := by decide +kernel

theorem all : ∀ i < 4, okNode cfg t i = true := by
  intro i hi
  exact okFrom_iff ok0 i (by omega) (by omega)

theorem found {V : Type} {G : SimpleGraph V} {O A : Set V} {μ : V → V} {φ : ℕ → V} (H : Hyp cfg G O A μ) (L : Lab cfg O A μ φ) : Found cfg G O A μ :=
  run (n := 4) ok all (by norm_num) (by decide +kernel) H L

end UnreachedComponent.C32
