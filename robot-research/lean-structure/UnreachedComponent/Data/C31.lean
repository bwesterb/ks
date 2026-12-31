import UnreachedComponent.Sound

/-! Search tree for m = 8: 3 pairs, 1 of them at axes.  7 states.  Made by num/cert.cpp and num/emit.py; checked here by the kernel. -/

namespace UnreachedComponent.C31

set_option maxRecDepth 100000

def cfg : Cfg := ⟨8, 0x67450213, 0x40008000100020000100030005000e, [0, 1, 2], [], false, false, []⟩

def t : Table := .node (.node (.node (.nil) ⟨4, 0, 0, 65536, 97, 0x80001d914c84100000001d950c8410000000000000113⟩ (.nil)) ⟨476677, 0, 0, 131072, 154, 0x19b00000000000000030000000000000143000000000000000300000000000001430000000000000003⟩ (.node (.nil) ⟨70, 0, 0, 65536, 145, 0x19b0008000151d8c84100100001d950c841⟩ (.nil))) ⟨1540, 0, 0, 131072, 90, 0x300000000000000030000000000000003000000000000000300000000000000030000000000000003⟩ (.node (.node (.nil) ⟨17924, 0, 0, 65536, 97, 0x11300000000000001130000000000000113⟩ (.nil)) ⟨17925, 0, 0, 65536, 145, 0x19b00040001d950c8410000000000000157⟩ (.node (.nil) ⟨0, 0, 0, 65536, 81, 0x140001d950c841000c000151d8c841000c0001d950c841⟩ (.nil)))

theorem ok : okCfg cfg = true := by decide +kernel
theorem ok0 : okFrom cfg t 0 7 = true := by decide +kernel

theorem all : ∀ i < 7, okNode cfg t i = true := by
  intro i hi
  exact okFrom_iff ok0 i (by omega) (by omega)

theorem found {V : Type} {G : SimpleGraph V} {O A : Set V} {μ : V → V} {φ : ℕ → V} (H : Hyp cfg G O A μ) (L : Lab cfg O A μ φ) : Found cfg G O A μ :=
  run (n := 7) ok all (by norm_num) (by decide +kernel) H L

end UnreachedComponent.C31
