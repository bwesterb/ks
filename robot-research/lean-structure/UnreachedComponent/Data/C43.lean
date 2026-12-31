import UnreachedComponent.Sound

/-! Search tree for m = 8: 4 pairs, 3 of them at axes.  4 states.  Made by num/cert.cpp and num/emit.py; checked here by the kernel. -/

namespace UnreachedComponent.C43

set_option maxRecDepth 100000

def cfg : Cfg := ⟨8, 0x67210543, 0x40008000040002000100230015000e, [0, 1, 2], [], false, false, []⟩

def t : Table := .node (.node (.node (.nil) ⟨0, 0, 4, 3, 0, 0x800019d50c84100080001d950c841000000000000008300000000000000430000000000000000000000000000000300000000000000030000000000000000⟩ (.nil)) ⟨17974, 0, 0, 65536, 177, 0x1d90d4409000000000000019b0000000000000087000000000000018f000000000000008b0000000000000047⟩ (.nil)) ⟨3626566, 0, 0, 65536, 177, 0x19b000000000000019b000000000000019b00000000000000cf000000000000008b0000000000000047⟩ (.node (.nil) ⟨54, 0, 0, 65536, 113, 0x40001d914c48100040001d950c841000000000000008700000000000000cf000000000000008b0000000000000047⟩ (.nil))

theorem ok : okCfg cfg = true := by decide +kernel
theorem ok0 : okFrom cfg t 0 4 = true := by decide +kernel

theorem all : ∀ i < 4, okNode cfg t i = true := by
  intro i hi
  exact okFrom_iff ok0 i (by omega) (by omega)

theorem found {V : Type} {G : SimpleGraph V} {O A : Set V} {μ : V → V} {φ : ℕ → V} (H : Hyp cfg G O A μ) (L : Lab cfg O A μ φ) : Found cfg G O A μ :=
  run (n := 4) ok all (by norm_num) (by decide +kernel) H L

end UnreachedComponent.C43
