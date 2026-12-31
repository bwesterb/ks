import UnreachedComponent.Sound

/-! Search tree for m = 7: 2 pairs, 0 of them at axes.  8 states.  Made by num/cert.cpp and num/emit.py; checked here by the kernel. -/

namespace UnreachedComponent.C20

set_option maxRecDepth 100000

def cfg : Cfg := ⟨7, 0x5634210, 0x20004000080010000300050006, [], [], true, false, [[1, 2, 18, 4, 52, 53, 6, 86]]⟩

def t : Table := .node (.node (.node (.node (.nil) ⟨0, 0, 4, 3, 4, 0x1800001590c841001800001950c84100000000000000000000000000000000001400001950c409001400001950c805001400001950c841⟩ (.nil)) ⟨406804, 0, 3, 0, 0, 0x800001950c8410004000010d94805000400001950c841⟩ (.nil)) ⟨406804, 65536, 0, 65536, 49, 0xcf000000000000019b0000000000000047⟩ (.node (.nil) ⟨3, 0, 4, 4, 3, 0x100000158d084100100000194d084100000000000000000000000000000000000000000000000f000000000000000f00000000000000cf⟩ (.nil))) ⟨406788, 0, 5, 0, 0, 0x0⟩ (.node (.node (.nil) ⟨13572, 0, 4, 6, 5, 0xd70000000000000157000c000010d94481000c000010d94841000000001950c841⟩ (.nil)) ⟨406804, 196608, 0, 196608, 76, 0x15700000000000000030000000000000107⟩ (.node (.nil) ⟨53, 0, 4, 4, 3, 0x14f00000000000000cf00000000000000000000000000000000001000001950c409001000001950c805001000001950c841⟩ (.nil)))

theorem ok : okCfg cfg = true := by decide +kernel
theorem ok0 : okFrom cfg t 0 8 = true := by decide +kernel

theorem all : ∀ i < 8, okNode cfg t i = true := by
  intro i hi
  exact okFrom_iff ok0 i (by omega) (by omega)

theorem found {V : Type} {G : SimpleGraph V} {O A : Set V} {μ : V → V} {φ : ℕ → V} (H : Hyp cfg G O A μ) (L : Lab cfg O A μ φ) : Found cfg G O A μ :=
  run (n := 8) ok all (by norm_num) (by decide +kernel) H L

end UnreachedComponent.C20
