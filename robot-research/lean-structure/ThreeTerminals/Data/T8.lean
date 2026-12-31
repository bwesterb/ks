import ThreeTerminals.Check

/-! The 10 graphs on 8 labels, in the order of the number of edges.  Written by num/lean.py. -/

namespace ThreeTerminals

def t8_0 : Tree := .node (.node (.node (.node (.leaf 0x0) (.leaf 0x212010)) (.node (.leaf 0x434030212010) (.leaf 0x545343212010))) (.node (.node (.leaf 0x656050434030212010) (.leaf 0x656151434030212010)) (.node (.leaf 0x767565434030212010) (.leaf 0x76756550434030212010)))) (.node (.node (.node (.leaf 0x76756551434030212010) (.leaf 0x7675656351434030212010)) (.leaf 0)) (.leaf 0))

def t8 : Tree := t8_0

end ThreeTerminals
