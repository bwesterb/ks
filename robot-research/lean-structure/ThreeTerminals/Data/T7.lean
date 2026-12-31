import ThreeTerminals.Check

/-! The 6 graphs on 7 labels, in the order of the number of edges.  Written by num/lean.py. -/

namespace ThreeTerminals

def t7_0 : Tree := .node (.node (.node (.leaf 0x0) (.leaf 0x212010)) (.node (.leaf 0x434030212010) (.leaf 0x545343212010))) (.node (.node (.leaf 0x656050434030212010) (.leaf 0x656151434030212010)) (.leaf 0))

def t7 : Tree := t7_0

end ThreeTerminals
