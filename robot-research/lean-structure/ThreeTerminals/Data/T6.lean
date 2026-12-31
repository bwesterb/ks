import ThreeTerminals.Check

/-! The 5 graphs on 6 labels, in the order of the number of edges.  Written by num/lean.py. -/

namespace ThreeTerminals

def t6_0 : Tree := .node (.node (.node (.leaf 0x0) (.leaf 0x212010)) (.node (.leaf 0x434030212010) (.leaf 0x545343212010))) (.node (.node (.leaf 0x54534330212010) (.leaf 0)) (.leaf 0))

def t6 : Tree := t6_0

end ThreeTerminals
