import ThreeTerminals.Check

/-! The 3 graphs on 5 labels, in the order of the number of edges.  Written by num/lean.py. -/

namespace ThreeTerminals

def t5_0 : Tree := .node (.node (.leaf 0x0) (.leaf 0x212010)) (.node (.leaf 0x434030212010) (.leaf 0))

def t5 : Tree := t5_0

end ThreeTerminals
