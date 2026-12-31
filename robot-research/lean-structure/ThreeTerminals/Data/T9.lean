import ThreeTerminals.Check

/-! The 18 graphs on 9 labels, in the order of the number of edges.  Written by num/lean.py. -/

namespace ThreeTerminals

def t9_0 : Tree := .node (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x212010)) (.node (.leaf 0x434030212010) (.leaf 0x545343212010))) (.node (.node (.leaf 0x656050434030212010) (.leaf 0x656151434030212010)) (.node (.leaf 0x767565434030212010) (.leaf 0x878676545343212010)))) (.node (.node (.node (.leaf 0x87867654534330212010) (.leaf 0x8786766054534330212010)) (.node (.leaf 0x8786766154534330212010) (.leaf 0x878070656050434030212010))) (.node (.node (.leaf 0x878171656050434030212010) (.leaf 0x878272656151434030212010)) (.node (.leaf 0x878373656151434030212010) (.leaf 0x878676746054534330212010))))) (.node (.node (.node (.node (.leaf 0x878676746154534330212010) (.leaf 0x87837573656151434030212010)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def t9 : Tree := t9_0

end ThreeTerminals
