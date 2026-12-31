import SingleBit.Chain

/-! Made by search/chains.py: 6 graphs with 26 vertices (digits of the graph6 string) and certificates. -/

set_option maxRecDepth 1000000

namespace SingleBit

def s26C16 : List ℕ := [
0x2b2288270028108200410100082002800140028000480500003110240200005201002000210400020e0,
0x2b2288270028108200410100082002800140028000480500002090008c80400800220400008c0900820,
0x2b228827002810820041010008200280014002800048050000201001108000160101200023040900880,
0x2b22882700221082004102c01020200040400c0002280044000810020480000600040400048c000a440,
0x2b22882700221082004102c01020200040400c0002280040000810002800004a0002500081480008340,
0x2b22882700221082004102c0102020004040048002280040000810020800004a0002500009480080340]

theorem s26C16_no : ListedSigns.Part 26 55 s26C16 :=
  part_chain (by decide) (by decide) (cs := [
{ i := 7, j := 13, k := 14, p := 15, q := 17, free := none, steps := [
  (16, 13, 15, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (18, 14, 17, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (22, 16, 18, ([(0, .ofNat 1)], [(1024, .ofNat 1)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (21, 18, 22, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (6, 7, 21, ([], [(0, .ofNat 1), (2048, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (25, 16, 22, ([(1024, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 17, 25, ([(1050624, .ofNat 1)], [(1049600, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0)]), [(0, .ofNat 1)]),
  (12, 17, 24, ([(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .negSucc 0), (1051648, .negSucc 0)]), [(0, .ofNat 1)]),
  (9, 6, 21, ([(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2099200, .negSucc 0)], [(2098176, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (11, 12, 15, ([(1048576, .ofNat 1), (1050624, .ofNat 1), (3145728, .ofNat 1)], [(3146752, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0)]), [(0, .ofNat 1)]),
  (20, 11, 15, ([(4195328, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 0), (4194304, .negSucc 0)], [(3146752, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 24, 25, ([(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 1), (4194304, .negSucc 0)], [(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .negSucc 0), (2100224, .negSucc 0)], [(3147776, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 9, 20, ([(1048576, .negSucc 0), (1050624, .negSucc 1), (1052672, .negSucc 0), (3145728, .negSucc 1), (3147776, .negSucc 2), (3149824, .negSucc 0), (5242880, .negSucc 0), (5244928, .negSucc 1)], [(3146752, .negSucc 0), (3148800, .negSucc 1), (3150848, .negSucc 0), (5243904, .negSucc 0), (5245952, .negSucc 1)], [(0, .ofNat 1), (2048, .ofNat 3), (4096, .ofNat 3), (6144, .ofNat 1), (2097152, .ofNat 2), (2099200, .ofNat 6), (2101248, .ofNat 5), (2103296, .ofNat 1), (4194304, .ofNat 1), (4196352, .ofNat 4), (4198400, .ofNat 2)]), [(0, .ofNat 1)]),
  (19, 20, 23, ([(5244928, .ofNat 1)], [(3146752, .ofNat 1), (3148800, .ofNat 1), (5243904, .ofNat 1), (5245952, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2097152, .negSucc 2), (2099200, .negSucc 4), (2101248, .negSucc 1), (4194304, .negSucc 2), (4196352, .negSucc 3), (4198400, .negSucc 0), (6291456, .negSucc 0)]), [(0, .ofNat 1), (2097152, .ofNat 1)])], rest := [
  ⟨10, 19, [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 2), (2099200, .ofNat 3), (2101248, .ofNat 1), (4194304, .ofNat 1), (4196352, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 2), (4096, .negSucc 2), (6144, .negSucc 0), (2097152, .negSucc 2), (2099200, .negSucc 8), (2101248, .negSucc 7), (2103296, .negSucc 1), (4194304, .negSucc 2), (4196352, .negSucc 9), (4198400, .negSucc 6), (4200448, .negSucc 0), (6291456, .negSucc 0), (6293504, .negSucc 4), (6295552, .negSucc 1)], [(0, .negSucc 0)], [(0, .negSucc 0)]⟩] },
{ i := 20, j := 16, k := 21, p := 13, q := 17, free := none, steps := [
  (12, 17, 21, ([(1024, .ofNat 1)], [(0, .negSucc 0)], []), [(0, .ofNat 1)]),
  (15, 13, 16, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (11, 12, 15, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (14, 13, 17, ([(1049600, .negSucc 0)], [(1048576, .ofNat 1)], [(1024, .ofNat 1)]), [(0, .ofNat 1)]),
  (7, 13, 14, ([(2097152, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (18, 14, 17, ([(2048, .negSucc 0)], [(1024, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 11, 15, ([(1024, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (24, 18, 23, ([(0, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)], [(1024, .ofNat 1)], [(1050624, .negSucc 0)]), [(1048576, .ofNat 1)]),
  (22, 23, 24, ([(3147776, .negSucc 0)], [(1049600, .negSucc 0), (1051648, .negSucc 0), (3146752, .negSucc 0), (3148800, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 0), (4194304, .negSucc 0), (4196352, .negSucc 0)]), [(0, .ofNat 1)]),
  (19, 20, 22, ([], [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 2), (2099200, .ofNat 1), (4194304, .ofNat 1), (4196352, .ofNat 1)], [(1049600, .negSucc 0), (1051648, .negSucc 0), (3146752, .negSucc 0), (3148800, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 19, 20, ([], [(1049600, .negSucc 0), (1051648, .negSucc 0), (3146752, .negSucc 0), (3148800, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 0), (4194304, .negSucc 0), (4196352, .negSucc 0)]), [(0, .ofNat 1)]),
  (25, 18, 24, ([(1049600, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0), (1052672, .negSucc 0), (3145728, .negSucc 0), (3147776, .negSucc 1), (3149824, .negSucc 0)], [(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .negSucc 0), (2100224, .negSucc 0)]), [(0, .ofNat 1)]),
  (6, 7, 25, ([(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 2)], [(2098176, .negSucc 0)], [(1048576, .ofNat 1), (3145728, .ofNat 1), (3147776, .ofNat 1)]), [(2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)]),
  (9, 6, 10, ([(2098176, .ofNat 2), (2100224, .ofNat 2), (4195328, .ofNat 4), (4197376, .ofNat 4), (4199424, .ofNat 1), (6292480, .ofNat 2), (6294528, .ofNat 3), (6296576, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 3), (2099200, .ofNat 6), (2101248, .ofNat 3), (4194304, .ofNat 3), (4196352, .ofNat 7), (4198400, .ofNat 3), (6291456, .ofNat 1), (6293504, .ofNat 3), (6295552, .ofNat 2)], [(1049600, .negSucc 0), (1051648, .negSucc 1), (1053696, .negSucc 0), (3146752, .negSucc 1), (3148800, .negSucc 4), (3150848, .negSucc 2), (5243904, .negSucc 0), (5245952, .negSucc 2), (5248000, .negSucc 1)]), [(0, .ofNat 1)])], rest := [
  ⟨25, 9, [(1048576, .ofNat 1), (1050624, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 3), (2099200, .negSucc 3), (2101248, .negSucc 1), (4194304, .negSucc 5), (4196352, .negSucc 8), (4198400, .negSucc 6), (4200448, .negSucc 0), (6291456, .negSucc 3), (6293504, .negSucc 9), (6295552, .negSucc 8), (6297600, .negSucc 2), (8388608, .negSucc 0), (8390656, .negSucc 3), (8392704, .negSucc 4), (8394752, .negSucc 1)], [(0, .negSucc 0)], [(0, .negSucc 0)]⟩] },
{ i := 23, j := 16, k := 24, p := 13, q := 17, free := none, steps := [
  (12, 17, 24, ([(1024, .ofNat 1)], [(0, .negSucc 0)], []), [(0, .ofNat 1)]),
  (15, 13, 16, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (11, 12, 15, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (14, 13, 17, ([(1049600, .negSucc 0)], [(1048576, .ofNat 1)], [(1024, .ofNat 1)]), [(0, .ofNat 1)]),
  (7, 13, 14, ([(2097152, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (18, 14, 17, ([(2048, .negSucc 0)], [(1024, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (21, 11, 15, ([(1024, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (22, 18, 21, ([(0, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)], [(1024, .ofNat 1)], [(1050624, .negSucc 0)]), [(1048576, .ofNat 1)]),
  (20, 21, 22, ([(3147776, .negSucc 0)], [(1049600, .negSucc 0), (1051648, .negSucc 0), (3146752, .negSucc 0), (3148800, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 0), (4194304, .negSucc 0), (4196352, .negSucc 0)]), [(0, .ofNat 1)]),
  (19, 20, 23, ([], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 0), (4194304, .negSucc 0), (4196352, .negSucc 0)], [(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)]), [(0, .ofNat 1)]),
  (25, 18, 22, ([(1049600, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0), (1052672, .negSucc 0), (3145728, .negSucc 0), (3147776, .negSucc 1), (3149824, .negSucc 0)], [(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .negSucc 0), (2100224, .negSucc 0)]), [(0, .ofNat 1)]),
  (6, 7, 25, ([(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 2)], [(2098176, .negSucc 0)], [(1048576, .ofNat 1), (3145728, .ofNat 1), (3147776, .ofNat 1)]), [(2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)]),
  (9, 6, 25, ([(2097152, .ofNat 1), (2099200, .ofNat 2), (2101248, .ofNat 2), (4194304, .ofNat 2), (4196352, .ofNat 5), (4198400, .ofNat 4), (4200448, .ofNat 1), (6291456, .ofNat 1), (6293504, .ofNat 3), (6295552, .ofNat 3), (6297600, .ofNat 1)], [(1024, .ofNat 1), (3072, .ofNat 2), (5120, .ofNat 1), (2098176, .ofNat 3), (2100224, .ofNat 5), (2102272, .ofNat 3), (4195328, .ofNat 2), (4197376, .ofNat 4), (4199424, .ofNat 2)], [(1048576, .negSucc 0), (1050624, .negSucc 1), (1052672, .negSucc 1), (1054720, .negSucc 0), (3145728, .negSucc 1), (3147776, .negSucc 4), (3149824, .negSucc 5), (3151872, .negSucc 2), (5242880, .negSucc 0), (5244928, .negSucc 3), (5246976, .negSucc 4), (5249024, .negSucc 1)]), [(0, .ofNat 1)]),
  (10, 19, 20, ([(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 4), (2099200, .ofNat 7), (2101248, .ofNat 4), (2103296, .ofNat 1), (4194304, .ofNat 6), (4196352, .ofNat 10), (4198400, .ofNat 7), (4200448, .ofNat 2), (6291456, .ofNat 4), (6293504, .ofNat 7), (6295552, .ofNat 4), (6297600, .ofNat 1), (8388608, .ofNat 1), (8390656, .ofNat 2), (8392704, .ofNat 1)], [(4197376, .negSucc 0), (4199424, .negSucc 0), (6294528, .negSucc 0), (6296576, .negSucc 0)], [(3147776, .negSucc 0), (3149824, .negSucc 0), (5244928, .negSucc 1), (5246976, .negSucc 0), (7342080, .negSucc 0), (7344128, .negSucc 0)]), [(0, .ofNat 1)])], rest := [
  ⟨9, 10, [(2097152, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 4), (4096, .ofNat 7), (6144, .ofNat 6), (8192, .ofNat 2), (2097152, .ofNat 6), (2099200, .ofNat 25), (2101248, .ofNat 44), (2103296, .ofNat 38), (2105344, .ofNat 16), (2107392, .ofNat 3), (4194304, .ofNat 15), (4196352, .ofNat 65), (4198400, .ofNat 116), (4200448, .ofNat 106), (4202496, .ofNat 53), (4204544, .ofNat 13), (4206592, .ofNat 1), (6291456, .ofNat 20), (6293504, .ofNat 90), (6295552, .ofNat 166), (6297600, .ofNat 162), (6299648, .ofNat 88), (6301696, .ofNat 25), (6303744, .ofNat 3), (8388608, .ofNat 15), (8390656, .ofNat 70), (8392704, .ofNat 135), (8394752, .ofNat 138), (8396800, .ofNat 79), (8398848, .ofNat 24), (8400896, .ofNat 3), (10485760, .ofNat 6), (10487808, .ofNat 29), (10489856, .ofNat 58), (10491904, .ofNat 61), (10493952, .ofNat 35), (10496000, .ofNat 10), (10498048, .ofNat 1), (12582912, .ofNat 1), (12584960, .ofNat 5), (12587008, .ofNat 10), (12589056, .ofNat 10), (12591104, .ofNat 5), (12593152, .ofNat 1)], [(0, .ofNat 1)], [(0, .ofNat 1)]⟩] },
{ i := 10, j := 17, k := 21, p := 11, q := 20, free := none, steps := [
  (18, 11, 17, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (22, 20, 21, ([(1024, .ofNat 1)], [(0, .negSucc 0)], []), [(0, .ofNat 1)]),
  (12, 11, 20, ([(1049600, .negSucc 0)], [(1048576, .ofNat 1)], [(1024, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 18, 22, ([(0, .ofNat 1)], [(1024, .ofNat 1)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (5, 11, 12, ([(2097152, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (4, 5, 10, ([], [(1048576, .ofNat 1)], [(1024, .ofNat 1), (2098176, .ofNat 1)]), [(0, .ofNat 1)]),
  (15, 18, 24, ([(1024, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (19, 12, 20, ([(2048, .negSucc 0)], [(1024, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 22, 24, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (2, 4, 5, ([(2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 2), (4196352, .ofNat 1)], [(2098176, .negSucc 0), (4195328, .negSucc 0)], [(3145728, .ofNat 1)]), [(0, .ofNat 1)]),
  (16, 15, 19, ([(0, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0)], [(1024, .negSucc 0)], [(1050624, .ofNat 1)]), [(1048576, .ofNat 1)]),
  (25, 19, 23, ([(1024, .ofNat 1), (2098176, .negSucc 0)], [(2048, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1), (2048, .ofNat 1)]),
  (7, 15, 16, ([(3147776, .ofNat 1)], [(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 2), (2099200, .ofNat 1), (4194304, .ofNat 1), (4196352, .ofNat 1)]), [(0, .ofNat 1)]),
  (14, 23, 25, ([(2048, .negSucc 0), (4096, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 1)], [(1024, .ofNat 1), (3072, .ofNat 1), (2100224, .negSucc 0)], [(3145728, .negSucc 0), (3147776, .negSucc 0)]), [(0, .ofNat 1)]),
  (3, 2, 7, ([(2098176, .negSucc 0), (2100224, .negSucc 0), (4195328, .negSucc 2), (4197376, .negSucc 1), (6292480, .negSucc 0), (6294528, .negSucc 0)], [(2048, .negSucc 0), (4096, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 3), (2101248, .negSucc 1), (4194304, .negSucc 0), (4196352, .negSucc 2), (4198400, .negSucc 1), (6293504, .negSucc 0), (6295552, .negSucc 0)], [(1051648, .ofNat 1), (1053696, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 3), (3150848, .ofNat 2), (5245952, .ofNat 2), (5248000, .ofNat 1)]), [(0, .ofNat 1), (2097152, .ofNat 1)]),
  (6, 7, 14, ([(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .negSucc 0), (4195328, .negSucc 0), (4197376, .negSucc 0)], [(2048, .negSucc 0), (4096, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 2), (2101248, .negSucc 0), (4194304, .negSucc 0), (4196352, .negSucc 1), (4198400, .negSucc 0)], [(1051648, .ofNat 1), (1053696, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 3), (3150848, .ofNat 1)]), [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)])], rest := [
  ⟨3, 6, [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)], [(4096, .ofNat 1), (6144, .ofNat 1), (2099200, .ofNat 3), (2101248, .ofNat 7), (2103296, .ofNat 4), (2105344, .ofNat 1), (4194304, .ofNat 1), (4196352, .ofNat 9), (4198400, .ofNat 14), (4200448, .ofNat 10), (4202496, .ofNat 3), (6291456, .ofNat 1), (6293504, .ofNat 8), (6295552, .ofNat 14), (6297600, .ofNat 11), (6299648, .ofNat 3), (8390656, .ofNat 2), (8392704, .ofNat 5), (8394752, .ofNat 4), (8396800, .ofNat 1)], [(0, .ofNat 1)], [(0, .ofNat 1)]⟩] },
{ i := 5, j := 11, k := 12, p := 17, q := 19, free := none, steps := [
  (18, 11, 17, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (20, 12, 19, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (23, 18, 20, ([(0, .ofNat 1)], [(1024, .ofNat 1)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 17, 19, ([(1049600, .negSucc 0)], [(1048576, .ofNat 1)], [(1024, .ofNat 1)]), [(0, .ofNat 1)]),
  (10, 17, 24, ([(2097152, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (4, 5, 10, ([], [(1048576, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)]), [(0, .ofNat 1)]),
  (2, 4, 5, ([], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (15, 18, 23, ([(1024, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (22, 19, 24, ([(2048, .ofNat 1)], [(1024, .negSucc 0)], [(1048576, .ofNat 1), (1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (25, 20, 23, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (16, 15, 22, ([(0, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0)], [(1024, .negSucc 0)], [(1050624, .ofNat 1)]), [(1048576, .ofNat 1)]),
  (21, 22, 25, ([(1024, .ofNat 1), (2098176, .negSucc 0)], [(2048, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1), (2048, .ofNat 1)]),
  (7, 15, 16, ([(3147776, .negSucc 0)], [(1049600, .negSucc 0), (1051648, .negSucc 0), (3146752, .negSucc 0), (3148800, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 0), (4194304, .negSucc 0), (4196352, .negSucc 0)]), [(0, .ofNat 1)]),
  (14, 21, 25, ([(2048, .negSucc 0), (4096, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 1)], [(1024, .ofNat 1), (3072, .ofNat 1), (2100224, .negSucc 0)], [(3145728, .negSucc 0), (3147776, .negSucc 0)]), [(0, .ofNat 1)]),
  (3, 2, 7, ([(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 4), (2099200, .ofNat 3), (4194304, .ofNat 4), (4196352, .ofNat 3), (6291456, .ofNat 1), (6293504, .ofNat 1)], [(4195328, .negSucc 0)], [(3147776, .negSucc 0), (5244928, .negSucc 0)]), [(1024, .ofNat 1)]),
  (6, 3, 14, ([(3148800, .ofNat 1), (3150848, .ofNat 1), (5245952, .ofNat 1), (7341056, .ofNat 1), (7343104, .ofNat 1), (7345152, .negSucc 0)], [(3145728, .ofNat 1), (3147776, .ofNat 2), (3149824, .ofNat 2), (3151872, .ofNat 1), (5242880, .ofNat 4), (5244928, .ofNat 8), (5246976, .ofNat 6), (5249024, .ofNat 1), (7340032, .ofNat 4), (7342080, .ofNat 8), (7344128, .ofNat 5), (9437184, .ofNat 1), (9439232, .ofNat 2), (9441280, .ofNat 1)], [(1024, .ofNat 1), (3072, .ofNat 2), (5120, .ofNat 1), (2098176, .ofNat 4), (2100224, .ofNat 6), (2102272, .ofNat 2), (4195328, .ofNat 4), (4197376, .ofNat 2), (4199424, .negSucc 0), (6294528, .negSucc 3), (6296576, .negSucc 1), (8391680, .negSucc 0), (8393728, .negSucc 0)]), [(0, .ofNat 1)])], rest := [
  ⟨7, 6, [(1024, .ofNat 1), (3072, .ofNat 2), (5120, .ofNat 1), (2098176, .ofNat 2), (2100224, .ofNat 2), (4195328, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 3), (2099200, .negSucc 2), (4194304, .negSucc 4), (4196352, .negSucc 2), (4198400, .negSucc 0), (6291456, .negSucc 2), (6293504, .negSucc 3), (6295552, .negSucc 1), (8388608, .negSucc 0), (8390656, .negSucc 1), (8392704, .negSucc 0)], [(0, .negSucc 0)], [(0, .negSucc 0)]⟩] },
{ i := 17, j := 11, k := 18, p := 12, q := 15, free := none, steps := [
  (5, 11, 12, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 15, 18, ([(1024, .ofNat 1)], [(0, .negSucc 0)], []), [(0, .ofNat 1)]),
  (20, 12, 23, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (19, 12, 20, ([(2098176, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 17, 19, ([], [(1049600, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1)]), [(0, .ofNat 1)]),
  (14, 17, 24, ([], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (25, 20, 23, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (22, 19, 24, ([(0, .ofNat 1), (2097152, .ofNat 2), (2099200, .ofNat 1), (4194304, .ofNat 1)], [(2098176, .ofNat 1), (4195328, .ofNat 1)], [(3147776, .ofNat 1)]), [(0, .ofNat 1)]),
  (16, 15, 22, ([(3147776, .ofNat 1)], [(3146752, .negSucc 0)], [(0, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0)]), [(1024, .ofNat 1)]),
  (7, 15, 16, ([(1024, .negSucc 0), (2098176, .negSucc 0), (2100224, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)], [(3146752, .negSucc 0), (3148800, .negSucc 0)]), [(0, .ofNat 1)]),
  (21, 16, 25, ([(1024, .negSucc 0), (2098176, .negSucc 0), (2100224, .negSucc 0), (4195328, .ofNat 1), (4197376, .ofNat 1)], [(0, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1), (4196352, .ofNat 1), (4198400, .ofNat 1)], [(3146752, .negSucc 0), (3148800, .negSucc 0)]), [(0, .ofNat 1)]),
  (6, 7, 14, ([(1048576, .negSucc 0), (3145728, .negSucc 1), (3147776, .negSucc 1), (5242880, .negSucc 0), (5244928, .negSucc 0)], [(1049600, .negSucc 0), (3146752, .negSucc 0), (3148800, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 2), (2099200, .ofNat 1), (4194304, .ofNat 1), (4196352, .ofNat 1)]), [(1024, .ofNat 1)]),
  (13, 6, 14, ([(0, .ofNat 1), (2097152, .ofNat 3), (2099200, .ofNat 2), (4194304, .ofNat 3), (4196352, .ofNat 3), (4198400, .ofNat 1), (6291456, .ofNat 1), (6293504, .ofNat 1)], [(2098176, .negSucc 0), (4195328, .negSucc 1), (4197376, .negSucc 1), (6292480, .negSucc 0), (6294528, .negSucc 0)], [(1048576, .ofNat 1), (3145728, .ofNat 3), (3147776, .ofNat 2), (5242880, .ofNat 3), (5244928, .ofNat 3), (7340032, .ofNat 1), (7342080, .ofNat 1)]), [(0, .ofNat 1)]),
  (10, 21, 25, ([(1048576, .negSucc 0), (3147776, .negSucc 0)], [(1049600, .negSucc 0), (3146752, .ofNat 1)], [(0, .ofNat 1)]), [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 2), (2101248, .ofNat 1)]),
  (4, 5, 10, ([(0, .negSucc 0), (2097152, .ofNat 1)], [(2098176, .ofNat 1)], [(1048576, .negSucc 0), (3145728, .ofNat 1)]), [(1049600, .ofNat 1)]),
  (9, 4, 10, ([(4195328, .ofNat 2), (6292480, .negSucc 0)], [(0, .ofNat 1), (4194304, .negSucc 0), (4196352, .ofNat 1), (6293504, .negSucc 0)], [(1049600, .ofNat 1), (3146752, .negSucc 0), (5243904, .ofNat 1), (5245952, .ofNat 1)]), [(0, .ofNat 1)])], rest := [
  ⟨13, 9, [(4195328, .ofNat 1)], [(0, .ofNat 2), (2097152, .ofNat 6), (2099200, .ofNat 4), (4194304, .ofNat 6), (4196352, .ofNat 8), (4198400, .ofNat 2), (6291456, .ofNat 2), (6293504, .ofNat 6), (6295552, .ofNat 3), (8390656, .ofNat 2), (8392704, .ofNat 2)], [(0, .ofNat 1)], [(0, .ofNat 1)]⟩] }])
    (by decide +kernel) (by decide +kernel)

end SingleBit
