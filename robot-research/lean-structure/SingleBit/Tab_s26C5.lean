import SingleBit.Chain

/-! Made by search/chains.py: 6 graphs with 26 vertices (digits of the graph6 string) and certificates. -/

set_option maxRecDepth 1000000

namespace SingleBit

def s26C5 : List ℕ := [
0x2b22882700281082404101080820004000c0030004200103000120240080000601210000020c00014a0,
0x2b22882700281082404101080820004000c003000420010300012024008000060001a000020c02400a0,
0x2b2288270028108240410100082012800140028000480101002010008480004600006009000400020e0,
0x2b228827002810824041010008201280014000800048010400205000848000580000440900040020160,
0x2b2288270028108240410100082012800140008000480104002050000481200200100c0020840002c20,
0x2b2288270028108240410100082004800340008000481202000050090200001200421000002c00220a0]

theorem s26C5_no : ListedSigns.Part 26 55 s26C5 :=
  part_chain (by decide) (by decide) (cs := [
{ i := 10, j := 18, k := 19, p := 20, q := 17, free := none, steps := [
  (15, 18, 20, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (25, 17, 19, ([(1024, .ofNat 1)], [(0, .negSucc 0)], []), [(0, .ofNat 1)]),
  (22, 20, 25, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (21, 20, 22, ([(2098176, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (9, 10, 21, ([], [(1049600, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1)]), [(0, .ofNat 1)]),
  (4, 9, 10, ([], [(0, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 22, 25, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (16, 15, 24, ([(1024, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (14, 15, 16, ([(0, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)], [(1024, .ofNat 1), (2098176, .ofNat 1)], [(1048576, .ofNat 1), (3145728, .ofNat 1), (3147776, .ofNat 1)]), [(0, .ofNat 1)]),
  (13, 14, 17, ([(1024, .negSucc 0), (2098176, .negSucc 0), (2100224, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)], [(1051648, .ofNat 1)]), [(1048576, .ofNat 1)]),
  (12, 13, 17, ([(1052672, .negSucc 0)], [(1051648, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 1), (2101248, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 16, 24, ([(1048576, .negSucc 0), (1050624, .negSucc 1), (3145728, .negSucc 0), (3147776, .negSucc 1), (3149824, .negSucc 0)], [(1051648, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)]), [(0, .ofNat 1)]),
  (5, 4, 12, ([(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 2), (2101248, .negSucc 1), (4194304, .negSucc 0), (4196352, .negSucc 1), (4198400, .negSucc 0)], [(2102272, .negSucc 0)], [(1052672, .ofNat 1), (3149824, .ofNat 1)]), [(0, .ofNat 1)]),
  (11, 12, 23, ([(2102272, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 2), (2099200, .ofNat 5), (2101248, .ofNat 4), (4194304, .ofNat 1), (4196352, .ofNat 3), (4198400, .ofNat 3), (4200448, .ofNat 1)], [(1051648, .ofNat 1), (1053696, .ofNat 1), (3148800, .ofNat 1), (3150848, .ofNat 1)]), [(1048576, .ofNat 1), (1050624, .ofNat 1)])], rest := [
  ⟨5, 11, [(6300672, .ofNat 1), (6302720, .ofNat 1)], [(0, .negSucc 0)], [(0, .negSucc 0)], [(0, .negSucc 0)]⟩] },
{ i := 15, j := 14, k := 16, p := 7, q := 24, free := none, steps := [
  (13, 7, 14, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (23, 16, 24, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (17, 13, 23, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (12, 13, 17, ([(1024, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (19, 17, 23, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (18, 15, 19, ([], [(0, .ofNat 1), (2048, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (20, 15, 18, ([], [(1049600, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (22, 20, 24, ([(1024, .negSucc 0), (3072, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (25, 22, 24, ([(1050624, .negSucc 0)], [(1049600, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 18, 19, ([(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2099200, .negSucc 0)], [(2098176, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (21, 20, 22, ([(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2099200, .negSucc 0)], [(1024, .negSucc 0), (3072, .negSucc 1), (5120, .negSucc 0)], [(1050624, .negSucc 0), (1052672, .negSucc 0)]), [(0, .ofNat 1)]),
  (6, 7, 21, ([(1049600, .ofNat 1), (1051648, .ofNat 2), (1053696, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0), (3147776, .negSucc 0)], [(1024, .negSucc 0), (3072, .negSucc 1), (5120, .negSucc 0)]), [(0, .ofNat 1)]),
  (11, 12, 25, ([(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1), (2101248, .ofNat 1)], [(1024, .ofNat 1), (3072, .ofNat 2), (5120, .ofNat 1), (2100224, .negSucc 0)], [(3147776, .negSucc 0)]), [(0, .ofNat 1)]),
  (5, 11, 12, ([(1050624, .ofNat 1), (1052672, .ofNat 2), (1054720, .ofNat 1), (3147776, .negSucc 0), (3149824, .negSucc 0), (5244928, .negSucc 0)], [(1049600, .negSucc 0), (1051648, .negSucc 1), (1053696, .negSucc 0), (3146752, .negSucc 0), (3148800, .negSucc 1), (3150848, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 2), (4096, .negSucc 2), (6144, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 2), (2101248, .negSucc 0), (4194304, .negSucc 0), (4196352, .negSucc 0), (4198400, .negSucc 0)]), [(0, .ofNat 1)]),
  (9, 6, 10, ([(2097152, .ofNat 1), (2099200, .ofNat 3), (2101248, .ofNat 3), (2103296, .ofNat 1), (4196352, .ofNat 1), (4198400, .ofNat 1)], [(1024, .ofNat 1), (3072, .ofNat 4), (5120, .ofNat 6), (7168, .ofNat 4), (9216, .ofNat 1), (2098176, .ofNat 1), (2100224, .ofNat 4), (2102272, .ofNat 5), (2104320, .ofNat 2)], [(1048576, .negSucc 0), (1050624, .negSucc 2), (1052672, .negSucc 2), (1054720, .negSucc 0), (3147776, .negSucc 0), (3149824, .negSucc 0), (5246976, .negSucc 0)]), [(0, .ofNat 1)]),
  (4, 5, 10, ([(2098176, .ofNat 2), (2100224, .ofNat 4), (2102272, .ofNat 2), (4195328, .ofNat 1), (4197376, .ofNat 1), (4199424, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 4), (4096, .ofNat 6), (6144, .ofNat 4), (8192, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 4), (2101248, .ofNat 5), (2103296, .ofNat 2), (4200448, .ofNat 1)], [(1049600, .negSucc 0), (1051648, .negSucc 2), (1053696, .negSucc 2), (1055744, .negSucc 0), (3148800, .negSucc 0), (3150848, .negSucc 1), (3152896, .negSucc 0), (5245952, .negSucc 0)]), [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)])], rest := [
  ⟨9, 4, [(1024, .ofNat 1), (3072, .ofNat 1), (2098176, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 7), (4096, .ofNat 21), (6144, .ofNat 35), (8192, .ofNat 35), (10240, .ofNat 21), (12288, .ofNat 7), (14336, .ofNat 1), (2097152, .ofNat 2), (2099200, .ofNat 13), (2101248, .ofNat 35), (2103296, .ofNat 50), (2105344, .ofNat 40), (2107392, .ofNat 17), (2109440, .ofNat 3), (4194304, .ofNat 1), (4196352, .ofNat 6), (4198400, .ofNat 14), (4200448, .ofNat 17), (4202496, .ofNat 12), (4204544, .ofNat 5), (4206592, .ofNat 1), (6293504, .ofNat 1), (6295552, .ofNat 3), (6297600, .ofNat 3), (6299648, .ofNat 2), (6301696, .ofNat 1), (8394752, .ofNat 1)], [(0, .ofNat 1)], [(0, .ofNat 1)]⟩] },
{ i := 6, j := 9, k := 24, p := 10, q := 25, free := none, steps := [
  (23, 24, 25, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (19, 10, 23, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (18, 19, 23, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (20, 10, 19, ([(2098176, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (22, 20, 25, ([(1050624, .ofNat 1)], [(1049600, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)]), [(0, .ofNat 1)]),
  (16, 22, 25, ([(1024, .negSucc 0), (2098176, .negSucc 0), (2100224, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)], [(1049600, .ofNat 1), (1051648, .ofNat 1)]), [(0, .ofNat 1)]),
  (21, 20, 22, ([(0, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 1), (4194304, .negSucc 0), (4196352, .negSucc 0)], [(2098176, .negSucc 0), (2100224, .negSucc 0), (4195328, .negSucc 0), (4197376, .negSucc 0)], [(1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (17, 18, 21, ([(1051648, .negSucc 0), (3146752, .negSucc 0), (3148800, .negSucc 0)], [(1048576, .ofNat 1), (1050624, .ofNat 2), (3145728, .ofNat 1), (3147776, .ofNat 1)], [(1024, .negSucc 0)]), [(0, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)]),
  (14, 17, 18, ([(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 2), (2101248, .negSucc 1), (4194304, .negSucc 0), (4196352, .negSucc 1), (4198400, .negSucc 0)], [(1024, .ofNat 1), (2100224, .negSucc 0), (2102272, .negSucc 0), (4195328, .negSucc 0), (4197376, .negSucc 1), (4199424, .negSucc 0)], [(1048576, .ofNat 1), (1050624, .ofNat 2), (1052672, .ofNat 1), (3145728, .ofNat 1), (3147776, .ofNat 2), (3149824, .ofNat 1)]), [(0, .ofNat 1)]),
  (7, 6, 14, ([], [(1048576, .negSucc 0), (1050624, .negSucc 1), (1052672, .negSucc 0), (3145728, .negSucc 0), (3147776, .negSucc 1), (3149824, .negSucc 0)], [(1024, .ofNat 1), (2100224, .negSucc 0), (2102272, .negSucc 0), (4195328, .negSucc 0), (4197376, .negSucc 1), (4199424, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 7, 16, ([(0, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 2), (2101248, .negSucc 1), (2103296, .negSucc 0), (6291456, .ofNat 1), (6293504, .ofNat 3), (6295552, .ofNat 3), (6297600, .ofNat 1)], [(1024, .negSucc 0), (2098176, .negSucc 0), (2102272, .ofNat 1), (4195328, .ofNat 1), (4197376, .ofNat 3), (4199424, .ofNat 3), (4201472, .ofNat 1), (6292480, .ofNat 1), (6294528, .ofNat 3), (6296576, .ofNat 3), (6298624, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 1), (1052672, .negSucc 0), (3145728, .negSucc 1), (3147776, .negSucc 4), (3149824, .negSucc 3), (3151872, .negSucc 0), (5242880, .negSucc 0), (5244928, .negSucc 2), (5246976, .negSucc 2), (5249024, .negSucc 0)]), [(1024, .ofNat 1)])], rest := [
  ⟨14, 13, [(6291456, .ofNat 1), (6293504, .ofNat 6), (6295552, .ofNat 15), (6297600, .ofNat 20), (6299648, .ofNat 15), (6301696, .ofNat 6), (6303744, .ofNat 1), (8388608, .ofNat 2), (8390656, .ofNat 12), (8392704, .ofNat 30), (8394752, .ofNat 40), (8396800, .ofNat 30), (8398848, .ofNat 12), (8400896, .ofNat 2), (10485760, .ofNat 1), (10487808, .ofNat 6), (10489856, .ofNat 15), (10491904, .ofNat 20), (10493952, .ofNat 15), (10496000, .ofNat 6), (10498048, .ofNat 1)], [(0, .negSucc 0)], [(0, .negSucc 0)], [(0, .negSucc 0)]⟩] },
{ i := 10, j := 19, k := 20, p := 16, q := 17, free := none, steps := [
  (21, 17, 20, ([(1024, .ofNat 1)], [(0, .negSucc 0)], []), [(0, .ofNat 1)]),
  (22, 16, 19, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (18, 17, 22, ([(1024, .ofNat 1)], [(0, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (14, 17, 18, ([(1050624, .ofNat 1)], [(1049600, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 18, 22, ([(0, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 14, 16, ([(2098176, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0), (2099200, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (25, 21, 23, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2099200, .negSucc 0)]), [(0, .ofNat 1)]),
  (12, 21, 25, ([(0, .ofNat 1), (2048, .ofNat 1), (2099200, .ofNat 1)], [(1024, .ofNat 1), (3072, .ofNat 1), (2100224, .ofNat 1)], [(1048576, .ofNat 1), (1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (15, 13, 16, ([(1048576, .negSucc 0), (1050624, .negSucc 0), (3147776, .negSucc 0)], [(1049600, .ofNat 1), (3146752, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 1), (2099200, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 23, 25, ([(1024, .ofNat 1), (3072, .ofNat 1), (2098176, .ofNat 2), (2100224, .ofNat 2), (4197376, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0)], [(3146752, .ofNat 1)]), [(0, .ofNat 1)]),
  (9, 10, 24, ([], [(3146752, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0)]), [(0, .ofNat 1)]),
  (4, 9, 10, ([], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0)], [(3146752, .ofNat 1)]), [(0, .ofNat 1)]),
  (5, 4, 12, ([(1048576, .negSucc 0), (1050624, .negSucc 1), (1052672, .negSucc 0), (3145728, .negSucc 0), (3147776, .negSucc 2), (3149824, .negSucc 1), (5246976, .negSucc 0)], [(3146752, .ofNat 1), (3148800, .ofNat 1), (5245952, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 3), (2101248, .ofNat 2), (4196352, .ofNat 1), (4198400, .ofNat 1)]), [(0, .ofNat 1)]),
  (11, 12, 15, ([(1024, .ofNat 1), (3072, .ofNat 2), (5120, .ofNat 1), (2098176, .negSucc 0), (2100224, .ofNat 1), (2102272, .ofNat 2), (4195328, .negSucc 0), (4197376, .negSucc 0), (4199424, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 3), (2101248, .negSucc 2), (4196352, .negSucc 0), (4198400, .negSucc 1)], [(1049600, .ofNat 2), (1051648, .ofNat 3), (1053696, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 4), (3150848, .ofNat 2), (5245952, .ofNat 1), (5248000, .ofNat 1)]), [(0, .ofNat 1)])], rest := [
  ⟨5, 11, [(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 4), (2101248, .ofNat 3), (4194304, .ofNat 1), (4196352, .ofNat 3), (4198400, .ofNat 3), (6295552, .ofNat 1)], [(0, .ofNat 1)], [(0, .ofNat 1)]⟩] },
{ i := 14, j := 17, k := 18, p := 20, q := 24, free := none, steps := [
  (21, 17, 20, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (25, 18, 24, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (19, 20, 25, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (23, 21, 24, ([(1024, .ofNat 1)], [(0, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (10, 19, 20, ([(2098176, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (12, 23, 24, ([(1050624, .negSucc 0)], [(1049600, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (16, 19, 25, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 14, 16, ([], [(1048576, .ofNat 1), (1050624, .ofNat 1)], [(1024, .negSucc 0)]), [(0, .ofNat 1)]),
  (22, 21, 23, ([(0, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (15, 13, 16, ([(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 1), (2101248, .negSucc 0)], [(1024, .ofNat 1)], [(1048576, .ofNat 1), (1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (9, 10, 22, ([(1048576, .negSucc 0), (1050624, .ofNat 1)], [(1049600, .negSucc 0)], [(0, .ofNat 1), (2099200, .ofNat 1)]), [(0, .ofNat 1), (2097152, .ofNat 1)]),
  (4, 9, 10, ([(0, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 1), (4196352, .negSucc 0)], [(2100224, .negSucc 0), (4197376, .negSucc 0)], [(1048576, .negSucc 0), (1050624, .ofNat 1), (3145728, .negSucc 0)]), [(0, .ofNat 1)]),
  (11, 12, 15, ([(1024, .negSucc 0), (2098176, .ofNat 1)], [(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0), (2101248, .negSucc 0)], [(3146752, .ofNat 1), (3148800, .ofNat 1)]), [(0, .ofNat 1), (2048, .ofNat 1)]),
  (5, 11, 12, ([(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0), (2101248, .negSucc 0), (4196352, .negSucc 0)], [(1024, .ofNat 1), (2098176, .negSucc 0), (4197376, .negSucc 0)], [(1050624, .negSucc 0), (3149824, .negSucc 0)]), [(0, .ofNat 1), (2048, .ofNat 1)])], rest := [
  ⟨4, 5, [(0, .ofNat 1)], [(2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 3), (2101248, .ofNat 1), (4194304, .ofNat 1), (4196352, .ofNat 5), (4198400, .ofNat 5), (4200448, .ofNat 1), (6293504, .ofNat 2), (6295552, .ofNat 5), (6297600, .ofNat 2), (8392704, .ofNat 1), (8394752, .ofNat 1)], [(0, .ofNat 1)], [(0, .ofNat 1)]⟩] },
{ i := 17, j := 19, k := 20, p := 9, q := 24, free := some (14, 17, 19, 20), steps := [
  (6, 9, 19, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (18, 14, 17, ([], [(1, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 20, 24, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (7, 6, 14, ([(0, .negSucc 0)], [(1048577, .ofNat 1)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 9, 23, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (22, 18, 24, ([(1024, .ofNat 1)], [(0, .negSucc 0)], [(1, .negSucc 0)]), [(0, .ofNat 1)]),
  (3, 6, 7, ([(1048577, .negSucc 0)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(2097153, .negSucc 0)]), [(0, .ofNat 1)]),
  (4, 9, 10, ([(2098176, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 7, 14, ([(1048576, .ofNat 1), (1048578, .ofNat 1)], [(1, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (15, 10, 23, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (25, 22, 24, ([(1025, .ofNat 1)], [(1, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (2, 3, 4, ([(1024, .ofNat 1), (1048577, .negSucc 0)], [(1049601, .negSucc 0)], [(1, .ofNat 1), (1049600, .ofNat 1)]), [(1048576, .ofNat 1), (3145728, .ofNat 1)]),
  (16, 13, 15, ([(1024, .negSucc 0), (1048577, .negSucc 0), (1050625, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1), (2097154, .ofNat 1), (2099200, .ofNat 1), (2099202, .ofNat 1)], [(1, .ofNat 1), (1049600, .negSucc 0), (1049602, .negSucc 0)]), [(0, .ofNat 1)]),
  (5, 2, 4, ([(1, .ofNat 1), (1049600, .ofNat 1), (2097153, .ofNat 1), (2099201, .ofNat 1), (3146752, .ofNat 1)], [(1050624, .ofNat 1), (3147776, .ofNat 1)], [(1024, .negSucc 0), (1048577, .ofNat 1), (2098176, .negSucc 0), (3145729, .ofNat 1), (3147777, .ofNat 1)]), [(0, .ofNat 1)]),
  (12, 16, 25, ([(0, .ofNat 1), (2, .ofNat 1), (2048, .ofNat 1), (1049601, .negSucc 0), (1049603, .negSucc 0), (2097152, .ofNat 1), (2097154, .ofNat 1), (2099200, .ofNat 2), (2099202, .ofNat 2), (2101248, .ofNat 1), (2101250, .ofNat 1)], [(1024, .ofNat 1), (1026, .ofNat 1), (3072, .ofNat 1), (1048577, .ofNat 1), (1050625, .ofNat 1), (1050627, .negSucc 0), (1052673, .ofNat 1)], [(1048578, .ofNat 1), (1050626, .ofNat 1), (2098177, .negSucc 0), (2098179, .negSucc 0), (2100225, .negSucc 0), (2100227, .negSucc 0)]), [(0, .ofNat 1)])], rest := [
  ⟨13, 15, [(0, .ofNat 1)], [(1025, .negSucc 0), (1048578, .negSucc 0), (1050624, .ofNat 1)], [], [(2097152, .ofNat 1), (3146753, .negSucc 0), (4194304, .ofNat 1), (4194306, .ofNat 1), (4196352, .ofNat 2), (4196354, .ofNat 4), (4198400, .ofNat 1), (4198402, .ofNat 2)]⟩,
  ⟨25, 16, [(1048576, .ofNat 1), (1050624, .ofNat 1)], [(1024, .negSucc 0), (1026, .negSucc 1), (1048577, .negSucc 0), (1048579, .negSucc 0)], [(1027, .negSucc 1), (1048578, .negSucc 0), (2098179, .negSucc 3), (2100227, .negSucc 3), (3145730, .negSucc 0), (4195331, .negSucc 1), (4197379, .negSucc 3), (4199427, .negSucc 1)], [(1049600, .negSucc 0), (1051648, .negSucc 1), (1053696, .negSucc 0), (2097153, .negSucc 0), (3146752, .negSucc 0), (3148800, .negSucc 3), (3150848, .negSucc 1), (3150850, .negSucc 0), (4194305, .negSucc 0), (4196353, .negSucc 2), (4198401, .negSucc 0)]⟩,
  ⟨5, 12, [(0, .ofNat 1)], [(1, .ofNat 1), (3, .ofNat 1), (2049, .ofNat 1), (1049600, .ofNat 1), (1049602, .negSucc 0), (1049604, .negSucc 0), (1051648, .ofNat 2), (1053696, .ofNat 1), (2097153, .ofNat 2), (2097155, .ofNat 3), (2099201, .ofNat 5), (2099203, .ofNat 4), (2101249, .ofNat 4), (2101251, .ofNat 1), (2103297, .ofNat 1), (3146752, .ofNat 2), (3146754, .negSucc 0), (3146756, .negSucc 1), (3148800, .ofNat 4), (3148804, .negSucc 1), (3150848, .ofNat 2), (3150850, .ofNat 1), (4194305, .ofNat 1), (4194307, .ofNat 2), (4196353, .ofNat 4), (4196355, .ofNat 5), (4198401, .ofNat 5), (4198403, .ofNat 4), (4200449, .ofNat 2), (4200451, .ofNat 1), (5243904, .ofNat 1), (5243908, .negSucc 0), (5245952, .ofNat 2), (5245956, .negSucc 1), (5248000, .ofNat 1), (5248004, .negSucc 0)], [(0, .ofNat 2), (2, .ofNat 2)], [(1024, .negSucc 0), (1026, .negSucc 1)]⟩] }])
    (by decide +kernel) (by decide +kernel)

end SingleBit
