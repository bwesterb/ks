import SingleBit.Chain

/-! Made by search/chains.py: 6 graphs with 26 vertices (digits of the graph6 string) and certificates. -/

set_option maxRecDepth 1000000

namespace SingleBit

def s26C6 : List ℕ := [
0x2b22882700281082404101000820048001400280004804840000b0021000042200000c0900040000a60,
0x2b2288270028108240410100082004800140028000480484000090021200001604800000210400002e0,
0x2b2288270028108240410100082004800140028000480484000090021200001204800400002c0021220,
0x2b2288270028108240410100082004800140028000480046000090240080000601204000008c00840a0,
0x2b2288270028108240410100082004800140008000480148000850090200001204800400020c0003220,
0x2b228827002810824041010008200480014000800048004400081024008000260001600240840085080]

theorem s26C6_no : ListedSigns.Part 26 55 s26C6 :=
  part_chain (by decide) (by decide) (cs := [
{ i := 18, j := 20, k := 25, p := 16, q := 24, free := some (14, 18, 20, 25), steps := [
  (17, 14, 18, ([], [(1, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (19, 16, 20, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (23, 24, 25, ([(1024, .ofNat 1)], [(0, .negSucc 0)], []), [(0, .ofNat 1)]),
  (13, 14, 16, ([(1048576, .ofNat 1)], [(1, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (22, 17, 23, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1025, .negSucc 0)]), [(0, .ofNat 1)]),
  (7, 13, 14, ([(0, .ofNat 1), (2, .ofNat 1)], [(1048577, .negSucc 0)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (12, 17, 22, ([(1024, .negSucc 0), (1026, .negSucc 0)], [(0, .ofNat 1)], [(1, .ofNat 1)]), [(0, .ofNat 1)]),
  (15, 13, 16, ([(1048577, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1, .negSucc 0)]), [(0, .ofNat 1)]),
  (21, 22, 23, ([(1025, .negSucc 0)], [(2049, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (6, 7, 24, ([(1049600, .negSucc 0)], [(1048576, .ofNat 1)], [(1024, .ofNat 1), (1026, .ofNat 1), (1048577, .ofNat 1)]), [(0, .ofNat 1)]),
  (11, 12, 19, ([(0, .ofNat 1)], [(1024, .ofNat 1), (1026, .ofNat 1), (1048577, .negSucc 0)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (9, 6, 24, ([(2048, .negSucc 0), (2050, .negSucc 0), (1049601, .negSucc 0)], [(1024, .ofNat 1), (1026, .ofNat 1), (1048577, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 15, 21, ([(0, .negSucc 0), (2048, .negSucc 0), (2050, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0)], [(1026, .ofNat 1), (1048577, .negSucc 0), (1050625, .negSucc 0)], [(1025, .negSucc 0), (1050626, .negSucc 0), (2098177, .negSucc 0)]), [(0, .ofNat 1)]),
  (5, 11, 12, ([(1025, .ofNat 1), (1027, .ofNat 1), (1048576, .negSucc 0), (1048578, .negSucc 0)], [(1, .negSucc 0), (1049600, .negSucc 0), (1049602, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1), (2050, .ofNat 2), (2052, .ofNat 1), (1049601, .negSucc 0), (1049603, .negSucc 0)]), [(0, .ofNat 1)]),
  (4, 9, 10, ([(2049, .negSucc 0), (2051, .negSucc 0), (1051652, .negSucc 0), (2097153, .negSucc 0), (2099201, .negSucc 2), (2099203, .negSucc 1), (2101249, .negSucc 0), (3146754, .negSucc 0)], [(3073, .negSucc 0), (3075, .negSucc 0), (1048576, .ofNat 1), (1050624, .ofNat 2), (1052672, .ofNat 1), (1052676, .negSucc 0), (2100225, .negSucc 0), (2100227, .negSucc 1), (3145728, .ofNat 1), (3147776, .ofNat 2), (3147778, .negSucc 0), (3149824, .ofNat 1)], [(1024, .ofNat 1), (1026, .ofNat 1), (3072, .ofNat 1), (3074, .ofNat 1), (1048577, .ofNat 1), (1050625, .ofNat 2), (1050627, .ofNat 1), (1052673, .ofNat 1), (1052675, .ofNat 1), (2098176, .ofNat 1), (2098178, .ofNat 2), (2100224, .ofNat 1), (2100226, .ofNat 2), (3145729, .ofNat 1), (3147777, .ofNat 1)]), [(0, .ofNat 1)])], rest := [
  ⟨15, 21, [(1, .ofNat 1)], [(0, .negSucc 0), (1049601, .negSucc 0), (2099200, .ofNat 1)], [(2097158, .negSucc 0), (3146757, .negSucc 1)], [(1025, .ofNat 2), (1027, .ofNat 2), (3073, .ofNat 2), (1052672, .negSucc 0), (1052678, .ofNat 4), (2098177, .ofNat 2)]⟩,
  ⟨9, 10, [(0, .ofNat 1), (2048, .ofNat 1)], [(2048, .ofNat 1), (2050, .ofNat 2), (2052, .ofNat 1), (1049601, .ofNat 1), (2097154, .negSucc 0), (2099200, .ofNat 1), (2099202, .ofNat 2), (3146753, .ofNat 2)], [(4, .ofNat 1), (2097152, .ofNat 2), (2097154, .ofNat 1), (2099200, .ofNat 4), (2099202, .ofNat 2), (2099204, .ofNat 1), (2101248, .ofNat 2), (2101250, .ofNat 1)], [(1025, .negSucc 1), (1027, .negSucc 3), (3073, .negSucc 1), (3075, .negSucc 1), (1048576, .ofNat 2), (1050624, .ofNat 3), (1050626, .ofNat 2), (1052672, .ofNat 2), (1052674, .ofNat 3), (2098177, .negSucc 0)]⟩,
  ⟨5, 4, [(0, .ofNat 1)], [(1024, .ofNat 1), (1026, .ofNat 1), (3072, .ofNat 2), (3074, .ofNat 4), (3076, .ofNat 2), (5120, .ofNat 1), (5122, .ofNat 3), (5124, .ofNat 3), (5126, .ofNat 1), (1050625, .ofNat 1), (1050627, .ofNat 3), (1050629, .ofNat 1), (1052673, .ofNat 2), (1052675, .ofNat 6), (1052677, .ofNat 4), (1054721, .ofNat 1), (1054723, .ofNat 3), (1054725, .ofNat 3), (1054727, .ofNat 1), (2098178, .negSucc 0), (2098180, .negSucc 1), (2102274, .ofNat 1), (2102276, .ofNat 3), (2102278, .ofNat 2), (3145729, .ofNat 1), (3145731, .ofNat 1), (3147777, .ofNat 2), (3147779, .ofNat 4), (3149825, .ofNat 1), (3149827, .ofNat 3), (3149829, .ofNat 1), (4195328, .negSucc 0), (4195330, .negSucc 0), (4197376, .negSucc 1), (4197378, .negSucc 1), (4199424, .negSucc 0), (4199426, .negSucc 0)], [(1024, .ofNat 2), (1048577, .ofNat 2)], [(1, .ofNat 2), (1049600, .negSucc 1)]⟩] },
{ i := 19, j := 16, k := 20, p := 13, q := 22, free := none, steps := [
  (15, 13, 16, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (25, 20, 22, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (21, 15, 22, ([(1024, .negSucc 0)], [(0, .ofNat 1)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 15, 21, ([(0, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (18, 21, 22, ([(1050624, .ofNat 1)], [(1049600, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (14, 13, 18, ([(2098176, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 1), (2099200, .ofNat 1)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (17, 14, 18, ([(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2099200, .negSucc 1), (2101248, .negSucc 0)], [(2098176, .ofNat 1)], [(1050624, .negSucc 0), (1052672, .negSucc 0), (3147776, .negSucc 0), (3149824, .negSucc 0)]), [(0, .ofNat 1)]),
  (24, 17, 25, ([(1050624, .ofNat 1), (3147776, .ofNat 1)], [(1051648, .ofNat 1), (3148800, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2099200, .negSucc 0)]), [(0, .ofNat 1), (2048, .ofNat 1)]),
  (23, 24, 25, ([(0, .ofNat 1), (2048, .ofNat 1), (2099200, .ofNat 1)], [(1024, .ofNat 1), (3072, .ofNat 1), (2100224, .ofNat 1)], [(1050624, .ofNat 1), (1052672, .ofNat 1), (3147776, .ofNat 1), (3149824, .ofNat 1)]), [(0, .ofNat 1)]),
  (9, 10, 23, ([(1024, .ofNat 1), (5120, .negSucc 0), (2100224, .negSucc 0), (2102272, .negSucc 1), (4197376, .negSucc 0), (4199424, .negSucc 0)], [(0, .negSucc 0), (4096, .ofNat 1), (2101248, .ofNat 1)], [(1049600, .ofNat 1), (1051648, .ofNat 1), (3148800, .ofNat 1)]), [(1048576, .ofNat 1)]),
  (4, 9, 10, ([(1048576, .ofNat 1), (1050624, .ofNat 1), (3147776, .ofNat 1), (3149824, .ofNat 1), (5246976, .ofNat 1)], [(1051648, .negSucc 0), (1053696, .negSucc 0), (3148800, .negSucc 1), (3150848, .negSucc 1), (5245952, .negSucc 0), (5248000, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0), (4096, .ofNat 1), (6144, .ofNat 1), (2099200, .negSucc 0), (2101248, .ofNat 2), (2103296, .ofNat 3), (4198400, .ofNat 2), (4200448, .ofNat 3), (6295552, .ofNat 1), (6297600, .ofNat 1)]), [(0, .ofNat 1)]),
  (12, 17, 24, ([(2098176, .negSucc 0), (2100224, .negSucc 0), (2102272, .ofNat 1), (2104320, .ofNat 1), (4197376, .negSucc 0), (4199424, .ofNat 2), (4201472, .ofNat 2), (6296576, .ofNat 1), (6298624, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 2), (4096, .negSucc 2), (6144, .negSucc 0), (2099200, .negSucc 2), (2101248, .negSucc 5), (2103296, .negSucc 2), (4198400, .negSucc 3), (4200448, .negSucc 2), (6295552, .negSucc 0), (6297600, .negSucc 0)], [(1051648, .negSucc 0), (1053696, .negSucc 1), (1055744, .negSucc 0), (3148800, .negSucc 1), (3150848, .negSucc 3), (3152896, .negSucc 1), (5245952, .negSucc 0), (5248000, .negSucc 1), (5250048, .negSucc 0)]), [(0, .ofNat 1)]),
  (11, 12, 19, ([], [(1051648, .negSucc 0), (1053696, .negSucc 1), (1055744, .negSucc 0), (3148800, .negSucc 1), (3150848, .negSucc 3), (3152896, .negSucc 1), (5245952, .negSucc 0), (5248000, .negSucc 1), (5250048, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 3), (4096, .ofNat 3), (6144, .ofNat 1), (2099200, .ofNat 3), (2101248, .ofNat 6), (2103296, .ofNat 3), (4198400, .ofNat 4), (4200448, .ofNat 3), (6295552, .ofNat 1), (6297600, .ofNat 1)]), [(0, .ofNat 1)]),
  (5, 4, 11, ([(3072, .negSucc 1), (5120, .negSucc 6), (7168, .negSucc 7), (9216, .negSucc 1), (11264, .ofNat 2), (13312, .ofNat 1), (2100224, .negSucc 3), (2102272, .negSucc 17), (2104320, .negSucc 24), (2106368, .negSucc 6), (2108416, .ofNat 9), (2110464, .ofNat 5), (4197376, .negSucc 1), (4199424, .negSucc 14), (4201472, .negSucc 27), (4203520, .negSucc 7), (4205568, .ofNat 17), (4207616, .ofNat 10), (6296576, .negSucc 3), (6298624, .negSucc 12), (6300672, .negSucc 1), (6302720, .ofNat 17), (6304768, .ofNat 10), (8395776, .negSucc 1), (8397824, .ofNat 2), (8399872, .ofNat 9), (8401920, .ofNat 5), (10494976, .ofNat 1), (10497024, .ofNat 2), (10499072, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 3), (4096, .negSucc 5), (6144, .negSucc 3), (8192, .negSucc 0), (2099200, .negSucc 3), (2101248, .negSucc 12), (2103296, .negSucc 14), (2105344, .negSucc 6), (2107392, .negSucc 0), (4198400, .negSucc 7), (4200448, .negSucc 18), (4202496, .negSucc 14), (4204544, .negSucc 3), (6295552, .negSucc 0), (6297600, .negSucc 8), (6299648, .negSucc 13), (6301696, .negSucc 5), (8394752, .negSucc 0), (8396800, .negSucc 5), (8398848, .negSucc 3), (10493952, .negSucc 0), (10496000, .negSucc 0)], [(1051648, .negSucc 0), (1053696, .negSucc 2), (1055744, .negSucc 2), (1057792, .negSucc 0), (3148800, .negSucc 1), (3150848, .negSucc 6), (3152896, .negSucc 8), (3154944, .negSucc 4), (3156992, .negSucc 0), (5245952, .negSucc 0), (5248000, .negSucc 4), (5250048, .negSucc 9), (5252096, .negSucc 8), (5254144, .negSucc 2), (7345152, .negSucc 0), (7347200, .negSucc 4), (7349248, .negSucc 6), (7351296, .negSucc 2), (9444352, .negSucc 0), (9446400, .negSucc 1), (9448448, .negSucc 0)]), [(1048576, .ofNat 1)])], rest := [
  ⟨12, 5, [(0, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 7), (4096, .ofNat 21), (6144, .ofNat 35), (8192, .ofNat 35), (10240, .ofNat 21), (12288, .ofNat 7), (14336, .ofNat 1), (2099200, .ofNat 7), (2101248, .ofNat 45), (2103296, .ofNat 121), (2105344, .ofNat 173), (2107392, .ofNat 136), (2109440, .ofNat 52), (2111488, .ofNat 5), (2113536, .ofNat 1), (2115584, .ofNat 3), (2117632, .ofNat 1), (4198400, .ofNat 28), (4200448, .ofNat 153), (4202496, .ofNat 330), (4204544, .ofNat 343), (4206592, .ofNat 159), (4208640, .ofNat 19), (4210688, .ofNat 12), (4212736, .ofNat 21), (4214784, .ofNat 7), (6295552, .ofNat 4), (6297600, .ofNat 84), (6299648, .ofNat 306), (6301696, .ofNat 440), (6303744, .ofNat 264), (6305792, .ofNat 57), (6307840, .ofNat 49), (6309888, .ofNat 63), (6311936, .ofNat 21), (8394752, .ofNat 18), (8396800, .ofNat 141), (8398848, .ofNat 309), (8400896, .ofNat 262), (8402944, .ofNat 106), (8404992, .ofNat 100), (8407040, .ofNat 105), (8409088, .ofNat 35), (10491904, .ofNat 1), (10493952, .ofNat 29), (10496000, .ofNat 118), (10498048, .ofNat 160), (10500096, .ofNat 115), (10502144, .ofNat 115), (10504192, .ofNat 105), (10506240, .ofNat 35), (12591104, .ofNat 2), (12593152, .ofNat 23), (12595200, .ofNat 59), (12597248, .ofNat 71), (12599296, .ofNat 76), (12601344, .ofNat 63), (12603392, .ofNat 21), (14690304, .ofNat 2), (14692352, .ofNat 12), (14694400, .ofNat 23), (14696448, .ofNat 27), (14698496, .ofNat 21), (14700544, .ofNat 7), (16789504, .ofNat 1), (16791552, .ofNat 3), (16793600, .ofNat 4), (16795648, .ofNat 3), (16797696, .ofNat 1)], [(0, .ofNat 1)], [(0, .ofNat 1)]⟩] },
{ i := 22, j := 23, k := 24, p := 9, q := 25, free := some (18, 22, 23, 24), steps := [
  (6, 9, 23, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (20, 24, 25, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (21, 18, 22, ([], [(1, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 9, 21, ([(1048577, .negSucc 0)], [(0, .ofNat 1)], [(1, .ofNat 1)]), [(0, .ofNat 1)]),
  (17, 18, 25, ([(1025, .negSucc 0)], [(1, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (4, 9, 10, ([(1048576, .negSucc 0)], [(1, .negSucc 0), (2097153, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (12, 17, 25, ([(1024, .ofNat 1)], [(0, .negSucc 0)], [(1, .negSucc 0), (2049, .negSucc 0)]), [(0, .ofNat 1)]),
  (14, 17, 18, ([(0, .ofNat 1), (2, .ofNat 1)], [(1026, .ofNat 1)], [(1025, .negSucc 0)]), [(0, .ofNat 1)]),
  (15, 10, 21, ([(0, .negSucc 0), (2, .negSucc 0)], [(1048577, .negSucc 0)], [(1048578, .negSucc 0)]), [(0, .ofNat 1)]),
  (7, 6, 14, ([(1026, .negSucc 0)], [(0, .ofNat 1), (2, .ofNat 1), (1049601, .negSucc 0)], [(1049602, .negSucc 0)]), [(0, .ofNat 1)]),
  (16, 15, 20, ([(1048578, .ofNat 1)], [(1049602, .ofNat 1)], [(0, .negSucc 0), (2, .negSucc 0), (1049601, .negSucc 0)]), [(0, .ofNat 1)]),
  (3, 6, 7, ([(0, .negSucc 0), (2, .negSucc 0), (1049601, .ofNat 1)], [(1026, .negSucc 0), (2098178, .negSucc 0)], [(1048576, .negSucc 0), (1048578, .negSucc 0), (2098177, .ofNat 1)]), [(0, .ofNat 1)]),
  (19, 16, 20, ([(0, .ofNat 1), (2, .ofNat 1), (1049601, .ofNat 1)], [(1024, .ofNat 1), (1026, .ofNat 1), (1050625, .ofNat 1)], [(1048578, .ofNat 1), (1050626, .ofNat 1)]), [(0, .ofNat 1)]),
  (5, 4, 12, ([(0, .ofNat 1), (2, .ofNat 1), (2050, .ofNat 1), (2097154, .ofNat 1), (2099202, .ofNat 1)], [(1024, .ofNat 1), (1048577, .negSucc 0), (1050625, .negSucc 0)], [(1025, .ofNat 1), (1048576, .ofNat 1), (2098177, .ofNat 1)]), [(0, .ofNat 1)]),
  (13, 14, 15, ([(1049601, .negSucc 0)], [(1024, .ofNat 1), (1048577, .ofNat 1)], [(1025, .ofNat 1), (1048576, .negSucc 0)]), [(1, .ofNat 1), (3, .ofNat 1)]),
  (2, 3, 4, ([(1026, .negSucc 0), (1048577, .negSucc 0), (1048579, .negSucc 0), (2098178, .ofNat 1)], [(0, .ofNat 1), (2, .ofNat 1), (1049601, .negSucc 0)], [(1, .ofNat 1), (3, .ofNat 1), (1049602, .negSucc 1)]), [(0, .ofNat 1), (2097152, .ofNat 1)]),
  (11, 12, 19, ([(1025, .ofNat 1), (1027, .ofNat 1), (1048578, .negSucc 0), (1050626, .ofNat 1)], [(1, .negSucc 0), (3, .negSucc 0), (1049602, .negSucc 1)], [(0, .ofNat 1), (2, .ofNat 1), (1049601, .ofNat 1)]), [(0, .ofNat 1), (2048, .ofNat 1)])], rest := [
  ⟨7, 13, [(0, .ofNat 1)], [(1024, .ofNat 1), (1026, .ofNat 1), (1048577, .ofNat 1), (1048579, .ofNat 1), (1050625, .negSucc 0)], [(2097153, .ofNat 1)], []⟩,
  ⟨16, 13, [(0, .ofNat 1)], [(1025, .negSucc 0), (1027, .negSucc 0), (1048576, .ofNat 1), (1048578, .ofNat 1), (2098177, .ofNat 1)], [], [(3073, .negSucc 0)]⟩,
  ⟨5, 2, [(0, .ofNat 1)], [(1024, .ofNat 1), (1026, .ofNat 1), (3076, .negSucc 0), (1048577, .negSucc 0), (1048579, .negSucc 1), (1048581, .negSucc 0), (1050625, .negSucc 1), (1050627, .negSucc 3), (1050629, .negSucc 0), (2098178, .ofNat 1), (2098180, .ofNat 1), (2100226, .ofNat 1), (3145731, .negSucc 0), (3145733, .negSucc 0), (3147779, .negSucc 2), (3147781, .negSucc 0), (4195332, .ofNat 1), (4197380, .ofNat 1)], [], [(1024, .ofNat 1)]⟩,
  ⟨5, 11, [(0, .ofNat 1)], [(1025, .ofNat 1), (1027, .ofNat 2), (1029, .ofNat 1), (3075, .ofNat 1), (3077, .ofNat 1), (1048576, .ofNat 1), (1048578, .ofNat 1), (1050626, .ofNat 1), (1050628, .ofNat 1), (1052676, .ofNat 1), (2098177, .ofNat 2), (2098179, .ofNat 4), (2098181, .ofNat 1), (2100227, .ofNat 3), (2100229, .ofNat 1), (3145732, .negSucc 0), (3147778, .ofNat 1), (3149828, .ofNat 1)], [(0, .ofNat 1)], []⟩] },
{ i := 10, j := 15, k := 25, p := 16, q := 24, free := none, steps := [
  (13, 15, 16, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (22, 24, 25, ([(1024, .ofNat 1)], [(0, .negSucc 0)], []), [(0, .ofNat 1)]),
  (20, 16, 22, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (19, 16, 20, ([(2098176, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (21, 20, 22, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (9, 10, 21, ([], [(1048576, .ofNat 1), (1050624, .ofNat 1)], [(1024, .negSucc 0)]), [(0, .ofNat 1)]),
  (6, 9, 21, ([(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 1), (2101248, .negSucc 0)], [(1024, .ofNat 1)], [(1048576, .ofNat 1), (1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (7, 6, 13, ([(0, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0), (2100224, .negSucc 0)], [(1048576, .negSucc 0)]), [(1024, .ofNat 1)]),
  (14, 7, 13, ([(1024, .ofNat 1), (2098176, .ofNat 1), (2100224, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)]), [(0, .ofNat 1)]),
  (18, 14, 24, ([(1050624, .negSucc 0), (3147776, .negSucc 0), (3149824, .negSucc 0)], [(1049600, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1), (2101248, .ofNat 1)]), [(0, .ofNat 1)]),
  (17, 14, 19, ([(1048576, .negSucc 1), (3145728, .negSucc 0), (3147776, .negSucc 0)], [(1049600, .negSucc 0), (3146752, .negSucc 0), (3148800, .negSucc 0)], [(0, .ofNat 1), (2099200, .ofNat 1)]), [(1024, .ofNat 1), (2098176, .ofNat 1)])], rest := [
  ⟨18, 17, [(0, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 3), (2101248, .ofNat 2), (4196352, .ofNat 2), (4198400, .ofNat 2), (4200448, .ofNat 1)], [(0, .ofNat 1)], [(0, .ofNat 1)]⟩] },
{ i := 7, j := 13, k := 14, p := 16, q := 17, free := none, steps := [
  (15, 13, 16, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (18, 14, 17, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (25, 16, 17, ([(1049600, .negSucc 0)], [(1048576, .ofNat 1)], [(1024, .ofNat 1)]), [(0, .ofNat 1)]),
  (20, 17, 25, ([(2048, .ofNat 1)], [(1024, .negSucc 0)], [(1048576, .ofNat 1), (1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 16, 25, ([(2097152, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (19, 15, 20, ([(1024, .negSucc 0)], [(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (22, 18, 24, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)]), [(0, .ofNat 1)]),
  (10, 15, 19, ([(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0)], [(1024, .ofNat 1), (2098176, .ofNat 1)], [(1050624, .negSucc 0), (3145728, .negSucc 0), (3147776, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 22, 24, ([(3072, .ofNat 1), (2098176, .ofNat 2), (2100224, .ofNat 2), (4195328, .ofNat 1), (4197376, .ofNat 1)], [(2097152, .negSucc 0), (2099200, .negSucc 0), (4194304, .negSucc 0), (4196352, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (6, 7, 23, ([], [(1024, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0), (3145728, .negSucc 0), (3147776, .negSucc 0)]), [(1048576, .ofNat 1)]),
  (9, 6, 10, ([(1049600, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1), (5243904, .ofNat 1), (5245952, .ofNat 1)], [(1050624, .ofNat 1), (1052672, .ofNat 1), (3145728, .ofNat 1), (3147776, .ofNat 3), (3149824, .ofNat 2), (5242880, .ofNat 1), (5244928, .ofNat 2), (5246976, .ofNat 1)], [(3072, .ofNat 1), (2098176, .ofNat 1), (2100224, .ofNat 1)]), [(0, .ofNat 1)])], rest := [
  ⟨23, 9, [(5242880, .ofNat 1), (5244928, .ofNat 2), (5246976, .ofNat 1), (7340032, .ofNat 2), (7342080, .ofNat 4), (7344128, .ofNat 2), (9437184, .ofNat 1), (9439232, .ofNat 2), (9441280, .ofNat 1)], [(0, .negSucc 0)], [(0, .negSucc 0)], [(0, .negSucc 0)]⟩] },
{ i := 7, j := 13, k := 14, p := 16, q := 17, free := none, steps := [
  (15, 13, 16, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (18, 14, 17, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (23, 16, 18, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (25, 15, 17, ([(1024, .ofNat 1)], [(0, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (10, 15, 25, ([(0, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (19, 16, 23, ([(2098176, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (22, 17, 25, ([(1050624, .ofNat 1)], [(1049600, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (20, 19, 22, ([(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)], [(2098176, .ofNat 1)], [(1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (21, 20, 22, ([(2098176, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1), (2101248, .ofNat 1)], [(1049600, .negSucc 0), (1051648, .negSucc 0), (3146752, .negSucc 0), (3148800, .negSucc 0)]), [(0, .ofNat 1)]),
  (6, 7, 21, ([], [(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1), (2101248, .ofNat 1)]), [(0, .ofNat 1)]),
  (9, 6, 10, ([(1024, .ofNat 1), (3072, .ofNat 2), (5120, .ofNat 1), (2098176, .ofNat 1), (2100224, .ofNat 2), (2102272, .ofNat 2), (4199424, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0), (2101248, .negSucc 0)], [(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)]), [(0, .ofNat 1)])], rest := [
  ⟨21, 9, [(0, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 3), (4096, .negSucc 5), (6144, .negSucc 3), (8192, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 7), (2101248, .negSucc 11), (2103296, .negSucc 7), (2105344, .negSucc 1), (4194304, .negSucc 0), (4196352, .negSucc 4), (4198400, .negSucc 8), (4200448, .negSucc 5), (4202496, .negSucc 0), (6293504, .negSucc 0), (6295552, .negSucc 1), (6297600, .negSucc 1)], [(0, .negSucc 0)], [(0, .negSucc 0)]⟩] }])
    (by decide +kernel) (by decide +kernel)

end SingleBit
