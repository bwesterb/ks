import SingleBit.Chain

/-! Made by search/chains.py: 6 graphs with 26 vertices (digits of the graph6 string) and certificates. -/

set_option maxRecDepth 1000000

namespace SingleBit

def s26C18 : List ℕ := [
0x2b2288270022108200410220102022004040022001080601000030002c00010600480000440400002e0,
0x2b22882700221082004102201020220040400200010806020000d0002200001200480400440c000a300,
0x2b22882700221082004102201020220040400200010801220000d0002200001201800400440c000a300,
0x2b228827002210820041022010202200404002000108012200005000220000520181040044200008320,
0x2b22882700221082004102201020200040400d000228004400081000208000960180000008140002460,
0x2b22882700221082004102101020200040400d0004280044000290001200600000041400001c0020520]

theorem s26C18_no : ListedSigns.Part 26 55 s26C18 :=
  part_chain (by decide) (by decide) (cs := [
{ i := 14, j := 21, k := 22, p := 16, q := 25, free := some (6, 14, 21, 22), steps := [
  (13, 6, 14, ([], [(1, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (17, 16, 21, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (20, 22, 25, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (7, 6, 16, ([(1048576, .ofNat 1)], [(1, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (18, 17, 20, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 13, 25, ([(1024, .ofNat 1)], [(0, .negSucc 0)], [(1, .negSucc 0)]), [(0, .ofNat 1)]),
  (3, 6, 7, ([(0, .negSucc 0), (2, .negSucc 0)], [(1048577, .ofNat 1)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 13, 23, ([(0, .negSucc 0), (2, .negSucc 0)], [(1024, .negSucc 0)], [(1025, .negSucc 0)]), [(0, .ofNat 1)]),
  (12, 17, 18, ([(1024, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (15, 7, 16, ([(1048577, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1, .negSucc 0)]), [(0, .ofNat 1)]),
  (19, 18, 20, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (24, 23, 25, ([(1025, .ofNat 1)], [(1, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (9, 10, 19, ([(1024, .ofNat 1), (3072, .ofNat 1), (1050625, .ofNat 1)], [(0, .negSucc 0), (2, .negSucc 0), (2048, .negSucc 0), (2050, .negSucc 0), (1049601, .negSucc 0)], [(1049602, .negSucc 0)]), [(0, .ofNat 1)]),
  (11, 12, 15, ([(1, .ofNat 1), (1049600, .ofNat 1)], [(1025, .ofNat 1)], [(1024, .negSucc 0), (1048577, .ofNat 1)]), [(0, .ofNat 1), (2097152, .ofNat 1)]),
  (5, 11, 12, ([(1024, .negSucc 0), (1048577, .ofNat 1), (1050625, .ofNat 1), (2098176, .negSucc 0), (3145729, .ofNat 1)], [(2048, .negSucc 0), (2099200, .negSucc 0)], [(1, .negSucc 0), (2049, .negSucc 0), (1049600, .negSucc 0), (2097153, .negSucc 0), (3146752, .negSucc 0)]), [(0, .ofNat 1)]),
  (4, 9, 10, ([(1025, .ofNat 1), (1027, .ofNat 1), (3073, .ofNat 1), (3075, .ofNat 1)], [(2049, .ofNat 1), (4097, .ofNat 1), (1049602, .ofNat 1), (1049604, .ofNat 1), (1051650, .ofNat 1)], [(0, .negSucc 0), (2, .negSucc 1), (4, .negSucc 0), (2048, .negSucc 1), (2050, .negSucc 1), (2052, .negSucc 0), (4096, .negSucc 0), (1049601, .negSucc 0), (1049603, .negSucc 0), (1051649, .negSucc 0)]), [(0, .ofNat 1)]),
  (2, 3, 5, ([(1048578, .negSucc 0), (1050624, .negSucc 0), (1050626, .negSucc 0), (2098177, .negSucc 0), (3145730, .negSucc 0), (3147776, .negSucc 0), (4195329, .negSucc 0)], [(1, .negSucc 0), (3, .negSucc 0), (2049, .negSucc 0), (2051, .negSucc 0), (1049602, .negSucc 0), (2097153, .negSucc 1), (2097155, .negSucc 0), (2099201, .negSucc 0), (3146754, .negSucc 0), (4194305, .negSucc 0)], [(2048, .ofNat 1), (2050, .ofNat 1), (1049601, .ofNat 1), (2097154, .negSucc 0), (2099200, .ofNat 1), (3146753, .ofNat 1), (4194306, .negSucc 0)]), [(0, .ofNat 1)])], rest := [
  ⟨15, 24, [(1, .ofNat 1)], [(2048, .negSucc 0), (1049601, .ofNat 1), (2097152, .ofNat 1)], [(4, .ofNat 1), (2097154, .ofNat 1)], []⟩,
  ⟨24, 11, [(0, .ofNat 1)], [(1024, .negSucc 0), (3072, .negSucc 0), (1048577, .ofNat 1), (1050625, .ofNat 2)], [(1048577, .ofNat 1), (3145731, .ofNat 1)], [(1024, .negSucc 1), (1026, .negSucc 5), (1028, .negSucc 1), (3072, .negSucc 1), (3074, .negSucc 1), (1048577, .ofNat 1), (1050625, .ofNat 4), (2098176, .negSucc 1), (2100224, .negSucc 1), (3147777, .ofNat 2)]⟩,
  ⟨4, 2, [(0, .ofNat 1), (2, .ofNat 1)], [(2048, .negSucc 0), (2050, .negSucc 2), (2052, .negSucc 0), (4096, .negSucc 1), (4098, .negSucc 3), (4100, .negSucc 0), (6144, .negSucc 0), (6146, .negSucc 0), (1049601, .negSucc 0), (1049603, .negSucc 2), (1049605, .negSucc 0), (1051649, .negSucc 3), (1051651, .negSucc 5), (1051653, .negSucc 0), (1053697, .negSucc 2), (1053699, .negSucc 1), (2097154, .ofNat 1), (2097156, .ofNat 1), (2099200, .negSucc 0), (2099202, .negSucc 2), (2101248, .negSucc 1), (2101250, .negSucc 3), (2103296, .negSucc 0), (3146753, .negSucc 0), (3146755, .negSucc 2), (3146757, .negSucc 0), (3148801, .negSucc 3), (3148803, .negSucc 3), (3150849, .negSucc 2), (4194306, .ofNat 1), (4194308, .ofNat 1), (4196354, .negSucc 0), (4198402, .negSucc 1)], [(0, .negSucc 0)], [(0, .ofNat 2)]⟩] },
{ i := 14, j := 21, k := 25, p := 18, q := 16, free := some (6, 14, 21, 25), steps := [
  (13, 6, 14, ([], [(1, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (20, 16, 25, ([(1024, .ofNat 1)], [(0, .negSucc 0)], []), [(0, .ofNat 1)]),
  (22, 18, 21, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (7, 6, 16, ([(1025, .negSucc 0)], [(1, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (17, 18, 20, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 13, 22, ([(1, .ofNat 1)], [(1048576, .ofNat 1)], [(1048577, .ofNat 1)]), [(0, .ofNat 1)]),
  (3, 6, 7, ([(0, .negSucc 0), (2, .negSucc 0)], [(1026, .negSucc 0)], [(1025, .ofNat 1)]), [(0, .ofNat 1)]),
  (10, 13, 23, ([(1048576, .ofNat 1), (1048578, .ofNat 1)], [(1, .negSucc 0)], [(2, .negSucc 0)]), [(0, .ofNat 1)]),
  (12, 17, 18, ([(2098176, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (15, 7, 16, ([(1024, .ofNat 1)], [(0, .negSucc 0)], [(1, .negSucc 0), (2049, .negSucc 0)]), [(0, .ofNat 1)]),
  (19, 17, 20, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (24, 22, 23, ([(1048576, .negSucc 0)], [(1, .ofNat 1), (2097153, .ofNat 1)], [(2097152, .negSucc 0)]), [(0, .ofNat 1)]),
  (9, 10, 19, ([(1026, .negSucc 0), (1048577, .ofNat 1), (1050625, .ofNat 1)], [(2, .ofNat 1), (2097152, .ofNat 1), (2097154, .ofNat 1), (2099200, .ofNat 1), (2099202, .ofNat 1)], [(1, .negSucc 0), (1049600, .negSucc 0), (1049602, .negSucc 0)]), [(0, .ofNat 1)]),
  (11, 12, 15, ([(1, .ofNat 1), (2049, .ofNat 1), (1049600, .negSucc 0), (2097153, .ofNat 1), (2099201, .ofNat 1)], [(1050624, .negSucc 0), (2098177, .ofNat 1), (2100225, .ofNat 1)], [(1024, .ofNat 1)]), [(0, .ofNat 1)]),
  (5, 11, 12, ([(1024, .ofNat 1), (2098176, .ofNat 1), (2100224, .ofNat 1), (3147777, .negSucc 0), (3149825, .negSucc 0)], [(1049601, .ofNat 1), (1051649, .ofNat 1), (3146753, .ofNat 1), (3148801, .ofNat 1)], [(1, .negSucc 0), (2049, .negSucc 0), (1049600, .ofNat 1), (2097153, .negSucc 1), (2099201, .negSucc 1), (3146752, .ofNat 1), (3148800, .ofNat 1), (4194305, .negSucc 0), (4196353, .negSucc 1), (4198401, .negSucc 0)]), [(0, .ofNat 1)]),
  (4, 9, 10, ([(2, .negSucc 0), (4, .negSucc 0), (1049601, .negSucc 0), (1049603, .negSucc 0), (2097154, .negSucc 0), (2097156, .negSucc 0), (2099202, .negSucc 0), (2099204, .negSucc 0)], [(1028, .negSucc 0), (1048577, .negSucc 0), (1050627, .ofNat 1), (2098176, .negSucc 0), (2098178, .negSucc 1), (2098180, .negSucc 0)], [(1027, .ofNat 1), (1048578, .negSucc 1), (1048580, .negSucc 0), (1050626, .negSucc 0), (3145728, .negSucc 0), (3145730, .negSucc 1), (3145732, .negSucc 0), (3147776, .negSucc 0), (3147778, .negSucc 1), (3147780, .negSucc 0)]), [(0, .ofNat 1)]),
  (2, 3, 5, ([(1027, .ofNat 1), (3075, .ofNat 1), (1050626, .negSucc 1), (1052674, .negSucc 0), (2098179, .ofNat 2), (2100227, .ofNat 2), (3147778, .negSucc 1), (3149826, .negSucc 1), (4195331, .ofNat 1), (4197379, .ofNat 2), (4199427, .ofNat 1)], [(1, .negSucc 0), (3, .negSucc 0), (2051, .negSucc 0), (1049600, .ofNat 1), (1049602, .ofNat 1), (2097153, .negSucc 1), (2097155, .negSucc 1), (2099201, .negSucc 0), (2099203, .negSucc 1), (2101249, .ofNat 1), (3146752, .ofNat 1), (3146754, .ofNat 1), (3148800, .ofNat 1), (3150850, .negSucc 0), (4194305, .negSucc 0), (4194307, .negSucc 0), (4196353, .negSucc 1), (4196355, .negSucc 1), (4198401, .negSucc 0), (4198403, .negSucc 0)], [(2050, .ofNat 1), (1049601, .negSucc 0), (1049603, .negSucc 0), (1051649, .negSucc 0), (1051651, .negSucc 0), (2099202, .ofNat 1), (2101250, .ofNat 1), (3146753, .negSucc 0), (3146755, .negSucc 0), (3148801, .negSucc 0), (3148803, .negSucc 1), (3150851, .negSucc 0)]), [(0, .ofNat 1)])], rest := [
  ⟨15, 24, [(0, .ofNat 1)], [(1, .negSucc 0), (1049600, .negSucc 0), (2099201, .ofNat 1)], [(1051652, .negSucc 23), (1053700, .negSucc 23), (2101251, .negSucc 3), (3150852, .negSucc 7)], []⟩,
  ⟨24, 11, [(1048577, .ofNat 1), (3145729, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 1), (1049601, .ofNat 1), (1051649, .ofNat 1)], [(4, .negSucc 11), (2052, .negSucc 11), (1049603, .ofNat 36), (1051651, .ofNat 12), (2097152, .negSucc 5), (2097154, .negSucc 5), (2097156, .negSucc 23), (2099202, .negSucc 11), (2101252, .ofNat 24), (3146755, .ofNat 12), (3148803, .ofNat 4), (4194304, .negSucc 6), (4194306, .negSucc 3), (4194308, .negSucc 15), (4196352, .negSucc 5), (4196354, .negSucc 19), (4196356, .negSucc 19), (4198404, .ofNat 8), (6291456, .negSucc 1), (6291460, .negSucc 3), (6293504, .negSucc 3), (6293506, .negSucc 7), (6293508, .negSucc 7)], [(3076, .negSucc 1), (1048577, .ofNat 1), (2100228, .negSucc 0), (3147777, .ofNat 1)]⟩,
  ⟨4, 2, [(1048576, .ofNat 1), (1048578, .ofNat 1)], [(2, .ofNat 1), (2052, .negSucc 2), (4100, .negSucc 1), (1049603, .ofNat 4), (1049605, .ofNat 1), (1051651, .ofNat 7), (1053699, .ofNat 2), (1053701, .negSucc 0), (2097154, .ofNat 2), (2099200, .negSucc 0), (2099202, .negSucc 1), (2099204, .negSucc 4), (2101250, .negSucc 1), (2101252, .negSucc 2), (2103300, .ofNat 1), (3146753, .ofNat 2), (3146755, .ofNat 8), (3146757, .ofNat 2), (3148801, .ofNat 2), (3148803, .ofNat 14), (3148805, .ofNat 2), (3150851, .ofNat 6), (4194306, .ofNat 1), (4196352, .negSucc 0), (4196354, .negSucc 0), (4196356, .negSucc 1), (4198400, .negSucc 0), (4198402, .negSucc 1), (4198404, .negSucc 1), (5243905, .ofNat 2), (5243907, .ofNat 4), (5243909, .ofNat 1), (5245953, .ofNat 4), (5245955, .ofNat 9), (5245957, .ofNat 2), (5248001, .ofNat 2), (5248003, .ofNat 6), (5248005, .ofNat 1), (5250051, .ofNat 1)], [(0, .ofNat 12), (2097152, .ofNat 8)], []⟩,
  ⟨5, 4, [(0, .ofNat 1)], [(1026, .negSucc 0), (1028, .negSucc 1), (3076, .negSucc 0), (1048579, .ofNat 2), (1048581, .ofNat 1), (1050625, .negSucc 0), (1050627, .ofNat 3), (1052675, .ofNat 1), (1052677, .negSucc 0), (2098178, .negSucc 4), (2098180, .negSucc 4), (2100226, .negSucc 3), (2100228, .negSucc 2), (2102276, .ofNat 1), (3145729, .ofNat 1), (3145731, .ofNat 6), (3145733, .ofNat 3), (3147779, .ofNat 9), (3147781, .ofNat 3), (3149825, .negSucc 0), (3149827, .ofNat 3), (4195328, .negSucc 0), (4195330, .negSucc 5), (4195332, .negSucc 3), (4197376, .negSucc 0), (4197378, .negSucc 6), (4197380, .negSucc 3), (4199426, .negSucc 0), (5242881, .ofNat 2), (5242883, .ofNat 6), (5242885, .ofNat 3), (5244929, .ofNat 3), (5244931, .ofNat 12), (5244933, .ofNat 6), (5246977, .ofNat 1), (5246979, .ofNat 8), (5246981, .ofNat 4), (5249027, .ofNat 2), (5249029, .ofNat 1), (6292480, .negSucc 0), (6292482, .negSucc 1), (6292484, .negSucc 0), (6294528, .negSucc 1), (6294530, .negSucc 3), (6294532, .negSucc 1), (6296576, .negSucc 0), (6296578, .negSucc 1), (6296580, .negSucc 0), (7340033, .ofNat 1), (7340035, .ofNat 2), (7340037, .ofNat 1), (7342081, .ofNat 3), (7342083, .ofNat 6), (7342085, .ofNat 3), (7344129, .ofNat 3), (7344131, .ofNat 6), (7344133, .ofNat 3), (7346177, .ofNat 1), (7346179, .ofNat 2), (7346181, .ofNat 1)], [], [(0, .negSucc 1)]⟩] },
{ i := 16, j := 20, k := 25, p := 17, q := 21, free := none, steps := [
  (14, 21, 25, ([(1024, .ofNat 1)], [(0, .negSucc 0)], []), [(0, .ofNat 1)]),
  (19, 17, 20, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (13, 14, 19, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (18, 17, 21, ([(1049600, .negSucc 0)], [(1048576, .ofNat 1)], [(1024, .ofNat 1)]), [(0, .ofNat 1)]),
  (6, 13, 14, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (7, 6, 16, ([], [(0, .ofNat 1), (2048, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (15, 7, 16, ([], [(1049600, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 13, 19, ([(1024, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (12, 17, 18, ([(2097152, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (3, 6, 7, ([(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2099200, .negSucc 0)], [(2098176, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (11, 12, 15, ([(1024, .ofNat 1), (3072, .ofNat 1), (2100224, .ofNat 1)], [(2097152, .negSucc 0), (2099200, .negSucc 0)], [(3146752, .negSucc 0)]), [(0, .ofNat 1)]),
  (5, 11, 12, ([(3145728, .negSucc 0), (3147776, .negSucc 1), (5244928, .negSucc 0)], [(1049600, .negSucc 0), (1051648, .negSucc 0), (3148800, .negSucc 0), (5243904, .ofNat 1)], [(2048, .negSucc 0), (4096, .negSucc 0), (2099200, .negSucc 0), (2101248, .negSucc 1), (4194304, .negSucc 0), (4196352, .negSucc 0), (4198400, .negSucc 0)]), [(0, .ofNat 1)]),
  (4, 5, 10, ([(2048, .ofNat 1), (4096, .ofNat 1), (2099200, .ofNat 2), (2101248, .ofNat 3), (4194304, .ofNat 1), (4198400, .ofNat 1)], [(3072, .ofNat 1), (5120, .ofNat 1), (2102272, .ofNat 1), (4197376, .negSucc 0)], [(1050624, .negSucc 0), (1052672, .negSucc 0), (3145728, .negSucc 0), (3147776, .negSucc 0), (5244928, .negSucc 0)]), [(0, .ofNat 1), (2097152, .ofNat 1)]),
  (2, 3, 5, ([(2097152, .negSucc 0), (2099200, .negSucc 2), (2101248, .negSucc 1), (4196352, .negSucc 1), (4198400, .negSucc 2), (6295552, .negSucc 0)], [(1024, .negSucc 0), (3072, .negSucc 2), (5120, .negSucc 2), (7168, .negSucc 0), (2098176, .negSucc 0), (2100224, .negSucc 4), (2102272, .negSucc 5), (2104320, .negSucc 1), (4197376, .negSucc 2), (4199424, .negSucc 4), (4201472, .negSucc 0), (6296576, .negSucc 0)], [(1048576, .ofNat 1), (1050624, .ofNat 3), (1052672, .ofNat 3), (1054720, .ofNat 1), (3147776, .ofNat 2), (3149824, .ofNat 3), (3151872, .ofNat 1)]), [(1024, .ofNat 1)])], rest := [
  ⟨4, 2, [(0, .ofNat 1), (2097152, .ofNat 1)], [(4096, .negSucc 0), (6144, .negSucc 3), (8192, .negSucc 5), (10240, .negSucc 3), (12288, .negSucc 0), (2099200, .negSucc 1), (2101248, .negSucc 7), (2103296, .negSucc 13), (2105344, .negSucc 13), (2107392, .negSucc 7), (2109440, .negSucc 1), (4194304, .negSucc 0), (4196352, .negSucc 3), (4198400, .negSucc 9), (4200448, .negSucc 13), (4202496, .negSucc 9), (4204544, .negSucc 3), (4206592, .negSucc 0), (6293504, .negSucc 1), (6295552, .negSucc 3), (6297600, .negSucc 3), (6299648, .negSucc 1), (8392704, .negSucc 0)], [(0, .negSucc 0)], [(0, .negSucc 0)]⟩] },
{ i := 5, j := 11, k := 12, p := 24, q := 17, free := none, steps := [
  (15, 11, 24, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (18, 12, 17, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (20, 17, 24, ([(1049600, .ofNat 1)], [(1048576, .negSucc 0)], [(1024, .negSucc 0)]), [(0, .ofNat 1)]),
  (19, 17, 20, ([(2048, .negSucc 0)], [(1024, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (25, 20, 24, ([(2097152, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (21, 18, 25, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)]), [(0, .ofNat 1)]),
  (22, 18, 21, ([(2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)], [(3072, .ofNat 1), (2098176, .ofNat 1), (2100224, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (16, 15, 22, ([(2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)], [(1024, .negSucc 0)], [(1050624, .ofNat 1), (3145728, .ofNat 1), (3147776, .ofNat 1)]), [(1024, .ofNat 1)]),
  (7, 15, 16, ([(1024, .negSucc 0)], [(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 1), (4194304, .negSucc 0), (4196352, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (14, 21, 25, ([(3072, .ofNat 1), (2098176, .ofNat 2), (2100224, .ofNat 2), (4195328, .ofNat 1), (4197376, .ofNat 1)], [(2097152, .negSucc 0), (2099200, .negSucc 0), (4194304, .negSucc 0), (4196352, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 14, 19, ([(1048576, .ofNat 1), (3145728, .ofNat 1), (3147776, .ofNat 1)], [(1049600, .ofNat 2), (1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)], [(2048, .ofNat 1)]), [(2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)]),
  (6, 7, 13, ([(4096, .negSucc 0), (2099200, .ofNat 1), (2101248, .negSucc 0)], [(3072, .ofNat 1), (2098176, .negSucc 0), (4195328, .negSucc 0), (4197376, .negSucc 0)], [(1050624, .negSucc 0), (1052672, .negSucc 0), (3145728, .ofNat 1), (3147776, .ofNat 2), (5242880, .ofNat 2), (5244928, .ofNat 4), (5246976, .ofNat 2), (7340032, .ofNat 1), (7342080, .ofNat 2), (7344128, .ofNat 1)]), [(0, .ofNat 1)])], rest := [
  ⟨14, 6, [(5120, .ofNat 1), (2102272, .ofNat 2), (4199424, .ofNat 1)], [(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0)], [(0, .negSucc 0)], [(0, .negSucc 0)]⟩] },
{ i := 7, j := 15, k := 16, p := 18, q := 25, free := none, steps := [
  (19, 16, 25, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (22, 15, 18, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (20, 19, 22, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (12, 19, 20, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (21, 20, 22, ([(1024, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (11, 12, 18, ([(2098176, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 21, 25, ([(1050624, .negSucc 0)], [(1049600, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)]), [(0, .ofNat 1)]),
  (17, 11, 18, ([(1048576, .ofNat 1), (1050624, .ofNat 1), (3145728, .ofNat 1)], [(1049600, .ofNat 1), (3146752, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0)]), [(0, .ofNat 1)]),
  (14, 21, 24, ([(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 1), (4194304, .negSucc 0)], [(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .negSucc 0), (2100224, .negSucc 0)], [(3147776, .negSucc 0)]), [(0, .ofNat 1)]),
  (6, 7, 14, ([], [(3146752, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0)]), [(1024, .ofNat 1)]),
  (13, 6, 17, ([(1024, .ofNat 1), (3072, .ofNat 1), (2098176, .ofNat 1), (2100224, .ofNat 1), (4197376, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 2), (2101248, .negSucc 0), (4194304, .negSucc 0), (4196352, .negSucc 0)], [(3146752, .negSucc 0), (3148800, .negSucc 0), (5243904, .negSucc 0)]), [(1048576, .ofNat 1)])], rest := [
  ⟨14, 13, [(3072, .ofNat 1), (5120, .ofNat 2), (7168, .ofNat 1), (2100224, .ofNat 2), (2102272, .ofNat 4), (2104320, .ofNat 2), (4197376, .ofNat 1), (4199424, .ofNat 2), (4201472, .ofNat 1)], [(0, .ofNat 1)], [(0, .ofNat 1)], [(0, .ofNat 1)]⟩] },
{ i := 12, j := 19, k := 25, p := 16, q := 24, free := some (5, 12, 19, 25), steps := [
  (11, 5, 12, ([], [(1, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (20, 16, 19, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (21, 24, 25, ([(1024, .ofNat 1)], [(0, .negSucc 0)], []), [(0, .ofNat 1)]),
  (15, 16, 21, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 20, 24, ([(1024, .negSucc 0)], [(0, .ofNat 1)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (7, 15, 16, ([(2098176, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (14, 20, 23, ([(0, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (18, 15, 21, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (22, 23, 24, ([(1050624, .ofNat 1)], [(1049600, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 11, 14, ([(1024, .negSucc 0), (1048577, .negSucc 0), (2098176, .negSucc 0)], [(0, .ofNat 1)], [(1, .ofNat 1)]), [(0, .ofNat 1)]),
  (17, 11, 18, ([(1024, .negSucc 0), (1048577, .negSucc 0), (1050625, .negSucc 0)], [(0, .ofNat 1)], [(1, .ofNat 1)]), [(0, .ofNat 1)]),
  (6, 7, 14, ([(1048576, .ofNat 1), (1050624, .negSucc 0)], [(1049600, .ofNat 1)], [(0, .negSucc 0), (2099200, .negSucc 0)]), [(0, .ofNat 1), (2097152, .ofNat 1)]),
  (3, 6, 7, ([(0, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 1), (4196352, .negSucc 0)], [(2100224, .negSucc 0), (4197376, .negSucc 0)], [(1048576, .negSucc 0), (1050624, .ofNat 1), (3145728, .negSucc 0)]), [(0, .ofNat 1)]),
  (2, 3, 5, ([(1048576, .ofNat 1), (1050624, .negSucc 0), (2100225, .negSucc 0), (3145728, .ofNat 1), (4197377, .negSucc 0)], [(1, .ofNat 1), (2097153, .ofNat 1), (2099201, .ofNat 2), (4196353, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 1), (4196352, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 17, 18, ([(1025, .ofNat 1), (1048576, .negSucc 0), (1050624, .negSucc 0)], [(1, .negSucc 0), (1049600, .negSucc 0), (1051648, .negSucc 0), (2097153, .negSucc 0), (2099201, .negSucc 1), (2101249, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1), (1049601, .ofNat 1), (1051649, .ofNat 1)]), [(0, .ofNat 1)]),
  (4, 2, 5, ([(0, .ofNat 1), (2, .ofNat 1), (2097152, .ofNat 1), (2097154, .ofNat 1), (2099200, .ofNat 2), (2099202, .ofNat 2), (4196352, .ofNat 1), (4196354, .ofNat 1)], [(1048577, .negSucc 0), (1050625, .ofNat 1), (2100226, .ofNat 1), (3145729, .negSucc 0), (4197378, .ofNat 1)], [(1048576, .ofNat 1), (1050624, .negSucc 0), (2100225, .negSucc 0), (3145728, .ofNat 1), (4197377, .negSucc 0)]), [(0, .ofNat 1)]),
  (9, 10, 22, ([(1, .ofNat 1), (1049600, .ofNat 2), (1051648, .ofNat 1), (2097153, .ofNat 1), (2099201, .ofNat 3), (2101249, .ofNat 1)], [(1025, .ofNat 1), (1048576, .negSucc 0), (2100225, .ofNat 1)], [(2098176, .ofNat 1), (2100224, .ofNat 1), (3147777, .ofNat 1), (3149825, .ofNat 1)]), [(0, .ofNat 1), (2048, .ofNat 1)])], rest := [
  ⟨13, 6, [(0, .ofNat 1)], [(1, .negSucc 0), (1051648, .ofNat 1), (2097153, .negSucc 0), (3146752, .negSucc 0), (3148800, .ofNat 1)], [], [(3073, .negSucc 1), (1048576, .negSucc 1), (1050626, .ofNat 12), (1052674, .ofNat 12), (2100225, .negSucc 4), (3145728, .negSucc 3), (3145730, .ofNat 2), (4195329, .ofNat 2)]⟩,
  ⟨13, 17, [(0, .ofNat 1)], [(0, .ofNat 1), (2, .ofNat 1), (2048, .ofNat 1), (1049601, .ofNat 2), (1051649, .ofNat 1), (2097154, .ofNat 1), (2099200, .ofNat 1), (2099202, .ofNat 1), (3146753, .ofNat 1), (3148801, .ofNat 1)], [(5248001, .ofNat 1)], [(2098176, .ofNat 8), (2100224, .negSucc 0), (3149825, .negSucc 15), (4195328, .ofNat 10)]⟩,
  ⟨10, 4, [(0, .ofNat 1)], [(1025, .ofNat 1), (1027, .ofNat 1), (1050624, .negSucc 0), (1050626, .negSucc 1), (1052672, .negSucc 0), (2098177, .ofNat 3), (2098179, .ofNat 1), (2100225, .ofNat 1), (2100227, .ofNat 1), (2102273, .negSucc 2), (3145730, .ofNat 1), (3147776, .negSucc 1), (3147778, .negSucc 1), (3149824, .negSucc 1), (3149826, .negSucc 4), (3151874, .negSucc 2), (4195329, .ofNat 2), (4197377, .ofNat 2), (4197379, .negSucc 0), (4199425, .negSucc 0), (4199427, .negSucc 1), (4201475, .negSucc 0), (5242882, .ofNat 1), (5244928, .negSucc 0), (5244930, .ofNat 1), (5246976, .negSucc 0), (5246978, .negSucc 1), (5249026, .negSucc 1), (6294531, .negSucc 0), (6296579, .negSucc 1), (6298627, .negSucc 0)], [], [(1, .ofNat 6), (1049600, .negSucc 5)]⟩,
  ⟨4, 9, [(0, .ofNat 1)], [(1, .ofNat 1), (3, .ofNat 1), (1049600, .ofNat 2), (1049602, .ofNat 1), (1051648, .ofNat 1), (1051650, .ofNat 2), (2097153, .ofNat 3), (2097155, .ofNat 2), (2099201, .ofNat 4), (2099203, .ofNat 5), (2101249, .ofNat 1), (2101251, .ofNat 2), (3146752, .ofNat 3), (3146754, .ofNat 1), (3148800, .ofNat 5), (3148802, .ofNat 3), (3150848, .ofNat 1), (3150850, .ofNat 3), (4194305, .ofNat 2), (4194307, .ofNat 1), (4196353, .ofNat 7), (4196355, .ofNat 6), (4198401, .ofNat 6), (4198403, .ofNat 8), (4200451, .ofNat 3), (5243904, .ofNat 1), (5245952, .ofNat 3), (5248000, .ofNat 1), (5250050, .negSucc 0), (6293505, .ofNat 2), (6293507, .ofNat 1), (6295553, .ofNat 3), (6295555, .ofNat 3), (6297603, .ofNat 2), (7345154, .negSucc 0), (7347202, .negSucc 0)], [(1, .ofNat 3), (1049600, .ofNat 1)], [(1025, .ofNat 6), (1048576, .negSucc 3)]⟩] }])
    (by decide +kernel) (by decide +kernel)

end SingleBit
