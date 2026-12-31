import SingleBit.Chain

/-! Made by search/chains.py: 6 graphs with 26 vertices (digits of the graph6 string) and certificates. -/

set_option maxRecDepth 1000000

namespace SingleBit

def s26C13 : List ℕ := [
0x2b22882700281082004101100820004000c0050014000103000050241000008601014000220400202a0,
0x2b2288270028108200410100082010800940048000480144000830240000082200000c0204040000a60,
0x2b2288270028108200410100082010800940008000480184001050008200040201020400012c0900900,
0x2b2288270028108200410100082010800540088000480142000810000280000604800402040c0042900,
0x2b228827002810820041010008201080054000800048050800201000840004060480880042800000aa0,
0x2b2288270028108200410100082010800540008000480184002050081200001204800400200c0021220]

theorem s26C13_no : ListedSigns.Part 26 55 s26C13 :=
  part_chain (by decide) (by decide) (cs := [
{ i := 12, j := 24, k := 25, p := 23, q := 20, free := some (5, 12, 24, 25), steps := [
  (11, 5, 12, ([], [(1, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (16, 23, 24, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (22, 20, 25, ([(1024, .ofNat 1)], [(0, .negSucc 0)], []), [(0, .ofNat 1)]),
  (15, 16, 22, ([(0, .ofNat 1)], [(1024, .ofNat 1)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (17, 11, 20, ([(1024, .ofNat 1)], [(0, .negSucc 0)], [(1, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 11, 17, ([(0, .negSucc 0), (2, .negSucc 0)], [(1024, .negSucc 0)], [(1025, .negSucc 0)]), [(0, .ofNat 1)]),
  (14, 15, 16, ([(1024, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (19, 17, 20, ([(1025, .ofNat 1)], [(1, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (21, 15, 22, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (18, 19, 23, ([(1048577, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1), (1049601, .negSucc 0)], [(1, .ofNat 1)]), [(0, .ofNat 1)]),
  (7, 13, 14, ([(1025, .negSucc 0), (1050624, .negSucc 0), (2098177, .negSucc 0)], [(2049, .negSucc 0), (1049600, .ofNat 1), (1049602, .ofNat 1)], [(0, .ofNat 1), (2, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1), (2097154, .ofNat 1)]), [(0, .ofNat 1)]),
  (10, 18, 19, ([(0, .ofNat 1), (2, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (1049601, .negSucc 0), (1051649, .negSucc 0)], [(1026, .ofNat 1), (1048577, .ofNat 1), (1050625, .ofNat 1)], [(1025, .negSucc 0), (3073, .negSucc 0), (1048578, .ofNat 1), (1050626, .ofNat 1)]), [(0, .ofNat 1)]),
  (4, 5, 10, ([(1025, .negSucc 0), (1027, .negSucc 0), (3073, .negSucc 0)], [(1, .ofNat 1), (3, .ofNat 1), (2049, .ofNat 2), (4097, .ofNat 1), (1049602, .negSucc 0), (1051650, .negSucc 0)], [(0, .negSucc 0), (2, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (1049601, .ofNat 1), (1051649, .ofNat 1)]), [(0, .ofNat 1)]),
  (6, 7, 21, ([(2049, .ofNat 1), (4097, .ofNat 1), (1049600, .negSucc 1), (1049602, .negSucc 1), (1051648, .negSucc 1), (1051650, .negSucc 0), (3146752, .negSucc 0), (3146754, .negSucc 0)], [(1025, .negSucc 0), (3073, .negSucc 0), (1048576, .ofNat 1), (1048578, .ofNat 1), (1052672, .negSucc 0), (2098177, .negSucc 0), (2100225, .negSucc 0), (3145728, .ofNat 1), (3145730, .ofNat 1)], [(2098176, .negSucc 0), (2098178, .negSucc 0), (2100224, .negSucc 0), (3147777, .negSucc 0)]), [(0, .ofNat 1)]),
  (9, 10, 21, ([(1026, .negSucc 0), (1048577, .negSucc 0), (2098178, .negSucc 0)], [(0, .ofNat 1), (2, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (1049601, .negSucc 1), (1051649, .negSucc 0), (2097154, .ofNat 1)], [(1049600, .ofNat 1), (1051648, .ofNat 1), (2097153, .negSucc 0), (2099201, .negSucc 0)]), [(0, .ofNat 1), (2048, .ofNat 1)])], rest := [
  ⟨13, 14, [(1024, .ofNat 1)], [(2, .negSucc 0), (1049601, .negSucc 0), (2097152, .ofNat 1)], [(3072, .ofNat 1), (5120, .ofNat 2), (7168, .ofNat 1), (1048581, .negSucc 0), (1052673, .negSucc 0), (1054721, .negSucc 0), (2100226, .negSucc 0), (2102274, .negSucc 0), (3145733, .negSucc 0), (3147779, .ofNat 1), (3149827, .ofNat 1)], []⟩,
  ⟨6, 9, [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)], [(1025, .negSucc 0), (1027, .negSucc 0), (3073, .negSucc 0), (1048576, .ofNat 1), (1048578, .ofNat 2), (1048580, .ofNat 1), (1050626, .ofNat 1), (1052672, .negSucc 0), (2098179, .negSucc 0), (3145730, .ofNat 1), (3145732, .ofNat 1), (3147778, .ofNat 1)], [(2097155, .ofNat 1)], []⟩,
  ⟨4, 9, [(0, .ofNat 1), (2048, .ofNat 1)], [(1, .ofNat 1), (3, .ofNat 2), (5, .ofNat 1), (2049, .ofNat 3), (2051, .ofNat 3), (4097, .ofNat 3), (6145, .ofNat 1), (1049600, .negSucc 0), (1049602, .negSucc 2), (1049604, .negSucc 1), (1051648, .negSucc 1), (1051650, .negSucc 4), (1053696, .negSucc 0), (1053698, .negSucc 1), (2097153, .ofNat 1), (2097155, .ofNat 2), (2097157, .ofNat 1), (2099201, .ofNat 3), (2099203, .ofNat 4), (2101249, .ofNat 2), (2101251, .ofNat 1), (3146754, .negSucc 0), (3146756, .negSucc 0), (3148802, .negSucc 0)], [(1025, .ofNat 1), (1048578, .ofNat 1), (1050624, .ofNat 1), (2098177, .ofNat 1)], [(1026, .negSucc 0)]⟩] },
{ i := 14, j := 17, k := 18, p := 22, q := 25, free := some (7, 14, 17, 18), steps := [
  (11, 17, 22, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 7, 14, ([], [(1, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (20, 18, 25, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (12, 11, 20, ([(0, .ofNat 1)], [(1024, .ofNat 1)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (23, 22, 25, ([(1049600, .negSucc 0)], [(1048576, .ofNat 1)], [(1024, .ofNat 1)]), [(0, .ofNat 1)]),
  (5, 11, 12, ([(1024, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (19, 12, 20, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (21, 22, 23, ([(2097152, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 23, 25, ([(2048, .negSucc 0)], [(1024, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (6, 7, 21, ([(1025, .ofNat 1), (1048576, .ofNat 1), (2098177, .ofNat 1)], [(2097153, .negSucc 0)], [(2097152, .ofNat 1)]), [(0, .ofNat 1)]),
  (15, 13, 24, ([(1024, .ofNat 1), (1048577, .negSucc 0), (1050625, .negSucc 0)], [(2048, .ofNat 1)], [(2049, .ofNat 1)]), [(0, .ofNat 1)]),
  (16, 13, 19, ([(1, .ofNat 1), (2049, .ofNat 1), (1049600, .negSucc 0)], [(1048576, .ofNat 1)], [(1048577, .ofNat 1)]), [(0, .ofNat 1)]),
  (9, 6, 21, ([(2098176, .ofNat 1), (3145729, .negSucc 0), (4195328, .ofNat 1)], [(1049601, .negSucc 0), (2097152, .negSucc 0), (3146753, .negSucc 0), (4194304, .negSucc 0)], [(2049, .negSucc 0), (1049600, .negSucc 0), (2099201, .negSucc 1), (3146752, .negSucc 0), (4194305, .negSucc 0), (4196353, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 16, 19, ([(1048576, .ofNat 1), (1050624, .ofNat 1), (2098177, .ofNat 1)], [(1, .negSucc 0), (2049, .negSucc 1), (4097, .negSucc 0), (1049600, .ofNat 1), (1051648, .ofNat 1), (2097153, .negSucc 0)], [(1049601, .negSucc 0), (1051649, .negSucc 0), (2097152, .ofNat 1), (2099200, .ofNat 1)]), [(0, .ofNat 1)]),
  (4, 5, 9, ([(2049, .ofNat 1), (1049600, .ofNat 1), (2099201, .ofNat 3), (3146752, .ofNat 2), (4194305, .ofNat 1), (4196353, .ofNat 1)], [(3073, .ofNat 1), (1050624, .ofNat 1), (2100225, .ofNat 1), (3147776, .ofNat 1)], [(1050625, .negSucc 0), (3145729, .negSucc 0), (4195328, .ofNat 1)]), [(0, .ofNat 1), (2097152, .ofNat 1)])], rest := [
  ⟨15, 16, [(1, .ofNat 1)], [(1024, .ofNat 1), (3072, .ofNat 1), (1048577, .negSucc 0), (1050625, .negSucc 0), (1052673, .negSucc 0), (2098176, .ofNat 1), (2100224, .ofNat 1)], [(4195329, .ofNat 1)], [(1, .negSucc 0), (2097153, .negSucc 0)]⟩,
  ⟨10, 4, [(1024, .ofNat 1), (3072, .ofNat 1), (2098176, .ofNat 1)], [(2050, .negSucc 0), (4098, .negSucc 0), (2097152, .ofNat 1), (2099200, .ofNat 1), (2099202, .ofNat 1), (2101250, .negSucc 0), (3146753, .ofNat 1), (4194304, .ofNat 1), (4194306, .ofNat 1), (4196352, .ofNat 1), (4196354, .ofNat 1)], [(1049600, .ofNat 1)], []⟩,
  ⟨9, 10, [(1048576, .ofNat 1)], [(1026, .ofNat 1), (3074, .ofNat 3), (5122, .ofNat 2), (1048577, .ofNat 1), (1050625, .ofNat 1), (2098176, .negSucc 0), (2098178, .ofNat 2), (2100224, .negSucc 0), (2100226, .ofNat 4), (2102274, .ofNat 3), (3145729, .ofNat 1), (3149825, .negSucc 0), (4195328, .negSucc 0), (4195330, .ofNat 1), (4197376, .negSucc 0), (4197378, .ofNat 2), (4199426, .ofNat 1), (5244929, .negSucc 0), (5246977, .negSucc 0)], [(1048576, .ofNat 1)], [(1, .negSucc 0)]⟩] },
{ i := 5, j := 11, k := 12, p := 19, q := 21, free := some (2, 5, 11, 12), steps := [
  (4, 2, 5, ([], [(1, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (20, 11, 19, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (22, 12, 21, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (10, 4, 19, ([(1048577, .ofNat 1)], [(0, .negSucc 0)], [(1, .negSucc 0)]), [(0, .ofNat 1)]),
  (24, 20, 22, ([(0, .ofNat 1)], [(1024, .ofNat 1)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (9, 4, 10, ([(0, .negSucc 0), (2, .negSucc 0)], [(1048577, .negSucc 0)], [(1048578, .negSucc 0)]), [(0, .ofNat 1)]),
  (16, 10, 19, ([(1048576, .negSucc 0)], [(1, .negSucc 0), (2097153, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (17, 20, 24, ([(1024, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (23, 22, 24, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (18, 17, 21, ([(1050624, .negSucc 0)], [(1049600, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)]), [(0, .ofNat 1)]),
  (25, 9, 21, ([(1049602, .ofNat 1)], [(1048578, .negSucc 0)], [(1024, .negSucc 0), (1026, .negSucc 0), (1048577, .ofNat 1)]), [(0, .ofNat 1)]),
  (15, 16, 23, ([(1, .ofNat 1), (2049, .ofNat 1), (1049600, .negSucc 0), (2097153, .ofNat 1), (2099201, .ofNat 1)], [(1050624, .negSucc 0)], [(1048577, .ofNat 1), (2098176, .negSucc 0), (3145729, .ofNat 1)]), [(0, .ofNat 1)]),
  (14, 17, 18, ([(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 1), (4194304, .negSucc 0)], [(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .negSucc 0), (2100224, .negSucc 0)], [(3147776, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 15, 16, ([(1048578, .ofNat 1), (1050624, .negSucc 0), (2098177, .negSucc 0), (3145730, .ofNat 2), (4195329, .negSucc 0), (5242882, .ofNat 1)], [(1, .negSucc 0), (2049, .negSucc 0), (1049600, .ofNat 1), (2097153, .negSucc 1), (2099201, .negSucc 0), (3146752, .ofNat 1), (4194305, .negSucc 0)], [(2, .negSucc 0), (2050, .negSucc 0), (1049601, .ofNat 1), (2097154, .negSucc 1), (2099200, .negSucc 0), (2099202, .negSucc 1), (3146753, .ofNat 1), (4194306, .negSucc 0), (4196354, .negSucc 0)]), [(0, .ofNat 1)])], rest := [
  ⟨18, 25, [(0, .ofNat 1)], [(1024, .negSucc 0), (1026, .negSucc 0), (3072, .negSucc 0), (3074, .negSucc 0), (1048577, .ofNat 1), (1050625, .ofNat 1), (2098176, .negSucc 0), (2098178, .negSucc 1), (2100226, .negSucc 0), (3145729, .ofNat 1)], [(1025, .negSucc 0), (3073, .negSucc 1), (1048576, .negSucc 0), (1050624, .negSucc 1), (2098177, .negSucc 1), (2100225, .negSucc 0), (3145728, .negSucc 0)], [(3148801, .ofNat 1)]⟩,
  ⟨14, 13, [(1, .ofNat 1), (2097153, .ofNat 2), (4194305, .ofNat 1)], [(1024, .ofNat 1), (3072, .ofNat 2), (5120, .ofNat 1), (1048577, .negSucc 0), (1050625, .negSucc 0), (2098176, .ofNat 2), (2100224, .ofNat 2), (3145729, .negSucc 1), (3147777, .negSucc 0), (3149825, .ofNat 1), (4195328, .ofNat 1), (5242881, .negSucc 0)], [(1048576, .negSucc 0)], [(0, .ofNat 3), (2, .ofNat 1), (1049601, .negSucc 0)]⟩] },
{ i := 12, j := 19, k := 20, p := 17, q := 21, free := none, steps := [
  (10, 17, 19, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (22, 20, 21, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (18, 17, 21, ([(1049600, .negSucc 0)], [(1048576, .ofNat 1)], [(1024, .ofNat 1)]), [(0, .ofNat 1)]),
  (14, 17, 18, ([(2097152, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (25, 18, 21, ([(2048, .negSucc 0)], [(1024, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (11, 12, 25, ([], [(1048576, .ofNat 1), (1050624, .ofNat 1)], [(1024, .ofNat 1)]), [(0, .ofNat 1)]),
  (5, 11, 12, ([], [(1024, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (4, 5, 10, ([(1024, .ofNat 1)], [(2097152, .ofNat 1), (2099200, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (9, 4, 10, ([(2097152, .ofNat 1), (2099200, .ofNat 1)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(3145728, .ofNat 1), (3147776, .ofNat 1)]), [(0, .ofNat 1)]),
  (16, 11, 25, ([(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 1), (2101248, .negSucc 0)], [(3072, .negSucc 0)], [(1050624, .ofNat 1), (1052672, .ofNat 1)]), [(0, .ofNat 1)]),
  (23, 9, 22, ([(3145728, .negSucc 0), (3147776, .negSucc 0)], [(3146752, .negSucc 0), (3148800, .negSucc 0)], [(2048, .negSucc 0), (2097152, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 22, 23, ([(2048, .negSucc 0), (2097152, .ofNat 1)], [(3072, .negSucc 0), (2098176, .ofNat 1)], [(3145728, .ofNat 1), (3147776, .ofNat 2), (3149824, .ofNat 1)]), [(0, .ofNat 1)]),
  (13, 14, 16, ([(1051648, .negSucc 0)], [(1048576, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0), (2100224, .negSucc 0)]), [(2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)]),
  (15, 13, 16, ([(4096, .negSucc 0), (2099200, .negSucc 0), (2101248, .negSucc 1), (2103296, .negSucc 0)], [(3072, .ofNat 1), (2098176, .ofNat 1), (2100224, .ofNat 3), (2102272, .ofNat 3), (2104320, .ofNat 1), (4195328, .ofNat 1), (4197376, .ofNat 3), (4199424, .ofNat 3), (4201472, .ofNat 1)], [(1050624, .negSucc 0), (1054720, .ofNat 1), (3145728, .negSucc 0), (3147776, .negSucc 1), (3149824, .negSucc 0)]), [(0, .ofNat 1)])], rest := [
  ⟨24, 15, [(2097152, .ofNat 1), (2099200, .ofNat 2), (2101248, .ofNat 1)], [(6144, .negSucc 0), (2099200, .negSucc 0), (4194304, .negSucc 0), (4196352, .negSucc 0)], [(0, .negSucc 0)], [(0, .negSucc 0)]⟩] },
{ i := 12, j := 21, k := 22, p := 23, q := 20, free := none, steps := [
  (17, 21, 23, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (25, 20, 22, ([(1024, .ofNat 1)], [(0, .negSucc 0)], []), [(0, .ofNat 1)]),
  (18, 17, 25, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (14, 17, 18, ([(1024, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (24, 18, 25, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (11, 12, 24, ([], [(0, .negSucc 0), (2048, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (5, 11, 12, ([], [(1049600, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (16, 11, 24, ([(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2099200, .negSucc 0)], [(2098176, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 14, 16, ([(1048576, .negSucc 0)], [(1051648, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 1), (2099200, .ofNat 1)]), [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)]),
  (7, 13, 14, ([(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 1), (2101248, .negSucc 0), (4196352, .negSucc 0)], [(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .negSucc 0), (2100224, .negSucc 0)], [(1048576, .negSucc 0), (1052672, .ofNat 1), (3145728, .negSucc 0)]), [(0, .ofNat 1)]),
  (6, 7, 23, ([(1048576, .negSucc 0), (1050624, .negSucc 0)], [(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(1024, .ofNat 1), (2098176, .ofNat 1)]),
  (9, 6, 23, ([(2098176, .ofNat 1), (2100224, .ofNat 1), (4195328, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)], [(1049600, .negSucc 0), (1051648, .negSucc 0), (3146752, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 9, 20, ([(1050624, .ofNat 1), (1052672, .ofNat 1), (3147776, .ofNat 1)], [(1049600, .negSucc 0), (1051648, .negSucc 0), (3146752, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0), (2101248, .ofNat 1), (4196352, .ofNat 1)]), [(0, .ofNat 1)]),
  (19, 10, 20, ([(1024, .ofNat 1), (3072, .ofNat 1), (2098176, .ofNat 1), (2102272, .negSucc 0), (4197376, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0), (2101248, .ofNat 1), (4196352, .ofNat 1)], [(1049600, .ofNat 1), (1051648, .ofNat 2), (1053696, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)]), [(0, .ofNat 1)]),
  (4, 5, 9, ([(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0), (4196352, .ofNat 1)], [(2098176, .ofNat 1), (2100224, .ofNat 2), (2102272, .ofNat 1), (4195328, .ofNat 1), (4197376, .ofNat 1)], [(3147776, .ofNat 1), (3149824, .ofNat 1), (5244928, .ofNat 1)]), [(0, .ofNat 1)]),
  (15, 13, 16, ([(2098176, .negSucc 0), (2100224, .negSucc 1), (2102272, .negSucc 0), (4197376, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 2), (4096, .negSucc 2), (6144, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 2), (2101248, .negSucc 2), (2103296, .negSucc 0), (4198400, .negSucc 0)], [(1051648, .ofNat 1), (1053696, .ofNat 2), (1055744, .ofNat 1), (3146752, .negSucc 0), (3150848, .ofNat 1)]), [(0, .ofNat 1)]),
  (2, 4, 5, ([(2098176, .ofNat 1), (2100224, .ofNat 3), (2102272, .ofNat 3), (2104320, .ofNat 1), (4195328, .ofNat 1), (4197376, .ofNat 3), (4199424, .ofNat 2), (6294528, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 3), (4096, .ofNat 3), (6144, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 2), (2101248, .ofNat 1), (4196352, .negSucc 0), (4198400, .negSucc 0)], [(1049600, .ofNat 1), (1051648, .ofNat 2), (1053696, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1), (5245952, .negSucc 0)]), [(0, .ofNat 1)]),
  (3, 6, 7, ([(1024, .ofNat 1), (3072, .ofNat 2), (5120, .ofNat 1), (2100224, .ofNat 1), (2102272, .ofNat 2), (2104320, .ofNat 1), (4195328, .negSucc 1), (4197376, .negSucc 0), (4199424, .ofNat 1), (6292480, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 3), (2101248, .negSucc 1), (4194304, .negSucc 0), (4196352, .negSucc 1), (4198400, .negSucc 0)], [(1049600, .ofNat 2), (1051648, .ofNat 4), (1053696, .ofNat 2), (3146752, .ofNat 3), (3148800, .ofNat 6), (3150848, .ofNat 4), (3152896, .ofNat 1), (5243904, .ofNat 1), (5245952, .ofNat 3), (5248000, .ofNat 2), (7343104, .ofNat 1)]), [(0, .ofNat 1)])], rest := [
  ⟨10, 4, [(1050624, .ofNat 1), (1052672, .ofNat 2), (1054720, .ofNat 1), (3147776, .ofNat 2), (3149824, .ofNat 2), (5244928, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 0), (4196352, .ofNat 1)], [(0, .negSucc 176), (2048, .negSucc 84), (4096, .negSucc 21), (2097152, .negSucc 29), (2099200, .negSucc 62), (2101248, .negSucc 18), (2103296, .negSucc 23), (2105344, .negSucc 4), (4198400, .negSucc 25), (4200448, .negSucc 10), (4202496, .negSucc 2), (6297600, .negSucc 2)], [(0, .negSucc 176), (2048, .negSucc 84), (4096, .negSucc 21), (2097152, .negSucc 29), (2099200, .negSucc 62), (2101248, .negSucc 18), (2103296, .negSucc 23), (2105344, .negSucc 4), (4198400, .negSucc 25), (4200448, .negSucc 10), (4202496, .negSucc 2), (6297600, .negSucc 2)]⟩,
  ⟨19, 15, [(0, .ofNat 1), (2048, .ofNat 3), (4096, .ofNat 3), (6144, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 2), (2101248, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1), (2103296, .ofNat 1), (4196352, .negSucc 1), (4198400, .ofNat 1)], [(2101248, .ofNat 4), (4194304, .ofNat 9), (4196352, .ofNat 24), (4198400, .ofNat 2), (6293504, .ofNat 6), (6295552, .ofNat 3)], [(2101248, .ofNat 4), (4194304, .ofNat 9), (4196352, .ofNat 24), (4198400, .ofNat 2), (6293504, .ofNat 6), (6295552, .ofNat 3)]⟩,
  ⟨2, 3, [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 2), (4096, .negSucc 2), (6144, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 2), (2101248, .ofNat 1), (2103296, .ofNat 3), (2105344, .ofNat 1), (4194304, .negSucc 0), (4196352, .ofNat 1), (4198400, .ofNat 6), (4200448, .ofNat 7), (4202496, .ofNat 4), (4204544, .ofNat 1), (6297600, .ofNat 3), (6299648, .ofNat 2), (8390656, .negSucc 0), (8392704, .negSucc 2), (10489856, .negSucc 0)], [(0, .negSucc 11)], [(0, .negSucc 11)]⟩] },
{ i := 16, j := 11, k := 19, p := 12, q := 10, free := none, steps := [
  (5, 11, 12, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (20, 10, 19, ([(1024, .ofNat 1)], [(0, .negSucc 0)], []), [(0, .ofNat 1)]),
  (4, 5, 10, ([(1024, .ofNat 1)], [(0, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (25, 12, 20, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (2, 4, 5, ([(0, .ofNat 1)], [(1024, .ofNat 1), (2098176, .ofNat 1)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (9, 4, 10, ([(1050624, .negSucc 0)], [(1049600, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (17, 20, 25, ([(0, .ofNat 1)], [(1024, .ofNat 1)], [(1048576, .ofNat 1), (1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 12, 25, ([(2098176, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (23, 9, 24, ([(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0)], [(2098176, .negSucc 0)], [(1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (6, 9, 23, ([(2098176, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0), (2101248, .negSucc 0)], [(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)]), [(0, .ofNat 1)]),
  (22, 23, 24, ([(1050624, .ofNat 1)], [(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 0), (4194304, .negSucc 0), (4196352, .negSucc 0)]), [(0, .ofNat 1)]),
  (3, 2, 6, ([(1048576, .ofNat 1), (1050624, .ofNat 2), (3145728, .ofNat 1), (3147776, .ofNat 1)], [(1049600, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0)]), [(0, .ofNat 1), (2048, .ofNat 1), (2099200, .ofNat 1)]),
  (18, 17, 22, ([(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .negSucc 1), (2100224, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)]),
  (14, 17, 18, ([(1048576, .negSucc 0), (1050624, .negSucc 0), (1052672, .negSucc 0), (3145728, .negSucc 0), (3147776, .negSucc 0)], [(1049600, .negSucc 1), (1051648, .negSucc 1), (1053696, .negSucc 0), (3146752, .negSucc 1), (3148800, .negSucc 2), (3150848, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 2), (2101248, .ofNat 1)]), [(0, .ofNat 1)]),
  (13, 14, 16, ([], [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 2), (2101248, .ofNat 1)], [(1049600, .ofNat 2), (1051648, .ofNat 2), (1053696, .ofNat 1), (3146752, .ofNat 2), (3148800, .ofNat 3), (3150848, .ofNat 1)]), [(0, .ofNat 1)]),
  (7, 3, 6, ([(0, .negSucc 0), (2048, .negSucc 2), (4096, .negSucc 2), (6144, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 4), (2101248, .negSucc 3), (2103296, .negSucc 0), (4194304, .negSucc 0), (4196352, .negSucc 1), (4198400, .negSucc 1)], [(2098176, .negSucc 1), (2100224, .negSucc 3), (2102272, .negSucc 1), (4195328, .negSucc 2), (4197376, .negSucc 4), (4199424, .negSucc 2), (6292480, .negSucc 0), (6294528, .negSucc 1), (6296576, .negSucc 0)], [(1048576, .negSucc 0), (1050624, .negSucc 3), (1052672, .negSucc 4), (1054720, .negSucc 1), (3145728, .negSucc 1), (3147776, .negSucc 4), (3149824, .negSucc 5), (3151872, .negSucc 2), (5242880, .negSucc 0), (5244928, .negSucc 1), (5246976, .negSucc 1), (5249024, .negSucc 0)]), [(0, .ofNat 1)])], rest := [
  ⟨13, 7, [(2098176, .ofNat 1), (2100224, .ofNat 1)], [(0, .negSucc 3), (2048, .negSucc 13), (4096, .negSucc 16), (6144, .negSucc 8), (8192, .negSucc 1), (2097152, .negSucc 10), (2099200, .negSucc 32), (2101248, .negSucc 41), (2103296, .negSucc 22), (2105344, .negSucc 4), (4194304, .negSucc 9), (4196352, .negSucc 26), (4198400, .negSucc 32), (4200448, .negSucc 18), (4202496, .negSucc 3), (6291456, .negSucc 2), (6293504, .negSucc 7), (6295552, .negSucc 8), (6297600, .negSucc 4), (6299648, .negSucc 0)], [(0, .negSucc 0)], [(0, .negSucc 0)]⟩] }])
    (by decide +kernel) (by decide +kernel)

end SingleBit
