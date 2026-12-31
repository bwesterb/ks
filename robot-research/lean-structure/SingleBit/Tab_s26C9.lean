import SingleBit.Chain

/-! Made by search/chains.py: 6 graphs with 26 vertices (digits of the graph6 string) and certificates. -/

set_option maxRecDepth 1000000

namespace SingleBit

def s26C9 : List ℕ := [
0x2b22882700281082004101200820024000c0022000180121000030240080000601220002000c00210a0,
0x2b22882700281082004101200820024000c0022000180121000030011080000601108002000c09000a0,
0x2b22882700281082004101200820004000c090400228004400009008008008160100080090040020460,
0x2b22882700281082004101200820004000c090400028008400009008800004060100480090280040c40,
0x2b22882700281082004101200820004000c090400028008400009002c000040601004002002c0040c40,
0x2b22882700281082004101200820004000c020400228004400009024008008160100800090040020460]

theorem s26C9_no : ListedSigns.Part 26 55 s26C9 :=
  part_chain (by decide) (by decide) (cs := [
{ i := 4, j := 9, k := 10, p := 21, q := 19, free := none, steps := [
  (6, 9, 21, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 10, 19, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (7, 6, 13, ([(0, .ofNat 1)], [(1024, .ofNat 1)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (20, 19, 21, ([(1049600, .ofNat 1)], [(1048576, .negSucc 0)], [(1024, .negSucc 0)]), [(0, .ofNat 1)]),
  (3, 6, 7, ([(1024, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (2, 3, 4, ([], [(1049600, .ofNat 1)], [(0, .ofNat 1), (2097152, .ofNat 1)]), [(0, .ofNat 1)]),
  (5, 2, 4, ([], [(0, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (14, 7, 13, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (18, 19, 20, ([(2048, .negSucc 0)], [(1024, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (22, 20, 21, ([(2097152, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (16, 14, 18, ([(1024, .negSucc 0), (2098176, .ofNat 1)], [(2048, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1), (2048, .ofNat 1)]),
  (17, 16, 18, ([(1050624, .ofNat 2), (1052672, .ofNat 1), (3145728, .ofNat 1), (3147776, .ofNat 1)], [(1049600, .negSucc 0), (3146752, .ofNat 1), (3148800, .ofNat 1)], [(2048, .negSucc 0), (4096, .negSucc 0)]), [(0, .ofNat 1)]),
  (12, 5, 17, ([(2048, .negSucc 0), (4096, .negSucc 0), (2099200, .negSucc 1), (2101248, .negSucc 0), (4196352, .ofNat 1), (4198400, .ofNat 1)], [(2100224, .negSucc 1), (2102272, .negSucc 0), (4195328, .negSucc 0), (4197376, .negSucc 0)], [(1050624, .negSucc 1), (1052672, .negSucc 0), (3145728, .negSucc 0), (3147776, .negSucc 2), (3149824, .negSucc 0), (5242880, .negSucc 0), (5244928, .negSucc 0)]), [(0, .ofNat 1)]),
  (25, 17, 22, ([(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .ofNat 1)], [(2097152, .negSucc 0)], [(1049600, .negSucc 1), (1051648, .negSucc 0)]), [(2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)])], rest := [
  ⟨12, 25, [(1024, .ofNat 1)], [(2048, .ofNat 1), (4096, .ofNat 2), (6144, .ofNat 1), (2099200, .ofNat 5), (2101248, .ofNat 6), (2103296, .ofNat 2), (4194304, .ofNat 2), (4196352, .ofNat 6), (4198400, .ofNat 3), (6291456, .ofNat 3), (6293504, .ofNat 5), (6295552, .ofNat 2)], [(0, .ofNat 1)], [(0, .ofNat 1)]⟩] },
{ i := 11, j := 15, k := 21, p := 16, q := 20, free := none, steps := [
  (14, 15, 16, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (22, 20, 21, ([(1024, .ofNat 1)], [(0, .negSucc 0)], []), [(0, .ofNat 1)]),
  (18, 16, 20, ([(1049600, .negSucc 0)], [(1048576, .ofNat 1)], [(1024, .ofNat 1)]), [(0, .ofNat 1)]),
  (17, 16, 18, ([(2097152, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (12, 11, 17, ([], [(1048576, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)]), [(0, .ofNat 1)]),
  (19, 18, 20, ([(2048, .negSucc 0)], [(1024, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 14, 19, ([(1024, .ofNat 1)], [(2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (7, 13, 14, ([(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0)], [(1024, .ofNat 1), (2098176, .ofNat 1)], [(1050624, .negSucc 0), (3145728, .negSucc 0), (3147776, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 12, 17, ([(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 1), (4196352, .negSucc 0)], [(2098176, .ofNat 1), (4195328, .ofNat 1)], [(3145728, .negSucc 0)]), [(0, .ofNat 1)]),
  (24, 22, 23, ([(3145728, .ofNat 1)], [(3146752, .ofNat 1)], [(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0)]), [(0, .ofNat 1)]),
  (25, 22, 24, ([(2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)], [(3072, .ofNat 1), (2098176, .ofNat 1), (2100224, .ofNat 1)], [(3145728, .ofNat 1), (3147776, .ofNat 1)]), [(0, .ofNat 1)]),
  (10, 13, 19, ([(1050624, .negSucc 1), (1052672, .negSucc 0), (3145728, .negSucc 0), (3147776, .negSucc 1), (3149824, .negSucc 0)], [(1049600, .ofNat 1)], [(2048, .ofNat 1), (4096, .ofNat 1), (2099200, .ofNat 1), (2101248, .ofNat 1)]), [(0, .ofNat 1)]),
  (6, 7, 25, ([(1052672, .ofNat 1), (3145728, .ofNat 1), (3147776, .ofNat 3), (3149824, .ofNat 2), (5242880, .ofNat 2), (5244928, .ofNat 3), (5246976, .ofNat 1)], [(1051648, .negSucc 0), (3146752, .negSucc 0), (3148800, .negSucc 0)], [(2048, .negSucc 0), (4096, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 3), (2101248, .negSucc 1), (4194304, .negSucc 1), (4196352, .negSucc 2), (4198400, .negSucc 0)]), [(1024, .ofNat 1)]),
  (9, 10, 25, ([(5120, .negSucc 0), (2100224, .negSucc 0), (2102272, .negSucc 1), (4195328, .ofNat 1), (4197376, .negSucc 0), (4199424, .negSucc 0)], [(4096, .ofNat 1), (2099200, .ofNat 1), (2101248, .ofNat 2), (4196352, .ofNat 3), (4198400, .ofNat 2), (6291456, .ofNat 1), (6293504, .ofNat 2), (6295552, .ofNat 1)], [(1051648, .negSucc 0), (1053696, .negSucc 0), (3146752, .negSucc 0), (3148800, .negSucc 2), (3150848, .negSucc 1), (5243904, .negSucc 0), (5245952, .negSucc 1), (5248000, .negSucc 0)]), [(0, .ofNat 1), (2048, .ofNat 1)])], rest := [
  ⟨6, 9, [(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)], [(4096, .ofNat 1), (2099200, .ofNat 2), (2101248, .ofNat 3), (4194304, .ofNat 1), (4196352, .ofNat 5), (4198400, .ofNat 2), (6291456, .ofNat 3), (6293504, .ofNat 2)], [(0, .ofNat 1)], [(0, .ofNat 1)]⟩] },
{ i := 17, j := 6, k := 9, p := 3, q := 10, free := none, steps := [
  (4, 9, 10, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (7, 3, 6, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (2, 3, 4, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (13, 7, 10, ([(1024, .negSucc 0)], [(0, .ofNat 1)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (5, 2, 4, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (14, 7, 13, ([(0, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (15, 14, 17, ([], [(1048576, .negSucc 0)], [(1024, .ofNat 1), (2098176, .ofNat 1)]), [(0, .ofNat 1)]),
  (18, 15, 17, ([], [(1024, .ofNat 1), (2098176, .ofNat 1)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 10, 13, ([(1050624, .negSucc 0)], [(1049600, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (11, 5, 18, ([(1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)], [(1048576, .ofNat 1)], [(1024, .negSucc 0), (2098176, .negSucc 0)]), [(0, .ofNat 1)]),
  (16, 14, 15, ([(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 1), (4196352, .negSucc 0)], [(1024, .ofNat 1), (2098176, .ofNat 1)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (12, 5, 11, ([(2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 2)], [(1024, .negSucc 0), (2098176, .negSucc 0), (2100224, .negSucc 0), (2102272, .negSucc 0), (4195328, .negSucc 0), (4197376, .negSucc 1), (4199424, .negSucc 0)], [(1048576, .negSucc 0), (1052672, .ofNat 1), (3147776, .ofNat 1), (3149824, .ofNat 1)]), [(0, .ofNat 1)]),
  (25, 12, 24, ([(1024, .negSucc 0), (2100224, .negSucc 1), (2102272, .negSucc 0), (4195328, .negSucc 0), (4197376, .negSucc 2), (4199424, .negSucc 0)], [(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0), (2101248, .negSucc 0), (4198400, .negSucc 0)], [(3146752, .ofNat 1), (3150848, .negSucc 0), (5245952, .negSucc 0), (5248000, .negSucc 0)]), [(0, .ofNat 1), (2048, .ofNat 1)]),
  (19, 12, 16, ([(4096, .negSucc 0), (2099200, .negSucc 1), (2101248, .negSucc 2), (4194304, .negSucc 0), (4196352, .negSucc 2), (4198400, .negSucc 1)], [(5120, .negSucc 0), (2100224, .negSucc 1), (2102272, .negSucc 2), (4197376, .negSucc 2), (4199424, .negSucc 2), (6294528, .negSucc 0), (6296576, .negSucc 0)], [(1052672, .negSucc 0), (1054720, .negSucc 0), (3147776, .negSucc 2), (3149824, .negSucc 4), (3151872, .negSucc 2), (5242880, .negSucc 0), (5244928, .negSucc 4), (5246976, .negSucc 5), (5249024, .negSucc 2), (7342080, .negSucc 0), (7344128, .negSucc 1), (7346176, .negSucc 0)]), [(1049600, .ofNat 1)])], rest := [
  ⟨25, 19, [(1024, .ofNat 1), (3072, .ofNat 1)], [(4096, .ofNat 1), (2099200, .ofNat 2), (2101248, .ofNat 4), (2103296, .ofNat 2), (4194304, .ofNat 1), (4196352, .ofNat 4), (4198400, .ofNat 10), (4200448, .ofNat 8), (4202496, .ofNat 1), (6293504, .ofNat 4), (6295552, .ofNat 14), (6297600, .ofNat 14), (6299648, .ofNat 4), (8390656, .ofNat 2), (8392704, .ofNat 10), (8394752, .ofNat 14), (8396800, .ofNat 6), (10489856, .ofNat 4), (10491904, .ofNat 8), (10493952, .ofNat 4), (12587008, .ofNat 1), (12589056, .ofNat 2), (12591104, .ofNat 1)], [(0, .ofNat 1)], [(0, .ofNat 1)]⟩] },
{ i := 3, j := 6, k := 7, p := 17, q := 14, free := none, steps := [
  (9, 6, 17, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 7, 14, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (10, 9, 13, ([(0, .ofNat 1)], [(1024, .ofNat 1)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (15, 14, 17, ([(1049600, .ofNat 1)], [(1048576, .negSucc 0)], [(1024, .negSucc 0)]), [(0, .ofNat 1)]),
  (4, 9, 10, ([(1024, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (2, 3, 4, ([], [(1049600, .negSucc 0)], [(0, .negSucc 0), (2097152, .negSucc 0)]), [(0, .ofNat 1)]),
  (1, 2, 3, ([], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (16, 14, 15, ([(2048, .negSucc 0)], [(1024, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (18, 15, 17, ([(2097152, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 10, 13, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (5, 2, 4, ([(0, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 0), (4194304, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (20, 16, 24, ([(1024, .ofNat 1), (2098176, .negSucc 0)], [(2048, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1), (2048, .ofNat 1)]),
  (19, 16, 20, ([(1050624, .ofNat 2), (1052672, .ofNat 1), (3145728, .ofNat 1), (3147776, .ofNat 1)], [(1049600, .negSucc 0), (3146752, .ofNat 1), (3148800, .ofNat 1)], [(2048, .negSucc 0), (4096, .negSucc 0)]), [(0, .ofNat 1)]),
  (22, 20, 24, ([(2048, .ofNat 1), (4096, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 2)], [(1024, .negSucc 0), (3072, .negSucc 0), (2100224, .ofNat 1)], [(3145728, .ofNat 1), (3147776, .ofNat 1)]), [(0, .ofNat 1)]),
  (25, 18, 19, ([(1024, .ofNat 1), (3072, .ofNat 1), (2098176, .negSucc 0)], [(2097152, .ofNat 1)], [(1049600, .ofNat 2), (1051648, .ofNat 1)]), [(2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)]),
  (23, 18, 25, ([(1050624, .negSucc 1), (1052672, .negSucc 0), (3145728, .negSucc 0), (3147776, .negSucc 1), (3149824, .negSucc 0)], [(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)], [(2048, .ofNat 1), (4096, .ofNat 1), (2101248, .ofNat 1), (4194304, .negSucc 0), (4196352, .negSucc 0)]), [(0, .ofNat 1)]),
  (8, 1, 23, ([(2048, .negSucc 0), (4096, .negSucc 0), (2099200, .negSucc 1), (2101248, .negSucc 2), (4194304, .ofNat 1), (4198400, .negSucc 1), (6291456, .ofNat 1), (6293504, .ofNat 1)], [(2100224, .negSucc 1), (2102272, .negSucc 0), (4195328, .negSucc 0), (4197376, .negSucc 1), (4199424, .negSucc 0)], [(1050624, .negSucc 1), (1052672, .negSucc 0), (3145728, .negSucc 0), (3147776, .negSucc 3), (3149824, .negSucc 1), (5242880, .negSucc 0), (5244928, .negSucc 1), (5246976, .negSucc 0)]), [(0, .ofNat 1)]),
  (11, 5, 25, ([(1050624, .negSucc 1), (1052672, .negSucc 0), (3147776, .negSucc 2), (3149824, .negSucc 0)], [(1049600, .ofNat 2), (1051648, .ofNat 2), (1053696, .ofNat 1), (3146752, .ofNat 4), (3148800, .ofNat 3), (3150848, .ofNat 1), (5243904, .ofNat 2), (5245952, .ofNat 1)], [(2048, .ofNat 1), (4096, .ofNat 1), (2097152, .negSucc 0), (2101248, .ofNat 1), (4194304, .negSucc 1), (4196352, .negSucc 1), (6291456, .negSucc 0)]), [(0, .ofNat 1)]),
  (12, 5, 22, ([(1051648, .ofNat 1), (3146752, .negSucc 0), (3148800, .negSucc 0)], [(1052672, .ofNat 1), (3145728, .ofNat 1), (3147776, .ofNat 1), (5242880, .ofNat 1), (5244928, .ofNat 1)], [(1024, .ofNat 1), (3072, .ofNat 1), (2098176, .ofNat 2), (2100224, .ofNat 2), (4197376, .negSucc 0)]), [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)]),
  (21, 12, 22, ([(2048, .ofNat 1), (4096, .ofNat 1), (2099200, .ofNat 1), (2101248, .ofNat 1), (4196352, .negSucc 0), (4198400, .negSucc 1), (6291456, .ofNat 1), (6293504, .ofNat 2), (6295552, .ofNat 1)], [(3072, .ofNat 1), (5120, .ofNat 1), (2098176, .ofNat 1), (2100224, .ofNat 3), (2102272, .ofNat 2), (4195328, .ofNat 1), (4197376, .ofNat 1), (4199424, .negSucc 0)], [(1052672, .negSucc 0), (1054720, .negSucc 0), (5242880, .negSucc 0), (5244928, .negSucc 2), (5246976, .negSucc 1)]), [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)])], rest := [
  ⟨11, 12, [(1024, .ofNat 1), (3072, .ofNat 1), (2098176, .ofNat 2), (2100224, .ofNat 1), (4195328, .ofNat 1)], [(2048, .ofNat 1), (4096, .ofNat 1), (2097152, .negSucc 0), (2101248, .ofNat 2), (2103296, .ofNat 1), (4198400, .ofNat 1), (6291456, .ofNat 2), (6293504, .ofNat 4), (6295552, .ofNat 1)], [(4198400, .ofNat 84)], [(4198400, .ofNat 84)]⟩,
  ⟨19, 11, [(2048, .ofNat 1)], [(2048, .negSucc 0), (4096, .negSucc 1), (6144, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 4), (2101248, .negSucc 5), (2103296, .negSucc 1), (4194304, .negSucc 1), (4196352, .negSucc 3), (4198400, .negSucc 1), (6293504, .ofNat 3), (6295552, .ofNat 3), (6297600, .ofNat 1), (8388608, .ofNat 2), (8390656, .ofNat 3), (8392704, .ofNat 1)], [(0, .negSucc 27), (2048, .negSucc 53), (4096, .negSucc 83), (2099200, .negSucc 6), (2101248, .negSucc 83)], [(0, .negSucc 27), (2048, .negSucc 53), (4096, .negSucc 83), (2099200, .negSucc 6), (2101248, .negSucc 83)]⟩,
  ⟨8, 21, [(0, .ofNat 1)], [(4096, .negSucc 0), (6144, .negSucc 1), (8192, .negSucc 0), (2101248, .negSucc 2), (2103296, .negSucc 6), (2105344, .negSucc 3), (4196352, .ofNat 1), (4198400, .negSucc 1), (4200448, .negSucc 8), (4202496, .negSucc 6), (4204544, .negSucc 0), (6293504, .ofNat 2), (6295552, .ofNat 3), (6297600, .ofNat 1), (6299648, .ofNat 2), (8388608, .ofNat 1), (8390656, .ofNat 4), (8392704, .ofNat 6), (8394752, .ofNat 7), (8396800, .ofNat 6), (8398848, .ofNat 1), (10485760, .ofNat 2), (10487808, .ofNat 6), (10489856, .ofNat 5), (10491904, .ofNat 1), (12582912, .ofNat 1), (12584960, .ofNat 3), (12587008, .ofNat 3), (12589056, .ofNat 1)], [(0, .ofNat 110)], [(0, .ofNat 110)]⟩] },
{ i := 17, j := 6, k := 9, p := 3, q := 10, free := none, steps := [
  (4, 9, 10, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (7, 3, 6, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (2, 3, 4, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (13, 7, 10, ([(1024, .negSucc 0)], [(0, .ofNat 1)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (5, 2, 4, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (14, 7, 13, ([(0, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (15, 14, 17, ([], [(1048576, .negSucc 0)], [(1024, .ofNat 1), (2098176, .ofNat 1)]), [(0, .ofNat 1)]),
  (18, 15, 17, ([], [(1024, .ofNat 1), (2098176, .ofNat 1)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (21, 10, 13, ([(1050624, .negSucc 0)], [(1049600, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (16, 14, 15, ([(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 1), (4196352, .negSucc 0)], [(1024, .ofNat 1), (2098176, .ofNat 1)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (12, 5, 21, ([(1024, .negSucc 0), (2098176, .ofNat 1)], [(0, .ofNat 1), (2099200, .ofNat 1)], [(1049600, .negSucc 0)]), [(0, .ofNat 1), (2048, .ofNat 1)]),
  (11, 5, 12, ([(1048576, .ofNat 1), (1050624, .ofNat 2), (3147776, .ofNat 1), (3149824, .ofNat 1)], [(1051648, .ofNat 1), (3146752, .negSucc 0), (3148800, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (22, 12, 21, ([(0, .ofNat 1), (2048, .ofNat 1), (2099200, .ofNat 2), (2101248, .ofNat 1)], [(1024, .ofNat 1), (3072, .ofNat 1), (2098176, .negSucc 0)], [(3147776, .ofNat 1), (3149824, .ofNat 1)]), [(0, .ofNat 1)]),
  (25, 11, 18, ([(1024, .ofNat 1), (3072, .ofNat 1), (2098176, .ofNat 1), (2100224, .ofNat 2), (4195328, .negSucc 0), (4197376, .negSucc 0)], [(2097152, .negSucc 0), (2099200, .negSucc 1), (4196352, .negSucc 0), (4198400, .negSucc 0)], [(1049600, .ofNat 1), (1051648, .ofNat 2), (3146752, .ofNat 1), (3148800, .ofNat 3), (3150848, .ofNat 1), (5245952, .ofNat 1), (5248000, .ofNat 1)]), [(0, .ofNat 1)]),
  (23, 18, 25, ([(1050624, .ofNat 1), (1052672, .ofNat 2), (3145728, .ofNat 1), (3147776, .ofNat 4), (3149824, .ofNat 5), (3151872, .ofNat 1), (5244928, .ofNat 2), (5246976, .ofNat 5), (5249024, .ofNat 2), (7344128, .ofNat 1), (7346176, .ofNat 1)], [(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 2), (5243904, .negSucc 0), (5245952, .negSucc 0)], [(2048, .negSucc 0), (4096, .negSucc 0), (2099200, .negSucc 1), (2101248, .negSucc 2), (4198400, .negSucc 0), (6293504, .ofNat 1), (6295552, .ofNat 1)]), [(0, .ofNat 1)]),
  (20, 16, 22, ([(1049600, .negSucc 0), (3146752, .ofNat 1), (3148800, .ofNat 1)], [(1048576, .ofNat 1), (3147776, .ofNat 1), (3149824, .ofNat 1), (5244928, .ofNat 1), (5246976, .ofNat 1)], [(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .negSucc 1), (2100224, .negSucc 1), (4195328, .ofNat 1)]), [(0, .ofNat 1), (2048, .ofNat 1), (2099200, .ofNat 1)]),
  (24, 20, 22, ([(2048, .ofNat 1), (4096, .ofNat 1), (2099200, .ofNat 1), (2101248, .ofNat 1), (4196352, .negSucc 1), (4198400, .negSucc 0), (6293504, .ofNat 1), (6295552, .ofNat 2), (6297600, .ofNat 1)], [(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .negSucc 1), (2100224, .negSucc 2), (2102272, .negSucc 0), (4195328, .ofNat 1), (4197376, .negSucc 0), (4199424, .negSucc 0)], [(1048576, .negSucc 0), (1050624, .negSucc 0), (5244928, .negSucc 1), (5246976, .negSucc 2), (5249024, .negSucc 0)]), [(0, .ofNat 1), (2048, .ofNat 1), (2099200, .ofNat 1)])], rest := [
  ⟨23, 24, [(1050624, .ofNat 1)], [(2048, .ofNat 1), (4096, .ofNat 3), (6144, .ofNat 2), (2099200, .ofNat 3), (2101248, .ofNat 9), (2103296, .ofNat 7), (2105344, .ofNat 1), (4194304, .ofNat 1), (4196352, .ofNat 3), (4198400, .ofNat 9), (4200448, .ofNat 12), (4202496, .ofNat 4), (6293504, .ofNat 2), (6295552, .ofNat 10), (6297600, .ofNat 17), (6299648, .ofNat 7), (8390656, .ofNat 2), (8392704, .ofNat 7), (8394752, .ofNat 12), (8396800, .ofNat 7), (8398848, .ofNat 1), (10489856, .ofNat 2), (10491904, .ofNat 7), (10493952, .ofNat 7), (10496000, .ofNat 2), (12587008, .ofNat 1), (12589056, .ofNat 3), (12591104, .ofNat 3), (12593152, .ofNat 1)], [(0, .ofNat 1)], [(0, .ofNat 1)]⟩] },
{ i := 5, j := 11, k := 12, p := 18, q := 25, free := none, steps := [
  (19, 12, 25, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (22, 11, 18, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (20, 19, 22, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (16, 19, 20, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1)]), [(0, .ofNat 1)]),
  (21, 20, 22, ([(1024, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (15, 16, 18, ([(2098176, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (17, 15, 18, ([(1048576, .ofNat 1), (1050624, .ofNat 1), (3145728, .ofNat 1)], [(1049600, .ofNat 1), (3146752, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 17, 25, ([(1024, .ofNat 1), (3072, .ofNat 1), (2098176, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0)], [(1051648, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 23, 25, ([(1052672, .negSucc 0)], [(1051648, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 1)]), [(0, .ofNat 1)]),
  (14, 15, 16, ([(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 2)], [(2100224, .ofNat 1)], [(1048576, .ofNat 1), (1050624, .ofNat 1), (3145728, .ofNat 1), (3147776, .ofNat 1)]), [(0, .ofNat 1)]),
  (13, 14, 24, ([(2102272, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 2), (4096, .negSucc 2), (6144, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 4), (2101248, .negSucc 3), (4194304, .negSucc 0), (4196352, .negSucc 1), (4198400, .negSucc 0)], [(1051648, .ofNat 1), (1053696, .ofNat 1), (3148800, .ofNat 1), (3150848, .ofNat 1)]), [(0, .ofNat 1), (2048, .ofNat 1)]),
  (10, 13, 24, ([(0, .negSucc 0), (2048, .negSucc 3), (4096, .negSucc 5), (6144, .negSucc 3), (8192, .negSucc 0), (2097152, .negSucc 2), (2099200, .negSucc 9), (2101248, .negSucc 11), (2103296, .negSucc 5), (4194304, .negSucc 2), (4196352, .negSucc 7), (4198400, .negSucc 6), (4200448, .negSucc 1), (6291456, .negSucc 0), (6293504, .negSucc 1), (6295552, .negSucc 0)], [(2102272, .negSucc 0), (2104320, .negSucc 1), (4199424, .negSucc 0), (4201472, .negSucc 0)], [(1052672, .negSucc 0), (1054720, .negSucc 1), (1056768, .negSucc 0), (3149824, .negSucc 1), (3151872, .negSucc 2), (5246976, .negSucc 0), (5249024, .negSucc 0)]), [(0, .ofNat 1), (2048, .ofNat 1)]),
  (4, 5, 10, ([], [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 2), (2099200, .ofNat 3), (4194304, .ofNat 1), (4196352, .ofNat 1)], [(1049600, .negSucc 0), (1051648, .negSucc 1), (3146752, .negSucc 0), (3148800, .negSucc 0)]), [(1052672, .ofNat 1)]),
  (9, 4, 21, ([(1052672, .ofNat 1)], [(1049600, .negSucc 0), (1051648, .negSucc 1), (3146752, .negSucc 0), (3148800, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 2), (4194304, .negSucc 0), (4196352, .negSucc 0)]), [(1024, .ofNat 1)])], rest := [
  ⟨10, 9, [(3149824, .ofNat 1), (3151872, .ofNat 1), (5246976, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 4), (4096, .ofNat 4), (2097152, .ofNat 2), (2099200, .ofNat 6), (2101248, .ofNat 4), (4194304, .ofNat 1), (4196352, .ofNat 2), (4198400, .ofNat 1)], [(0, .ofNat 1)], [(0, .ofNat 1)]⟩] }])
    (by decide +kernel) (by decide +kernel)

end SingleBit
