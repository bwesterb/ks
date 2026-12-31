import SingleBit.Chain

/-! Made by search/chains.py: 6 graphs with 26 vertices (digits of the graph6 string) and certificates. -/

set_option maxRecDepth 1000000

namespace SingleBit

def s26C2 : List ℕ := [
0x2b22882700281082804100a00120014000c000200018004801104000048042100000640900100000560,
0x2b22882700281082804100a00120004000c0444000280044000090240080000601080400008c0020c20,
0x2b22882700281082804100a00120004000c0444000280044000090084080001604800000204400008e0,
0x2b22882700281082804100a00120004000c0024000280004000090240200001a0108100021240440480,
0x2b22882700281082804100a00120004000c0024000280004000090110200001a0480100021240210480,
0x2b22882700281082804100a00120004000c0024000280004000090084200001a0480100021240440480]

theorem s26C2_no : ListedSigns.Part 26 55 s26C2 :=
  part_chain (by decide) (by decide) (cs := [
{ i := 16, j := 17, k := 18, p := 20, q := 22, free := none, steps := [
  (21, 17, 20, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 18, 22, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (25, 21, 23, ([(0, .ofNat 1)], [(1024, .ofNat 1)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (19, 23, 25, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (15, 16, 19, ([], [(0, .ofNat 1), (2048, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (14, 15, 16, ([], [(1049600, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 14, 22, ([(1024, .ofNat 1), (3072, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (24, 21, 25, ([(1024, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (12, 15, 19, ([(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2099200, .negSucc 0)], [(2098176, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (11, 12, 20, ([(2097152, .ofNat 1)], [(1024, .ofNat 1), (3072, .ofNat 1), (2098176, .ofNat 1)], [(1048576, .negSucc 0)]), [(1049600, .ofNat 1)]),
  (7, 11, 20, ([(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 1)], [(1048576, .negSucc 0), (3145728, .negSucc 0)], [(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 13, 14, ([(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2099200, .ofNat 1)], [(1024, .ofNat 1), (3072, .ofNat 2), (5120, .ofNat 1)], [(1050624, .ofNat 1), (1052672, .ofNat 1)]), [(0, .ofNat 1)]),
  (6, 7, 24, ([(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1)], [(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .negSucc 0)], [(1050624, .negSucc 0), (3145728, .negSucc 0)]), [(1024, .ofNat 1), (2098176, .ofNat 1)]),
  (9, 6, 24, ([(1050624, .negSucc 1), (1052672, .negSucc 0), (3145728, .negSucc 0), (3147776, .negSucc 1), (5242880, .negSucc 0)], [(1049600, .ofNat 1), (3146752, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 3), (2099200, .ofNat 2), (4194304, .ofNat 2)]), [(0, .ofNat 1)])], rest := [
  ⟨10, 9, [(3145728, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 0), (2101248, .negSucc 0), (4196352, .negSucc 0)], [(0, .negSucc 0)], [(0, .negSucc 0)]⟩] },
{ i := 12, j := 19, k := 25, p := 16, q := 24, free := none, steps := [
  (18, 24, 25, ([(1024, .ofNat 1)], [(0, .negSucc 0)], []), [(0, .ofNat 1)]),
  (20, 16, 19, ([(1048576, .negSucc 0)], [], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (15, 16, 18, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (22, 20, 24, ([(1024, .negSucc 0)], [(0, .ofNat 1)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (14, 15, 16, ([(2098176, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (17, 15, 18, ([(0, .negSucc 0)], [(1024, .negSucc 0)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (11, 12, 17, ([], [(1048576, .ofNat 1), (1050624, .ofNat 1)], [(1024, .negSucc 0)]), [(0, .ofNat 1)]),
  (5, 11, 12, ([], [(1024, .negSucc 0)], [(1048576, .negSucc 0), (1050624, .negSucc 0)]), [(0, .ofNat 1)]),
  (21, 20, 22, ([(0, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 22, 24, ([(1050624, .ofNat 1)], [(1049600, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 14, 23, ([(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)], [(2098176, .ofNat 1)], [(1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (10, 13, 14, ([(1050624, .ofNat 1)], [(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 0), (4194304, .negSucc 0), (4196352, .negSucc 0)]), [(0, .ofNat 1)]),
  (4, 5, 10, ([(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 3), (2099200, .ofNat 3), (2101248, .ofNat 1), (4194304, .ofNat 2), (4196352, .ofNat 3), (4198400, .ofNat 1)], [(2098176, .negSucc 0), (2100224, .negSucc 0)], [(1050624, .ofNat 1)]), [(1024, .ofNat 1)]),
  (9, 4, 21, ([(1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 2)], [(1048576, .ofNat 1), (3145728, .ofNat 3), (3147776, .ofNat 3), (3149824, .ofNat 1), (5242880, .ofNat 2), (5244928, .ofNat 3), (5246976, .ofNat 1)], [(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .negSucc 4), (2100224, .negSucc 4), (2102272, .negSucc 0), (4195328, .negSucc 4), (4197376, .negSucc 5), (4199424, .negSucc 1), (6292480, .negSucc 1), (6294528, .negSucc 2), (6296576, .negSucc 0)]), [(0, .ofNat 1)])], rest := [
  ⟨10, 9, [(1024, .ofNat 1), (2098176, .ofNat 2), (4195328, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 6), (2099200, .ofNat 10), (2101248, .ofNat 6), (2103296, .ofNat 1), (4194304, .ofNat 7), (4196352, .ofNat 14), (4198400, .ofNat 9), (4200448, .ofNat 2), (6291456, .ofNat 2), (6293504, .ofNat 5), (6295552, .ofNat 4), (6297600, .ofNat 1)], [(0, .ofNat 1)], [(0, .ofNat 1)]⟩] },
{ i := 14, j := 15, k := 16, p := 17, q := 19, free := none, steps := [
  (18, 15, 17, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (20, 16, 19, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (22, 18, 20, ([(0, .ofNat 1)], [(1024, .ofNat 1)], [(1048576, .ofNat 1)]), [(0, .ofNat 1)]),
  (21, 20, 22, ([(1048576, .ofNat 1)], [(1049600, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 14, 21, ([], [(0, .ofNat 1), (2048, .ofNat 1)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (10, 13, 14, ([], [(1049600, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (25, 18, 22, ([(1024, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 19, 25, ([(1050624, .ofNat 1)], [(1049600, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0)]), [(0, .ofNat 1)]),
  (12, 19, 24, ([(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)], [(1049600, .negSucc 0), (1051648, .negSucc 0)]), [(0, .ofNat 1)]),
  (11, 12, 17, ([(1048576, .ofNat 1), (1050624, .ofNat 1), (3145728, .ofNat 1)], [(3146752, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 0)]), [(0, .ofNat 1)]),
  (7, 11, 17, ([(4195328, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 0), (4194304, .negSucc 0)], [(3146752, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 24, 25, ([(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 1), (4194304, .negSucc 0)], [(1024, .negSucc 0), (3072, .negSucc 0), (2098176, .negSucc 0), (2100224, .negSucc 0)], [(3147776, .negSucc 0)]), [(0, .ofNat 1)]),
  (9, 10, 23, ([(1024, .negSucc 0), (3072, .negSucc 1), (5120, .negSucc 0), (2098176, .negSucc 0), (2100224, .negSucc 1), (2102272, .negSucc 0), (4197376, .negSucc 0)], [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2097152, .ofNat 2), (2099200, .ofNat 4), (2101248, .ofNat 2), (4194304, .ofNat 1), (4196352, .ofNat 1)], [(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 2), (3148800, .ofNat 2), (5243904, .ofNat 1)]), [(0, .ofNat 1)]),
  (6, 7, 23, ([(5244928, .ofNat 1)], [(3146752, .ofNat 1), (3148800, .ofNat 1), (5243904, .ofNat 1), (5245952, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2097152, .negSucc 2), (2099200, .negSucc 4), (2101248, .negSucc 1), (4194304, .negSucc 2), (4196352, .negSucc 3), (4198400, .negSucc 0), (6291456, .negSucc 0)]), [(0, .ofNat 1), (2097152, .ofNat 1)])], rest := [
  ⟨9, 6, [(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 2), (3148800, .ofNat 1), (5243904, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 1), (4096, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 3), (2101248, .negSucc 1), (4194304, .negSucc 1), (4196352, .negSucc 2), (4198400, .negSucc 0), (6291456, .negSucc 0)], [(0, .negSucc 0)], [(0, .negSucc 0)]⟩] },
{ i := 14, j := 15, k := 16, p := 17, q := 19, free := none, steps := [
  (18, 15, 17, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (20, 16, 19, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (22, 18, 19, ([(1024, .ofNat 1)], [(0, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 17, 20, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (12, 17, 24, ([(2098176, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (21, 18, 22, ([(0, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 20, 24, ([(0, .ofNat 1)], [(1024, .ofNat 1)], [(1048576, .ofNat 1), (1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (13, 14, 23, ([], [(1048576, .negSucc 0), (1050624, .negSucc 0)], [(1024, .ofNat 1)]), [(0, .ofNat 1)]),
  (10, 13, 14, ([], [(1024, .ofNat 1)], [(1048576, .ofNat 1), (1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (25, 19, 22, ([(1050624, .ofNat 1)], [(1049600, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (9, 10, 21, ([(1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)], [(1048576, .negSucc 0), (1050624, .negSucc 0)], [(1024, .ofNat 1)]), [(0, .ofNat 1)]),
  (11, 12, 25, ([(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)], [(2098176, .ofNat 1)], [(1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (4, 9, 10, ([(2048, .negSucc 0), (2097152, .negSucc 0), (2099200, .negSucc 1), (2101248, .negSucc 0)], [(2100224, .negSucc 0), (2102272, .negSucc 0), (4195328, .negSucc 0), (4197376, .negSucc 1), (4199424, .negSucc 0)], [(1052672, .ofNat 1), (3147776, .ofNat 1), (3149824, .ofNat 1)]), [(0, .ofNat 1)]),
  (5, 11, 12, ([(1050624, .ofNat 1)], [(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 0), (4194304, .negSucc 0), (4196352, .negSucc 0)]), [(0, .ofNat 1)])], rest := [
  ⟨4, 5, [(1050624, .ofNat 1)], [(2048, .negSucc 1), (4096, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 6), (2101248, .negSucc 4), (2103296, .negSucc 0), (4194304, .negSucc 2), (4196352, .negSucc 7), (4198400, .negSucc 6), (4200448, .negSucc 1), (6291456, .negSucc 1), (6293504, .negSucc 4), (6295552, .negSucc 3), (6297600, .negSucc 0)], [(0, .negSucc 0)], [(0, .negSucc 0)]⟩] },
{ i := 14, j := 15, k := 16, p := 17, q := 19, free := none, steps := [
  (18, 15, 17, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (20, 16, 19, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (22, 18, 19, ([(1024, .ofNat 1)], [(0, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 17, 20, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (12, 17, 24, ([(2098176, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (21, 18, 22, ([(0, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 20, 24, ([(0, .ofNat 1)], [(1024, .ofNat 1)], [(1048576, .ofNat 1), (1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (25, 19, 22, ([(1050624, .ofNat 1)], [(1049600, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 14, 25, ([], [(0, .ofNat 1), (2048, .ofNat 1)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 13, 14, ([], [(1049600, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (9, 10, 23, ([(1024, .ofNat 1), (3072, .ofNat 1), (2098176, .negSucc 0), (2100224, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (11, 12, 21, ([(1048576, .ofNat 1), (1050624, .negSucc 0)], [(1049600, .ofNat 1)], [(0, .negSucc 0), (2099200, .negSucc 0)]), [(0, .ofNat 1), (2097152, .ofNat 1)]),
  (7, 11, 21, ([(1024, .negSucc 0), (2098176, .negSucc 1), (2100224, .negSucc 0), (4197376, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1)], [(1051648, .ofNat 1), (3146752, .negSucc 0), (3148800, .ofNat 1)]), [(0, .ofNat 1)]),
  (6, 9, 23, ([(1048576, .negSucc 0), (1050624, .negSucc 2), (1052672, .negSucc 0)], [(1051648, .negSucc 1), (1053696, .negSucc 0), (3146752, .ofNat 1), (3148800, .ofNat 2), (3150848, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 1), (2099200, .negSucc 0), (2101248, .negSucc 0)]), [(0, .ofNat 1)])], rest := [
  ⟨7, 6, [(1049600, .ofNat 1)], [(0, .ofNat 1), (2048, .ofNat 2), (4096, .ofNat 2), (6144, .ofNat 1), (2097152, .ofNat 2), (2099200, .ofNat 6), (2101248, .ofNat 5), (2103296, .ofNat 1), (4194304, .ofNat 1), (4196352, .ofNat 4), (4198400, .ofNat 4)], [(0, .ofNat 1)], [(0, .ofNat 1)]⟩] },
{ i := 14, j := 15, k := 16, p := 17, q := 19, free := none, steps := [
  (18, 15, 17, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (20, 16, 19, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (22, 18, 19, ([(1024, .ofNat 1)], [(0, .negSucc 0)], [(1049600, .ofNat 1)]), [(0, .ofNat 1)]),
  (24, 17, 20, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (12, 17, 24, ([(2098176, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (21, 18, 22, ([(0, .negSucc 0)], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 14, 21, ([], [(1048576, .ofNat 1)], [(1024, .negSucc 0), (2098176, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 13, 14, ([], [(1024, .negSucc 0), (2098176, .negSucc 0)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 20, 24, ([(0, .ofNat 1)], [(1024, .ofNat 1)], [(1048576, .ofNat 1), (1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (25, 19, 22, ([(1050624, .ofNat 1)], [(1049600, .negSucc 0)], [(0, .negSucc 0), (2048, .negSucc 0)]), [(0, .ofNat 1)]),
  (9, 10, 23, ([(1051648, .negSucc 0), (3146752, .negSucc 0), (3148800, .negSucc 0)], [(1048576, .negSucc 0)], [(1024, .ofNat 1), (2098176, .ofNat 1)]), [(0, .ofNat 1)]),
  (11, 12, 25, ([(0, .ofNat 1), (2048, .ofNat 1), (2097152, .ofNat 1)], [(2098176, .ofNat 1)], [(1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (4, 9, 10, ([(2048, .ofNat 1), (2097152, .ofNat 1), (2099200, .ofNat 2), (4196352, .ofNat 1)], [(2100224, .negSucc 0), (4195328, .negSucc 0), (4197376, .negSucc 0)], [(1052672, .ofNat 1), (3147776, .ofNat 1), (3149824, .ofNat 2), (5244928, .ofNat 1), (5246976, .ofNat 1)]), [(0, .ofNat 1)]),
  (5, 11, 12, ([(1050624, .ofNat 1)], [(1049600, .ofNat 1), (1051648, .ofNat 1), (3146752, .ofNat 1), (3148800, .ofNat 1)], [(0, .negSucc 0), (2048, .negSucc 0), (2097152, .negSucc 1), (2099200, .negSucc 0), (4194304, .negSucc 0), (4196352, .negSucc 0)]), [(0, .ofNat 1)])], rest := [
  ⟨4, 5, [(1050624, .ofNat 1)], [(4096, .negSucc 0), (2099200, .negSucc 3), (2101248, .negSucc 3), (4194304, .negSucc 3), (4196352, .negSucc 9), (4198400, .negSucc 5), (6291456, .negSucc 3), (6293504, .negSucc 7), (6295552, .negSucc 3), (8388608, .negSucc 0), (8390656, .negSucc 1), (8392704, .negSucc 0)], [(0, .negSucc 0)], [(0, .negSucc 0)]⟩] }])
    (by decide +kernel) (by decide +kernel)

end SingleBit
