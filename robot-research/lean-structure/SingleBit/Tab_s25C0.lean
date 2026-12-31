import SingleBit.Chain

/-! Made by search/chains.py: 2 graphs with 25 vertices (digits of the graph6 string) and certificates. -/

set_option maxRecDepth 1000000

namespace SingleBit

def s25C0 : List ℕ := [
0xf2610a0412010222040421010082880401024401002014000208400a04001048001440000a3,
0xf2610a0412010222040421010082880401024401002014000208400282001048010480000a3]

theorem s25C0_no : ListedSigns.Part 25 50 s25C0 :=
  part_chain (by decide) (by decide) (cs := [
{ i := 0, j := 1, k := 2, p := 8, q := 9, free := some (3, 0, 1, 2), steps := [
  (4, 0, 3, ([], [(1, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (7, 1, 8, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 2, 9, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (11, 3, 7, ([(0, .negSucc 0)], [(1048577, .ofNat 1)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 4, 9, ([(1024, .negSucc 0)], [(0, .ofNat 1)], [(1, .ofNat 1)]), [(0, .ofNat 1)]),
  (19, 8, 10, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (12, 3, 11, ([(1048576, .negSucc 0), (1048578, .negSucc 0)], [(1, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (14, 4, 13, ([(0, .negSucc 0), (2, .negSucc 0)], [(1024, .negSucc 0)], [(1025, .negSucc 0)]), [(0, .ofNat 1)]),
  (15, 7, 11, ([(1048577, .ofNat 1)], [(0, .ofNat 1), (2097152, .ofNat 1)], [(2097153, .ofNat 1)]), [(0, .ofNat 1)]),
  (5, 0, 15, ([], [(2097153, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1)]), [(0, .ofNat 1)]),
  (6, 0, 5, ([], [(0, .negSucc 0), (2097152, .negSucc 0)], [(2097153, .negSucc 0)]), [(0, .ofNat 1)]),
  (17, 6, 9, ([(2098177, .ofNat 1)], [(2097153, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1)]), [(0, .ofNat 1)]),
  (20, 8, 19, ([(2098176, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (21, 10, 19, ([(0, .ofNat 1)], [(1024, .ofNat 1)], [(1048576, .ofNat 1), (1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (16, 5, 15, ([(0, .negSucc 0), (2097152, .negSucc 1), (4194304, .negSucc 0), (4194306, .negSucc 0)], [(1048577, .ofNat 1), (3145729, .ofNat 1)], [(3145730, .ofNat 1)]), [(0, .ofNat 1)]),
  (23, 14, 20, ([(1025, .negSucc 0), (1050624, .ofNat 1), (2098177, .negSucc 0)], [(1049600, .negSucc 0), (1049602, .negSucc 0), (2099201, .negSucc 0)], [(0, .ofNat 1), (2, .ofNat 1), (2097152, .ofNat 1), (2097154, .ofNat 1), (2099200, .ofNat 1)]), [(0, .ofNat 1)])], rest := [
  ⟨13, 17, [(1, .ofNat 1)], [(0, .ofNat 1), (2099200, .negSucc 0)], [(2097153, .negSucc 0)], [(1048576, .ofNat 1), (1048578, .ofNat 1)]⟩,
  ⟨14, 20, [(1024, .ofNat 1)], [(0, .ofNat 1), (1049601, .ofNat 1), (2097154, .negSucc 0)], [(1, .ofNat 2), (1049600, .ofNat 2), (2097153, .ofNat 1)], [(1048576, .negSucc 0), (1048578, .negSucc 0)]⟩,
  ⟨12, 21, [(0, .ofNat 1)], [(1025, .negSucc 0), (1048578, .negSucc 0), (1050624, .ofNat 1)], [(1048577, .negSucc 1), (3145729, .negSucc 0)], []⟩,
  ⟨16, 23, [(0, .ofNat 1), (2097152, .ofNat 1)], [(1025, .ofNat 1), (1050624, .negSucc 0), (2098177, .ofNat 1), (2098179, .negSucc 0), (3145730, .ofNat 1), (3145732, .ofNat 1), (3147776, .negSucc 0), (3147778, .negSucc 0), (4195329, .ofNat 1), (4195331, .ofNat 1)], [], [(0, .negSucc 0)]⟩] },
{ i := 0, j := 1, k := 2, p := 8, q := 9, free := some (3, 0, 1, 2), steps := [
  (4, 0, 3, ([], [(1, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (7, 1, 8, ([(1048576, .ofNat 1)], [], [(0, .negSucc 0)]), [(0, .ofNat 1)]),
  (10, 2, 9, ([(1024, .negSucc 0)], [(0, .ofNat 1)], []), [(0, .ofNat 1)]),
  (11, 3, 7, ([(0, .negSucc 0)], [(1048577, .ofNat 1)], [(1048576, .negSucc 0)]), [(0, .ofNat 1)]),
  (13, 4, 9, ([(1024, .negSucc 0)], [(0, .ofNat 1)], [(1, .ofNat 1)]), [(0, .ofNat 1)]),
  (19, 8, 10, ([(1048576, .negSucc 0)], [(1049600, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (12, 3, 11, ([(1048576, .negSucc 0), (1048578, .negSucc 0)], [(1, .negSucc 0)], [(0, .ofNat 1)]), [(0, .ofNat 1)]),
  (14, 4, 13, ([(0, .negSucc 0), (2, .negSucc 0)], [(1024, .negSucc 0)], [(1025, .negSucc 0)]), [(0, .ofNat 1)]),
  (15, 7, 11, ([(1048577, .ofNat 1)], [(0, .ofNat 1), (2097152, .ofNat 1)], [(2097153, .ofNat 1)]), [(0, .ofNat 1)]),
  (5, 0, 15, ([], [(2097153, .negSucc 0)], [(0, .ofNat 1), (2097152, .ofNat 1)]), [(0, .ofNat 1)]),
  (20, 8, 19, ([(2098176, .ofNat 1)], [(0, .negSucc 0), (2097152, .negSucc 0)], [(1049600, .negSucc 0)]), [(0, .ofNat 1)]),
  (23, 10, 19, ([(0, .ofNat 1)], [(1024, .ofNat 1)], [(1048576, .ofNat 1), (1050624, .ofNat 1)]), [(0, .ofNat 1)]),
  (16, 5, 15, ([(0, .negSucc 0), (2097152, .negSucc 1), (4194304, .negSucc 0), (4194306, .negSucc 0)], [(1048577, .ofNat 1), (3145729, .ofNat 1)], [(3145730, .ofNat 1)]), [(0, .ofNat 1)]),
  (21, 12, 14, ([(1024, .ofNat 1)], [(0, .negSucc 0), (1049601, .negSucc 0)], [(1, .negSucc 0), (1049600, .ofNat 1)]), [(0, .ofNat 1), (2, .ofNat 1)])], rest := [
  ⟨20, 21, [(0, .ofNat 1)], [(0, .ofNat 1), (1049601, .ofNat 2), (2097152, .ofNat 1), (3146753, .ofNat 1)], [(1, .ofNat 1)], [(1049601, .ofNat 1)]⟩,
  ⟨23, 16, [(0, .ofNat 1)], [(0, .negSucc 0), (1049601, .ofNat 1), (2097152, .negSucc 1), (3146753, .ofNat 1), (4194304, .negSucc 0), (4196354, .ofNat 1)], [], [(0, .negSucc 0)]⟩] }])
    (by decide +kernel) (by decide +kernel)

end SingleBit
