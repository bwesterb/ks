/-! Data for `Examples.lean`, written by `num/gen.py`.  Everything is checked by the kernel there. -/

namespace CubicArrows.Examples

/-- A proof that there is no colouring: pick a base, one case for each of its three rays; `off`: this ray is already excluded. -/
inductive Cert
  | off
  | node (a b d : Nat) (p q r : Cert)

def s41_vecs : List (Int × Int × Int) := [(0, 0, 1), (0, 1, -2), (0, 1, -1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, -1), (0, 2, 1), (1, -4, -1), (1,
  -4, 0), (1, -2, 2), (1, -1, -4), (1, -1, -2), (1, -1, -1), (1, -1, 0), (1, -1, 1), (1, -1, 2), (1, 0, -4), (1, 0, -1), (1, 0, 0), (1, 0, 1), (1, 0,
  2), (1, 1, -1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, -2), (1, 2, -1), (1, 2, 0), (1, 2, 1), (1, 2, 2), (2, -2, 1), (2, -1, -1), (2, -1, 0), (2,
  -1, 1), (2, 0, -1), (2, 1, -2), (4, -1, 1), (4, 0, 1), (4, 1, -1), (4, 1, 0)]
def s41_nb : List Nat := [1108378927624, 537395328, 5386018832, 309241708545, 704446497796, 2282225728, 34082848, 68720066562, 1168232153088,
  1649267441665, 584115552272, 277033779200, 8421440, 143720452, 62914561, 545525776, 34368135296, 412316860424, 554729480, 255, 68858159368,
  38654705672, 17214488592, 2147612673, 4295245828, 34363949120, 146028888080, 8590991392, 30064771073, 8590229506, 113816633348, 69801609248,
  287309828, 2080374785, 272629776, 1109459976, 3222274432, 67239952, 133128, 1552, 769]
def s41_tris : List (Fin 41 × Fin 41 × Fin 41) := [(0, 3, 19), (0, 9, 40), (0, 14, 23), (0, 28, 33), (1, 7, 19), (2, 4, 19), (2, 24, 32), (3, 17, 38),
  (3, 18, 20), (3, 21, 35), (4, 10, 39), (4, 22, 34), (4, 26, 37), (5, 6, 19), (8, 20, 36), (11, 23, 31), (12, 15, 23), (13, 16, 23), (13, 20, 27),
  (14, 22, 25), (15, 18, 29), (30, 31, 36)]
def s41_cert : Cert := (.node 0 3 19 (.node 1 7 19 (.node 2 4 19 (.node 13 16 23 .off (.node 3 21 35 .off (.node 3 17 38 .off (.node 4 26 37 .off
  (.node 3 18 20 .off (.node 12 15 23 (.node 5 6 19 (.node 13 20 27 .off .off .off) .off .off) .off .off) (.node 4 22 34 .off .off (.node 14 22 25
  .off .off (.node 5 6 19 (.node 30 31 36 .off .off .off) .off .off)))) .off) (.node 11 23 31 .off .off (.node 5 6 19 .off (.node 12 15 23 .off (.node
  3 18 20 .off .off (.node 14 22 25 .off .off .off)) .off) .off))) .off) .off) (.node 12 15 23 (.node 5 6 19 (.node 11 23 31 (.node 3 17 38 .off
  (.node 14 22 25 .off .off (.node 3 21 35 .off (.node 2 24 32 .off (.node 15 18 29 .off .off .off) .off) .off)) .off) .off .off) .off .off) .off
  .off) .off) (.node 13 16 23 (.node 2 4 19 .off (.node 3 18 20 .off (.node 2 24 32 .off .off (.node 3 21 35 .off .off (.node 14 22 25 .off .off
  .off))) .off) .off) .off .off) .off) (.node 0 9 40 .off (.node 0 14 23 .off (.node 0 28 33 .off (.node 2 24 32 (.node 4 22 34 .off .off .off) .off
  .off) (.node 13 20 27 (.node 2 4 19 .off (.node 15 18 29 .off .off .off) .off) .off .off)) (.node 13 20 27 .off .off (.node 0 28 33 .off (.node 5 6
  19 .off (.node 14 22 25 .off (.node 2 4 19 (.node 4 10 39 .off (.node 15 18 29 .off .off (.node 1 7 19 .off (.node 30 31 36 .off .off .off) .off))
  .off) .off .off) .off) .off) .off))) (.node 8 20 36 .off .off (.node 1 7 19 (.node 15 18 29 (.node 0 14 23 .off (.node 2 4 19 (.node 4 22 34 .off
  .off (.node 0 28 33 .off .off (.node 13 20 27 .off .off .off))) .off .off) .off) .off .off) .off .off))) (.node 0 9 40 .off (.node 4 10 39 .off
  (.node 3 21 35 .off (.node 2 24 32 .off (.node 0 14 23 .off .off (.node 3 18 20 .off .off (.node 4 22 34 .off .off (.node 0 28 33 .off .off (.node
  15 18 29 .off .off .off))))) .off) .off) .off) (.node 0 14 23 .off (.node 2 24 32 .off .off (.node 0 28 33 .off .off (.node 3 21 35 .off .off (.node
  4 10 39 .off .off (.node 4 22 34 .off .off (.node 4 26 37 .off .off (.node 3 17 38 .off .off (.node 11 23 31 .off .off (.node 8 20 36 .off (.node 13
  16 23 .off .off .off) .off))))))))) (.node 0 28 33 .off (.node 2 24 32 .off (.node 3 18 20 .off .off (.node 4 22 34 .off .off .off)) .off) (.node 4
  26 37 .off .off (.node 3 17 38 .off .off (.node 13 20 27 .off (.node 15 18 29 .off .off .off) .off)))))))
/-- For every ray `q` a colouring of the others. -/
def s41_cols : List Nat := [107374606386, 1664292913, 2089505374208, 1169267622912, 69122247246, 844064980999, 2071987096, 1664292913, 2128157110272,
  1028645482752, 478889669376, 2194729103360, 826989150535, 618549090343, 107374590003, 1181116033114, 2128157917184, 1919851198464, 2130738413568,
  1215476168720, 1663187121, 73048406067, 1168700984398, 1539799811072, 68755535923, 107374590003, 1782412376064, 1881195792430, 1185612418126,
  1127422003, 138391062476, 979289341991, 1879079864, 2169106071552, 139989206862, 1544042431488, 2128157110272, 1782412376064, 1919851198464,
  478889669376, 1028645482752]

def s40_vecs : List (Int × Int × Int) := [(0, 0, 1), (0, 1, -2), (0, 1, -1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, -1), (0, 2, 1), (1, -1, -2), (1,
  -1, -1), (1, -1, 0), (1, -1, 1), (1, -1, 2), (1, 0, -2), (1, 0, -1), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, -2), (1, 1, -1), (1, 1, 0), (1, 1, 1),
  (1, 1, 2), (1, 2, -1), (1, 2, 0), (1, 2, 1), (2, -1, -1), (2, -1, 0), (2, -1, 1), (2, 0, -1), (2, 0, 1), (4, -39, 12), (24, 12, 31), (33, -4, -24),
  (8, -36, -3), (24, 3, 28), (27, 8, -24), (3, 4, 12), (4, -12, 3), (12, 3, -4)]
def s40_nb : List Nat := [152077320, 33587328, 69239312, 1610866689, 268994564, 8421440, 4227360, 299010, 1074792512, 9506820, 8126465, 34619664,
  537920128, 1342177288, 35719176, 255, 8929800, 603979784, 1075840128, 272696336, 7937, 67388420, 537396288, 134283808, 469762049, 134236162,
  19005444, 58720257, 17309712, 4329480, 270600, 150323855360, 79456894976, 6442450944, 652835028992, 85899345920, 55834574848, 826781204480,
  687194767360, 429496729600]
def s40_tris : List (Fin 40 × Fin 40 × Fin 40) := [(0, 3, 15), (0, 10, 20), (0, 24, 27), (1, 7, 15), (2, 4, 15), (2, 21, 26), (3, 13, 30), (3, 14,
  16), (3, 17, 29), (4, 19, 28), (5, 6, 15), (8, 11, 20), (9, 12, 20), (9, 16, 23), (10, 18, 21), (10, 19, 22), (11, 14, 25), (31, 32, 33), (34, 35,
  36), (37, 38, 39)]
def s40_cert : Cert := (.node 0 3 15 (.node 1 7 15 (.node 2 4 15 (.node 9 12 20 .off (.node 3 17 29 .off (.node 10 18 21 .off (.node 3 13 30 .off
  (.node 4 19 28 .off (.node 3 14 16 .off (.node 8 11 20 (.node 5 6 15 (.node 9 16 23 .off .off .off) .off .off) .off .off) .off) .off) .off) .off)
  .off) .off) (.node 8 11 20 (.node 3 13 30 .off (.node 5 6 15 (.node 10 19 22 .off .off (.node 3 17 29 .off (.node 2 21 26 .off (.node 11 14 25 .off
  .off .off) .off) .off)) .off .off) .off) .off .off) .off) (.node 9 12 20 (.node 2 4 15 .off (.node 3 14 16 .off (.node 10 18 21 .off .off .off)
  .off) .off) .off .off) .off) (.node 0 10 20 .off (.node 0 24 27 .off (.node 2 21 26 (.node 4 19 28 .off .off .off) .off .off) (.node 9 16 23 (.node
  2 4 15 .off (.node 11 14 25 .off .off .off) .off) .off .off)) (.node 9 16 23 .off .off (.node 0 24 27 .off (.node 5 6 15 .off (.node 10 19 22 .off
  (.node 2 4 15 (.node 10 18 21 .off (.node 1 7 15 (.node 11 14 25 .off .off .off) .off .off) .off) .off .off) .off) .off) .off))) (.node 0 10 20 .off
  (.node 2 21 26 .off .off (.node 0 24 27 .off .off (.node 3 17 29 .off .off (.node 4 19 28 .off .off (.node 3 13 30 .off .off (.node 8 11 20 .off
  (.node 3 14 16 .off .off (.node 9 12 20 .off .off .off)) .off)))))) (.node 0 24 27 .off (.node 2 21 26 .off (.node 3 14 16 .off .off (.node 4 19 28
  .off .off .off)) .off) (.node 9 16 23 .off (.node 11 14 25 .off .off .off) .off))))

end CubicArrows.Examples
