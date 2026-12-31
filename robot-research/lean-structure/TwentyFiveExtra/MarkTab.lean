import TwentyFiveExtra.MarkArc
import TwentyFiveExtra.Grid

/-!
# Inequality (3) of 056r

`paired_marks : PairedMarks 131713`, a hypothesis of `BlockedCandidates` and `SavingsProof`.  The heights are cut into 415 intervals of length `1/(1000 √3)`;
row `i` of `tab` is `(m, R)`: `m / 2^20` bounds the sine of half the arc allowed by the marks, `R / 2^20 ≤ √(3 - τ^2)`.  The angle `β` is cut at
`tan (β/2) = k / 2^14`, `k` in `cuts`.  `ok` is the check of one interval of `β`.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace ENNReal

namespace TwentyFiveExtra

open TriangleRules (E)
open SharedWinner BlockedCandidates TwoAverages
open PatternRule (dir)

def tab : List (ℕ × ℕ) := [
  (526, 1482168), (1052, 1481425), (1580, 1480681), (2110, 1479935), (2642, 1479189), (3175, 1478441), (3709, 1477692), (4246, 1476943), (4784, 1476192), (5323, 1475439), (5864, 1474686), (6407, 1473932),
  (6952, 1473176), (7498, 1472420), (8046, 1471662), (8595, 1470903), (9146, 1470143), (9699, 1469382), (10254, 1468620), (10810, 1467856), (11368, 1467091), (11928, 1466326), (12489, 1465559), (13052, 1464791),
  (13617, 1464022), (14184, 1463251), (14752, 1462480), (15323, 1461707), (15895, 1460933), (16468, 1460158), (17044, 1459382), (17621, 1458605), (18201, 1457826), (18782, 1457046), (19364, 1456265), (19949, 1455483),
  (20536, 1454700), (21124, 1453916), (21714, 1453130), (22306, 1452344), (22900, 1451556), (23496, 1450766), (24094, 1449976), (24694, 1449185), (25295, 1448392), (25899, 1447598), (26504, 1446803), (27111, 1446007),
  (27721, 1445209), (28332, 1444411), (28945, 1443611), (29561, 1442810), (30178, 1442007), (30797, 1441204), (31418, 1440399), (32041, 1439593), (32667, 1438786), (33294, 1437978), (33923, 1437168), (34555, 1436357),
  (35188, 1435545), (35823, 1434732), (36461, 1433917), (37101, 1433102), (37743, 1432285), (38386, 1431467), (39032, 1430647), (39681, 1429827), (40331, 1429005), (40983, 1428182), (41638, 1427357), (42295, 1426532),
  (42954, 1425705), (43615, 1424877), (44278, 1424047), (44944, 1423217), (45612, 1422385), (46282, 1421551), (46954, 1420717), (47629, 1419881), (48306, 1419044), (48985, 1418206), (49667, 1417367), (50350, 1416526),
  (51037, 1415684), (51725, 1414841), (52416, 1413996), (53109, 1413150), (53805, 1412303), (54502, 1411454), (55203, 1410605), (55905, 1409754), (56611, 1408901), (57318, 1408048), (58028, 1407193), (58741, 1406337),
  (59456, 1405479), (60173, 1404620), (60893, 1403760), (61616, 1402899), (62341, 1402036), (63068, 1401172), (63798, 1400306), (64531, 1399440), (65266, 1398572), (66004, 1397702), (66744, 1396831), (67487, 1395959),
  (68233, 1395086), (68981, 1394211), (69732, 1393335), (70486, 1392458), (71243, 1391579), (72002, 1390699), (72763, 1389818), (73528, 1388935), (74295, 1388051), (75065, 1387165), (75838, 1386278), (76614, 1385390),
  (77392, 1384501), (78174, 1383610), (78958, 1382717), (79745, 1381824), (80535, 1380929), (81328, 1380032), (82123, 1379134), (82922, 1378235), (83723, 1377335), (84528, 1376433), (85336, 1375529), (86146, 1374625),
  (86960, 1373719), (87776, 1372811), (88596, 1371902), (89418, 1370992), (90244, 1370080), (91073, 1369167), (91905, 1368252), (92740, 1367336), (93579, 1366419), (94420, 1365500), (95265, 1364580), (96113, 1363658),
  (96964, 1362735), (97818, 1361810), (98676, 1360884), (99537, 1359957), (100401, 1359028), (101268, 1358098), (102139, 1357166), (103014, 1356233), (103891, 1355298), (104772, 1354362), (105657, 1353424), (106545, 1352485),
  (107437, 1351545), (108332, 1350603), (109230, 1349659), (110132, 1348714), (111038, 1347768), (111947, 1346820), (112860, 1345871), (113776, 1344920), (114696, 1343968), (115620, 1343014), (116548, 1342058), (117479, 1341102),
  (118414, 1340143), (119352, 1339183), (120295, 1338222), (121241, 1337259), (122192, 1336295), (123146, 1335329), (124104, 1334361), (125066, 1333392), (126032, 1332422), (127001, 1331450), (127975, 1330476), (128953, 1329501),
  (129935, 1328525), (130921, 1327546), (131911, 1326567), (132905, 1325585), (133904, 1324603), (134907, 1323618), (135913, 1322632), (136925, 1321645), (137940, 1320655), (138960, 1319665), (139984, 1318673), (141012, 1317679),
  (142045, 1316683), (143082, 1315686), (144124, 1314688), (145170, 1313687), (146221, 1312686), (147276, 1311682), (148336, 1310677), (149401, 1309671), (150470, 1308662), (151544, 1307652), (152623, 1306641), (153706, 1305628),
  (154794, 1304613), (155887, 1303597), (156985, 1302579), (158088, 1301559), (159195, 1300538), (160308, 1299515), (161426, 1298490), (162549, 1297464), (163676, 1296436), (164809, 1295406), (165947, 1294375), (167091, 1293342),
  (168239, 1292308), (169393, 1291271), (170552, 1290233), (171717, 1289194), (172887, 1288152), (174062, 1287109), (175243, 1286065), (176429, 1285018), (177621, 1283970), (178819, 1282920), (180022, 1281869), (181231, 1280815),
  (182446, 1279760), (183667, 1278703), (184893, 1277645), (186125, 1276585), (187363, 1275523), (188608, 1274459), (189858, 1273393), (191114, 1272326), (192377, 1271257), (193646, 1270186), (194921, 1269114), (196202, 1268040),
  (197489, 1266964), (198783, 1265886), (200084, 1264806), (201391, 1263725), (202704, 1262641), (204025, 1261556), (205352, 1260469), (206685, 1259381), (208026, 1258290), (209373, 1257198), (210727, 1256104), (212088, 1255008),
  (213457, 1253910), (214832, 1252810), (216215, 1251709), (217604, 1250606), (219002, 1249500), (220406, 1248393), (221818, 1247285), (223237, 1246174), (224665, 1245061), (226099, 1243947), (227542, 1242830), (228992, 1241712),
  (230450, 1240592), (231916, 1239470), (233390, 1238346), (234872, 1237220), (236363, 1236092), (237862, 1234962), (239369, 1233830), (240884, 1232697), (242408, 1231561), (243941, 1230424), (245482, 1229284), (247032, 1228143),
  (248591, 1227000), (250159, 1225854), (251736, 1224707), (253322, 1223558), (254917, 1222407), (256522, 1221253), (258136, 1220098), (259760, 1218941), (261393, 1217782), (263036, 1216621), (264689, 1215457), (266352, 1214292),
  (268025, 1213125), (269708, 1211956), (271401, 1210784), (273105, 1209611), (274820, 1208435), (276545, 1207258), (278281, 1206078), (280027, 1204897), (281785, 1203713), (283554, 1202527), (285335, 1201340), (287126, 1200150),
  (288930, 1198958), (290745, 1197763), (292571, 1196567), (294410, 1195369), (296261, 1194168), (298125, 1192966), (300001, 1191761), (301889, 1190554), (303790, 1189345), (305704, 1188134), (307632, 1186920), (309572, 1185705),
  (311527, 1184487), (313494, 1183267), (315476, 1182045), (317472, 1180821), (319482, 1179594), (321506, 1178366), (323545, 1177135), (325599, 1175902), (327667, 1174666), (329752, 1173429), (331851, 1172189), (333967, 1170947),
  (336098, 1169702), (338246, 1168456), (340410, 1167207), (342590, 1165956), (344788, 1164702), (347003, 1163446), (349236, 1162188), (351486, 1160928), (353754, 1159665), (356041, 1158400), (358346, 1157133), (360671, 1155863),
  (363015, 1154591), (365378, 1153317), (367762, 1152040), (370166, 1150761), (372591, 1149479), (375037, 1148195), (377504, 1146909), (379993, 1145620), (382505, 1144329), (385040, 1143036), (387597, 1141740), (390179, 1140441),
  (392784, 1139141), (395415, 1137837), (398070, 1136532), (400751, 1135223), (401795, 1133913), (399085, 1132599), (396343, 1131284), (393566, 1129966), (390754, 1128645), (387907, 1127322), (385023, 1125996), (382101, 1124668),
  (379140, 1123337), (376140, 1122003), (373099, 1120667), (370016, 1119329), (366890, 1117988), (363720, 1116644), (360503, 1115297), (357240, 1113949), (353928, 1112597), (350566, 1111243), (347153, 1109886), (343686, 1108526),
  (340163, 1107164), (336584, 1105799), (332946, 1104432), (329246, 1103062), (325483, 1101689), (321654, 1100313), (317756, 1098935), (313787, 1097554), (309744, 1096170), (305624, 1094783), (301423, 1093394), (297138, 1092002),
  (292765, 1090607), (288299, 1089209), (283736, 1087809), (279070, 1086405), (274298, 1084999), (269412, 1083590), (264405, 1082178), (259272, 1080763), (254003, 1079346), (248590, 1077925), (243024, 1076502), (237291, 1075076),
  (231381, 1073647), (225279, 1072214), (218969, 1070779), (212431, 1069341), (205643, 1067900), (198580, 1066456), (191210, 1065009), (183497, 1063560), (175394, 1062107), (166844, 1060651), (157774, 1059192), (148088, 1057729),
  (137655, 1056264), (126290, 1054796), (113712, 1053325), (99462, 1051850), (82679, 1050373), (61315, 1048892), (25763, 1048576)]

/-- The cuts after `0`. -/
def cuts : List ℕ := [4296, 4365, 4411, 4448, 4480, 4510, 4539, 4569, 4601, 4636, 4675, 4721, 4776, 4844, 4930, 5040, 5184, 5371, 5610, 5903, 6237, 6584, 6914]

def rowOk (i : ℕ) (r : ℕ × ℕ) : Bool :=
  Nat.blt 0 r.2 && Nat.ble (r.1 * 10000) (3832 * 1048576) &&
  Nat.ble (r.2 ^ 2 * 1000000) ((3000000 - min ((1001 + i) ^ 2) 2000000) * 1048576 ^ 2) &&
  (Nat.ble ((2000000 - (1000 + i) ^ 2) * 1048576 ^ 2) (r.1 ^ 2 * (3000000 - (1000 + i) ^ 2)) ||
    (Nat.ble (2 * r.1 ^ 2) (1048576 ^ 2) && Nat.ble ((1001 + i) ^ 2) 2000000 &&
      Nat.ble ((1048576 ^ 2 - 2 * r.1 ^ 2) ^ 2 * (3000000 - (1001 + i) ^ 2) ^ 2) (4 * (2000000 - (1001 + i) ^ 2) * 1000000 * 1048576 ^ 4)))

def rowsOk : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | i, r :: L => rowOk i r && rowsOk (i + 1) L

/-- An upper bound for `2^20 * 10^6 * arcsin (m / 2^20)`. -/
def pp (m : ℕ) : ℕ :=
  fc (m * m / 1048576 + 1) fun X => fc ((75000 + 80700 * X / 1048576 + 1) * X / 1048576 + 1 + 166667) fun c => m * (1000000 + c * X / 1048576 + 1)

/-- An upper bound for the sine of half the arc allowed by `y`, times `2^20`. -/
def qn (C Sn D i R : ℕ) : ℕ := (1000 * D - (1000 + i) * C) * 1048576 ^ 2 / (1000 * R * Sn) + 1

def sm (C Sn D : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | i, r :: L => fc (min (qn C Sn D i r.2) r.1) pp + sm C Sn D (i + 1) L

def ok (k0 k1 : ℕ) : Bool :=
  Nat.blt 0 k1 && Nat.blt k1 16384 && Nat.blt k0 16384 &&
  Nat.ble ((sm (16384 ^ 2 - k1 ^ 2) (2 * k1 * 16384) (16384 ^ 2 + k1 ^ 2) 0 tab + sm (2 * k0 * 16384) (16384 ^ 2 - k0 ^ 2) (16384 ^ 2 + k0 ^ 2) 0 tab)
    * (10 ^ 7 * 5773503)) (131713 * 3141592 * (1000 * 1048576 * 10 ^ 7))

def allOk : List ℕ → Bool
  | a :: b :: L => ok a b && allOk (b :: L)
  | _ => true

theorem rows_ok : rowsOk 0 tab = true := by decide +kernel
theorem all_ok : allOk (0 :: cuts) = true := by decide +kernel
theorem first_ok : ok 0 4296 = true := by decide +kernel
theorem cuts_last : (0 :: cuts).getLast (by simp) = 6914 := by decide +kernel
theorem tab_len : tab.length = 415 := by decide +kernel

/-! ### Soundness -/

lemma arcsin_poly {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 0.3832) : arcsin x ≤ x * (1 + x ^ 2 * (1 / 6 + x ^ 2 * (0.075 + 0.0807 * x ^ 2))) := by
  let f : ℝ → ℝ := fun x => x * (1 + x ^ 2 * (1 / 6 + x ^ 2 * (0.075 + 0.0807 * x ^ 2))) - arcsin x
  have d : ∀ y ∈ Ioo (0:ℝ) 0.3832, HasDerivAt f (1 + y ^ 2 / 2 + 0.375 * y ^ 4 + 0.5649 * y ^ 6 - 1 / √(1 - y ^ 2)) y := by
    intro y hy
    have h1 := hasDerivAt_arcsin (x := y) (by linarith [hy.1]) (by have := hy.2; norm_num at this ⊢; linarith)
    have h2 : HasDerivAt (fun x : ℝ => x + 1 / 6 * x ^ 3 + 0.075 * x ^ 5 + 0.0807 * x ^ 7) (1 + 1 / 6 * (3 * y ^ 2) + 0.075 * (5 * y ^ 4) + 0.0807 * (7 * y ^ 6)) y := by
      have p3 := (hasDerivAt_pow 3 y).const_mul (1 / 6 : ℝ)
      have p5 := (hasDerivAt_pow 5 y).const_mul (0.075 : ℝ)
      have p7 := (hasDerivAt_pow 7 y).const_mul (0.0807 : ℝ)
      convert (((hasDerivAt_id y).add p3).add p5).add p7 using 1
      funext x; simp only [Pi.add_apply, id]
    convert h2.sub h1 using 1
    · funext x; simp only [f, Pi.sub_apply]; ring
    · ring
  have m : MonotoneOn f (Icc 0 0.3832) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact Continuous.continuousOn (by have := continuous_arcsin; fun_prop)
    · intro y hy; rw [interior_Icc] at hy; exact (d y hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(d y hy).deriv]
      have y2 : y ^ 2 ≤ 0.1469 := by have := hy.1; have := hy.2; norm_num at *; nlinarith
      have y0 : 0 ≤ y ^ 2 := sq_nonneg y
      obtain ⟨X, hX⟩ : ∃ X, X = y ^ 2 := ⟨_, rfl⟩
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, show y ^ 6 = (y ^ 2) ^ 3 by ring]
      rw [← hX] at y2 y0 ⊢
      have r0 : 0 < 1 - X := by norm_num at y2; linarith
      have g0 : 0 ≤ 1 + X / 2 + 0.375 * X ^ 2 + 0.5649 * X ^ 3 := by positivity
      rw [sub_nonneg, div_le_iff₀ (sqrt_pos.2 r0), ← sqrt_sq g0, ← sqrt_mul (sq_nonneg _), one_le_sqrt]
      have e : (1 + X / 2 + 0.375 * X ^ 2 + 0.5649 * X ^ 3) ^ 2 * (1 - X) - 1 =
          X ^ 3 * (0.5048 - 0.799275 * X - 0.28185 * X ^ 2 - 0.10456299 * X ^ 3 - 0.31911201 * X ^ 4) + 0 := by ring
      have : 0 ≤ X ^ 3 * (0.5048 - 0.799275 * X - 0.28185 * X ^ 2 - 0.10456299 * X ^ 3 - 0.31911201 * X ^ 4) := by
        have x2 : X ^ 2 ≤ 1 := pow_le_one₀ y0 (by linarith)
        have x3 : X ^ 3 ≤ X := by nlinarith
        have x4 : X ^ 4 ≤ X := by nlinarith
        have x5 : X ^ 2 ≤ X := by nlinarith
        refine mul_nonneg (by positivity) ?_
        norm_num at y2 ⊢
        linarith
      linarith
  have := m ⟨le_refl _, by norm_num⟩ ⟨x0, x1⟩ x0
  simp only [f, arcsin_zero] at this
  linarith

lemma div_up (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ (a / b : ℕ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have := (Nat.lt_div_mul_add (a := a) hb).le
  have : a ≤ (a / b + 1) * b := by linarith
  exact_mod_cast this

lemma pp_ok {m : ℕ} (h : (m:ℝ) / 1048576 ≤ 0.3832) : arcsin ((m:ℝ) / 1048576) ≤ pp m / (1048576 * 10 ^ 6) := by
  refine (arcsin_poly (by positivity) h).trans ?_
  unfold pp
  simp only [fc_eq]
  set X := m * m / 1048576 + 1 with hX
  set c := (75000 + 80700 * X / 1048576 + 1) * X / 1048576 + 1 + 166667 with hc
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (m:ℝ) / 1048576 := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have a1 : x ^ 2 ≤ X / 1048576 := by
    have k : (m:ℝ) * m / 1048576 ≤ X := by
      have := div_up (m * m) 1048576 (by norm_num)
      rw [hX]; push_cast at this ⊢; exact this
    calc x ^ 2 = ((m:ℝ) * m / 1048576) / 1048576 := by rw [hx]; ring
      _ ≤ _ := by gcongr
  have a2 := div_up (80700 * X) 1048576 (by norm_num)
  have a3 := div_up ((75000 + 80700 * X / 1048576 + 1) * X) 1048576 (by norm_num)
  have a4 := div_up (c * X) 1048576 (by norm_num)
  have b2 : 0.0807 * x ^ 2 * 10 ^ 6 ≤ (80700 * X / 1048576 : ℕ) + 1 := by push_cast at a2 ⊢; linarith
  have b3 : (1 / 6 + x ^ 2 * (0.075 + 0.0807 * x ^ 2)) * 10 ^ 6 ≤ c := by
    have : x ^ 2 * ((0.075 + 0.0807 * x ^ 2) * 10 ^ 6) ≤ (X / 1048576) * ((75000 + 80700 * X / 1048576 + 1 : ℕ) : ℝ) := by
      refine mul_le_mul a1 ?_ (by positivity) (by positivity)
      push_cast at b2 ⊢; linarith
    have e : (X / 1048576) * ((75000 + 80700 * X / 1048576 + 1 : ℕ) : ℝ) = (((75000 + 80700 * X / 1048576 + 1) * X : ℕ) : ℝ) / (1048576 : ℕ) := by push_cast; ring
    rw [e] at this
    have := this.trans a3
    rw [hc]; push_cast at this ⊢; linarith
  have b4 : (1 + x ^ 2 * (1 / 6 + x ^ 2 * (0.075 + 0.0807 * x ^ 2))) * 10 ^ 6 ≤ (1000000 + c * X / 1048576 + 1 : ℕ) := by
    have : x ^ 2 * ((1 / 6 + x ^ 2 * (0.075 + 0.0807 * x ^ 2)) * 10 ^ 6) ≤ (X / 1048576) * c := mul_le_mul a1 b3 (by positivity) (by positivity)
    have e : ((X:ℝ) / 1048576) * c = ((c * X : ℕ) : ℝ) / (1048576 : ℕ) := by push_cast; ring
    rw [e] at this
    have := this.trans a4
    push_cast at this ⊢; linarith
  rw [← hx, le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left b4 (Nat.cast_nonneg (α := ℝ) m)
  have e : (m:ℝ) = x * 1048576 := by rw [hx]; field_simp
  rw [Nat.cast_mul]
  calc _ = (m:ℝ) * ((1 + x ^ 2 * (1 / 6 + x ^ 2 * (0.075 + 0.0807 * x ^ 2))) * 10 ^ 6) := by rw [e]; ring
    _ ≤ _ := this

/-- The angle `β` lies before the one with cosine `C / D` and sine `Sn / D`. -/
structure Before (c s : ℝ) (C Sn D : ℕ) : Prop where
  c0 : 0 ≤ c
  s0 : 0 ≤ s
  one : s ^ 2 + c ^ 2 = 1
  pos : 0 < Sn
  half : (Sn:ℝ) * (1 - c) ≤ s * (D - C)
  sine : s * C ≤ c * Sn

lemma Before.turn {c s : ℝ} {C Sn D : ℕ} (h : Before c s C Sn D) {t X : ℝ} (t1 : 1 < t) (hX : t * c + s * X ≤ 1) : t * C + Sn * X ≤ D := by
  have s1 : 0 < s := by
    rcases h.s0.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have o := h.one
      rw [← h'] at o hX
      have : c = 1 := by nlinarith [h.c0]
      rw [this] at hX; linarith
  have p : (0:ℝ) < Sn := by exact_mod_cast h.pos
  have h1 := mul_le_mul_of_nonneg_left hX p.le
  have h2 := mul_le_mul_of_nonneg_left h.sine (by linarith : 0 ≤ t - 1)
  have h3 := h.half
  have : s * (t * C + Sn * X) ≤ s * D := by nlinarith
  exact le_of_mul_le_mul_left this s1

/-- One interval of heights. -/
lemma cell_ok {β s : ℝ} {C Sn D : ℕ} (hB : Before (cos β) (sin β) C Sn D) {i : ℕ} {r : ℕ × ℕ} (h : rowOk i r = true) :
    π * dir.real (Nn β s ∩ {p | ht (ax 1) p ∈ Ico (z1 * (1 + i / 1000)) (z1 * (1 + (i + 1) / 1000))}) ≤
      z1 / 1000 * (2 * (pp (min (qn C Sn D i r.2) r.1) / (1048576 * 10 ^ 6))) := by
  obtain ⟨m, R⟩ := r
  simp only [rowOk, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h ⊢
  obtain ⟨⟨⟨R0, m1⟩, hR⟩, hm⟩ := h
  have zp := z1_pos
  have zq := z1_sq
  set M := min (qn C Sn D i R) m with hMdef
  have mr : (M : ℝ) / 1048576 ≤ 0.3832 := by
    have : M * 10000 ≤ 3832 * 1048576 := le_trans (Nat.mul_le_mul_right _ (min_le_right _ _)) m1
    have : (M:ℝ) * 10000 ≤ 3832 * 1048576 := by exact_mod_cast this
    rw [div_le_iff₀ (by norm_num)]; linarith
  have key := pp_ok mr
  have w0 : 0 ≤ arcsin (((M : ℕ) : ℝ) / 1048576) := arcsin_nonneg.2 (by positivity)
  have c := cell_le (β := β) (s := s) (lo := z1 * (1 + i / 1000)) (hi := z1 * (1 + (i + 1) / 1000)) (w := 2 * arcsin ((M : ℝ) / 1048576)) (mul_le_mul_of_nonneg_left (by linarith) zp.le) (by linarith) ?_
  · refine c.trans ?_
    rw [show z1 * (1 + ((i:ℝ) + 1) / 1000) - z1 * (1 + i / 1000) = z1 / 1000 by ring]
    gcongr
  intro z hz u hu u' hu' q q'
  -- `t = √3 z`
  have h3 : √3 * z1 = 1 := by unfold z1; exact mul_inv_cancel₀ (by positivity)
  have s3 : (0:ℝ) < √3 := by positivity
  have s3' : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  obtain ⟨t, ht⟩ : ∃ t, t = √3 * z := ⟨_, rfl⟩
  have t2 : 3 * z ^ 2 = t ^ 2 := by rw [ht, mul_pow, s3']
  have ta : 1 + (i:ℝ) / 1000 ≤ t := by
    have := mul_le_mul_of_nonneg_left hz.1 s3.le
    rw [← mul_assoc, h3, one_mul] at this; rw [ht]; exact this
  have tb : t ≤ 1 + ((i:ℝ) + 1) / 1000 := by
    have := mul_le_mul_of_nonneg_left hz.2.le s3.le
    rw [← mul_assoc, h3, one_mul] at this; rw [ht]; exact this
  have i0 : (0:ℝ) ≤ i := by positivity
  have t1 : 1 ≤ t := by linarith [div_nonneg i0 (by norm_num : (0:ℝ) ≤ 1000)]
  have t1' : 1 < t := by
    have := q.1; rw [t2] at this
    by_contra hh; nlinarith
  -- what `Q` says about one azimuth
  have one : ∀ u, Q β s z u → (3 - t ^ 2) * cos u ^ 2 < 2 - t ^ 2 ∧ t * cos β + sin β * (√(3 - t ^ 2) * |cos u|) ≤ 1 := by
    rintro u ⟨-, a, -, -, b⟩
    have o := sin_sq_add_cos_sq u
    constructor
    · have : 3 * ((1 - z ^ 2) * sin u ^ 2) = (3 - t ^ 2) * (1 - cos u ^ 2) := by rw [← t2]; linear_combination 3 * (1 - z ^ 2) * o
      rw [this] at a; linarith
    · have e : √3 * √((1 - z ^ 2) * cos u ^ 2) = √(3 - t ^ 2) * |cos u| := by
        rw [← sqrt_mul (by norm_num), ← sqrt_sq_eq_abs, ← sqrt_mul' _ (sq_nonneg _), ← t2]; congr 1; ring
      rw [← e]; rw [ht]; linarith
  have t3 : t ^ 2 < 2 := by
    by_contra hh
    have a := q.2.1
    have o := sin_sq_add_cos_sq u
    have : 3 * ((1 - z ^ 2) * sin u ^ 2) = (3 - t ^ 2) * sin u ^ 2 := by rw [← t2]; ring
    rw [this] at a
    have := not_lt.1 hh
    nlinarith [sq_nonneg (sin u), sq_nonneg (cos u), mul_nonneg (by linarith : 0 ≤ t ^ 2 - 2) (sq_nonneg (sin u))]
  have hR' : ((R:ℝ) / 1048576) ^ 2 ≤ 3 - t ^ 2 := by
    have a : (R:ℝ) ^ 2 * 1000000 ≤ ((3000000 - min ((1001 + i) ^ 2) 2000000 : ℕ) : ℝ) * 1048576 ^ 2 := by exact_mod_cast hR
    rw [Nat.cast_sub ((min_le_right _ _).trans (by norm_num)), Nat.cast_min] at a
    push_cast at a
    have b : 1000000 * t ^ 2 ≤ min ((1001 + (i:ℝ)) ^ 2) 2000000 := by
      refine le_min ?_ (by linarith)
      have : 1000 * t ≤ 1001 + i := by linarith
      calc 1000000 * t ^ 2 = (1000 * t) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by linarith) this 2
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  have Rr : (R:ℝ) / 1048576 ≤ √(3 - t ^ 2) := le_sqrt_of_sq_le hR'
  have Rp : (0:ℝ) < R := by exact_mod_cast R0
  have Sp : (0:ℝ) < Sn := by exact_mod_cast hB.pos
  rcases le_total (qn C Sn D i R) m with le | le
  · -- the ray `y` counts
    rw [hMdef, min_eq_left le]
    have near : ∀ u, Q β s z u → |cos u| ≤ (qn C Sn D i R : ℝ) / 1048576 := by
      intro u h
      have a := (one u h).2
      have b : t * cos β + sin β * ((R:ℝ) / 1048576 * |cos u|) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Rr (abs_nonneg (cos u))) hB.s0
        linarith
      have c := hB.turn t1' b
      have d : (1000 * D - (1000 + i) * C : ℝ) ≤ ((1000 * D - (1000 + i) * C : ℕ) : ℝ) := by
        have k : 1000 * D ≤ (1000 * D - (1000 + i) * C) + (1000 + i) * C := by omega
        have k' : (1000 * D : ℝ) ≤ ((1000 * D - (1000 + i) * C : ℕ) : ℝ) + (1000 + i) * C := by exact_mod_cast k
        linarith
      have e : (1000 + (i:ℝ)) * C ≤ 1000 * (t * C) := by
        have : 1000 + (i:ℝ) ≤ 1000 * t := by linarith
        have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) C)
        linarith
      have f := div_up ((1000 * D - (1000 + i) * C) * 1048576 ^ 2) (1000 * R * Sn) (by have := hB.pos; positivity)
      have g : |cos u| * 1048576 ≤ (((1000 * D - (1000 + i) * C) * 1048576 ^ 2 : ℕ) : ℝ) / (1000 * R * Sn : ℕ) := by
        rw [le_div_iff₀ (by have := hB.pos; positivity)]
        rw [Nat.cast_mul]
        push_cast [-Nat.cast_sub]
        have h1 : 1000 * (Sn * ((R:ℝ) / 1048576 * |cos u|)) ≤ ((1000 * D - (1000 + i) * C : ℕ) : ℝ) := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ 1048576 ^ 2)
        calc _ = 1000 * (Sn * ((R:ℝ) / 1048576 * |cos u|)) * 1048576 ^ 2 := by ring
          _ ≤ _ := by linarith [h2]
      rw [le_div_iff₀ (by norm_num)]
      unfold qn; push_cast [-Nat.cast_sub] at f g ⊢; linarith
    exact arc_near hu hu' (near u q) (near u' q')
  · rw [hMdef, min_eq_right le]
    have m0 : (0:ℝ) ≤ (m:ℝ) / 1048576 := by positivity
    rcases hm with hm | ⟨⟨h2, h4⟩, h5⟩
    · -- the ray `x` counts
      have near : ∀ u, Q β s z u → |cos u| ≤ (m:ℝ) / 1048576 := by
        intro u h
        have a := (one u h).1
        refine abs_le_of_sq_le_sq' ?_ m0 |> abs_le.2
        set A := (1000 + (i:ℝ)) ^ 2 / 1000000 with hA
        have At : A ≤ t ^ 2 := by
          rw [hA, div_le_iff₀ (by norm_num)]
          have : 1000 + (i:ℝ) ≤ 1000 * t := by linarith
          calc _ ≤ (1000 * t) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
            _ = _ := by ring
        have A2 : (1000 + i) ^ 2 ≤ 2000000 := by
          have : ((1000 + i : ℕ) : ℝ) ^ 2 ≤ 2000000 := by rw [hA, div_le_iff₀ (by norm_num)] at At; push_cast; linarith
          exact_mod_cast this
        have b : ((2000000 - (1000 + i) ^ 2 : ℕ) : ℝ) * 1048576 ^ 2 ≤ m ^ 2 * ((3000000 - (1000 + i) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hm
        rw [Nat.cast_sub A2, Nat.cast_sub (by omega)] at b
        push_cast at b
        have b' : (2 - A) ≤ ((m:ℝ) / 1048576) ^ 2 * (3 - A) := by
          rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), hA]; linarith
        have c1 : cos u ^ 2 ≤ 1 := cos_sq_le_one u
        have : (3 - A) * cos u ^ 2 ≤ (3 - A) * ((m:ℝ) / 1048576) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 At) (sub_nonneg.2 c1)]
        exact le_of_mul_le_mul_left this (by linarith)
      exact arc_near hu hu' (near u q) (near u' q')
    · -- the marks count
      set B := (1001 + (i:ℝ)) ^ 2 / 1000000 with hB'
      have Bt : t ^ 2 ≤ B := by
        rw [hB', le_div_iff₀ (by norm_num)]
        have : 1000 * t ≤ 1001 + (i:ℝ) := by linarith
        calc _ = (1000 * t) ^ 2 := by ring
          _ ≤ _ := pow_le_pow_left₀ (by linarith) this 2
      have B2 : B ≤ 2 := by
        rw [hB', div_le_iff₀ (by norm_num)]
        have : ((1001 + i : ℕ) : ℝ) ^ 2 ≤ 2000000 := by exact_mod_cast h4
        push_cast at this; linarith
      set x := (m:ℝ) / 1048576 with hx
      have x2 : 2 * x ^ 2 ≤ 1 := by
        have : (2:ℝ) * m ^ 2 ≤ 1048576 ^ 2 := by exact_mod_cast h2
        rw [hx, div_pow, ← mul_div_assoc, div_le_one (by positivity)]; exact this
      have b : ((1048576 ^ 2 - 2 * m ^ 2 : ℕ) : ℝ) ^ 2 * ((3000000 - (1001 + i) ^ 2 : ℕ) : ℝ) ^ 2 ≤ 4 * ((2000000 - (1001 + i) ^ 2 : ℕ) : ℝ) * 1000000 * 1048576 ^ 4 := by
        exact_mod_cast h5
      rw [Nat.cast_sub h2, Nat.cast_sub h4, Nat.cast_sub (by omega)] at b
      push_cast at b
      have em : (m:ℝ) = x * 1048576 := by rw [hx]; field_simp
      have eB : (1001 + (i:ℝ)) ^ 2 = B * 1000000 := by rw [hB']; field_simp
      rw [em, eB] at b
      have b' : (1 - 2 * x ^ 2) ^ 2 * (3 - B) ^ 2 ≤ 4 * (2 - B) := by
        have p : (0:ℝ) < 1048576 ^ 4 * 1000000 ^ 2 := by positivity
        refine le_of_mul_le_mul_right ?_ p
        linear_combination b
      refine arc_mark hu hu' q q' m0 x2 ?_
      rw [show (3 - 3 * z ^ 2) = 3 - t ^ 2 by rw [t2], t2]
      have p : 0 < (3 - B) ^ 2 := by have : 0 < 3 - B := by linarith
                                     positivity
      refine le_of_mul_le_mul_right ?_ p
      have g1 := mul_le_mul_of_nonneg_right b' (sq_nonneg (3 - t ^ 2))
      have t4 : 1 ≤ t ^ 2 := one_le_pow₀ t1
      have g2 : 0 ≤ (B - t ^ 2) * (1 - (2 - t ^ 2) * (2 - B)) := by
        refine mul_nonneg (by linarith) ?_
        have : (2 - t ^ 2) * (2 - B) ≤ 1 * 1 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
        linarith
      linear_combination g1 + 4 * g2

lemma sum_ok {β s : ℝ} {C Sn D : ℕ} (hB : Before (cos β) (sin β) C Sn D) : ∀ (L : List (ℕ × ℕ)) (i : ℕ), rowsOk i L = true →
    π * dir.real (Nn β s ∩ {p | ht (ax 1) p ∈ Ico (z1 * (1 + i / 1000)) (z1 * (1 + (i + L.length) / 1000))}) ≤
      z1 / 1000 * (2 * (sm C Sn D i L / (1048576 * 10 ^ 6)))
  | [], i, _ => by simp [sm]
  | r :: L, i, h => by
    simp only [rowsOk, Bool.and_eq_true] at h
    have a := cell_ok (s := s) hB h.1
    have b := sum_ok (s := s) hB L (i + 1) h.2
    have sub : Nn β s ∩ {p | ht (ax 1) p ∈ Ico (z1 * (1 + i / 1000)) (z1 * (1 + (i + (r :: L).length) / 1000))} ⊆
        (Nn β s ∩ {p | ht (ax 1) p ∈ Ico (z1 * (1 + i / 1000)) (z1 * (1 + (i + 1) / 1000))}) ∪
        (Nn β s ∩ {p | ht (ax 1) p ∈ Ico (z1 * (1 + (i + 1 : ℕ) / 1000)) (z1 * (1 + ((i + 1 : ℕ) + L.length) / 1000))}) := by
      rintro p ⟨hp, h1, h2⟩
      rcases lt_or_ge (ht (ax 1) p) (z1 * (1 + (i + 1) / 1000)) with g | g
      · exact Or.inl ⟨hp, h1, g⟩
      · refine Or.inr ⟨hp, by push_cast; exact g, ?_⟩
        simp only [List.length_cons] at h2
        push_cast at h2 ⊢
        rwa [show (i:ℝ) + 1 + L.length = i + (L.length + 1) by ring]
    have c := (measureReal_mono (μ := dir) sub).trans (measureReal_union_le _ _)
    have c := (mul_le_mul_of_nonneg_left c pi_pos.le).trans_eq (mul_add _ _ _)
    refine c.trans ((add_le_add a b).trans (le_of_eq ?_))
    simp only [sm, fc_eq]; push_cast; ring

lemma nn_ok {β s : ℝ} {C Sn D : ℕ} (hB : Before (cos β) (sin β) C Sn D) : π * KK β s ≤ z1 / 1000 * (2 * (sm C Sn D 0 tab / (1048576 * 10 ^ 6))) := by
  have a := sum_ok (s := s) hB tab 0 rows_ok
  refine (mul_le_mul_of_nonneg_left ((KK_le hB.c0 hB.s0).trans (measureReal_mono ?_)) pi_pos.le).trans a
  intro p hp
  refine ⟨hp, ?_⟩
  have p0 : p ≠ 0 := by
    rintro rfl
    have := hp.1.1.1; simp [Cand] at this
  obtain ⟨h1, h2, -⟩ := (char p0 (az_azim fr' p0)).1 hp
  have hz := ht_mem fr.na p
  set z := ht (ax 1) p
  have zp := z1_pos; have zq := z1_sq
  have o := sin_sq_add_cos_sq (azim (-ax 2) (ax 0) p)
  constructor
  · simp only [Nat.cast_zero, zero_div, add_zero, mul_one]
    refine (abs_le_of_sq_le_sq' ?_ hz.1).2; rw [zq]; linarith
  · rw [tab_len]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, zq]
    have : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have : (1 - z ^ 2) * sin (azim (-ax 2) (ax 0) p) ^ 2 ≤ 1 - z ^ 2 := mul_le_of_le_one_right this (sin_sq_le_one _)
    norm_num; linarith

lemma z1_le : z1 ≤ 0.5773503 := by
  refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2; rw [z1_sq]; norm_num

/-- One interval of `β`: `T = tan (β/2)`. -/
lemma ok_sound {k0 k1 : ℕ} (h : ok k0 k1 = true) {β T : ℝ} (c0 : 0 ≤ cos β) (s0 : 0 ≤ sin β) (T0 : 0 ≤ T) (T1 : T ≤ 1)
    (hc : cos β * (1 + T ^ 2) = 1 - T ^ 2) (hs : sin β * (1 + T ^ 2) = 2 * T) (h0 : k0 ≤ T * 16384) (h1 : T * 16384 ≤ k1) (s s' : ℝ) :
    10 ^ 7 / 2 * (KK β s + KK (π / 2 - β) s') ≤ 131713 := by
  simp only [ok, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨p1, l1⟩, l0⟩, h⟩ := h
  have pT : 0 < 1 + T ^ 2 := by positivity
  have o := sin_sq_add_cos_sq β
  have q1 : k1 ^ 2 ≤ 16384 ^ 2 := Nat.pow_le_pow_left l1.le 2
  have q0 : k0 ^ 2 < 16384 ^ 2 := Nat.pow_lt_pow_left l0 two_ne_zero
  have r1 : (k1:ℝ) < 16384 := by exact_mod_cast l1
  have r0 : (k0:ℝ) < 16384 := by exact_mod_cast l0
  have k1p : (0:ℝ) < k1 := by exact_mod_cast p1
  have k0p : (0:ℝ) ≤ k0 := by positivity
  have B1 : Before (cos β) (sin β) (16384 ^ 2 - k1 ^ 2) (2 * k1 * 16384) (16384 ^ 2 + k1 ^ 2) := by
    refine ⟨c0, s0, o, by positivity, ?_, ?_⟩ <;> rw [Nat.cast_sub q1] <;> push_cast <;> refine le_of_mul_le_mul_right ?_ pT
    · have g : 0 ≤ T * k1 * (k1 - T * 16384) := mul_nonneg (by positivity) (by linarith)
      linear_combination 4 * g - (2 * k1 * 16384) * hc - 2 * k1 ^ 2 * hs
    · have g : 0 ≤ (k1 - T * 16384) * (16384 + T * k1) := mul_nonneg (by linarith) (by positivity)
      linear_combination 2 * g + (16384 ^ 2 - k1 ^ 2 : ℝ) * hs - (2 * k1 * 16384) * hc
  have B0 : Before (cos (π / 2 - β)) (sin (π / 2 - β)) (2 * k0 * 16384) (16384 ^ 2 - k0 ^ 2) (16384 ^ 2 + k0 ^ 2) := by
    rw [cos_pi_div_two_sub, sin_pi_div_two_sub]
    refine ⟨s0, c0, by rw [add_comm]; exact o, by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub q0.le] <;> push_cast <;> refine le_of_mul_le_mul_right ?_ pT
    · have g : 0 ≤ (16384 - k0) * (1 - T) * (T * 16384 - k0) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linear_combination 2 * g - (16384 ^ 2 - k0 ^ 2 : ℝ) * hs - (16384 - k0 : ℝ) ^ 2 * hc
    · have g : 0 ≤ (T * 16384 - k0) * (16384 + T * k0) := mul_nonneg (by linarith) (by positivity)
      linear_combination 2 * g + (2 * k0 * 16384) * hc - (16384 ^ 2 - k0 ^ 2 : ℝ) * hs
  have a := nn_ok (s := s) B1
  have b := nn_ok (s := s') B0
  set S1 := sm (16384 ^ 2 - k1 ^ 2) (2 * k1 * 16384) (16384 ^ 2 + k1 ^ 2) 0 tab
  set S0 := sm (2 * k0 * 16384) (16384 ^ 2 - k0 ^ 2) (16384 ^ 2 + k0 ^ 2) 0 tab
  have h' : ((S1:ℝ) + S0) * (10 ^ 7 * 5773503) ≤ 131713 * 3141592 * (1000 * 1048576 * 10 ^ 7) := by exact_mod_cast h
  clear_value S1 S0
  clear h
  have hπ := pi_gt_d6
  have e : π * (KK β s + KK (π / 2 - β) s') ≤ z1 / 1000 * (2 * ((S1 + S0) / (1048576 * 10 ^ 6))) := by
    calc _ = π * KK β s + π * KK (π / 2 - β) s' := by ring
      _ ≤ _ := add_le_add a b
      _ = _ := by ring
  have e2 : z1 / 1000 * (2 * (((S1:ℝ) + S0) / (1048576 * 10 ^ 6))) ≤ 0.5773503 / 1000 * (2 * (((S1:ℝ) + S0) / (1048576 * 10 ^ 6))) := by
    have := z1_le; gcongr
  have e3 : 0.5773503 / 1000 * (2 * (((S1:ℝ) + S0) / (1048576 * 10 ^ 6))) ≤ 131713 * 3.141592 * 2 / 10 ^ 7 := by
    norm_num at h' ⊢; linarith
  by_contra hh
  have hh := not_le.1 hh
  have : π * (131713 * 2 / 10 ^ 7) < π * (KK β s + KK (π / 2 - β) s') := mul_lt_mul_of_pos_left (by linarith) pi_pos
  have k : 3.141592 * (131713 * 2 / 10 ^ 7) < π * (131713 * 2 / 10 ^ 7) := mul_lt_mul_of_pos_right hπ (by norm_num)
  linarith

lemma all_sound : ∀ (L : List ℕ) (a : ℕ), allOk (a :: L) = true → ∀ X : ℝ, a ≤ X → X ≤ ((a :: L).getLast (by simp) : ℕ) → X ≠ a →
    ∃ k0 k1, ok k0 k1 = true ∧ (k0:ℝ) ≤ X ∧ X ≤ k1
  | [], a, _, X, h0, h1, ne => absurd (le_antisymm (by simpa using h1) h0) ne
  | b :: L, a, h, X, h0, h1, ne => by
    simp only [allOk, Bool.and_eq_true] at h
    by_cases hb : X ≤ b
    · exact ⟨a, b, h.1, h0, hb⟩
    · have hb := not_le.1 hb
      exact all_sound L b h.2 X hb.le (by simpa using h1) hb.ne'

/-- The first half of the angles. -/
lemma low {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ π / 4) (s s' : ℝ) : 10 ^ 7 / 2 * (KK β s + KK (π / 2 - β) s') ≤ 131713 := by
  have hπ := pi_pos
  have s0 : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi b0 (by linarith)
  have cs : sin β ≤ cos β := by
    rw [← cos_pi_div_two_sub]; exact cos_le_cos_of_nonneg_of_le_pi b0 (by linarith) (by linarith)
  have o := sin_sq_add_cos_sq β
  have c0 : 0 ≤ cos β := s0.trans cs
  have p : 0 < 1 + cos β := by linarith
  obtain ⟨T, hT⟩ : ∃ T, T = sin β / (1 + cos β) := ⟨_, rfl⟩
  have eT : T * (1 + cos β) = sin β := by rw [hT]; field_simp
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have e2 : (1 + T ^ 2) * (1 + cos β) = 2 := by
    refine mul_right_cancel₀ p.ne' ?_
    linear_combination (T * (1 + cos β) + sin β) * eT + o
  have hc : cos β * (1 + T ^ 2) = 1 - T ^ 2 := by linear_combination e2
  have hs : sin β * (1 + T ^ 2) = 2 * T := by rw [← eT]; linear_combination T * e2
  have c1 : 0.7071 ≤ cos β := by
    refine (abs_le_of_sq_le_sq' ?_ c0).2; norm_num; nlinarith
  have s1 : sin β ≤ 0.70711 := by
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2; norm_num; nlinarith
  have T1 : T ≤ 0.42 := by rw [hT, div_le_iff₀ p]; norm_num at c1 s1 ⊢; linarith
  have h0 : ((0:ℕ):ℝ) ≤ T * 16384 := by push_cast; positivity
  have g : ∃ k0 k1, ok k0 k1 = true ∧ (k0:ℝ) ≤ T * 16384 ∧ T * 16384 ≤ k1 := by
    by_cases z : T * 16384 = ((0:ℕ):ℝ)
    · exact ⟨0, 4296, first_ok, h0, by rw [z]; norm_num⟩
    · refine all_sound cuts 0 all_ok _ h0 ?_ z
      rw [cuts_last]
      norm_num at T1 ⊢; linarith
  obtain ⟨k0, k1, h, a, b⟩ := g
  exact ok_sound h c0 s0 T0 (by norm_num at T1; linarith) hc hs a b s s'

/-- **Inequality (3) of 056r**: `C(z) - 2 H(z,y) + C(w) - 2 H(w,y) ≤ 131713`. -/
theorem paired_marks : PairedMarks 131713 := by
  intro β hβ s s'
  rcases le_total β (π / 4) with h | h
  · exact low hβ.1 h s s'
  · have := low (β := π / 2 - β) (by linarith [hβ.2]) (by linarith) s' s
    rw [sub_sub_cancel] at this
    linarith

end TwentyFiveExtra
