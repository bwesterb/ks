import TenBases.Zones

/-! Lower bounds on `E' + S2` for 10 to 17 bases.  Generated numerical instances of
`lower_bound_zones`: threshold `t = 1/(2(1+ρ²))` with rational `ρ`, uniform zones in `[0, ρ]`. -/

namespace TenBases

/-- `T = 10`: threshold `t = 8/17` (≈ 0.47059), `ρ = 1/4`, 16 zones. -/
theorem lower_bound_10 (S : Finset E) (hKS : IsKS S) (hT : (bases S).card = 10) :
    39 ≤ E' S + S2 S := by
  have h := lower_bound_zones (8 / 17) (294373 / 10000000)
    [((1 / 64), 1), ((1 / 32), (24997 / 25000)), ((3 / 64), (6247 / 6250)), ((1 / 16), (99891 / 100000)), ((5 / 64), (49903 / 50000)), ((3 / 32), (99697 / 100000)), ((7 / 64), (24891 / 25000)), ((1 / 8), (6213 / 6250)), ((9 / 64), (24807 / 25000)), ((5 / 32), (49513 / 50000)), ((11 / 64), (49401 / 50000)), ((3 / 16), (19711 / 20000)), ((13 / 64), (6143 / 6250)), ((7 / 32), (97999 / 100000)), ((15 / 64), (97691 / 100000)), ((1 / 4), (48681 / 50000))]
    10 38 (857493 / 1250000) _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [zonesOK]) rfl (by norm_num) (by norm_num)
    (by norm_num [zoneSum, zoneBound, zoneK]) (by norm_num [zoneSum, zoneBound, zoneK])
    S hKS (by exact_mod_cast hT)
  exact h

/-- `T = 11`: threshold `t = 529/1156` (≈ 0.45761), `ρ = 7/23`, 16 zones. -/
theorem lower_bound_11 (S : Finset E) (hKS : IsKS S) (hT : (bases S).card = 11) :
    31 ≤ E' S + S2 S := by
  have h := lower_bound_zones (529 / 1156) (1327 / 31250)
    [((7 / 368), 1), ((7 / 184), (49991 / 50000)), ((21 / 368), (12491 / 12500)), ((7 / 92), (49919 / 50000)), ((35 / 368), (3116 / 3125)), ((21 / 184), (99551 / 100000)), ((49 / 368), (24839 / 25000)), ((7 / 46), (49563 / 50000)), ((63 / 368), (49431 / 50000)), ((35 / 184), (98567 / 100000)), ((77 / 368), (98239 / 100000)), ((21 / 92), (97881 / 100000)), ((91 / 368), (97493 / 100000)), ((49 / 184), (97077 / 100000)), ((105 / 368), (96633 / 100000)), ((7 / 23), (96163 / 100000))]
    11 30 (3382353 / 5000000) _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [zonesOK]) rfl (by norm_num) (by norm_num)
    (by norm_num [zoneSum, zoneBound, zoneK]) (by norm_num [zoneSum, zoneBound, zoneK])
    S hKS (by exact_mod_cast hT)
  exact h

/-- `T = 12`: threshold `t = 512/1145` (≈ 0.44716), `ρ = 11/32`, 8 zones. -/
theorem lower_bound_12 (S : Finset E) (hKS : IsKS S) (hT : (bases S).card = 12) :
    26 ≤ E' S + S2 S := by
  have h := lower_bound_zones (512 / 1145) (132467 / 2500000)
    [((11 / 256), 1), ((11 / 128), (24977 / 25000)), ((33 / 256), (99633 / 100000)), ((11 / 64), (4959 / 5000)), ((55 / 256), (19711 / 20000)), ((33 / 128), (9777 / 10000)), ((77 / 256), (48417 / 50000)), ((11 / 32), (95763 / 100000))]
    12 25 (1337403 / 2000000) _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [zonesOK]) rfl (by norm_num) (by norm_num)
    (by norm_num [zoneSum, zoneBound, zoneK]) (by norm_num [zoneSum, zoneBound, zoneK])
    S hKS (by exact_mod_cast hT)
  exact h

/-- `T = 13`: threshold `t = 32/73` (≈ 0.43836), `ρ = 3/8`, 24 zones. -/
theorem lower_bound_13 (S : Finset E) (hKS : IsKS S) (hT : (bases S).card = 13) :
    24 ≤ E' S + S2 S := by
  have h := lower_bound_zones (32 / 73) (618799 / 10000000)
    [((1 / 64), 1), ((1 / 32), (24997 / 25000)), ((3 / 64), (6247 / 6250)), ((1 / 16), (99891 / 100000)), ((5 / 64), (49903 / 50000)), ((3 / 32), (99697 / 100000)), ((7 / 64), (24891 / 25000)), ((1 / 8), (6213 / 6250)), ((9 / 64), (24807 / 25000)), ((5 / 32), (49513 / 50000)), ((11 / 64), (49401 / 50000)), ((3 / 16), (19711 / 20000)), ((13 / 64), (6143 / 6250)), ((7 / 32), (97999 / 100000)), ((15 / 64), (97691 / 100000)), ((1 / 4), (48681 / 50000)), ((17 / 64), (19403 / 20000)), ((9 / 32), (96649 / 100000)), ((19 / 64), (48133 / 50000)), ((5 / 16), (19173 / 20000)), ((21 / 64), (11931 / 12500)), ((11 / 32), (11877 / 12500)), ((23 / 64), (94569 / 100000)), ((3 / 8), (23527 / 25000))]
    13 23 (413803 / 625000) _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [zonesOK]) rfl (by norm_num) (by norm_num)
    (by norm_num [zoneSum, zoneBound, zoneK]) (by norm_num [zoneSum, zoneBound, zoneK])
    S hKS (by exact_mod_cast hT)
  exact h

/-- `T = 14`: threshold `t = 25/58` (≈ 0.43103), `ρ = 2/5`, 16 zones. -/
theorem lower_bound_14 (S : Finset E) (hKS : IsKS S) (hT : (bases S).card = 14) :
    22 ≤ E' S + S2 S := by
  have h := lower_bound_zones (25 / 58) (692967 / 10000000)
    [((1 / 40), 1), ((1 / 20), (99969 / 100000)), ((3 / 40), (24969 / 25000)), ((1 / 10), (2493 / 2500)), ((1 / 8), (6219 / 6250)), ((3 / 20), (24807 / 25000)), ((7 / 40), (49447 / 50000)), ((1 / 5), (12313 / 12500)), ((9 / 40), (98059 / 100000)), ((1 / 4), (97561 / 100000)), ((11 / 40), (19403 / 20000)), ((3 / 10), (96421 / 100000)), ((13 / 40), (95783 / 100000)), ((7 / 20), (2972 / 3125)), ((3 / 8), (47193 / 50000)), ((2 / 5), (93633 / 100000))]
    14 21 (3282661 / 5000000) _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [zonesOK]) rfl (by norm_num) (by norm_num)
    (by norm_num [zoneSum, zoneBound, zoneK]) (by norm_num [zoneSum, zoneBound, zoneK])
    S hKS (by exact_mod_cast hT)
  exact h

/-- `T = 15`: threshold `t = 361/850` (≈ 0.42471), `ρ = 8/19`, 8 zones. -/
theorem lower_bound_15 (S : Finset E) (hKS : IsKS S) (hT : (bases S).card = 15) :
    20 ≤ E' S + S2 S := by
  have h := lower_bound_zones (361 / 850) (757259 / 10000000)
    [((1 / 19), 1), ((2 / 19), (49931 / 50000)), ((3 / 19), (99451 / 100000)), ((4 / 19), (98777 / 100000)), ((5 / 19), (19571 / 20000)), ((6 / 19), (24177 / 25000)), ((7 / 19), (95359 / 100000)), ((8 / 19), (18767 / 20000))]
    15 19 (6516947 / 10000000) _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [zonesOK]) rfl (by norm_num) (by norm_num)
    (by norm_num [zoneSum, zoneBound, zoneK]) (by norm_num [zoneSum, zoneBound, zoneK])
    S hKS (by exact_mod_cast hT)
  exact h

/-- `T = 16`: threshold `t = 625/1492` (≈ 0.41890), `ρ = 11/25`, 8 zones. -/
theorem lower_bound_16 (S : Finset E) (hKS : IsKS S) (hT : (bases S).card = 16) :
    19 ≤ E' S + S2 S := by
  have h := lower_bound_zones (625 / 1492) (408199 / 5000000)
    [((11 / 200), 1), ((11 / 100), (1997 / 2000)), ((33 / 200), (99401 / 100000)), ((11 / 50), (49333 / 50000)), ((11 / 40), (19533 / 20000)), ((33 / 100), (96421 / 100000)), ((77 / 200), (94963 / 100000)), ((11 / 25), (93323 / 100000))]
    16 18 (1294451 / 2000000) _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [zonesOK]) rfl (by norm_num) (by norm_num)
    (by norm_num [zoneSum, zoneBound, zoneK]) (by norm_num [zoneSum, zoneBound, zoneK])
    S hKS (by exact_mod_cast hT)
  exact h

/-- `T = 17`: threshold `t = 121/292` (≈ 0.41438), `ρ = 5/11`, 8 zones. -/
theorem lower_bound_17 (S : Finset E) (hKS : IsKS S) (hT : (bases S).card = 17) :
    18 ≤ E' S + S2 S := by
  have h := lower_bound_zones (121 / 292) (431267 / 5000000)
    [((5 / 88), 1), ((5 / 44), (99839 / 100000)), ((15 / 88), (99361 / 100000)), ((5 / 22), (98579 / 100000)), ((25 / 88), (48757 / 50000)), ((15 / 44), (48097 / 50000)), ((35 / 88), (23663 / 25000)), ((5 / 11), (92921 / 100000))]
    17 17 (402329 / 625000) _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [zonesOK]) rfl (by norm_num) (by norm_num)
    (by norm_num [zoneSum, zoneBound, zoneK]) (by norm_num [zoneSum, zoneBound, zoneK])
    S hKS (by exact_mod_cast hT)
  exact h

end TenBases
