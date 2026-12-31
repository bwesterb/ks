import OneSide.Ups
import OneSide.Q_c3_0
import OneSide.Q_c3_1
import OneSide.Q_c4a_0
import OneSide.Q_c4c_0
import OneSide.Q_c4d_0
import OneSide.Q_c4d_1
import OneSide.Q_c4e_0
import OneSide.Q_c4e_1
import OneSide.Q_c4t_0
import OneSide.Q_c5_0
import OneSide.Q_c5_1
import OneSide.Q_c5_2
import OneSide.Q_c5_3
import OneSide.Q_c5_4
import OneSide.Q_c6o_0
import OneSide.Q_c6o_1
import OneSide.Q_c6o_2
import OneSide.Q_c6o_3
import OneSide.Q_c6t_0
import OneSide.Q_c6t_1
import OneSide.Q_c6t_2
import OneSide.Q_c6t_3
import OneSide.Q_c6z_0

/-! # The boards hold (written by `gen/all.py`) -/

open TriangleRules BowTies OneCut FifteenActive SeventeenActive

namespace OneSide.Machine

theorem shapes1 : okShapes (gD 1) 1 (gC 1) = true := by decide +kernel
theorem shapes2 : okShapes (gD 2) 2 (gC 2) = true := by decide +kernel
theorem shapes3 : okShapes (gD 3) 3 (gC 3) = true := by decide +kernel
theorem shapes4 : okShapes (gD 4) 4 (gC 4) = true := by decide +kernel
theorem shapes5 : okShapes (gD 5) 5 (gC 5) = true := by decide +kernel
theorem shapes6 : okShapes (gD 6) 6 (gC 6) = true := by decide +kernel
theorem shapes7 : okShapes (gD 7) 7 (gC 7) = true := by decide +kernel
theorem shapes8 : okShapes (gD 8) 8 (gC 8) = true := by decide +kernel
theorem shapes9 : okShapes (gD 9) 9 (gC 9) = true := by decide +kernel
theorem shapes10 : okShapes (gD 10) 10 (gC 10) = true := by decide +kernel

/-- One point. -/
theorem complete1 : Complete (gD 1) (gC 1) 1 0 := by
  intro W _ G hW _ _
  have := Fintype.card_eq_one_iff.1 hW
  obtain ⟨x, hx⟩ := this
  refine ⟨0, by decide, fun _ => x, fun w => ⟨0, by omega, (hx w).symm⟩, fun i hi j hj => ?_⟩
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  exact ⟨fun h => absurd h (G.loopless.irrefl _), fun h => absurd h (by decide +kernel)⟩
theorem complete2 : Complete (gD 2) (gC 2) 2 (gd 2) :=
  complete_succ (d' := gd 1) (by norm_num) complete1 (by decide) shapes1 fun k hk => by
    change k < 1 at hk
    exact up1_0 k (by omega) hk
theorem complete3 : Complete (gD 3) (gC 3) 3 (gd 3) :=
  complete_succ (d' := gd 2) (by norm_num) complete2 (by decide) shapes2 fun k hk => by
    change k < 2 at hk
    exact up2_0 k (by omega) hk
theorem complete4 : Complete (gD 4) (gC 4) 4 (gd 4) :=
  complete_succ (d' := gd 3) (by norm_num) complete3 (by decide) shapes3 fun k hk => by
    change k < 4 at hk
    exact up3_0 k (by omega) hk
theorem complete5 : Complete (gD 5) (gC 5) 5 (gd 5) :=
  complete_succ (d' := gd 4) (by norm_num) complete4 (by decide) shapes4 fun k hk => by
    change k < 8 at hk
    exact up4_0 k (by omega) hk
theorem complete6 : Complete (gD 6) (gC 6) 6 (gd 6) :=
  complete_succ (d' := gd 5) (by norm_num) complete5 (by decide) shapes5 fun k hk => by
    change k < 18 at hk
    exact up5_0 k (by omega) hk
theorem complete7 : Complete (gD 7) (gC 7) 7 (gd 7) :=
  complete_succ (d' := gd 6) (by norm_num) complete6 (by decide) shapes6 fun k hk => by
    change k < 44 at hk
    exact up6_0 k (by omega) hk
theorem complete8 : Complete (gD 8) (gC 8) 8 (gd 8) :=
  complete_succ (d' := gd 7) (by norm_num) complete7 (by decide) shapes7 fun k hk => by
    change k < 117 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact up7_0 k (by omega) h
    exact up7_60 k (by omega) hk
theorem complete9 : Complete (gD 9) (gC 9) 9 (gd 9) :=
  complete_succ (d' := gd 8) (by norm_num) complete8 (by decide) shapes8 fun k hk => by
    change k < 351 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact up8_0 k (by omega) h
    rcases Nat.lt_or_ge k 120 with h | h
    · exact up8_60 k (by omega) h
    rcases Nat.lt_or_ge k 180 with h | h
    · exact up8_120 k (by omega) h
    rcases Nat.lt_or_ge k 240 with h | h
    · exact up8_180 k (by omega) h
    rcases Nat.lt_or_ge k 300 with h | h
    · exact up8_240 k (by omega) h
    exact up8_300 k (by omega) hk
theorem complete10 : Complete (gD 10) (gC 10) 10 (gd 10) :=
  complete_succ (d' := gd 9) (by norm_num) complete9 (by decide) shapes9 fun k hk => by
    change k < 879 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact up9_0 k (by omega) h
    rcases Nat.lt_or_ge k 120 with h | h
    · exact up9_60 k (by omega) h
    rcases Nat.lt_or_ge k 180 with h | h
    · exact up9_120 k (by omega) h
    rcases Nat.lt_or_ge k 240 with h | h
    · exact up9_180 k (by omega) h
    rcases Nat.lt_or_ge k 300 with h | h
    · exact up9_240 k (by omega) h
    rcases Nat.lt_or_ge k 360 with h | h
    · exact up9_300 k (by omega) h
    rcases Nat.lt_or_ge k 420 with h | h
    · exact up9_360 k (by omega) h
    rcases Nat.lt_or_ge k 480 with h | h
    · exact up9_420 k (by omega) h
    rcases Nat.lt_or_ge k 540 with h | h
    · exact up9_480 k (by omega) h
    rcases Nat.lt_or_ge k 600 with h | h
    · exact up9_540 k (by omega) h
    rcases Nat.lt_or_ge k 660 with h | h
    · exact up9_600 k (by omega) h
    rcases Nat.lt_or_ge k 720 with h | h
    · exact up9_660 k (by omega) h
    rcases Nat.lt_or_ge k 780 with h | h
    · exact up9_720 k (by omega) h
    rcases Nat.lt_or_ge k 840 with h | h
    · exact up9_780 k (by omega) h
    exact up9_840 k (by omega) hk

/-- **The lists have all square-free graphs with up to ten points** (at 9 and 10 points: without isolated points, with
all degrees at least 2). -/
theorem hasList : ∀ n, 1 ≤ n → n ≤ 10 → HasList n (gD n) (gC n) := by
  intro n h1 h2
  interval_cases n
  exacts [⟨shapes1, _, by decide, complete1⟩, ⟨shapes2, _, by decide, complete2⟩, ⟨shapes3, _, by decide, complete3⟩, ⟨shapes4, _, by decide, complete4⟩, ⟨shapes5, _, by decide, complete5⟩, ⟨shapes6, _, by decide, complete6⟩, ⟨shapes7, _, by decide, complete7⟩, ⟨shapes8, _, by decide, complete8⟩, ⟨shapes9, _, by decide, complete9⟩, ⟨shapes10, _, by decide, complete10⟩]

theorem full_c3 : FullBoards c3 10 := by
  refine fullBoards_of f_c3 (by norm_num) (fun n h1 h2 => hasList n h1 (by omega)) fun n h1 h2 k hk => ?_
  interval_cases n
  · change k < 1 at hk
    exact c3_1_0 k (by omega) hk
  · change k < 2 at hk
    exact c3_2_0 k (by omega) hk
  · change k < 4 at hk
    exact c3_3_0 k (by omega) hk
  · change k < 8 at hk
    exact c3_4_0 k (by omega) hk
  · change k < 18 at hk
    exact c3_5_0 k (by omega) hk
  · change k < 44 at hk
    exact c3_6_0 k (by omega) hk
  · change k < 117 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c3_7_0 k (by omega) h
    exact c3_7_60 k (by omega) hk
  · change k < 351 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c3_8_0 k (by omega) h
    rcases Nat.lt_or_ge k 120 with h | h
    · exact c3_8_60 k (by omega) h
    rcases Nat.lt_or_ge k 180 with h | h
    · exact c3_8_120 k (by omega) h
    rcases Nat.lt_or_ge k 240 with h | h
    · exact c3_8_180 k (by omega) h
    rcases Nat.lt_or_ge k 300 with h | h
    · exact c3_8_240 k (by omega) h
    exact c3_8_300 k (by omega) hk
  · change k < 879 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c3_9_0 k (by omega) h
    rcases Nat.lt_or_ge k 120 with h | h
    · exact c3_9_60 k (by omega) h
    rcases Nat.lt_or_ge k 180 with h | h
    · exact c3_9_120 k (by omega) h
    rcases Nat.lt_or_ge k 240 with h | h
    · exact c3_9_180 k (by omega) h
    rcases Nat.lt_or_ge k 300 with h | h
    · exact c3_9_240 k (by omega) h
    rcases Nat.lt_or_ge k 360 with h | h
    · exact c3_9_300 k (by omega) h
    rcases Nat.lt_or_ge k 420 with h | h
    · exact c3_9_360 k (by omega) h
    rcases Nat.lt_or_ge k 480 with h | h
    · exact c3_9_420 k (by omega) h
    rcases Nat.lt_or_ge k 540 with h | h
    · exact c3_9_480 k (by omega) h
    rcases Nat.lt_or_ge k 600 with h | h
    · exact c3_9_540 k (by omega) h
    rcases Nat.lt_or_ge k 660 with h | h
    · exact c3_9_600 k (by omega) h
    rcases Nat.lt_or_ge k 720 with h | h
    · exact c3_9_660 k (by omega) h
    rcases Nat.lt_or_ge k 780 with h | h
    · exact c3_9_720 k (by omega) h
    rcases Nat.lt_or_ge k 840 with h | h
    · exact c3_9_780 k (by omega) h
    exact c3_9_840 k (by omega) hk
  · change k < 546 at hk
    rcases Nat.lt_or_ge k 21 with h | h
    · exact c3_10_0 k (by omega) h
    rcases Nat.lt_or_ge k 48 with h | h
    · exact c3_10_21 k (by omega) h
    rcases Nat.lt_or_ge k 73 with h | h
    · exact c3_10_48 k (by omega) h
    rcases Nat.lt_or_ge k 101 with h | h
    · exact c3_10_73 k (by omega) h
    rcases Nat.lt_or_ge k 126 with h | h
    · exact c3_10_101 k (by omega) h
    rcases Nat.lt_or_ge k 151 with h | h
    · exact c3_10_126 k (by omega) h
    rcases Nat.lt_or_ge k 194 with h | h
    · exact c3_10_151 k (by omega) h
    rcases Nat.lt_or_ge k 229 with h | h
    · exact c3_10_194 k (by omega) h
    rcases Nat.lt_or_ge k 258 with h | h
    · exact c3_10_229 k (by omega) h
    rcases Nat.lt_or_ge k 287 with h | h
    · exact c3_10_258 k (by omega) h
    rcases Nat.lt_or_ge k 310 with h | h
    · exact c3_10_287 k (by omega) h
    rcases Nat.lt_or_ge k 338 with h | h
    · exact c3_10_310 k (by omega) h
    rcases Nat.lt_or_ge k 363 with h | h
    · exact c3_10_338 k (by omega) h
    rcases Nat.lt_or_ge k 386 with h | h
    · exact c3_10_363 k (by omega) h
    rcases Nat.lt_or_ge k 411 with h | h
    · exact c3_10_386 k (by omega) h
    rcases Nat.lt_or_ge k 440 with h | h
    · exact c3_10_411 k (by omega) h
    rcases Nat.lt_or_ge k 466 with h | h
    · exact c3_10_440 k (by omega) h
    rcases Nat.lt_or_ge k 490 with h | h
    · exact c3_10_466 k (by omega) h
    rcases Nat.lt_or_ge k 518 with h | h
    · exact c3_10_490 k (by omega) h
    exact c3_10_518 k (by omega) hk

theorem full_c4t : FullBoards c4t 9 := by
  refine fullBoards_of f_c4t (by norm_num) (fun n h1 h2 => hasList n h1 (by omega)) fun n h1 h2 k hk => ?_
  interval_cases n
  · change k < 1 at hk
    exact c4t_1_0 k (by omega) hk
  · change k < 2 at hk
    exact c4t_2_0 k (by omega) hk
  · change k < 4 at hk
    exact c4t_3_0 k (by omega) hk
  · change k < 8 at hk
    exact c4t_4_0 k (by omega) hk
  · change k < 18 at hk
    exact c4t_5_0 k (by omega) hk
  · change k < 44 at hk
    exact c4t_6_0 k (by omega) hk
  · change k < 117 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c4t_7_0 k (by omega) h
    exact c4t_7_60 k (by omega) hk
  · change k < 351 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c4t_8_0 k (by omega) h
    rcases Nat.lt_or_ge k 108 with h | h
    · exact c4t_8_60 k (by omega) h
    rcases Nat.lt_or_ge k 168 with h | h
    · exact c4t_8_108 k (by omega) h
    rcases Nat.lt_or_ge k 228 with h | h
    · exact c4t_8_168 k (by omega) h
    rcases Nat.lt_or_ge k 288 with h | h
    · exact c4t_8_228 k (by omega) h
    rcases Nat.lt_or_ge k 348 with h | h
    · exact c4t_8_288 k (by omega) h
    exact c4t_8_348 k (by omega) hk
  · change k < 879 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c4t_9_0 k (by omega) h
    rcases Nat.lt_or_ge k 79 with h | h
    · exact c4t_9_60 k (by omega) h
    rcases Nat.lt_or_ge k 125 with h | h
    · exact c4t_9_79 k (by omega) h
    rcases Nat.lt_or_ge k 155 with h | h
    · exact c4t_9_125 k (by omega) h
    rcases Nat.lt_or_ge k 174 with h | h
    · exact c4t_9_155 k (by omega) h
    rcases Nat.lt_or_ge k 224 with h | h
    · exact c4t_9_174 k (by omega) h
    rcases Nat.lt_or_ge k 283 with h | h
    · exact c4t_9_224 k (by omega) h
    rcases Nat.lt_or_ge k 336 with h | h
    · exact c4t_9_283 k (by omega) h
    rcases Nat.lt_or_ge k 396 with h | h
    · exact c4t_9_336 k (by omega) h
    rcases Nat.lt_or_ge k 450 with h | h
    · exact c4t_9_396 k (by omega) h
    rcases Nat.lt_or_ge k 506 with h | h
    · exact c4t_9_450 k (by omega) h
    rcases Nat.lt_or_ge k 566 with h | h
    · exact c4t_9_506 k (by omega) h
    rcases Nat.lt_or_ge k 577 with h | h
    · exact c4t_9_566 k (by omega) h
    rcases Nat.lt_or_ge k 637 with h | h
    · exact c4t_9_577 k (by omega) h
    rcases Nat.lt_or_ge k 697 with h | h
    · exact c4t_9_637 k (by omega) h
    rcases Nat.lt_or_ge k 757 with h | h
    · exact c4t_9_697 k (by omega) h
    rcases Nat.lt_or_ge k 817 with h | h
    · exact c4t_9_757 k (by omega) h
    rcases Nat.lt_or_ge k 877 with h | h
    · exact c4t_9_817 k (by omega) h
    exact c4t_9_877 k (by omega) hk

theorem full_c4a : FullBoards c4a 9 := by
  refine fullBoards_of f_c4a (by norm_num) (fun n h1 h2 => hasList n h1 (by omega)) fun n h1 h2 k hk => ?_
  interval_cases n
  · change k < 1 at hk
    exact c4a_1_0 k (by omega) hk
  · change k < 2 at hk
    exact c4a_2_0 k (by omega) hk
  · change k < 4 at hk
    exact c4a_3_0 k (by omega) hk
  · change k < 8 at hk
    exact c4a_4_0 k (by omega) hk
  · change k < 18 at hk
    exact c4a_5_0 k (by omega) hk
  · change k < 44 at hk
    exact c4a_6_0 k (by omega) hk
  · change k < 117 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c4a_7_0 k (by omega) h
    exact c4a_7_60 k (by omega) hk
  · change k < 351 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c4a_8_0 k (by omega) h
    rcases Nat.lt_or_ge k 120 with h | h
    · exact c4a_8_60 k (by omega) h
    rcases Nat.lt_or_ge k 180 with h | h
    · exact c4a_8_120 k (by omega) h
    rcases Nat.lt_or_ge k 240 with h | h
    · exact c4a_8_180 k (by omega) h
    rcases Nat.lt_or_ge k 300 with h | h
    · exact c4a_8_240 k (by omega) h
    exact c4a_8_300 k (by omega) hk
  · change k < 879 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c4a_9_0 k (by omega) h
    rcases Nat.lt_or_ge k 91 with h | h
    · exact c4a_9_60 k (by omega) h
    rcases Nat.lt_or_ge k 151 with h | h
    · exact c4a_9_91 k (by omega) h
    rcases Nat.lt_or_ge k 200 with h | h
    · exact c4a_9_151 k (by omega) h
    rcases Nat.lt_or_ge k 260 with h | h
    · exact c4a_9_200 k (by omega) h
    rcases Nat.lt_or_ge k 320 with h | h
    · exact c4a_9_260 k (by omega) h
    rcases Nat.lt_or_ge k 380 with h | h
    · exact c4a_9_320 k (by omega) h
    rcases Nat.lt_or_ge k 440 with h | h
    · exact c4a_9_380 k (by omega) h
    rcases Nat.lt_or_ge k 500 with h | h
    · exact c4a_9_440 k (by omega) h
    rcases Nat.lt_or_ge k 560 with h | h
    · exact c4a_9_500 k (by omega) h
    rcases Nat.lt_or_ge k 620 with h | h
    · exact c4a_9_560 k (by omega) h
    rcases Nat.lt_or_ge k 680 with h | h
    · exact c4a_9_620 k (by omega) h
    rcases Nat.lt_or_ge k 740 with h | h
    · exact c4a_9_680 k (by omega) h
    rcases Nat.lt_or_ge k 800 with h | h
    · exact c4a_9_740 k (by omega) h
    rcases Nat.lt_or_ge k 860 with h | h
    · exact c4a_9_800 k (by omega) h
    exact c4a_9_860 k (by omega) hk

theorem full_c4c : FullBoards c4c 9 := by
  refine fullBoards_of f_c4c (by norm_num) (fun n h1 h2 => hasList n h1 (by omega)) fun n h1 h2 k hk => ?_
  interval_cases n
  · change k < 1 at hk
    exact c4c_1_0 k (by omega) hk
  · change k < 2 at hk
    exact c4c_2_0 k (by omega) hk
  · change k < 4 at hk
    exact c4c_3_0 k (by omega) hk
  · change k < 8 at hk
    exact c4c_4_0 k (by omega) hk
  · change k < 18 at hk
    exact c4c_5_0 k (by omega) hk
  · change k < 44 at hk
    exact c4c_6_0 k (by omega) hk
  · change k < 117 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c4c_7_0 k (by omega) h
    exact c4c_7_60 k (by omega) hk
  · change k < 351 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c4c_8_0 k (by omega) h
    rcases Nat.lt_or_ge k 120 with h | h
    · exact c4c_8_60 k (by omega) h
    rcases Nat.lt_or_ge k 180 with h | h
    · exact c4c_8_120 k (by omega) h
    rcases Nat.lt_or_ge k 240 with h | h
    · exact c4c_8_180 k (by omega) h
    rcases Nat.lt_or_ge k 300 with h | h
    · exact c4c_8_240 k (by omega) h
    exact c4c_8_300 k (by omega) hk
  · change k < 879 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c4c_9_0 k (by omega) h
    rcases Nat.lt_or_ge k 106 with h | h
    · exact c4c_9_60 k (by omega) h
    rcases Nat.lt_or_ge k 166 with h | h
    · exact c4c_9_106 k (by omega) h
    rcases Nat.lt_or_ge k 215 with h | h
    · exact c4c_9_166 k (by omega) h
    rcases Nat.lt_or_ge k 275 with h | h
    · exact c4c_9_215 k (by omega) h
    rcases Nat.lt_or_ge k 335 with h | h
    · exact c4c_9_275 k (by omega) h
    rcases Nat.lt_or_ge k 395 with h | h
    · exact c4c_9_335 k (by omega) h
    rcases Nat.lt_or_ge k 455 with h | h
    · exact c4c_9_395 k (by omega) h
    rcases Nat.lt_or_ge k 515 with h | h
    · exact c4c_9_455 k (by omega) h
    rcases Nat.lt_or_ge k 575 with h | h
    · exact c4c_9_515 k (by omega) h
    rcases Nat.lt_or_ge k 635 with h | h
    · exact c4c_9_575 k (by omega) h
    rcases Nat.lt_or_ge k 695 with h | h
    · exact c4c_9_635 k (by omega) h
    rcases Nat.lt_or_ge k 755 with h | h
    · exact c4c_9_695 k (by omega) h
    rcases Nat.lt_or_ge k 815 with h | h
    · exact c4c_9_755 k (by omega) h
    rcases Nat.lt_or_ge k 875 with h | h
    · exact c4c_9_815 k (by omega) h
    exact c4c_9_875 k (by omega) hk

theorem full_c4d : FullBoards c4d 9 := by
  refine fullBoards_of f_c4d (by norm_num) (fun n h1 h2 => hasList n h1 (by omega)) fun n h1 h2 k hk => ?_
  interval_cases n
  · change k < 1 at hk
    exact c4d_1_0 k (by omega) hk
  · change k < 2 at hk
    exact c4d_2_0 k (by omega) hk
  · change k < 4 at hk
    exact c4d_3_0 k (by omega) hk
  · change k < 8 at hk
    exact c4d_4_0 k (by omega) hk
  · change k < 18 at hk
    exact c4d_5_0 k (by omega) hk
  · change k < 44 at hk
    exact c4d_6_0 k (by omega) hk
  · change k < 117 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c4d_7_0 k (by omega) h
    exact c4d_7_60 k (by omega) hk
  · change k < 351 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c4d_8_0 k (by omega) h
    rcases Nat.lt_or_ge k 93 with h | h
    · exact c4d_8_60 k (by omega) h
    rcases Nat.lt_or_ge k 148 with h | h
    · exact c4d_8_93 k (by omega) h
    rcases Nat.lt_or_ge k 208 with h | h
    · exact c4d_8_148 k (by omega) h
    rcases Nat.lt_or_ge k 268 with h | h
    · exact c4d_8_208 k (by omega) h
    rcases Nat.lt_or_ge k 328 with h | h
    · exact c4d_8_268 k (by omega) h
    exact c4d_8_328 k (by omega) hk
  · change k < 879 at hk
    rcases Nat.lt_or_ge k 47 with h | h
    · exact c4d_9_0 k (by omega) h
    rcases Nat.lt_or_ge k 70 with h | h
    · exact c4d_9_47 k (by omega) h
    rcases Nat.lt_or_ge k 98 with h | h
    · exact c4d_9_70 k (by omega) h
    rcases Nat.lt_or_ge k 125 with h | h
    · exact c4d_9_98 k (by omega) h
    rcases Nat.lt_or_ge k 150 with h | h
    · exact c4d_9_125 k (by omega) h
    rcases Nat.lt_or_ge k 164 with h | h
    · exact c4d_9_150 k (by omega) h
    rcases Nat.lt_or_ge k 187 with h | h
    · exact c4d_9_164 k (by omega) h
    rcases Nat.lt_or_ge k 224 with h | h
    · exact c4d_9_187 k (by omega) h
    rcases Nat.lt_or_ge k 275 with h | h
    · exact c4d_9_224 k (by omega) h
    rcases Nat.lt_or_ge k 324 with h | h
    · exact c4d_9_275 k (by omega) h
    rcases Nat.lt_or_ge k 344 with h | h
    · exact c4d_9_324 k (by omega) h
    rcases Nat.lt_or_ge k 404 with h | h
    · exact c4d_9_344 k (by omega) h
    rcases Nat.lt_or_ge k 439 with h | h
    · exact c4d_9_404 k (by omega) h
    rcases Nat.lt_or_ge k 476 with h | h
    · exact c4d_9_439 k (by omega) h
    rcases Nat.lt_or_ge k 536 with h | h
    · exact c4d_9_476 k (by omega) h
    rcases Nat.lt_or_ge k 575 with h | h
    · exact c4d_9_536 k (by omega) h
    rcases Nat.lt_or_ge k 593 with h | h
    · exact c4d_9_575 k (by omega) h
    rcases Nat.lt_or_ge k 653 with h | h
    · exact c4d_9_593 k (by omega) h
    rcases Nat.lt_or_ge k 713 with h | h
    · exact c4d_9_653 k (by omega) h
    rcases Nat.lt_or_ge k 769 with h | h
    · exact c4d_9_713 k (by omega) h
    rcases Nat.lt_or_ge k 829 with h | h
    · exact c4d_9_769 k (by omega) h
    exact c4d_9_829 k (by omega) hk

theorem full_c4e : FullBoards c4e 9 := by
  refine fullBoards_of f_c4e (by norm_num) (fun n h1 h2 => hasList n h1 (by omega)) fun n h1 h2 k hk => ?_
  interval_cases n
  · change k < 1 at hk
    exact c4e_1_0 k (by omega) hk
  · change k < 2 at hk
    exact c4e_2_0 k (by omega) hk
  · change k < 4 at hk
    exact c4e_3_0 k (by omega) hk
  · change k < 8 at hk
    exact c4e_4_0 k (by omega) hk
  · change k < 18 at hk
    exact c4e_5_0 k (by omega) hk
  · change k < 44 at hk
    exact c4e_6_0 k (by omega) hk
  · change k < 117 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c4e_7_0 k (by omega) h
    exact c4e_7_60 k (by omega) hk
  · change k < 351 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c4e_8_0 k (by omega) h
    rcases Nat.lt_or_ge k 99 with h | h
    · exact c4e_8_60 k (by omega) h
    rcases Nat.lt_or_ge k 148 with h | h
    · exact c4e_8_99 k (by omega) h
    rcases Nat.lt_or_ge k 208 with h | h
    · exact c4e_8_148 k (by omega) h
    rcases Nat.lt_or_ge k 268 with h | h
    · exact c4e_8_208 k (by omega) h
    rcases Nat.lt_or_ge k 328 with h | h
    · exact c4e_8_268 k (by omega) h
    exact c4e_8_328 k (by omega) hk
  · change k < 879 at hk
    rcases Nat.lt_or_ge k 58 with h | h
    · exact c4e_9_0 k (by omega) h
    rcases Nat.lt_or_ge k 72 with h | h
    · exact c4e_9_58 k (by omega) h
    rcases Nat.lt_or_ge k 111 with h | h
    · exact c4e_9_72 k (by omega) h
    rcases Nat.lt_or_ge k 141 with h | h
    · exact c4e_9_111 k (by omega) h
    rcases Nat.lt_or_ge k 155 with h | h
    · exact c4e_9_141 k (by omega) h
    rcases Nat.lt_or_ge k 168 with h | h
    · exact c4e_9_155 k (by omega) h
    rcases Nat.lt_or_ge k 188 with h | h
    · exact c4e_9_168 k (by omega) h
    rcases Nat.lt_or_ge k 235 with h | h
    · exact c4e_9_188 k (by omega) h
    rcases Nat.lt_or_ge k 279 with h | h
    · exact c4e_9_235 k (by omega) h
    rcases Nat.lt_or_ge k 326 with h | h
    · exact c4e_9_279 k (by omega) h
    rcases Nat.lt_or_ge k 344 with h | h
    · exact c4e_9_326 k (by omega) h
    rcases Nat.lt_or_ge k 404 with h | h
    · exact c4e_9_344 k (by omega) h
    rcases Nat.lt_or_ge k 438 with h | h
    · exact c4e_9_404 k (by omega) h
    rcases Nat.lt_or_ge k 473 with h | h
    · exact c4e_9_438 k (by omega) h
    rcases Nat.lt_or_ge k 533 with h | h
    · exact c4e_9_473 k (by omega) h
    rcases Nat.lt_or_ge k 571 with h | h
    · exact c4e_9_533 k (by omega) h
    rcases Nat.lt_or_ge k 577 with h | h
    · exact c4e_9_571 k (by omega) h
    rcases Nat.lt_or_ge k 586 with h | h
    · exact c4e_9_577 k (by omega) h
    rcases Nat.lt_or_ge k 646 with h | h
    · exact c4e_9_586 k (by omega) h
    rcases Nat.lt_or_ge k 706 with h | h
    · exact c4e_9_646 k (by omega) h
    rcases Nat.lt_or_ge k 766 with h | h
    · exact c4e_9_706 k (by omega) h
    rcases Nat.lt_or_ge k 826 with h | h
    · exact c4e_9_766 k (by omega) h
    exact c4e_9_826 k (by omega) hk

theorem full_c5 : FullBoards c5 10 := by
  refine fullBoards_of f_c5 (by norm_num) (fun n h1 h2 => hasList n h1 (by omega)) fun n h1 h2 k hk => ?_
  interval_cases n
  · change k < 1 at hk
    exact c5_1_0 k (by omega) hk
  · change k < 2 at hk
    exact c5_2_0 k (by omega) hk
  · change k < 4 at hk
    exact c5_3_0 k (by omega) hk
  · change k < 8 at hk
    exact c5_4_0 k (by omega) hk
  · change k < 18 at hk
    exact c5_5_0 k (by omega) hk
  · change k < 44 at hk
    exact c5_6_0 k (by omega) hk
  · change k < 117 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c5_7_0 k (by omega) h
    exact c5_7_60 k (by omega) hk
  · change k < 351 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c5_8_0 k (by omega) h
    rcases Nat.lt_or_ge k 120 with h | h
    · exact c5_8_60 k (by omega) h
    rcases Nat.lt_or_ge k 180 with h | h
    · exact c5_8_120 k (by omega) h
    rcases Nat.lt_or_ge k 240 with h | h
    · exact c5_8_180 k (by omega) h
    rcases Nat.lt_or_ge k 300 with h | h
    · exact c5_8_240 k (by omega) h
    exact c5_8_300 k (by omega) hk
  · change k < 879 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c5_9_0 k (by omega) h
    rcases Nat.lt_or_ge k 79 with h | h
    · exact c5_9_60 k (by omega) h
    rcases Nat.lt_or_ge k 128 with h | h
    · exact c5_9_79 k (by omega) h
    rcases Nat.lt_or_ge k 171 with h | h
    · exact c5_9_128 k (by omega) h
    rcases Nat.lt_or_ge k 209 with h | h
    · exact c5_9_171 k (by omega) h
    rcases Nat.lt_or_ge k 235 with h | h
    · exact c5_9_209 k (by omega) h
    rcases Nat.lt_or_ge k 283 with h | h
    · exact c5_9_235 k (by omega) h
    rcases Nat.lt_or_ge k 343 with h | h
    · exact c5_9_283 k (by omega) h
    rcases Nat.lt_or_ge k 403 with h | h
    · exact c5_9_343 k (by omega) h
    rcases Nat.lt_or_ge k 463 with h | h
    · exact c5_9_403 k (by omega) h
    rcases Nat.lt_or_ge k 523 with h | h
    · exact c5_9_463 k (by omega) h
    rcases Nat.lt_or_ge k 583 with h | h
    · exact c5_9_523 k (by omega) h
    rcases Nat.lt_or_ge k 643 with h | h
    · exact c5_9_583 k (by omega) h
    rcases Nat.lt_or_ge k 703 with h | h
    · exact c5_9_643 k (by omega) h
    rcases Nat.lt_or_ge k 763 with h | h
    · exact c5_9_703 k (by omega) h
    rcases Nat.lt_or_ge k 823 with h | h
    · exact c5_9_763 k (by omega) h
    exact c5_9_823 k (by omega) hk
  · change k < 546 at hk
    rcases Nat.lt_or_ge k 6 with h | h
    · exact c5_10_0 k (by omega) h
    rcases Nat.lt_or_ge k 15 with h | h
    · exact c5_10_6 k (by omega) h
    rcases Nat.lt_or_ge k 21 with h | h
    · exact c5_10_15 k (by omega) h
    rcases Nat.lt_or_ge k 24 with h | h
    · exact c5_10_21 k (by omega) h
    rcases Nat.lt_or_ge k 28 with h | h
    · exact c5_10_24 k (by omega) h
    rcases Nat.lt_or_ge k 35 with h | h
    · exact c5_10_28 k (by omega) h
    rcases Nat.lt_or_ge k 42 with h | h
    · exact c5_10_35 k (by omega) h
    rcases Nat.lt_or_ge k 51 with h | h
    · exact c5_10_42 k (by omega) h
    rcases Nat.lt_or_ge k 63 with h | h
    · exact c5_10_51 k (by omega) h
    rcases Nat.lt_or_ge k 73 with h | h
    · exact c5_10_63 k (by omega) h
    rcases Nat.lt_or_ge k 78 with h | h
    · exact c5_10_73 k (by omega) h
    rcases Nat.lt_or_ge k 83 with h | h
    · exact c5_10_78 k (by omega) h
    rcases Nat.lt_or_ge k 88 with h | h
    · exact c5_10_83 k (by omega) h
    rcases Nat.lt_or_ge k 93 with h | h
    · exact c5_10_88 k (by omega) h
    rcases Nat.lt_or_ge k 102 with h | h
    · exact c5_10_93 k (by omega) h
    rcases Nat.lt_or_ge k 108 with h | h
    · exact c5_10_102 k (by omega) h
    rcases Nat.lt_or_ge k 113 with h | h
    · exact c5_10_108 k (by omega) h
    rcases Nat.lt_or_ge k 120 with h | h
    · exact c5_10_113 k (by omega) h
    rcases Nat.lt_or_ge k 122 with h | h
    · exact c5_10_120 k (by omega) h
    rcases Nat.lt_or_ge k 126 with h | h
    · exact c5_10_122 k (by omega) h
    rcases Nat.lt_or_ge k 129 with h | h
    · exact c5_10_126 k (by omega) h
    rcases Nat.lt_or_ge k 134 with h | h
    · exact c5_10_129 k (by omega) h
    rcases Nat.lt_or_ge k 137 with h | h
    · exact c5_10_134 k (by omega) h
    rcases Nat.lt_or_ge k 141 with h | h
    · exact c5_10_137 k (by omega) h
    rcases Nat.lt_or_ge k 151 with h | h
    · exact c5_10_141 k (by omega) h
    rcases Nat.lt_or_ge k 158 with h | h
    · exact c5_10_151 k (by omega) h
    rcases Nat.lt_or_ge k 162 with h | h
    · exact c5_10_158 k (by omega) h
    rcases Nat.lt_or_ge k 190 with h | h
    · exact c5_10_162 k (by omega) h
    rcases Nat.lt_or_ge k 202 with h | h
    · exact c5_10_190 k (by omega) h
    rcases Nat.lt_or_ge k 217 with h | h
    · exact c5_10_202 k (by omega) h
    rcases Nat.lt_or_ge k 234 with h | h
    · exact c5_10_217 k (by omega) h
    rcases Nat.lt_or_ge k 242 with h | h
    · exact c5_10_234 k (by omega) h
    rcases Nat.lt_or_ge k 246 with h | h
    · exact c5_10_242 k (by omega) h
    rcases Nat.lt_or_ge k 256 with h | h
    · exact c5_10_246 k (by omega) h
    rcases Nat.lt_or_ge k 267 with h | h
    · exact c5_10_256 k (by omega) h
    rcases Nat.lt_or_ge k 278 with h | h
    · exact c5_10_267 k (by omega) h
    rcases Nat.lt_or_ge k 288 with h | h
    · exact c5_10_278 k (by omega) h
    rcases Nat.lt_or_ge k 293 with h | h
    · exact c5_10_288 k (by omega) h
    rcases Nat.lt_or_ge k 298 with h | h
    · exact c5_10_293 k (by omega) h
    rcases Nat.lt_or_ge k 303 with h | h
    · exact c5_10_298 k (by omega) h
    rcases Nat.lt_or_ge k 308 with h | h
    · exact c5_10_303 k (by omega) h
    rcases Nat.lt_or_ge k 313 with h | h
    · exact c5_10_308 k (by omega) h
    rcases Nat.lt_or_ge k 319 with h | h
    · exact c5_10_313 k (by omega) h
    rcases Nat.lt_or_ge k 327 with h | h
    · exact c5_10_319 k (by omega) h
    rcases Nat.lt_or_ge k 334 with h | h
    · exact c5_10_327 k (by omega) h
    rcases Nat.lt_or_ge k 341 with h | h
    · exact c5_10_334 k (by omega) h
    rcases Nat.lt_or_ge k 349 with h | h
    · exact c5_10_341 k (by omega) h
    rcases Nat.lt_or_ge k 352 with h | h
    · exact c5_10_349 k (by omega) h
    rcases Nat.lt_or_ge k 355 with h | h
    · exact c5_10_352 k (by omega) h
    rcases Nat.lt_or_ge k 361 with h | h
    · exact c5_10_355 k (by omega) h
    rcases Nat.lt_or_ge k 366 with h | h
    · exact c5_10_361 k (by omega) h
    rcases Nat.lt_or_ge k 374 with h | h
    · exact c5_10_366 k (by omega) h
    rcases Nat.lt_or_ge k 382 with h | h
    · exact c5_10_374 k (by omega) h
    rcases Nat.lt_or_ge k 385 with h | h
    · exact c5_10_382 k (by omega) h
    rcases Nat.lt_or_ge k 395 with h | h
    · exact c5_10_385 k (by omega) h
    rcases Nat.lt_or_ge k 401 with h | h
    · exact c5_10_395 k (by omega) h
    rcases Nat.lt_or_ge k 407 with h | h
    · exact c5_10_401 k (by omega) h
    rcases Nat.lt_or_ge k 414 with h | h
    · exact c5_10_407 k (by omega) h
    rcases Nat.lt_or_ge k 418 with h | h
    · exact c5_10_414 k (by omega) h
    rcases Nat.lt_or_ge k 427 with h | h
    · exact c5_10_418 k (by omega) h
    rcases Nat.lt_or_ge k 443 with h | h
    · exact c5_10_427 k (by omega) h
    rcases Nat.lt_or_ge k 452 with h | h
    · exact c5_10_443 k (by omega) h
    rcases Nat.lt_or_ge k 460 with h | h
    · exact c5_10_452 k (by omega) h
    rcases Nat.lt_or_ge k 467 with h | h
    · exact c5_10_460 k (by omega) h
    rcases Nat.lt_or_ge k 473 with h | h
    · exact c5_10_467 k (by omega) h
    rcases Nat.lt_or_ge k 480 with h | h
    · exact c5_10_473 k (by omega) h
    rcases Nat.lt_or_ge k 490 with h | h
    · exact c5_10_480 k (by omega) h
    rcases Nat.lt_or_ge k 497 with h | h
    · exact c5_10_490 k (by omega) h
    rcases Nat.lt_or_ge k 506 with h | h
    · exact c5_10_497 k (by omega) h
    rcases Nat.lt_or_ge k 524 with h | h
    · exact c5_10_506 k (by omega) h
    exact c5_10_524 k (by omega) hk

theorem full_c6z : FullBoards c6z 9 := by
  refine fullBoards_of f_c6z (by norm_num) (fun n h1 h2 => hasList n h1 (by omega)) fun n h1 h2 k hk => ?_
  interval_cases n
  · change k < 1 at hk
    exact c6z_1_0 k (by omega) hk
  · change k < 2 at hk
    exact c6z_2_0 k (by omega) hk
  · change k < 4 at hk
    exact c6z_3_0 k (by omega) hk
  · change k < 8 at hk
    exact c6z_4_0 k (by omega) hk
  · change k < 18 at hk
    exact c6z_5_0 k (by omega) hk
  · change k < 44 at hk
    exact c6z_6_0 k (by omega) hk
  · change k < 117 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c6z_7_0 k (by omega) h
    exact c6z_7_60 k (by omega) hk
  · change k < 351 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c6z_8_0 k (by omega) h
    rcases Nat.lt_or_ge k 99 with h | h
    · exact c6z_8_60 k (by omega) h
    rcases Nat.lt_or_ge k 159 with h | h
    · exact c6z_8_99 k (by omega) h
    rcases Nat.lt_or_ge k 219 with h | h
    · exact c6z_8_159 k (by omega) h
    rcases Nat.lt_or_ge k 279 with h | h
    · exact c6z_8_219 k (by omega) h
    rcases Nat.lt_or_ge k 339 with h | h
    · exact c6z_8_279 k (by omega) h
    exact c6z_8_339 k (by omega) hk
  · change k < 879 at hk
    rcases Nat.lt_or_ge k 60 with h | h
    · exact c6z_9_0 k (by omega) h
    rcases Nat.lt_or_ge k 76 with h | h
    · exact c6z_9_60 k (by omega) h
    rcases Nat.lt_or_ge k 81 with h | h
    · exact c6z_9_76 k (by omega) h
    rcases Nat.lt_or_ge k 141 with h | h
    · exact c6z_9_81 k (by omega) h
    rcases Nat.lt_or_ge k 169 with h | h
    · exact c6z_9_141 k (by omega) h
    rcases Nat.lt_or_ge k 185 with h | h
    · exact c6z_9_169 k (by omega) h
    rcases Nat.lt_or_ge k 215 with h | h
    · exact c6z_9_185 k (by omega) h
    rcases Nat.lt_or_ge k 232 with h | h
    · exact c6z_9_215 k (by omega) h
    rcases Nat.lt_or_ge k 269 with h | h
    · exact c6z_9_232 k (by omega) h
    rcases Nat.lt_or_ge k 298 with h | h
    · exact c6z_9_269 k (by omega) h
    rcases Nat.lt_or_ge k 358 with h | h
    · exact c6z_9_298 k (by omega) h
    rcases Nat.lt_or_ge k 418 with h | h
    · exact c6z_9_358 k (by omega) h
    rcases Nat.lt_or_ge k 473 with h | h
    · exact c6z_9_418 k (by omega) h
    rcases Nat.lt_or_ge k 533 with h | h
    · exact c6z_9_473 k (by omega) h
    rcases Nat.lt_or_ge k 593 with h | h
    · exact c6z_9_533 k (by omega) h
    rcases Nat.lt_or_ge k 653 with h | h
    · exact c6z_9_593 k (by omega) h
    rcases Nat.lt_or_ge k 713 with h | h
    · exact c6z_9_653 k (by omega) h
    rcases Nat.lt_or_ge k 773 with h | h
    · exact c6z_9_713 k (by omega) h
    rcases Nat.lt_or_ge k 833 with h | h
    · exact c6z_9_773 k (by omega) h
    exact c6z_9_833 k (by omega) hk

theorem full_c6o : FullBoards c6o 9 := by
  refine fullBoards_of f_c6o (by norm_num) (fun n h1 h2 => hasList n h1 (by omega)) fun n h1 h2 k hk => ?_
  interval_cases n
  · change k < 1 at hk
    exact c6o_1_0 k (by omega) hk
  · change k < 2 at hk
    exact c6o_2_0 k (by omega) hk
  · change k < 4 at hk
    exact c6o_3_0 k (by omega) hk
  · change k < 8 at hk
    exact c6o_4_0 k (by omega) hk
  · change k < 18 at hk
    exact c6o_5_0 k (by omega) hk
  · change k < 44 at hk
    exact c6o_6_0 k (by omega) hk
  · change k < 117 at hk
    rcases Nat.lt_or_ge k 45 with h | h
    · exact c6o_7_0 k (by omega) h
    rcases Nat.lt_or_ge k 105 with h | h
    · exact c6o_7_45 k (by omega) h
    exact c6o_7_105 k (by omega) hk
  · change k < 351 at hk
    rcases Nat.lt_or_ge k 37 with h | h
    · exact c6o_8_0 k (by omega) h
    rcases Nat.lt_or_ge k 59 with h | h
    · exact c6o_8_37 k (by omega) h
    rcases Nat.lt_or_ge k 69 with h | h
    · exact c6o_8_59 k (by omega) h
    rcases Nat.lt_or_ge k 77 with h | h
    · exact c6o_8_69 k (by omega) h
    rcases Nat.lt_or_ge k 105 with h | h
    · exact c6o_8_77 k (by omega) h
    rcases Nat.lt_or_ge k 120 with h | h
    · exact c6o_8_105 k (by omega) h
    rcases Nat.lt_or_ge k 138 with h | h
    · exact c6o_8_120 k (by omega) h
    rcases Nat.lt_or_ge k 150 with h | h
    · exact c6o_8_138 k (by omega) h
    rcases Nat.lt_or_ge k 210 with h | h
    · exact c6o_8_150 k (by omega) h
    rcases Nat.lt_or_ge k 270 with h | h
    · exact c6o_8_210 k (by omega) h
    rcases Nat.lt_or_ge k 330 with h | h
    · exact c6o_8_270 k (by omega) h
    exact c6o_8_330 k (by omega) hk
  · change k < 879 at hk
    rcases Nat.lt_or_ge k 32 with h | h
    · exact c6o_9_0 k (by omega) h
    rcases Nat.lt_or_ge k 37 with h | h
    · exact c6o_9_32 k (by omega) h
    rcases Nat.lt_or_ge k 38 with h | h
    · exact c6o_9_37 k (by omega) h
    rcases Nat.lt_or_ge k 58 with h | h
    · exact c6o_9_38 k (by omega) h
    rcases Nat.lt_or_ge k 63 with h | h
    · exact c6o_9_58 k (by omega) h
    rcases Nat.lt_or_ge k 65 with h | h
    · exact c6o_9_63 k (by omega) h
    rcases Nat.lt_or_ge k 68 with h | h
    · exact c6o_9_65 k (by omega) h
    rcases Nat.lt_or_ge k 71 with h | h
    · exact c6o_9_68 k (by omega) h
    rcases Nat.lt_or_ge k 77 with h | h
    · exact c6o_9_71 k (by omega) h
    rcases Nat.lt_or_ge k 81 with h | h
    · exact c6o_9_77 k (by omega) h
    rcases Nat.lt_or_ge k 98 with h | h
    · exact c6o_9_81 k (by omega) h
    rcases Nat.lt_or_ge k 106 with h | h
    · exact c6o_9_98 k (by omega) h
    rcases Nat.lt_or_ge k 114 with h | h
    · exact c6o_9_106 k (by omega) h
    rcases Nat.lt_or_ge k 125 with h | h
    · exact c6o_9_114 k (by omega) h
    rcases Nat.lt_or_ge k 141 with h | h
    · exact c6o_9_125 k (by omega) h
    rcases Nat.lt_or_ge k 142 with h | h
    · exact c6o_9_141 k (by omega) h
    rcases Nat.lt_or_ge k 146 with h | h
    · exact c6o_9_142 k (by omega) h
    rcases Nat.lt_or_ge k 155 with h | h
    · exact c6o_9_146 k (by omega) h
    rcases Nat.lt_or_ge k 158 with h | h
    · exact c6o_9_155 k (by omega) h
    rcases Nat.lt_or_ge k 163 with h | h
    · exact c6o_9_158 k (by omega) h
    rcases Nat.lt_or_ge k 169 with h | h
    · exact c6o_9_163 k (by omega) h
    rcases Nat.lt_or_ge k 174 with h | h
    · exact c6o_9_169 k (by omega) h
    rcases Nat.lt_or_ge k 185 with h | h
    · exact c6o_9_174 k (by omega) h
    rcases Nat.lt_or_ge k 188 with h | h
    · exact c6o_9_185 k (by omega) h
    rcases Nat.lt_or_ge k 202 with h | h
    · exact c6o_9_188 k (by omega) h
    rcases Nat.lt_or_ge k 215 with h | h
    · exact c6o_9_202 k (by omega) h
    rcases Nat.lt_or_ge k 220 with h | h
    · exact c6o_9_215 k (by omega) h
    rcases Nat.lt_or_ge k 232 with h | h
    · exact c6o_9_220 k (by omega) h
    rcases Nat.lt_or_ge k 257 with h | h
    · exact c6o_9_232 k (by omega) h
    rcases Nat.lt_or_ge k 258 with h | h
    · exact c6o_9_257 k (by omega) h
    rcases Nat.lt_or_ge k 269 with h | h
    · exact c6o_9_258 k (by omega) h
    rcases Nat.lt_or_ge k 277 with h | h
    · exact c6o_9_269 k (by omega) h
    rcases Nat.lt_or_ge k 281 with h | h
    · exact c6o_9_277 k (by omega) h
    rcases Nat.lt_or_ge k 297 with h | h
    · exact c6o_9_281 k (by omega) h
    rcases Nat.lt_or_ge k 298 with h | h
    · exact c6o_9_297 k (by omega) h
    rcases Nat.lt_or_ge k 326 with h | h
    · exact c6o_9_298 k (by omega) h
    rcases Nat.lt_or_ge k 332 with h | h
    · exact c6o_9_326 k (by omega) h
    rcases Nat.lt_or_ge k 339 with h | h
    · exact c6o_9_332 k (by omega) h
    rcases Nat.lt_or_ge k 344 with h | h
    · exact c6o_9_339 k (by omega) h
    rcases Nat.lt_or_ge k 361 with h | h
    · exact c6o_9_344 k (by omega) h
    rcases Nat.lt_or_ge k 406 with h | h
    · exact c6o_9_361 k (by omega) h
    rcases Nat.lt_or_ge k 412 with h | h
    · exact c6o_9_406 k (by omega) h
    rcases Nat.lt_or_ge k 438 with h | h
    · exact c6o_9_412 k (by omega) h
    rcases Nat.lt_or_ge k 441 with h | h
    · exact c6o_9_438 k (by omega) h
    rcases Nat.lt_or_ge k 454 with h | h
    · exact c6o_9_441 k (by omega) h
    rcases Nat.lt_or_ge k 468 with h | h
    · exact c6o_9_454 k (by omega) h
    rcases Nat.lt_or_ge k 473 with h | h
    · exact c6o_9_468 k (by omega) h
    rcases Nat.lt_or_ge k 483 with h | h
    · exact c6o_9_473 k (by omega) h
    rcases Nat.lt_or_ge k 525 with h | h
    · exact c6o_9_483 k (by omega) h
    rcases Nat.lt_or_ge k 575 with h | h
    · exact c6o_9_525 k (by omega) h
    rcases Nat.lt_or_ge k 586 with h | h
    · exact c6o_9_575 k (by omega) h
    rcases Nat.lt_or_ge k 646 with h | h
    · exact c6o_9_586 k (by omega) h
    rcases Nat.lt_or_ge k 706 with h | h
    · exact c6o_9_646 k (by omega) h
    rcases Nat.lt_or_ge k 766 with h | h
    · exact c6o_9_706 k (by omega) h
    rcases Nat.lt_or_ge k 826 with h | h
    · exact c6o_9_766 k (by omega) h
    exact c6o_9_826 k (by omega) hk

theorem full_c6t : FullBoards c6t 9 := by
  refine fullBoards_of f_c6t (by norm_num) (fun n h1 h2 => hasList n h1 (by omega)) fun n h1 h2 k hk => ?_
  interval_cases n
  · change k < 1 at hk
    exact c6t_1_0 k (by omega) hk
  · change k < 2 at hk
    exact c6t_2_0 k (by omega) hk
  · change k < 4 at hk
    exact c6t_3_0 k (by omega) hk
  · change k < 8 at hk
    exact c6t_4_0 k (by omega) hk
  · change k < 18 at hk
    exact c6t_5_0 k (by omega) hk
  · change k < 44 at hk
    exact c6t_6_0 k (by omega) hk
  · change k < 117 at hk
    rcases Nat.lt_or_ge k 45 with h | h
    · exact c6t_7_0 k (by omega) h
    rcases Nat.lt_or_ge k 105 with h | h
    · exact c6t_7_45 k (by omega) h
    exact c6t_7_105 k (by omega) hk
  · change k < 351 at hk
    rcases Nat.lt_or_ge k 37 with h | h
    · exact c6t_8_0 k (by omega) h
    rcases Nat.lt_or_ge k 59 with h | h
    · exact c6t_8_37 k (by omega) h
    rcases Nat.lt_or_ge k 69 with h | h
    · exact c6t_8_59 k (by omega) h
    rcases Nat.lt_or_ge k 77 with h | h
    · exact c6t_8_69 k (by omega) h
    rcases Nat.lt_or_ge k 105 with h | h
    · exact c6t_8_77 k (by omega) h
    rcases Nat.lt_or_ge k 120 with h | h
    · exact c6t_8_105 k (by omega) h
    rcases Nat.lt_or_ge k 138 with h | h
    · exact c6t_8_120 k (by omega) h
    rcases Nat.lt_or_ge k 148 with h | h
    · exact c6t_8_138 k (by omega) h
    rcases Nat.lt_or_ge k 205 with h | h
    · exact c6t_8_148 k (by omega) h
    rcases Nat.lt_or_ge k 265 with h | h
    · exact c6t_8_205 k (by omega) h
    rcases Nat.lt_or_ge k 325 with h | h
    · exact c6t_8_265 k (by omega) h
    exact c6t_8_325 k (by omega) hk
  · change k < 879 at hk
    rcases Nat.lt_or_ge k 32 with h | h
    · exact c6t_9_0 k (by omega) h
    rcases Nat.lt_or_ge k 37 with h | h
    · exact c6t_9_32 k (by omega) h
    rcases Nat.lt_or_ge k 38 with h | h
    · exact c6t_9_37 k (by omega) h
    rcases Nat.lt_or_ge k 54 with h | h
    · exact c6t_9_38 k (by omega) h
    rcases Nat.lt_or_ge k 61 with h | h
    · exact c6t_9_54 k (by omega) h
    rcases Nat.lt_or_ge k 64 with h | h
    · exact c6t_9_61 k (by omega) h
    rcases Nat.lt_or_ge k 67 with h | h
    · exact c6t_9_64 k (by omega) h
    rcases Nat.lt_or_ge k 70 with h | h
    · exact c6t_9_67 k (by omega) h
    rcases Nat.lt_or_ge k 72 with h | h
    · exact c6t_9_70 k (by omega) h
    rcases Nat.lt_or_ge k 77 with h | h
    · exact c6t_9_72 k (by omega) h
    rcases Nat.lt_or_ge k 81 with h | h
    · exact c6t_9_77 k (by omega) h
    rcases Nat.lt_or_ge k 98 with h | h
    · exact c6t_9_81 k (by omega) h
    rcases Nat.lt_or_ge k 106 with h | h
    · exact c6t_9_98 k (by omega) h
    rcases Nat.lt_or_ge k 114 with h | h
    · exact c6t_9_106 k (by omega) h
    rcases Nat.lt_or_ge k 125 with h | h
    · exact c6t_9_114 k (by omega) h
    rcases Nat.lt_or_ge k 141 with h | h
    · exact c6t_9_125 k (by omega) h
    rcases Nat.lt_or_ge k 142 with h | h
    · exact c6t_9_141 k (by omega) h
    rcases Nat.lt_or_ge k 146 with h | h
    · exact c6t_9_142 k (by omega) h
    rcases Nat.lt_or_ge k 155 with h | h
    · exact c6t_9_146 k (by omega) h
    rcases Nat.lt_or_ge k 158 with h | h
    · exact c6t_9_155 k (by omega) h
    rcases Nat.lt_or_ge k 163 with h | h
    · exact c6t_9_158 k (by omega) h
    rcases Nat.lt_or_ge k 169 with h | h
    · exact c6t_9_163 k (by omega) h
    rcases Nat.lt_or_ge k 174 with h | h
    · exact c6t_9_169 k (by omega) h
    rcases Nat.lt_or_ge k 185 with h | h
    · exact c6t_9_174 k (by omega) h
    rcases Nat.lt_or_ge k 188 with h | h
    · exact c6t_9_185 k (by omega) h
    rcases Nat.lt_or_ge k 202 with h | h
    · exact c6t_9_188 k (by omega) h
    rcases Nat.lt_or_ge k 215 with h | h
    · exact c6t_9_202 k (by omega) h
    rcases Nat.lt_or_ge k 220 with h | h
    · exact c6t_9_215 k (by omega) h
    rcases Nat.lt_or_ge k 232 with h | h
    · exact c6t_9_220 k (by omega) h
    rcases Nat.lt_or_ge k 257 with h | h
    · exact c6t_9_232 k (by omega) h
    rcases Nat.lt_or_ge k 258 with h | h
    · exact c6t_9_257 k (by omega) h
    rcases Nat.lt_or_ge k 269 with h | h
    · exact c6t_9_258 k (by omega) h
    rcases Nat.lt_or_ge k 277 with h | h
    · exact c6t_9_269 k (by omega) h
    rcases Nat.lt_or_ge k 281 with h | h
    · exact c6t_9_277 k (by omega) h
    rcases Nat.lt_or_ge k 297 with h | h
    · exact c6t_9_281 k (by omega) h
    rcases Nat.lt_or_ge k 298 with h | h
    · exact c6t_9_297 k (by omega) h
    rcases Nat.lt_or_ge k 327 with h | h
    · exact c6t_9_298 k (by omega) h
    rcases Nat.lt_or_ge k 336 with h | h
    · exact c6t_9_327 k (by omega) h
    rcases Nat.lt_or_ge k 340 with h | h
    · exact c6t_9_336 k (by omega) h
    rcases Nat.lt_or_ge k 361 with h | h
    · exact c6t_9_340 k (by omega) h
    rcases Nat.lt_or_ge k 406 with h | h
    · exact c6t_9_361 k (by omega) h
    rcases Nat.lt_or_ge k 410 with h | h
    · exact c6t_9_406 k (by omega) h
    rcases Nat.lt_or_ge k 436 with h | h
    · exact c6t_9_410 k (by omega) h
    rcases Nat.lt_or_ge k 439 with h | h
    · exact c6t_9_436 k (by omega) h
    rcases Nat.lt_or_ge k 454 with h | h
    · exact c6t_9_439 k (by omega) h
    rcases Nat.lt_or_ge k 468 with h | h
    · exact c6t_9_454 k (by omega) h
    rcases Nat.lt_or_ge k 473 with h | h
    · exact c6t_9_468 k (by omega) h
    rcases Nat.lt_or_ge k 483 with h | h
    · exact c6t_9_473 k (by omega) h
    rcases Nat.lt_or_ge k 525 with h | h
    · exact c6t_9_483 k (by omega) h
    rcases Nat.lt_or_ge k 575 with h | h
    · exact c6t_9_525 k (by omega) h
    rcases Nat.lt_or_ge k 586 with h | h
    · exact c6t_9_575 k (by omega) h
    rcases Nat.lt_or_ge k 646 with h | h
    · exact c6t_9_586 k (by omega) h
    rcases Nat.lt_or_ge k 706 with h | h
    · exact c6t_9_646 k (by omega) h
    rcases Nat.lt_or_ge k 766 with h | h
    · exact c6t_9_706 k (by omega) h
    rcases Nat.lt_or_ge k 826 with h | h
    · exact c6t_9_766 k (by omega) h
    exact c6t_9_826 k (by omega) hk

end OneSide.Machine

namespace OneSide

/-- **The finite checks of section 4 hold.** -/
theorem smallSides : SmallSides :=
  ⟨boards_of_full Machine.full_c3, boards_of_full Machine.full_c4t, boards_of_full Machine.full_c4a, boards_of_full Machine.full_c4c, boards_of_full Machine.full_c4d, boards_of_full Machine.full_c4e, boards_of_full Machine.full_c5, boards_of_full Machine.full_c6z, boards_of_full Machine.full_c6o, boards_of_full Machine.full_c6t⟩

end OneSide
