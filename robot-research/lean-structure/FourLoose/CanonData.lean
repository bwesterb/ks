/-!
# Tables for `Canon.lean`, written by `num/canon.py`

Slots of the four loose bases are `3 * base + slot`.  `reps`: the 62 patterns of right angles between four bases, up to renumbering; `perms`: renumberings
(digit `p` in base 16 is the image of `p`); `steps`: what a further right angle leads to; `emb`: a place among the 16 largest patterns.
-/

namespace FourLoose

/-- The patterns, each with its number of right angles. -/
def reps : List (Nat × List (Nat × Nat)) := [
  (0, []),
  (1, [(0, 3)]),
  (2, [(0, 3), (0, 6)]),
  (2, [(0, 3), (1, 6)]),
  (2, [(0, 3), (6, 9)]),
  (3, [(0, 3), (0, 6), (0, 9)]),
  (3, [(0, 3), (0, 6), (1, 9)]),
  (3, [(0, 3), (0, 6), (3, 6)]),
  (3, [(0, 3), (0, 6), (4, 7)]),
  (3, [(0, 3), (0, 6), (3, 9)]),
  (3, [(0, 3), (0, 6), (4, 9)]),
  (3, [(0, 3), (1, 6), (2, 9)]),
  (3, [(0, 3), (1, 6), (4, 7)]),
  (3, [(0, 3), (1, 6), (4, 9)]),
  (4, [(0, 3), (0, 6), (0, 9), (3, 6)]),
  (4, [(0, 3), (0, 6), (0, 9), (4, 7)]),
  (4, [(0, 3), (0, 6), (1, 9), (3, 6)]),
  (4, [(0, 3), (0, 6), (1, 9), (4, 7)]),
  (4, [(0, 3), (0, 6), (1, 9), (3, 10)]),
  (4, [(0, 3), (0, 6), (1, 9), (4, 9)]),
  (4, [(0, 3), (0, 6), (1, 9), (4, 10)]),
  (4, [(0, 3), (0, 6), (4, 7), (5, 9)]),
  (4, [(0, 3), (0, 6), (3, 9), (6, 10)]),
  (4, [(0, 3), (0, 6), (3, 9), (7, 10)]),
  (4, [(0, 3), (0, 6), (4, 9), (7, 9)]),
  (4, [(0, 3), (0, 6), (4, 9), (7, 10)]),
  (4, [(0, 3), (1, 6), (2, 9), (4, 7)]),
  (4, [(0, 3), (1, 6), (4, 9), (7, 10)]),
  (5, [(0, 3), (0, 6), (0, 9), (3, 6), (4, 10)]),
  (5, [(0, 3), (0, 6), (0, 9), (4, 7), (4, 10)]),
  (5, [(0, 3), (0, 6), (0, 9), (4, 7), (5, 10)]),
  (5, [(0, 3), (0, 6), (1, 9), (3, 6), (4, 9)]),
  (5, [(0, 3), (0, 6), (1, 9), (3, 6), (4, 10)]),
  (5, [(0, 3), (0, 6), (1, 9), (3, 10), (4, 7)]),
  (5, [(0, 3), (0, 6), (1, 9), (3, 10), (7, 9)]),
  (5, [(0, 3), (0, 6), (1, 9), (4, 7), (4, 10)]),
  (5, [(0, 3), (0, 6), (1, 9), (4, 7), (5, 9)]),
  (5, [(0, 3), (0, 6), (1, 9), (4, 7), (5, 10)]),
  (5, [(0, 3), (0, 6), (1, 9), (3, 10), (6, 11)]),
  (5, [(0, 3), (0, 6), (1, 9), (3, 10), (7, 10)]),
  (5, [(0, 3), (0, 6), (1, 9), (3, 10), (7, 11)]),
  (5, [(0, 3), (0, 6), (1, 9), (4, 10), (7, 10)]),
  (5, [(0, 3), (0, 6), (1, 9), (4, 10), (7, 11)]),
  (5, [(0, 3), (0, 6), (4, 7), (5, 9), (8, 9)]),
  (5, [(0, 3), (0, 6), (4, 7), (5, 9), (8, 10)]),
  (5, [(0, 3), (1, 6), (2, 9), (4, 7), (5, 10)]),
  (6, [(0, 3), (0, 6), (0, 9), (3, 6), (4, 10), (7, 10)]),
  (6, [(0, 3), (0, 6), (0, 9), (3, 6), (4, 10), (7, 11)]),
  (6, [(0, 3), (0, 6), (0, 9), (4, 7), (4, 10), (7, 10)]),
  (6, [(0, 3), (0, 6), (0, 9), (4, 7), (4, 10), (8, 11)]),
  (6, [(0, 3), (0, 6), (0, 9), (4, 7), (5, 10), (8, 11)]),
  (6, [(0, 3), (0, 6), (1, 9), (3, 6), (4, 9), (7, 10)]),
  (6, [(0, 3), (0, 6), (1, 9), (3, 6), (4, 10), (7, 11)]),
  (6, [(0, 3), (0, 6), (1, 9), (3, 10), (4, 7), (6, 11)]),
  (6, [(0, 3), (0, 6), (1, 9), (3, 10), (4, 7), (7, 9)]),
  (6, [(0, 3), (0, 6), (1, 9), (3, 10), (4, 7), (7, 11)]),
  (6, [(0, 3), (0, 6), (1, 9), (3, 10), (4, 7), (8, 11)]),
  (6, [(0, 3), (0, 6), (1, 9), (4, 7), (4, 10), (8, 9)]),
  (6, [(0, 3), (0, 6), (1, 9), (4, 7), (4, 10), (8, 11)]),
  (6, [(0, 3), (0, 6), (1, 9), (4, 7), (5, 10), (8, 10)]),
  (6, [(0, 3), (0, 6), (1, 9), (4, 7), (5, 10), (8, 11)]),
  (6, [(0, 3), (1, 6), (2, 9), (4, 7), (5, 10), (8, 11)])]

/-- Renumberings of the twelve slots. -/
def perms : List Nat := [
  205163983024656,
  205163982963216,
  205163981918736,
  205150245839376,
  205150245777936,
  205150244733456,
  148868997747216,
  148868997685776,
  148868996641296,
  205163983024641,
  205163982963201,
  205163981918721,
  205150245839361,
  205150245777921,
  205150244733441,
  148868997747201,
  148868997685761,
  148868996641281,
  205163983024386,
  205163982962946,
  205163981918466,
  205150245839106,
  205150245777666,
  205150244733186,
  148868997746946,
  148868997685506,
  148868996641026,
  205136505300291,
  205136505238851,
  205136504194371,
  148855257208131,
  148855257146691,
  148855256102211,
  205136505300276,
  205136505238836,
  205136504194356,
  148855257208116,
  148855257146676,
  148855256102196,
  205136505300021,
  205136505238581,
  205136504194101,
  148855257207861,
  148855257146421,
  148855256101941,
  92574005762166,
  92574005700726,
  92574004656246,
  92574005762151,
  92574005700711,
  92574004656231,
  92574005761896,
  92574005700456,
  92574004655976,
  204133190873616,
  186609724305936,
  205163983024416,
  204133190873376,
  186609724305696,
  205159956492816,
  205163982041616,
  205159955509776,
  204133189890576,
  186609723322896,
  204119453688336,
  186595987120656,
  205150244856336,
  204119452705296,
  186595986137616,
  92615224025601,
  92614972367361,
  92610694177281,
  148896468763971,
  148896217105731,
  148891938915651,
  205149987412086,
  205145709222006,
  92615217256566,
  92614965598326,
  92610687408246,
  205150244856321,
  204119452705281,
  186595986137601,
  92601476717481,
  92615216212086,
  92601475673001,
  36333969164406,
  36320228625321,
  36333968119926,
  36320227580841,
  148892445585936,
  148896471134736,
  148892444602896,
  92615224025616,
  92611197493776,
  92615223042576,
  92611196510736,
  188671308608016,
  188671307624976,
  188657571422736,
  188657570439696,
  204133187519811,
  186609720952131,
  205163979670611,
  204133187519571,
  186609720951891,
  205150239131766,
  204119446980726,
  186595980413046,
  205150239131526,
  204119446980486,
  186595980412806,
  147865676612931,
  147865424954691,
  147861146764611,
  36333972518196,
  36333720859956,
  36329442669876,
  91584425166966,
  91584173508726,
  91579895318646,
  36333969164391,
  36333717506151,
  36329439316071,
  130342210045251,
  147865676612691,
  130342210045011,
  132403794347331,
  188667282076176,
  36333971473716,
  92615217318006,
  205163728012611,
  205159449822531,
  148896216122691,
  148891937932611,
  148868734921641,
  148892445585696,
  148864456731561,
  148896471134496,
  148892444602656,
  92614963632246,
  92610685442166,
  92601223031721,
  92615224025121,
  92611197493281,
  92596944841641,
  92615223042081,
  92611196510241,
  148896220459536,
  148891942269456,
  204132935861571,
  186609469293891,
  91584425105526,
  91584173447286,
  91579895257206,
  35303177013351,
  35302925355111,
  35298647165031,
  204119195261046,
  186595728693366,
  92601486840321,
  92601486778881,
  92601485734401,
  36333972579636,
  205136249182326,
  91542961952886,
  36319976967081,
  36315698777001,
  36319983736116,
  36306243197031,
  36315705546036,
  147837943815081,
  147837943814841,
  130314477247401,
  130314477247161,
  91570432908201,
  91566154718121,
  36333715540071,
  36329437349991,
  147837942770601,
  91570432908186,
  91570431863706,
  36333970490676,
  36333715478631,
  147865423971651,
  147861145781571,
  19827309319476,
  91584171481206,
  91579893291126,
  2290102212711,
  92601484751361,
  91570430880666,
  204105457031286,
  35302923327591,
  132372296798736,
  204105713149251,
  204105712166211,
  130341958387011,
  130341958386771,
  130310199057321,
  130310199057081,
  57526817553321,
  74042688150441,
  188653544890896,
  132372296737296,
  132372295692816,
  130310198012841,
  74042688150426,
  74042687105946,
  58549559994486,
  2282049149031,
  35294618667111,
  74042686122921,
  17757411498906,
  36333720859971,
  130314728967081,
  35303177013366,
  35289184816041,
  92614972367376,
  17765718248361]

/-- One step: the right angle is there already; or it closes a square with the slots `w`, `v`; or the renumbering `g` leads to the pattern `r`. -/
inductive Step
  | old
  | bad (w v : Nat)
  | ext (r g : Nat)

/-- The steps from the pattern 0. -/
def steps0 : List Step := [.ext 1 0, .ext 1 1, .ext 1 2, .ext 1 3, .ext 1 4, .ext 1 5, .ext 1 6, .ext 1 7, .ext 1 8, .ext 1 9, .ext 1 10, .ext 1 11, .ext 1 12, .ext 1 13, .ext 1 14, .ext 1 15, .ext 1 16, .ext 1 17, .ext 1 18, .ext 1 19, .ext 1 20, .ext 1 21, .ext 1 22, .ext 1 23, .ext 1 24, .ext 1 25, .ext 1 26, .ext 1 27, .ext 1 28, .ext 1 29, .ext 1 30, .ext 1 31, .ext 1 32, .ext 1 33, .ext 1 34, .ext 1 35, .ext 1 36, .ext 1 37, .ext 1 38, .ext 1 39, .ext 1 40, .ext 1 41, .ext 1 42, .ext 1 43, .ext 1 44, .ext 1 45, .ext 1 46, .ext 1 47, .ext 1 48, .ext 1 49, .ext 1 50, .ext 1 51, .ext 1 52, .ext 1 53]
/-- The steps from the pattern 1. -/
def steps1 : List Step := [.old, .bad 3 5, .bad 3 4, .ext 2 0, .ext 2 4, .ext 2 5, .ext 2 6, .ext 2 7, .ext 2 8, .bad 2 0, .bad 0 3, .bad 0 3, .ext 3 0, .ext 3 13, .ext 3 14, .ext 3 15, .ext 3 16, .ext 3 17, .bad 1 0, .bad 0 3, .bad 0 3, .ext 3 21, .ext 3 22, .ext 3 23, .ext 3 24, .ext 3 25, .ext 3 26, .ext 2 27, .ext 2 28, .ext 2 29, .ext 2 30, .ext 2 31, .ext 2 32, .ext 3 33, .ext 3 34, .ext 3 35, .ext 3 36, .ext 3 37, .ext 3 38, .ext 3 39, .ext 3 40, .ext 3 41, .ext 3 42, .ext 3 43, .ext 3 44, .ext 4 0, .ext 4 46, .ext 4 47, .ext 4 48, .ext 4 49, .ext 4 50, .ext 4 51, .ext 4 52, .ext 4 53]
/-- The steps from the pattern 2. -/
def steps2 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 6 8, .bad 6 7, .ext 5 0, .ext 5 7, .ext 5 8, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .ext 6 0, .ext 6 54, .ext 6 55, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .ext 6 56, .ext 6 57, .ext 6 58, .ext 7 0, .bad 0 6, .bad 0 6, .ext 9 0, .ext 9 54, .ext 9 55, .bad 3 0, .ext 8 0, .ext 8 59, .ext 10 0, .ext 10 54, .ext 10 55, .bad 3 0, .ext 8 60, .ext 8 61, .ext 10 60, .ext 10 62, .ext 10 63, .ext 9 3, .ext 9 64, .ext 9 65, .ext 10 3, .ext 10 64, .ext 10 65, .ext 10 66, .ext 10 67, .ext 10 68]
/-- The steps from the pattern 3. -/
def steps3 : List Step := [.old, .bad 3 5, .bad 3 4, .bad 2 1, .bad 1 6, .bad 1 6, .ext 6 6, .ext 6 7, .ext 6 8, .bad 2 0, .bad 0 3, .bad 0 3, .old, .bad 6 8, .bad 6 7, .ext 6 69, .ext 6 70, .ext 6 71, .bad 1 0, .bad 0 3, .bad 0 3, .bad 0 1, .bad 1 6, .bad 1 6, .ext 11 0, .ext 11 25, .ext 11 26, .bad 0 1, .ext 8 28, .ext 8 29, .ext 10 72, .ext 10 73, .ext 10 74, .ext 8 75, .ext 12 0, .ext 12 35, .ext 13 0, .ext 13 54, .ext 13 55, .ext 8 76, .ext 12 40, .ext 12 41, .ext 13 60, .ext 13 62, .ext 13 63, .ext 10 77, .ext 10 78, .ext 10 79, .ext 13 12, .ext 13 78, .ext 13 79, .ext 13 80, .ext 13 81, .ext 13 82]
/-- The steps from the pattern 4. -/
def steps4 : List Step := [.old, .bad 3 5, .bad 3 4, .ext 9 3, .ext 10 4, .ext 10 5, .ext 9 6, .ext 10 7, .ext 10 8, .bad 2 0, .bad 0 3, .bad 0 3, .ext 10 77, .ext 13 13, .ext 13 14, .ext 10 83, .ext 13 16, .ext 13 17, .bad 1 0, .bad 0 3, .bad 0 3, .ext 10 84, .ext 13 22, .ext 13 23, .ext 10 85, .ext 13 25, .ext 13 26, .ext 9 27, .ext 10 28, .ext 10 29, .ext 9 30, .ext 10 31, .ext 10 32, .ext 10 86, .ext 13 34, .ext 13 35, .ext 10 87, .ext 13 37, .ext 13 38, .ext 10 88, .ext 13 40, .ext 13 41, .ext 10 89, .ext 13 43, .ext 13 44, .old, .bad 9 11, .bad 9 10, .bad 8 6, .bad 6 9, .bad 6 9, .bad 7 6, .bad 6 9, .bad 6 9]
/-- The steps from the pattern 5. -/
def steps5 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 6 8, .bad 6 7, .old, .bad 9 11, .bad 9 10, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .bad 2 0, .bad 0 9, .bad 0 9, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 1 0, .bad 0 9, .bad 0 9, .ext 14 0, .bad 0 6, .bad 0 6, .ext 14 6, .bad 0 9, .bad 0 9, .bad 3 0, .ext 15 0, .ext 15 59, .bad 3 0, .ext 15 6, .ext 15 90, .bad 3 0, .ext 15 60, .ext 15 61, .bad 3 0, .ext 15 91, .ext 15 92, .ext 14 93, .bad 0 9, .bad 0 9, .bad 6 0, .ext 15 93, .ext 15 94, .bad 6 0, .ext 15 95, .ext 15 96]
/-- The steps from the pattern 6. -/
def steps6 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 6 8, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .ext 16 0, .bad 0 6, .bad 0 6, .bad 0 1, .ext 18 0, .ext 18 97, .bad 3 0, .ext 17 0, .ext 17 59, .ext 19 0, .ext 20 0, .ext 20 97, .bad 3 0, .ext 17 60, .ext 17 61, .ext 19 60, .ext 20 60, .ext 20 98, .bad 0 1, .ext 18 3, .ext 18 99, .ext 19 3, .ext 20 3, .ext 20 99, .ext 19 66, .ext 20 66, .ext 20 100]
/-- The steps from the pattern 7. -/
def steps7 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 6, .bad 3 6, .ext 14 0, .ext 14 54, .ext 14 55, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .ext 16 0, .ext 16 54, .ext 16 55, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .ext 16 56, .ext 16 57, .ext 16 58, .old, .bad 0 6, .bad 0 6, .ext 14 27, .ext 14 101, .ext 14 102, .bad 3 0, .bad 3 6, .bad 3 6, .ext 16 27, .ext 16 101, .ext 16 102, .bad 3 0, .bad 3 6, .bad 3 6, .ext 16 103, .ext 16 104, .ext 16 105, .ext 14 106, .ext 14 107, .ext 14 108, .ext 16 106, .ext 16 107, .ext 16 108, .ext 16 109, .ext 16 110, .ext 16 111]
/-- The steps from the pattern 8. -/
def steps8 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .ext 15 0, .ext 15 54, .ext 15 55, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .ext 17 0, .ext 17 54, .ext 17 55, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .ext 17 56, .ext 17 57, .ext 17 58, .bad 4 7, .bad 0 6, .bad 0 6, .ext 18 112, .ext 18 113, .ext 18 114, .bad 3 0, .old, .bad 7 6, .ext 19 115, .ext 19 116, .ext 19 117, .bad 3 0, .bad 3 4, .bad 4 7, .ext 21 0, .ext 21 54, .ext 21 55, .ext 18 118, .ext 18 119, .ext 18 120, .ext 19 121, .ext 19 122, .ext 19 123, .ext 21 3, .ext 21 64, .ext 21 65]
/-- The steps from the pattern 9. -/
def steps9 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 6 8, .bad 6 7, .ext 14 6, .bad 3 9, .bad 3 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .bad 0 3, .ext 18 54, .ext 18 55, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 3, .ext 18 57, .ext 18 58, .ext 14 27, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 3 0, .ext 18 112, .ext 18 124, .bad 5 3, .bad 3 9, .bad 3 9, .bad 3 0, .ext 18 125, .ext 18 126, .bad 4 3, .bad 3 9, .bad 3 9, .bad 0 3, .ext 22 0, .ext 22 65, .ext 22 72, .ext 23 0, .ext 23 97, .ext 22 127, .ext 23 59, .ext 23 128]
/-- The steps from the pattern 10. -/
def steps10 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 6 8, .bad 6 7, .bad 3 4, .ext 15 7, .ext 15 8, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .ext 19 0, .ext 20 54, .ext 20 55, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .ext 19 56, .ext 20 57, .ext 20 58, .ext 16 27, .bad 0 6, .bad 0 6, .bad 5 4, .bad 4 9, .bad 4 9, .bad 3 0, .ext 19 115, .ext 19 129, .old, .bad 9 11, .bad 9 10, .bad 3 0, .ext 21 60, .ext 21 61, .bad 3 4, .bad 4 9, .bad 4 9, .ext 22 130, .ext 23 64, .ext 23 65, .ext 24 0, .ext 25 0, .ext 25 65, .ext 24 59, .ext 25 59, .ext 25 68]
/-- The steps from the pattern 11. -/
def steps11 : List Step := [.old, .bad 3 5, .bad 3 4, .bad 2 1, .bad 1 6, .bad 1 6, .bad 1 2, .bad 2 9, .bad 2 9, .bad 2 0, .bad 0 3, .bad 0 3, .old, .bad 6 8, .bad 6 7, .bad 0 2, .bad 2 9, .bad 2 9, .bad 1 0, .bad 0 3, .bad 0 3, .bad 0 1, .bad 1 6, .bad 1 6, .old, .bad 9 11, .bad 9 10, .bad 0 1, .ext 21 131, .ext 21 132, .bad 0 2, .ext 21 133, .ext 21 134, .ext 21 75, .ext 26 0, .ext 26 59, .ext 21 135, .ext 26 24, .ext 26 136, .ext 21 76, .ext 26 60, .ext 26 61, .ext 21 137, .ext 26 138, .ext 26 139, .bad 1 2, .ext 21 140, .ext 21 141, .ext 21 142, .ext 26 143, .ext 26 144, .ext 21 145, .ext 26 146, .ext 26 147]
/-- The steps from the pattern 12. -/
def steps12 : List Step := [.old, .bad 3 5, .bad 3 4, .bad 2 1, .bad 1 6, .bad 1 6, .ext 20 90, .ext 20 148, .ext 20 149, .bad 2 0, .bad 0 3, .bad 0 3, .old, .bad 6 8, .bad 6 7, .ext 20 69, .ext 20 70, .ext 20 71, .bad 1 0, .bad 0 3, .bad 0 3, .bad 0 1, .bad 1 6, .bad 1 6, .ext 26 0, .ext 26 54, .ext 26 55, .bad 0 1, .bad 5 4, .bad 4 7, .ext 20 112, .ext 20 113, .ext 20 114, .bad 7 8, .old, .bad 7 6, .ext 20 115, .ext 20 116, .ext 20 117, .bad 4 7, .bad 3 4, .bad 4 7, .ext 26 34, .ext 26 150, .ext 26 151, .ext 20 152, .ext 20 153, .ext 20 154, .ext 20 155, .ext 20 156, .ext 20 157, .ext 26 75, .ext 26 158, .ext 26 159]
/-- The steps from the pattern 13. -/
def steps13 : List Step := [.old, .bad 3 5, .bad 3 4, .bad 2 1, .bad 1 6, .bad 1 6, .bad 3 4, .ext 17 7, .ext 17 8, .bad 2 0, .bad 0 3, .bad 0 3, .old, .bad 6 8, .bad 6 7, .ext 18 160, .ext 20 161, .ext 20 162, .bad 1 0, .bad 0 3, .bad 0 3, .bad 0 1, .bad 1 6, .bad 1 6, .ext 21 135, .ext 26 25, .ext 26 26, .bad 0 1, .ext 17 28, .ext 17 29, .bad 5 4, .bad 4 9, .bad 4 9, .ext 18 163, .ext 20 115, .ext 20 129, .old, .bad 9 11, .bad 9 10, .ext 21 164, .ext 26 40, .ext 26 41, .bad 3 4, .bad 4 9, .bad 4 9, .ext 23 165, .ext 25 78, .ext 25 79, .ext 25 166, .ext 27 0, .ext 27 79, .ext 25 167, .ext 27 59, .ext 27 82]
/-- The steps from the pattern 14. -/
def steps14 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 6, .bad 3 6, .old, .bad 9 11, .bad 9 10, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .bad 2 0, .bad 0 9, .bad 0 9, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .bad 1 0, .bad 0 9, .bad 0 9, .old, .bad 0 6, .bad 0 6, .bad 6 0, .bad 0 9, .bad 0 9, .bad 3 0, .bad 3 6, .bad 3 6, .bad 3 0, .ext 28 0, .ext 28 97, .bad 3 0, .bad 3 6, .bad 3 6, .bad 3 0, .ext 28 60, .ext 28 98, .bad 3 0, .bad 0 9, .bad 0 9, .bad 6 0, .ext 28 3, .ext 28 99, .bad 6 0, .ext 28 66, .ext 28 100]
/-- The steps from the pattern 15. -/
def steps15 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .old, .bad 9 11, .bad 9 10, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .bad 2 0, .bad 0 9, .bad 0 9, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 1 0, .bad 0 9, .bad 0 9, .bad 4 7, .bad 0 6, .bad 0 6, .ext 28 90, .bad 0 9, .bad 0 9, .bad 3 0, .old, .bad 7 6, .bad 3 0, .ext 29 0, .ext 29 90, .bad 3 0, .bad 3 4, .bad 4 7, .bad 3 0, .ext 30 0, .ext 30 92, .ext 28 93, .bad 0 9, .bad 0 9, .bad 6 0, .ext 29 3, .ext 29 94, .bad 6 0, .ext 30 3, .ext 30 96]
/-- The steps from the pattern 16. -/
def steps16 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 6, .bad 3 6, .bad 2 1, .bad 1 9, .bad 1 9, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .old, .bad 0 6, .bad 0 6, .bad 0 1, .ext 28 101, .ext 28 102, .bad 3 0, .bad 3 6, .bad 3 6, .ext 31 0, .ext 32 0, .ext 32 97, .bad 3 0, .bad 3 6, .bad 3 6, .ext 31 60, .ext 32 60, .ext 32 98, .bad 0 1, .ext 28 107, .ext 28 108, .ext 31 3, .ext 32 3, .ext 32 99, .ext 31 66, .ext 32 66, .ext 32 100]
/-- The steps from the pattern 17. -/
def steps17 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 0 1, .ext 33 0, .ext 33 97, .bad 3 0, .old, .bad 7 6, .ext 34 168, .ext 35 0, .ext 35 97, .bad 3 0, .bad 3 4, .bad 4 7, .ext 36 0, .ext 37 0, .ext 37 97, .bad 0 1, .ext 33 3, .ext 33 99, .ext 34 169, .ext 35 3, .ext 35 99, .ext 36 3, .ext 37 3, .ext 37 99]
/-- The steps from the pattern 18. -/
def steps18 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 6 8, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 0 3, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 0 3, .bad 1 9, .ext 28 101, .bad 0 6, .bad 0 6, .bad 0 1, .old, .bad 10 9, .bad 3 0, .ext 33 0, .ext 33 59, .bad 3 10, .bad 5 3, .bad 3 10, .bad 3 0, .ext 33 60, .ext 33 61, .bad 3 10, .bad 4 3, .bad 3 10, .bad 0 1, .bad 0 3, .ext 38 0, .ext 34 0, .ext 39 0, .ext 40 0, .ext 34 59, .ext 39 59, .ext 40 59]
/-- The steps from the pattern 19. -/
def steps19 : List Step := [.old, .bad 1 9, .bad 3 4, .old, .bad 6 8, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .ext 31 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 4 9, .bad 4 9, .bad 3 0, .ext 34 168, .ext 34 170, .old, .bad 9 11, .bad 9 10, .bad 3 0, .ext 36 60, .ext 36 61, .bad 3 4, .bad 4 9, .bad 4 9, .bad 0 1, .ext 34 3, .ext 34 99, .ext 29 171, .ext 35 171, .ext 35 172, .ext 29 173, .ext 35 173, .ext 35 174]
/-- The steps from the pattern 20. -/
def steps20 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 6 8, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .ext 32 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 5 4, .bad 4 10, .bad 3 0, .ext 35 0, .ext 35 59, .bad 10 11, .old, .bad 10 9, .bad 3 0, .ext 37 60, .ext 37 61, .bad 4 10, .bad 3 4, .bad 4 10, .bad 0 1, .ext 39 3, .ext 40 99, .ext 35 175, .ext 41 0, .ext 42 0, .ext 35 176, .ext 41 59, .ext 42 59]
/-- The steps from the pattern 21. -/
def steps21 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .bad 3 5, .ext 30 54, .ext 30 55, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .ext 36 0, .ext 37 54, .ext 37 55, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .ext 36 56, .ext 37 57, .ext 37 58, .bad 4 7, .bad 0 6, .bad 0 6, .bad 4 5, .bad 5 9, .bad 5 9, .bad 3 0, .old, .bad 7 6, .bad 3 5, .bad 5 9, .bad 5 9, .bad 3 0, .bad 3 4, .bad 4 7, .old, .bad 9 11, .bad 9 10, .ext 38 118, .ext 40 119, .ext 40 120, .bad 4 5, .ext 36 177, .ext 36 178, .ext 43 0, .ext 44 0, .ext 44 65]
/-- The steps from the pattern 22. -/
def steps22 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 6 8, .bad 6 7, .bad 6 10, .bad 3 9, .bad 3 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .bad 0 3, .bad 0 6, .ext 38 55, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 3, .bad 0 6, .ext 38 58, .bad 9 10, .bad 0 6, .bad 0 6, .old, .bad 0 6, .bad 9 10, .bad 3 0, .ext 39 112, .ext 39 124, .bad 5 3, .bad 3 9, .bad 3 9, .bad 3 0, .ext 39 125, .ext 39 126, .bad 4 3, .bad 3 9, .bad 3 9, .bad 0 3, .old, .bad 10 9, .bad 6 10, .bad 8 6, .bad 6 10, .bad 6 10, .bad 7 6, .bad 6 10]
/-- The steps from the pattern 23. -/
def steps23 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 6 8, .bad 6 7, .ext 28 6, .bad 3 9, .bad 3 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .bad 0 3, .ext 34 54, .ext 40 55, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 3, .ext 34 57, .ext 40 58, .ext 28 27, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 3 0, .ext 34 112, .ext 40 124, .bad 5 3, .bad 3 9, .bad 3 9, .bad 3 0, .ext 34 125, .ext 40 126, .bad 4 3, .bad 3 9, .bad 3 9, .bad 0 3, .bad 8 7, .bad 7 10, .bad 10 11, .old, .bad 10 9, .bad 7 10, .bad 6 7, .bad 7 10]
/-- The steps from the pattern 24. -/
def steps24 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 6 8, .bad 6 7, .bad 3 4, .ext 29 7, .ext 29 8, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .ext 29 171, .ext 41 54, .ext 41 55, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .ext 29 179, .ext 41 57, .ext 41 58, .ext 31 27, .bad 0 6, .bad 0 6, .bad 5 4, .bad 4 9, .bad 4 9, .bad 3 0, .ext 31 115, .bad 9 7, .old, .bad 9 11, .bad 9 10, .bad 3 0, .bad 4 9, .ext 43 61, .bad 3 4, .bad 4 9, .bad 4 9, .bad 8 7, .bad 7 9, .bad 7 9, .old, .bad 9 11, .bad 9 10, .bad 6 7, .bad 7 9, .bad 7 9]
/-- The steps from the pattern 25. -/
def steps25 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 6 8, .bad 6 7, .bad 3 4, .bad 6 7, .ext 30 8, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .ext 35 171, .ext 35 180, .ext 42 55, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .ext 35 179, .ext 35 181, .ext 42 58, .ext 32 27, .bad 0 6, .bad 0 6, .bad 5 4, .bad 4 9, .bad 4 9, .bad 3 0, .bad 9 10, .ext 36 182, .old, .bad 9 11, .bad 9 10, .bad 3 0, .ext 36 183, .ext 44 61, .bad 3 4, .bad 4 9, .bad 4 9, .bad 7 10, .bad 8 7, .bad 7 10, .bad 10 11, .old, .bad 10 9, .bad 7 10, .bad 6 7, .bad 7 10]
/-- The steps from the pattern 26. -/
def steps26 : List Step := [.old, .bad 3 5, .bad 3 4, .bad 2 1, .bad 1 6, .bad 1 6, .bad 1 2, .bad 2 9, .bad 2 9, .bad 2 0, .bad 0 3, .bad 0 3, .old, .bad 6 8, .bad 6 7, .bad 0 2, .bad 2 9, .bad 2 9, .bad 1 0, .bad 0 3, .bad 0 3, .bad 0 1, .bad 1 6, .bad 1 6, .old, .bad 9 11, .bad 9 10, .bad 0 1, .bad 5 4, .bad 4 7, .bad 0 2, .ext 37 184, .ext 37 185, .bad 7 8, .old, .bad 7 6, .ext 40 186, .ext 42 116, .ext 42 117, .bad 4 7, .bad 3 4, .bad 4 7, .ext 44 137, .ext 45 0, .ext 45 97, .bad 1 2, .ext 37 187, .ext 37 188, .ext 40 189, .ext 42 156, .ext 42 157, .ext 44 145, .ext 45 12, .ext 45 147]
/-- The steps from the pattern 27. -/
def steps27 : List Step := [.old, .bad 3 5, .bad 3 4, .bad 2 1, .bad 1 6, .bad 1 6, .bad 3 4, .ext 33 7, .ext 37 8, .bad 2 0, .bad 0 3, .bad 0 3, .old, .bad 6 8, .bad 6 7, .ext 33 160, .bad 6 7, .ext 37 190, .bad 1 0, .bad 0 3, .bad 0 3, .bad 0 1, .bad 1 6, .bad 1 6, .ext 37 179, .ext 37 191, .ext 45 26, .bad 0 1, .ext 33 28, .ext 37 29, .bad 5 4, .bad 4 9, .bad 4 9, .ext 33 163, .bad 9 10, .ext 37 182, .old, .bad 9 11, .bad 9 10, .ext 37 192, .ext 37 193, .ext 45 41, .bad 3 4, .bad 4 9, .bad 4 9, .bad 7 10, .bad 8 7, .bad 7 10, .bad 10 11, .old, .bad 10 9, .bad 7 10, .bad 6 7, .bad 7 10]
/-- The steps from the pattern 28. -/
def steps28 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 6, .bad 3 6, .old, .bad 3 4, .bad 9 10, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .bad 2 0, .bad 0 9, .bad 0 9, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .bad 1 0, .bad 0 9, .bad 0 9, .old, .bad 0 6, .bad 0 6, .bad 4 10, .bad 0 9, .bad 0 9, .bad 3 0, .bad 3 6, .bad 3 6, .bad 3 0, .old, .bad 10 9, .bad 3 0, .bad 3 6, .bad 3 6, .bad 3 0, .bad 3 4, .bad 4 10, .bad 3 0, .bad 0 9, .bad 0 9, .bad 6 0, .ext 46 0, .ext 47 0, .bad 6 0, .ext 46 59, .ext 47 59]
/-- The steps from the pattern 29. -/
def steps29 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .old, .bad 3 4, .bad 9 10, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .bad 2 0, .bad 0 9, .bad 0 9, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 1 0, .bad 0 9, .bad 0 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 4 10, .bad 0 9, .bad 0 9, .bad 3 0, .old, .bad 7 6, .bad 3 0, .old, .bad 10 9, .bad 3 0, .bad 3 4, .bad 4 7, .bad 3 0, .bad 3 4, .bad 4 10, .ext 46 93, .bad 0 9, .bad 0 9, .bad 4 10, .ext 48 0, .bad 4 10, .bad 6 0, .bad 7 4, .ext 49 0]
/-- The steps from the pattern 30. -/
def steps30 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .old, .bad 3 5, .bad 9 10, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .bad 2 0, .bad 0 9, .bad 0 9, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 1 0, .bad 0 9, .bad 0 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 5 10, .bad 0 9, .bad 0 9, .bad 3 0, .old, .bad 7 6, .bad 3 0, .bad 3 5, .bad 5 10, .bad 3 0, .bad 3 4, .bad 4 7, .bad 3 0, .old, .bad 10 9, .ext 47 93, .bad 0 9, .bad 0 9, .bad 6 0, .bad 4 5, .ext 49 94, .bad 6 0, .ext 49 194, .ext 50 0]
/-- The steps from the pattern 31. -/
def steps31 : List Step := [.old, .bad 1 9, .bad 3 4, .old, .bad 3 6, .bad 3 6, .bad 2 1, .bad 1 9, .bad 1 9, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .old, .bad 0 6, .bad 0 6, .bad 0 1, .bad 4 9, .bad 4 9, .bad 3 0, .bad 3 6, .bad 3 6, .old, .bad 9 11, .bad 9 10, .bad 3 0, .bad 3 6, .bad 3 6, .bad 3 4, .bad 4 9, .bad 4 9, .bad 0 1, .ext 46 107, .ext 46 108, .ext 48 171, .ext 51 0, .ext 51 97, .ext 48 173, .ext 51 59, .ext 51 128]
/-- The steps from the pattern 32. -/
def steps32 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 6, .bad 3 6, .bad 2 1, .bad 1 9, .bad 1 9, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .old, .bad 0 6, .bad 0 6, .bad 0 1, .bad 5 4, .bad 4 10, .bad 3 0, .bad 3 6, .bad 3 6, .bad 10 11, .old, .bad 10 9, .bad 3 0, .bad 3 6, .bad 3 6, .bad 4 10, .bad 3 4, .bad 4 10, .bad 0 1, .bad 3 4, .ext 47 108, .ext 51 3, .ext 51 195, .ext 52 0, .ext 51 66, .ext 51 196, .ext 52 59]
/-- The steps from the pattern 33. -/
def steps33 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 0 3, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 0 3, .bad 1 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 0 1, .old, .bad 10 9, .bad 3 0, .old, .bad 7 6, .bad 3 10, .bad 5 3, .bad 3 10, .bad 3 0, .bad 3 4, .bad 4 7, .bad 3 10, .bad 4 3, .bad 3 10, .bad 0 1, .bad 0 3, .ext 53 0, .ext 54 0, .bad 4 3, .ext 55 0, .ext 55 113, .ext 53 113, .ext 56 0]
/-- The steps from the pattern 34. -/
def steps34 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 1 9, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 0 3, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 0 3, .bad 1 9, .ext 46 101, .bad 0 6, .bad 0 6, .bad 0 1, .old, .bad 10 9, .bad 3 0, .ext 54 0, .ext 55 197, .bad 3 10, .bad 5 3, .bad 3 10, .bad 3 0, .ext 54 60, .ext 55 198, .bad 3 10, .bad 4 3, .bad 3 10, .bad 0 1, .bad 0 3, .bad 7 9, .old, .bad 9 11, .bad 9 10, .bad 6 7, .bad 7 9, .bad 7 9]
/-- The steps from the pattern 35. -/
def steps35 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 0 1, .bad 5 4, .bad 4 10, .bad 3 0, .old, .bad 7 6, .bad 10 11, .old, .bad 10 9, .bad 3 0, .bad 3 4, .bad 4 7, .bad 4 10, .bad 3 4, .bad 4 10, .bad 0 1, .bad 7 4, .ext 55 99, .bad 4 10, .ext 51 116, .bad 4 10, .ext 57 0, .bad 7 4, .ext 58 0]
/-- The steps from the pattern 36. -/
def steps36 : List Step := [.old, .bad 3 5, .bad 1 9, .old, .bad 3 4, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 0 1, .bad 5 9, .bad 5 9, .bad 3 0, .old, .bad 7 6, .bad 3 5, .bad 5 9, .bad 5 9, .bad 3 0, .bad 3 4, .bad 4 7, .old, .bad 9 11, .bad 9 10, .bad 0 1, .ext 55 119, .ext 55 120, .bad 4 5, .ext 57 3, .ext 57 99, .ext 49 199, .ext 58 199, .ext 58 200]
/-- The steps from the pattern 37. -/
def steps37 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 0 1, .bad 4 5, .bad 5 10, .bad 3 0, .old, .bad 7 6, .bad 5 10, .bad 3 5, .bad 5 10, .bad 3 0, .bad 3 4, .bad 4 7, .bad 10 11, .old, .bad 10 9, .bad 0 1, .ext 53 119, .ext 56 99, .ext 55 201, .bad 4 5, .ext 58 99, .ext 58 202, .ext 59 0, .ext 60 0]
/-- The steps from the pattern 38. -/
def steps38 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 6 8, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 0 3, .bad 0 6, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 0 3, .bad 0 6, .bad 10 11, .bad 0 6, .bad 0 6, .bad 0 1, .old, .bad 0 6, .bad 3 0, .ext 53 0, .ext 53 59, .bad 3 10, .bad 5 3, .bad 3 10, .bad 3 0, .ext 53 60, .ext 53 61, .bad 3 10, .bad 4 3, .bad 3 10, .bad 0 1, .bad 0 3, .old, .bad 6 11, .bad 6 11, .bad 8 6, .bad 6 11, .bad 6 11, .bad 7 6]
/-- The steps from the pattern 39. -/
def steps39 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 10, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 0 3, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 0 3, .bad 1 9, .bad 10 7, .bad 0 6, .bad 0 6, .bad 0 1, .old, .bad 10 9, .bad 3 0, .bad 3 10, .ext 53 197, .bad 3 10, .bad 5 3, .bad 3 10, .bad 3 0, .bad 3 10, .ext 53 198, .bad 3 10, .bad 4 3, .bad 3 10, .bad 0 1, .bad 0 3, .bad 7 10, .bad 10 11, .old, .bad 10 9, .bad 7 10, .bad 6 7, .bad 7 10]
/-- The steps from the pattern 40. -/
def steps40 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 6 8, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 0 3, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 0 3, .bad 1 9, .ext 47 101, .bad 0 6, .bad 0 6, .bad 0 1, .old, .bad 10 9, .bad 3 0, .ext 55 0, .ext 56 59, .bad 3 10, .bad 5 3, .bad 3 10, .bad 3 0, .ext 55 60, .ext 56 61, .bad 3 10, .bad 4 3, .bad 3 10, .bad 0 1, .bad 0 3, .bad 8 7, .bad 11 10, .bad 11 9, .old, .bad 7 11, .bad 7 11, .bad 6 7]
/-- The steps from the pattern 41. -/
def steps41 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 6 8, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .ext 51 195, .bad 0 6, .bad 0 6, .bad 0 1, .bad 5 4, .bad 4 10, .bad 3 0, .ext 51 116, .bad 10 7, .bad 10 11, .old, .bad 10 9, .bad 3 0, .bad 4 10, .ext 59 61, .bad 4 10, .bad 3 4, .bad 4 10, .bad 0 1, .bad 8 7, .bad 7 10, .bad 10 11, .old, .bad 10 9, .bad 7 10, .bad 6 7, .bad 7 10]
/-- The steps from the pattern 42. -/
def steps42 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 6 8, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .ext 52 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 5 4, .bad 4 10, .bad 3 0, .bad 10 11, .ext 58 59, .bad 10 11, .old, .bad 10 9, .bad 3 0, .ext 58 203, .ext 60 61, .bad 4 10, .bad 3 4, .bad 4 10, .bad 0 1, .bad 7 11, .bad 8 7, .bad 11 10, .bad 11 9, .old, .bad 7 11, .bad 7 11, .bad 6 7]
/-- The steps from the pattern 43. -/
def steps43 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .bad 3 5, .ext 49 204, .ext 49 205, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .ext 49 199, .ext 59 54, .ext 59 55, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .ext 49 206, .ext 59 57, .ext 59 58, .bad 4 7, .bad 0 6, .bad 0 6, .bad 4 5, .bad 5 9, .bad 5 9, .bad 3 0, .old, .bad 5 9, .bad 3 5, .bad 5 9, .bad 5 9, .bad 3 0, .bad 3 4, .bad 4 7, .old, .bad 9 11, .bad 9 10, .bad 7 8, .bad 8 9, .bad 8 9, .bad 4 5, .bad 8 9, .bad 8 9, .old, .bad 9 11, .bad 9 10]
/-- The steps from the pattern 44. -/
def steps44 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .bad 3 5, .bad 6 8, .ext 50 55, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .ext 58 199, .ext 58 207, .ext 60 55, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .ext 58 206, .ext 58 208, .ext 60 58, .bad 4 7, .bad 0 6, .bad 0 6, .bad 4 5, .bad 5 9, .bad 5 9, .bad 3 0, .old, .bad 7 6, .bad 3 5, .bad 5 9, .bad 5 9, .bad 3 0, .bad 3 4, .bad 4 7, .old, .bad 9 11, .bad 9 10, .bad 8 10, .bad 7 8, .bad 8 10, .bad 4 5, .bad 6 8, .bad 8 10, .bad 10 11, .old, .bad 10 9]
/-- The steps from the pattern 45. -/
def steps45 : List Step := [.old, .bad 3 5, .bad 3 4, .bad 2 1, .bad 1 6, .bad 1 6, .bad 1 2, .bad 2 9, .bad 2 9, .bad 2 0, .bad 0 3, .bad 0 3, .old, .bad 6 8, .bad 6 7, .bad 0 2, .bad 2 9, .bad 2 9, .bad 1 0, .bad 0 3, .bad 0 3, .bad 0 1, .bad 1 6, .bad 1 6, .old, .bad 9 11, .bad 9 10, .bad 0 1, .bad 5 4, .bad 4 7, .bad 0 2, .bad 4 5, .bad 5 10, .bad 7 8, .old, .bad 7 6, .bad 5 10, .bad 3 5, .bad 5 10, .bad 4 7, .bad 3 4, .bad 4 7, .bad 10 11, .old, .bad 10 9, .bad 1 2, .ext 56 209, .ext 60 188, .ext 56 210, .bad 4 5, .ext 60 211, .ext 60 212, .ext 60 213, .ext 61 0]
/-- The steps from the pattern 46. -/
def steps46 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 6, .bad 3 6, .old, .bad 3 4, .bad 9 10, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .bad 2 0, .bad 0 9, .bad 0 9, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .bad 1 0, .bad 0 9, .bad 0 9, .old, .bad 0 6, .bad 0 6, .bad 4 10, .bad 0 9, .bad 0 9, .bad 3 0, .bad 3 6, .bad 3 6, .bad 3 0, .old, .bad 10 9, .bad 3 0, .bad 3 6, .bad 3 6, .bad 3 0, .bad 3 4, .bad 4 10, .bad 3 0, .bad 0 9, .bad 0 9, .bad 6 0, .old, .bad 10 9, .bad 6 0, .bad 6 7, .bad 7 10]
/-- The steps from the pattern 47. -/
def steps47 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 6, .bad 3 6, .old, .bad 3 4, .bad 6 7, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .bad 2 0, .bad 0 9, .bad 0 9, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .bad 1 0, .bad 0 9, .bad 0 9, .old, .bad 0 6, .bad 0 6, .bad 4 10, .bad 0 9, .bad 0 9, .bad 3 0, .bad 3 6, .bad 3 6, .bad 3 0, .old, .bad 10 9, .bad 3 0, .bad 3 6, .bad 3 6, .bad 3 0, .bad 3 4, .bad 4 10, .bad 3 0, .bad 0 9, .bad 0 9, .bad 6 0, .bad 11 9, .old, .bad 6 0, .bad 7 11, .bad 6 7]
/-- The steps from the pattern 48. -/
def steps48 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .old, .bad 3 4, .bad 9 10, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .bad 2 0, .bad 0 9, .bad 0 9, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 1 0, .bad 0 9, .bad 0 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 4 10, .bad 0 9, .bad 0 9, .bad 3 0, .old, .bad 7 6, .bad 3 0, .old, .bad 7 10, .bad 3 0, .bad 3 4, .bad 4 7, .bad 3 0, .bad 3 4, .bad 4 10, .bad 7 10, .bad 0 9, .bad 0 9, .bad 4 10, .old, .bad 4 10, .bad 6 0, .bad 6 7, .bad 7 10]
/-- The steps from the pattern 49. -/
def steps49 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .old, .bad 3 4, .bad 6 8, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .bad 2 0, .bad 0 9, .bad 0 9, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 1 0, .bad 0 9, .bad 0 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 4 10, .bad 0 9, .bad 0 9, .bad 3 0, .old, .bad 7 6, .bad 3 0, .old, .bad 7 8, .bad 3 0, .bad 3 4, .bad 4 7, .bad 3 0, .bad 3 4, .bad 4 10, .bad 8 11, .bad 0 9, .bad 0 9, .bad 4 10, .bad 8 11, .bad 4 10, .bad 6 0, .bad 7 4, .old]
/-- The steps from the pattern 50. -/
def steps50 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .old, .bad 3 5, .bad 6 8, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .bad 2 0, .bad 0 9, .bad 0 9, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 1 0, .bad 0 9, .bad 0 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 5 10, .bad 0 9, .bad 0 9, .bad 3 0, .old, .bad 7 6, .bad 3 0, .bad 3 5, .bad 5 10, .bad 3 0, .bad 3 4, .bad 4 7, .bad 3 0, .old, .bad 10 9, .bad 8 11, .bad 0 9, .bad 0 9, .bad 6 0, .bad 4 5, .bad 6 8, .bad 6 0, .bad 11 9, .old]
/-- The steps from the pattern 51. -/
def steps51 : List Step := [.old, .bad 1 9, .bad 3 4, .old, .bad 3 6, .bad 3 6, .bad 2 1, .bad 1 9, .bad 1 9, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .old, .bad 0 6, .bad 0 6, .bad 0 1, .bad 4 9, .bad 4 9, .bad 3 0, .bad 3 6, .bad 3 6, .old, .bad 9 11, .bad 9 10, .bad 3 0, .bad 3 6, .bad 3 6, .bad 3 4, .bad 4 9, .bad 4 9, .bad 0 1, .bad 8 7, .bad 7 10, .bad 10 11, .old, .bad 10 9, .bad 7 10, .bad 6 7, .bad 7 10]
/-- The steps from the pattern 52. -/
def steps52 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 6, .bad 3 6, .bad 2 1, .bad 1 9, .bad 1 9, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 0 6, .bad 0 3, .bad 0 3, .bad 0 3, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .old, .bad 0 6, .bad 0 6, .bad 0 1, .bad 5 4, .bad 4 10, .bad 3 0, .bad 3 6, .bad 3 6, .bad 10 11, .old, .bad 10 9, .bad 3 0, .bad 3 6, .bad 3 6, .bad 4 10, .bad 3 4, .bad 4 10, .bad 0 1, .bad 3 4, .bad 8 7, .bad 11 10, .bad 11 9, .old, .bad 7 11, .bad 7 11, .bad 6 7]
/-- The steps from the pattern 53. -/
def steps53 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 0 3, .bad 0 6, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 0 3, .bad 0 6, .bad 4 7, .bad 0 6, .bad 0 6, .bad 0 1, .old, .bad 0 6, .bad 3 0, .old, .bad 7 6, .bad 3 10, .bad 5 3, .bad 3 10, .bad 3 0, .bad 3 4, .bad 4 7, .bad 3 10, .bad 4 3, .bad 3 10, .bad 0 1, .bad 0 3, .old, .bad 6 11, .bad 4 3, .bad 8 6, .bad 6 11, .bad 6 11, .bad 7 6]
/-- The steps from the pattern 54. -/
def steps54 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 1 9, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 0 3, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 0 3, .bad 1 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 0 1, .old, .bad 10 9, .bad 3 0, .old, .bad 7 6, .bad 3 10, .bad 5 3, .bad 3 10, .bad 3 0, .bad 3 4, .bad 4 7, .bad 3 10, .bad 4 3, .bad 3 10, .bad 0 1, .bad 0 3, .bad 7 9, .old, .bad 4 3, .bad 9 10, .bad 6 7, .bad 7 9, .bad 7 9]
/-- The steps from the pattern 55. -/
def steps55 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 0 3, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 0 3, .bad 1 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 0 1, .old, .bad 4 7, .bad 3 0, .old, .bad 7 6, .bad 3 10, .bad 5 3, .bad 3 10, .bad 3 0, .bad 3 4, .bad 4 7, .bad 3 10, .bad 4 3, .bad 3 10, .bad 0 1, .bad 0 3, .bad 8 7, .bad 11 10, .bad 4 3, .old, .bad 7 11, .bad 7 11, .bad 6 7]
/-- The steps from the pattern 56. -/
def steps56 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 0 3, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 0 3, .bad 1 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 0 1, .old, .bad 10 9, .bad 3 0, .old, .bad 7 6, .bad 3 10, .bad 5 3, .bad 3 10, .bad 3 0, .bad 3 4, .bad 4 7, .bad 3 10, .bad 4 3, .bad 3 10, .bad 0 1, .bad 0 3, .bad 7 8, .bad 8 11, .bad 4 3, .bad 6 8, .bad 11 10, .bad 11 9, .old]
/-- The steps from the pattern 57. -/
def steps57 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 1 9, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 0 1, .bad 5 4, .bad 4 10, .bad 3 0, .old, .bad 7 6, .bad 7 8, .old, .bad 10 9, .bad 3 0, .bad 3 4, .bad 4 7, .bad 4 10, .bad 3 4, .bad 4 10, .bad 0 1, .bad 7 4, .bad 8 9, .bad 4 10, .bad 8 9, .bad 4 10, .old, .bad 7 4, .bad 9 10]
/-- The steps from the pattern 58. -/
def steps58 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 0 1, .bad 5 4, .bad 4 10, .bad 3 0, .old, .bad 7 6, .bad 10 11, .old, .bad 7 8, .bad 3 0, .bad 3 4, .bad 4 7, .bad 4 10, .bad 3 4, .bad 4 10, .bad 0 1, .bad 7 4, .bad 7 8, .bad 4 10, .bad 8 11, .bad 4 10, .bad 11 10, .bad 7 4, .old]
/-- The steps from the pattern 59. -/
def steps59 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 0 1, .bad 4 5, .bad 5 10, .bad 3 0, .old, .bad 5 10, .bad 5 10, .bad 3 5, .bad 5 10, .bad 3 0, .bad 3 4, .bad 4 7, .bad 10 11, .old, .bad 10 9, .bad 0 1, .bad 7 8, .bad 8 10, .bad 8 10, .bad 4 5, .bad 8 10, .bad 10 11, .old, .bad 10 9]
/-- The steps from the pattern 60. -/
def steps60 : List Step := [.old, .bad 3 5, .bad 3 4, .old, .bad 3 4, .bad 6 7, .bad 2 1, .bad 1 9, .bad 1 9, .bad 2 0, .bad 0 3, .bad 0 3, .bad 2 0, .bad 0 6, .bad 0 6, .old, .bad 9 11, .bad 9 10, .bad 1 0, .bad 0 3, .bad 0 3, .bad 1 0, .bad 0 6, .bad 0 6, .bad 0 1, .bad 1 9, .bad 1 9, .bad 4 7, .bad 0 6, .bad 0 6, .bad 0 1, .bad 4 5, .bad 5 10, .bad 3 0, .old, .bad 7 6, .bad 5 10, .bad 3 5, .bad 5 10, .bad 3 0, .bad 3 4, .bad 4 7, .bad 10 11, .old, .bad 10 9, .bad 0 1, .bad 8 11, .bad 7 8, .bad 8 11, .bad 4 5, .bad 6 8, .bad 11 10, .bad 11 9, .old]
/-- The steps from the pattern 61. -/
def steps61 : List Step := [.old, .bad 3 5, .bad 3 4, .bad 2 1, .bad 1 6, .bad 1 6, .bad 1 2, .bad 2 9, .bad 2 9, .bad 2 0, .bad 0 3, .bad 0 3, .old, .bad 6 8, .bad 6 7, .bad 0 2, .bad 2 9, .bad 2 9, .bad 1 0, .bad 0 3, .bad 0 3, .bad 0 1, .bad 1 6, .bad 1 6, .old, .bad 9 11, .bad 9 10, .bad 0 1, .bad 5 4, .bad 4 7, .bad 0 2, .bad 4 5, .bad 5 10, .bad 7 8, .old, .bad 7 6, .bad 5 10, .bad 3 5, .bad 5 10, .bad 4 7, .bad 3 4, .bad 4 7, .bad 10 11, .old, .bad 10 9, .bad 1 2, .bad 8 11, .bad 7 8, .bad 8 11, .bad 4 5, .bad 6 8, .bad 11 10, .bad 11 9, .old]
/-- All steps. -/
def steps : List (List Step) := [
  steps0,
  steps1,
  steps2,
  steps3,
  steps4,
  steps5,
  steps6,
  steps7,
  steps8,
  steps9,
  steps10,
  steps11,
  steps12,
  steps13,
  steps14,
  steps15,
  steps16,
  steps17,
  steps18,
  steps19,
  steps20,
  steps21,
  steps22,
  steps23,
  steps24,
  steps25,
  steps26,
  steps27,
  steps28,
  steps29,
  steps30,
  steps31,
  steps32,
  steps33,
  steps34,
  steps35,
  steps36,
  steps37,
  steps38,
  steps39,
  steps40,
  steps41,
  steps42,
  steps43,
  steps44,
  steps45,
  steps46,
  steps47,
  steps48,
  steps49,
  steps50,
  steps51,
  steps52,
  steps53,
  steps54,
  steps55,
  steps56,
  steps57,
  steps58,
  steps59,
  steps60,
  steps61]

/-- The largest pattern above, and the renumbering. -/
def emb : List (Nat × Nat) := [
  (0, 0),
  (0, 0),
  (0, 0),
  (0, 112),
  (0, 93),
  (0, 0),
  (0, 101),
  (0, 0),
  (0, 6),
  (0, 6),
  (0, 54),
  (1, 214),
  (1, 215),
  (0, 216),
  (0, 0),
  (0, 6),
  (0, 101),
  (0, 217),
  (0, 101),
  (0, 107),
  (1, 108),
  (1, 218),
  (7, 55),
  (0, 6),
  (0, 54),
  (1, 55),
  (1, 219),
  (7, 7),
  (0, 0),
  (0, 93),
  (1, 93),
  (0, 107),
  (1, 108),
  (7, 0),
  (0, 101),
  (5, 116),
  (3, 199),
  (7, 119),
  (7, 0),
  (7, 197),
  (1, 101),
  (5, 116),
  (6, 0),
  (3, 199),
  (4, 55),
  (10, 209),
  (0, 0),
  (1, 0),
  (2, 0),
  (3, 0),
  (4, 0),
  (5, 0),
  (6, 0),
  (7, 0),
  (8, 0),
  (9, 0),
  (10, 0),
  (11, 0),
  (12, 0),
  (13, 0),
  (14, 0),
  (15, 0)]

/-- The 16 largest patterns. -/
def top : List (List (Nat × Nat)) := [
  [(0, 3), (0, 6), (0, 9), (3, 6), (4, 10), (7, 10)],
  [(0, 3), (0, 6), (0, 9), (3, 6), (4, 10), (7, 11)],
  [(0, 3), (0, 6), (0, 9), (4, 7), (4, 10), (7, 10)],
  [(0, 3), (0, 6), (0, 9), (4, 7), (4, 10), (8, 11)],
  [(0, 3), (0, 6), (0, 9), (4, 7), (5, 10), (8, 11)],
  [(0, 3), (0, 6), (1, 9), (3, 6), (4, 9), (7, 10)],
  [(0, 3), (0, 6), (1, 9), (3, 6), (4, 10), (7, 11)],
  [(0, 3), (0, 6), (1, 9), (3, 10), (4, 7), (6, 11)],
  [(0, 3), (0, 6), (1, 9), (3, 10), (4, 7), (7, 9)],
  [(0, 3), (0, 6), (1, 9), (3, 10), (4, 7), (7, 11)],
  [(0, 3), (0, 6), (1, 9), (3, 10), (4, 7), (8, 11)],
  [(0, 3), (0, 6), (1, 9), (4, 7), (4, 10), (8, 9)],
  [(0, 3), (0, 6), (1, 9), (4, 7), (4, 10), (8, 11)],
  [(0, 3), (0, 6), (1, 9), (4, 7), (5, 10), (8, 10)],
  [(0, 3), (0, 6), (1, 9), (4, 7), (5, 10), (8, 11)],
  [(0, 3), (1, 6), (2, 9), (4, 7), (5, 10), (8, 11)]]

/-- For each of them the smallest sets of forbidden slots that leave no choice, as masks. -/
def blocks : List (List Nat) := [
  [7, 54, 56, 390, 432, 448, 2086, 2310, 2600, 2848, 2880, 3078, 3584],
  [7, 54, 56, 294, 390, 432, 448, 872, 1286, 1840, 1856, 2086, 2600, 2976, 3078, 3584],
  [7, 54, 56, 294, 360, 390, 448, 2086, 2310, 2600, 2880, 3078, 3584],
  [7, 38, 56, 360, 390, 448, 616, 1158, 1728, 2600, 3078, 3584],
  [7, 54, 56, 150, 294, 360, 390, 448, 728, 1062, 1158, 1640, 1728, 2070, 2310, 2584, 2888, 3078, 3584],
  [7, 54, 56, 390, 432, 448, 2342, 2356, 2373, 2404, 2408, 2822, 2864, 2880, 3077, 3108, 3112, 3460, 3488, 3584],
  [7, 54, 56, 365, 390, 432, 448, 806, 872, 1332, 1349, 1798, 1840, 1856, 2093, 2468, 2598, 2600, 2976, 3077, 3124, 3460, 3584],
  [7, 54, 56, 294, 360, 390, 436, 448, 944, 1324, 1412, 1832, 1920, 2100, 2404, 2608, 2912, 3077, 3364, 3584],
  [7, 54, 56, 294, 360, 390, 448, 2100, 2400, 2608, 3077, 3332, 3392, 3584],
  [7, 54, 56, 294, 356, 360, 390, 448, 864, 1349, 1798, 1856, 2100, 2608, 3077, 3364, 3460, 3584],
  [7, 54, 56, 244, 294, 360, 390, 448, 752, 1133, 1221, 1574, 1640, 1670, 1728, 2100, 2404, 2608, 2912, 3077, 3364, 3460, 3584],
  [7, 54, 56, 294, 360, 390, 448, 2086, 2092, 2152, 2600, 3077, 3108, 3204, 3264, 3584],
  [7, 54, 56, 109, 294, 360, 390, 448, 550, 616, 1221, 1268, 1670, 1728, 2093, 2348, 2600, 3077, 3124, 3364, 3460, 3584],
  [7, 54, 56, 294, 360, 390, 448, 2077, 2125, 2245, 2292, 2460, 2566, 2584, 2632, 2752, 3077, 3124, 3364, 3460, 3584],
  [7, 54, 56, 221, 294, 360, 390, 448, 662, 728, 1133, 1221, 1268, 1574, 1640, 1670, 1728, 2077, 2381, 2460, 2582, 2584, 2822, 2888, 3077, 3124, 3364, 3460, 3584],
  [7, 54, 56, 219, 301, 358, 360, 389, 436, 448, 669, 726, 728, 1131, 1219, 1266, 1581, 1638, 1640, 1669, 1716, 1728, 2075, 2379, 2457, 2582, 2584, 2829, 2886, 2888, 2964, 3075, 3122, 3369, 3426, 3457, 3504, 3584]]

/-- A search for a smallest forbidden set: `hit m`: the set `m` is there; `out a b c d`: this choice is free; `at p x y`: is the slot `p` forbidden? -/
inductive CT
  | hit (m : Nat)
  | out (a b c d : Nat)
  | at (p : Nat) (x y : CT)

/-- The searches for the 16 largest patterns. -/
def trees : List CT := [
  .at 1 (.at 2 (.at 0 (.hit 7) (.at 5 (.at 4 (.hit 54) (.at 11 (.hit 2086) (.at 7 (.at 8 (.hit 390) (.out 0 1 2 2)) (.out 0 1 1 2)))) (.at 8 (.at 7 (.hit 390) (.at 11 (.hit 2310) (.out 0 2 1 2))) (.at 10 (.at 11 (.hit 3078) (.out 0 2 2 2)) (.out 0 2 2 1))))) (.at 9 (.at 5 (.at 8 (.at 11 (.hit 2848) (.at 4 (.at 3 (.hit 56) (.at 7 (.hit 432) (.out 2 0 1 2))) (.at 6 (.at 7 (.hit 448) (.out 2 1 1 2)) (.out 2 1 0 2)))) (.at 3 (.at 4 (.hit 56) (.at 11 (.hit 2600) (.out 2 1 2 2))) (.at 10 (.at 11 (.hit 3584) (.out 2 0 2 2)) (.out 2 0 2 1)))) (.at 6 (.at 8 (.at 7 (.hit 448) (.at 11 (.hit 2880) (.out 2 2 1 2))) (.at 10 (.at 11 (.hit 3584) (.out 2 2 2 2)) (.out 2 2 2 1))) (.at 10 (.at 11 (.hit 3584) (.out 2 2 0 2)) (.out 2 2 0 1)))) (.at 4 (.at 5 (.at 3 (.hit 56) (.at 7 (.at 8 (.hit 432) (.out 2 0 2 0)) (.out 2 0 1 0))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 2 2 2 0)) (.out 2 2 1 0)) (.out 2 2 0 0))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 2 1 2 0)) (.out 2 1 1 0)) (.out 2 1 0 0))))) (.at 9 (.at 5 (.at 8 (.at 11 (.hit 2848) (.at 4 (.at 3 (.hit 56) (.at 7 (.hit 432) (.out 1 0 1 2))) (.at 6 (.at 7 (.hit 448) (.out 1 1 1 2)) (.out 1 1 0 2)))) (.at 3 (.at 4 (.hit 56) (.at 11 (.hit 2600) (.out 1 1 2 2))) (.at 10 (.at 11 (.hit 3584) (.out 1 0 2 2)) (.out 1 0 2 1)))) (.at 6 (.at 8 (.at 7 (.hit 448) (.at 11 (.hit 2880) (.out 1 2 1 2))) (.at 10 (.at 11 (.hit 3584) (.out 1 2 2 2)) (.out 1 2 2 1))) (.at 10 (.at 11 (.hit 3584) (.out 1 2 0 2)) (.out 1 2 0 1)))) (.at 4 (.at 5 (.at 3 (.hit 56) (.at 7 (.at 8 (.hit 432) (.out 1 0 2 0)) (.out 1 0 1 0))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 1 2 2 0)) (.out 1 2 1 0)) (.out 1 2 0 0))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 1 1 2 0)) (.out 1 1 1 0)) (.out 1 1 0 0)))),
  .at 1 (.at 2 (.at 0 (.hit 7) (.at 5 (.at 4 (.hit 54) (.at 8 (.hit 294) (.at 11 (.hit 2086) (.out 0 1 2 2)))) (.at 10 (.at 8 (.hit 1286) (.at 11 (.hit 3078) (.out 0 2 2 2))) (.at 7 (.at 8 (.hit 390) (.out 0 2 2 1)) (.out 0 2 1 1))))) (.at 9 (.at 5 (.at 3 (.at 4 (.hit 56) (.at 11 (.hit 2600) (.at 6 (.at 8 (.hit 872) (.out 2 1 2 2)) (.out 2 1 0 2)))) (.at 10 (.at 11 (.hit 3584) (.at 8 (.at 4 (.hit 1840) (.at 6 (.hit 1856) (.out 2 1 0 2))) (.out 2 0 2 2))) (.at 7 (.at 8 (.at 4 (.hit 432) (.at 6 (.hit 448) (.at 11 (.hit 2976) (.out 2 1 0 2)))) (.out 2 0 2 1)) (.out 2 0 1 1)))) (.at 10 (.at 11 (.hit 3584) (.at 6 (.at 8 (.hit 1856) (.out 2 2 2 2)) (.out 2 2 0 2))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 2 2 2 1)) (.out 2 2 1 1)) (.out 2 2 0 1)))) (.at 4 (.at 5 (.at 3 (.hit 56) (.at 7 (.at 8 (.hit 432) (.out 2 0 2 0)) (.out 2 0 1 0))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 2 2 2 0)) (.out 2 2 1 0)) (.out 2 2 0 0))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 2 1 2 0)) (.out 2 1 1 0)) (.out 2 1 0 0))))) (.at 9 (.at 5 (.at 3 (.at 4 (.hit 56) (.at 11 (.hit 2600) (.at 6 (.at 8 (.hit 872) (.out 1 1 2 2)) (.out 1 1 0 2)))) (.at 10 (.at 11 (.hit 3584) (.at 8 (.at 4 (.hit 1840) (.at 6 (.hit 1856) (.out 1 1 0 2))) (.out 1 0 2 2))) (.at 7 (.at 8 (.at 4 (.hit 432) (.at 6 (.hit 448) (.at 11 (.hit 2976) (.out 1 1 0 2)))) (.out 1 0 2 1)) (.out 1 0 1 1)))) (.at 10 (.at 11 (.hit 3584) (.at 6 (.at 8 (.hit 1856) (.out 1 2 2 2)) (.out 1 2 0 2))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 1 2 2 1)) (.out 1 2 1 1)) (.out 1 2 0 1)))) (.at 4 (.at 5 (.at 3 (.hit 56) (.at 7 (.at 8 (.hit 432) (.out 1 0 2 0)) (.out 1 0 1 0))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 1 2 2 0)) (.out 1 2 1 0)) (.out 1 2 0 0))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 1 1 2 0)) (.out 1 1 1 0)) (.out 1 1 0 0)))),
  .at 1 (.at 2 (.at 0 (.hit 7) (.at 5 (.at 4 (.hit 54) (.at 8 (.hit 294) (.at 11 (.hit 2086) (.out 0 1 2 2)))) (.at 8 (.at 7 (.hit 390) (.at 11 (.hit 2310) (.out 0 2 1 2))) (.at 10 (.at 11 (.hit 3078) (.out 0 2 2 2)) (.out 0 2 2 1))))) (.at 3 (.at 6 (.at 5 (.at 4 (.hit 56) (.at 8 (.hit 360) (.at 9 (.at 11 (.hit 2600) (.out 2 1 2 2)) (.out 2 1 2 0)))) (.at 9 (.at 8 (.at 7 (.hit 448) (.at 11 (.hit 2880) (.out 2 2 1 2))) (.at 10 (.at 11 (.hit 3584) (.out 2 2 2 2)) (.out 2 2 2 1))) (.at 7 (.at 8 (.hit 448) (.out 2 2 2 0)) (.out 2 2 1 0)))) (.at 9 (.at 5 (.at 4 (.hit 56) (.at 11 (.hit 2600) (.out 2 1 0 2))) (.at 10 (.at 11 (.hit 3584) (.out 2 2 0 2)) (.out 2 2 0 1))) (.at 4 (.at 5 (.hit 56) (.out 2 2 0 0)) (.out 2 1 0 0)))) (.at 6 (.at 9 (.at 8 (.at 7 (.hit 448) (.at 11 (.hit 2880) (.out 2 0 1 2))) (.at 10 (.at 11 (.hit 3584) (.out 2 0 2 2)) (.out 2 0 2 1))) (.at 7 (.at 8 (.hit 448) (.out 2 0 2 0)) (.out 2 0 1 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 0 0 2)) (.out 2 0 0 1)) (.out 2 0 0 0))))) (.at 3 (.at 6 (.at 5 (.at 4 (.hit 56) (.at 8 (.hit 360) (.at 9 (.at 11 (.hit 2600) (.out 1 1 2 2)) (.out 1 1 2 0)))) (.at 9 (.at 8 (.at 7 (.hit 448) (.at 11 (.hit 2880) (.out 1 2 1 2))) (.at 10 (.at 11 (.hit 3584) (.out 1 2 2 2)) (.out 1 2 2 1))) (.at 7 (.at 8 (.hit 448) (.out 1 2 2 0)) (.out 1 2 1 0)))) (.at 9 (.at 5 (.at 4 (.hit 56) (.at 11 (.hit 2600) (.out 1 1 0 2))) (.at 10 (.at 11 (.hit 3584) (.out 1 2 0 2)) (.out 1 2 0 1))) (.at 4 (.at 5 (.hit 56) (.out 1 2 0 0)) (.out 1 1 0 0)))) (.at 6 (.at 9 (.at 8 (.at 7 (.hit 448) (.at 11 (.hit 2880) (.out 1 0 1 2))) (.at 10 (.at 11 (.hit 3584) (.out 1 0 2 2)) (.out 1 0 2 1))) (.at 7 (.at 8 (.hit 448) (.out 1 0 2 0)) (.out 1 0 1 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 1 0 0 2)) (.out 1 0 0 1)) (.out 1 0 0 0)))),
  .at 1 (.at 2 (.at 0 (.hit 7) (.at 5 (.hit 38) (.at 7 (.at 8 (.hit 390) (.at 10 (.hit 1158) (.out 0 2 2 1))) (.at 10 (.at 11 (.hit 3078) (.out 0 2 1 2)) (.out 0 2 1 1))))) (.at 3 (.at 6 (.at 5 (.at 4 (.hit 56) (.at 8 (.hit 360) (.at 9 (.hit 616) (.out 2 1 2 0)))) (.at 7 (.at 8 (.hit 448) (.at 9 (.at 10 (.hit 1728) (.out 2 2 2 1)) (.out 2 2 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 2 1 2)) (.out 2 2 1 1)) (.out 2 2 1 0)))) (.at 9 (.at 5 (.at 4 (.hit 56) (.at 11 (.hit 2600) (.out 2 1 0 2))) (.at 10 (.at 11 (.hit 3584) (.out 2 2 0 2)) (.out 2 2 0 1))) (.at 4 (.at 5 (.hit 56) (.out 2 2 0 0)) (.out 2 1 0 0)))) (.at 6 (.at 7 (.at 8 (.hit 448) (.at 9 (.at 10 (.hit 1728) (.out 2 0 2 1)) (.out 2 0 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 0 1 2)) (.out 2 0 1 1)) (.out 2 0 1 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 0 0 2)) (.out 2 0 0 1)) (.out 2 0 0 0))))) (.at 3 (.at 6 (.at 5 (.at 4 (.hit 56) (.at 8 (.hit 360) (.at 9 (.hit 616) (.out 1 1 2 0)))) (.at 7 (.at 8 (.hit 448) (.at 9 (.at 10 (.hit 1728) (.out 1 2 2 1)) (.out 1 2 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 1 2 1 2)) (.out 1 2 1 1)) (.out 1 2 1 0)))) (.at 9 (.at 5 (.at 4 (.hit 56) (.at 11 (.hit 2600) (.out 1 1 0 2))) (.at 10 (.at 11 (.hit 3584) (.out 1 2 0 2)) (.out 1 2 0 1))) (.at 4 (.at 5 (.hit 56) (.out 1 2 0 0)) (.out 1 1 0 0)))) (.at 6 (.at 7 (.at 8 (.hit 448) (.at 9 (.at 10 (.hit 1728) (.out 1 0 2 1)) (.out 1 0 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 1 0 1 2)) (.out 1 0 1 1)) (.out 1 0 1 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 1 0 0 2)) (.out 1 0 0 1)) (.out 1 0 0 0)))),
  .at 1 (.at 2 (.at 0 (.hit 7) (.at 4 (.at 5 (.hit 54) (.at 7 (.hit 150) (.at 11 (.hit 2070) (.out 0 2 1 2)))) (.at 8 (.at 5 (.hit 294) (.at 7 (.hit 390) (.at 11 (.hit 2310) (.out 0 2 1 2)))) (.at 10 (.at 5 (.hit 1062) (.at 7 (.hit 1158) (.at 11 (.hit 3078) (.out 0 2 1 2)))) (.out 0 1 2 1))))) (.at 3 (.at 4 (.at 5 (.hit 56) (.at 9 (.at 11 (.hit 2584) (.at 6 (.at 7 (.hit 728) (.out 2 2 1 2)) (.out 2 2 0 2))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 2 2 2 0)) (.out 2 2 1 0)) (.out 2 2 0 0)))) (.at 6 (.at 8 (.at 5 (.hit 360) (.at 7 (.hit 448) (.at 9 (.at 11 (.hit 2888) (.out 2 2 1 2)) (.out 2 2 1 0)))) (.at 9 (.at 10 (.at 5 (.hit 1640) (.at 7 (.hit 1728) (.at 11 (.hit 3584) (.out 2 2 1 2)))) (.out 2 1 2 1)) (.out 2 1 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 1 0 2)) (.out 2 1 0 1)) (.out 2 1 0 0)))) (.at 6 (.at 7 (.at 8 (.hit 448) (.at 9 (.at 10 (.hit 1728) (.out 2 0 2 1)) (.out 2 0 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 0 1 2)) (.out 2 0 1 1)) (.out 2 0 1 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 0 0 2)) (.out 2 0 0 1)) (.out 2 0 0 0))))) (.at 3 (.at 4 (.at 5 (.hit 56) (.at 9 (.at 11 (.hit 2584) (.at 6 (.at 7 (.hit 728) (.out 1 2 1 2)) (.out 1 2 0 2))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 1 2 2 0)) (.out 1 2 1 0)) (.out 1 2 0 0)))) (.at 6 (.at 8 (.at 5 (.hit 360) (.at 7 (.hit 448) (.at 9 (.at 11 (.hit 2888) (.out 1 2 1 2)) (.out 1 2 1 0)))) (.at 9 (.at 10 (.at 5 (.hit 1640) (.at 7 (.hit 1728) (.at 11 (.hit 3584) (.out 1 2 1 2)))) (.out 1 1 2 1)) (.out 1 1 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 1 1 0 2)) (.out 1 1 0 1)) (.out 1 1 0 0)))) (.at 6 (.at 7 (.at 8 (.hit 448) (.at 9 (.at 10 (.hit 1728) (.out 1 0 2 1)) (.out 1 0 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 1 0 1 2)) (.out 1 0 1 1)) (.out 1 0 1 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 1 0 0 2)) (.out 1 0 0 1)) (.out 1 0 0 0)))),
  .at 2 (.at 5 (.at 1 (.at 0 (.hit 7) (.at 4 (.hit 54) (.at 8 (.at 7 (.hit 390) (.at 11 (.hit 2342) (.out 0 1 1 2))) (.at 10 (.at 11 (.hit 3108) (.out 0 1 2 2)) (.out 0 1 2 1))))) (.at 4 (.at 3 (.hit 56) (.at 8 (.at 7 (.hit 432) (.at 11 (.hit 2356) (.out 1 0 1 2))) (.at 10 (.at 11 (.hit 3108) (.out 1 0 2 2)) (.out 1 0 2 1)))) (.at 6 (.at 8 (.at 7 (.hit 448) (.at 11 (.hit 2404) (.out 1 1 1 2))) (.at 10 (.at 11 (.hit 3108) (.out 1 1 2 2)) (.out 1 1 2 1))) (.at 10 (.at 11 (.hit 3108) (.out 1 1 0 2)) (.out 1 1 0 1))))) (.at 0 (.at 1 (.hit 7) (.at 6 (.at 8 (.at 7 (.hit 448) (.at 11 (.hit 2373) (.out 1 2 1 2))) (.at 10 (.at 11 (.hit 3077) (.out 1 2 2 2)) (.out 1 2 2 1))) (.at 10 (.at 11 (.hit 3077) (.out 1 2 0 2)) (.out 1 2 0 1)))) (.at 7 (.at 8 (.at 1 (.hit 390) (.at 6 (.hit 448) (.at 10 (.at 11 (.hit 3460) (.out 1 2 0 2)) (.out 1 2 0 1)))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 0 2 2 2)) (.out 0 2 2 1)) (.out 0 2 2 0))) (.at 9 (.at 11 (.at 10 (.hit 3584) (.at 8 (.at 1 (.hit 2822) (.at 6 (.hit 2880) (.out 1 2 0 1))) (.out 0 2 2 1))) (.out 0 2 1 2)) (.out 0 2 1 0))))) (.at 5 (.at 3 (.at 4 (.hit 56) (.at 6 (.at 8 (.at 7 (.hit 448) (.at 11 (.hit 2408) (.out 2 1 1 2))) (.at 10 (.at 11 (.hit 3112) (.out 2 1 2 2)) (.out 2 1 2 1))) (.at 10 (.at 11 (.hit 3112) (.out 2 1 0 2)) (.out 2 1 0 1)))) (.at 7 (.at 8 (.at 4 (.hit 432) (.at 6 (.hit 448) (.at 10 (.at 11 (.hit 3488) (.out 2 1 0 2)) (.out 2 1 0 1)))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 0 2 2)) (.out 2 0 2 1)) (.out 2 0 2 0))) (.at 9 (.at 11 (.at 10 (.hit 3584) (.at 8 (.at 4 (.hit 2864) (.at 6 (.hit 2880) (.out 2 1 0 1))) (.out 2 0 2 1))) (.out 2 0 1 2)) (.out 2 0 1 0)))) (.at 6 (.at 9 (.at 8 (.at 7 (.hit 448) (.at 11 (.hit 2880) (.out 2 2 1 2))) (.at 10 (.at 11 (.hit 3584) (.out 2 2 2 2)) (.out 2 2 2 1))) (.at 7 (.at 8 (.hit 448) (.out 2 2 2 0)) (.out 2 2 1 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 2 0 2)) (.out 2 2 0 1)) (.out 2 2 0 0)))),
  .at 2 (.at 0 (.at 1 (.hit 7) (.at 5 (.at 3 (.at 4 (.hit 56) (.at 11 (.hit 2093) (.at 6 (.at 8 (.hit 365) (.out 1 1 2 2)) (.out 1 1 0 2)))) (.at 10 (.at 11 (.hit 3077) (.at 8 (.at 4 (.hit 1332) (.at 6 (.hit 1349) (.out 1 1 0 2))) (.out 1 0 2 2))) (.at 7 (.at 8 (.at 4 (.hit 432) (.at 6 (.hit 448) (.at 11 (.hit 2468) (.out 1 1 0 2)))) (.out 1 0 2 1)) (.out 1 0 1 1)))) (.at 10 (.at 11 (.hit 3077) (.at 6 (.at 8 (.hit 1349) (.out 1 2 2 2)) (.out 1 2 0 2))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 1 2 2 1)) (.out 1 2 1 1)) (.out 1 2 0 1))))) (.at 4 (.at 5 (.at 1 (.hit 54) (.at 3 (.hit 56) (.at 10 (.at 8 (.hit 1332) (.at 11 (.hit 3124) (.out 1 0 2 2))) (.at 7 (.at 8 (.hit 432) (.out 1 0 2 1)) (.out 1 0 1 1))))) (.at 7 (.at 8 (.at 1 (.hit 390) (.at 6 (.hit 448) (.at 10 (.at 11 (.hit 3460) (.out 1 2 0 2)) (.out 1 2 0 1)))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 0 2 2 2)) (.out 0 2 2 1)) (.out 0 2 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.at 8 (.at 1 (.hit 1798) (.at 6 (.hit 1856) (.out 1 2 0 2))) (.out 0 2 2 2))) (.out 0 2 1 1)) (.out 0 2 1 0)))) (.at 7 (.at 8 (.at 1 (.hit 390) (.at 6 (.hit 448) (.at 11 (.at 5 (.hit 2468) (.at 10 (.hit 3460) (.out 1 2 0 1))) (.out 1 1 0 2)))) (.at 9 (.at 11 (.at 10 (.hit 3584) (.at 5 (.at 1 (.hit 2598) (.at 3 (.hit 2600) (.out 1 0 2 1))) (.out 0 2 2 1))) (.out 0 1 2 2)) (.out 0 1 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.at 8 (.at 1 (.hit 1798) (.at 6 (.hit 1856) (.out 1 1 0 2))) (.out 0 1 2 2))) (.at 5 (.at 1 (.at 8 (.hit 806) (.at 11 (.hit 2598) (.out 0 1 2 2))) (.at 3 (.at 11 (.hit 2600) (.at 6 (.at 8 (.hit 872) (.out 0 1 2 2)) (.out 1 1 0 2))) (.out 1 0 1 1))) (.out 0 2 1 1))) (.out 0 1 1 0))))) (.at 9 (.at 5 (.at 3 (.at 4 (.hit 56) (.at 11 (.hit 2600) (.at 6 (.at 8 (.hit 872) (.out 2 1 2 2)) (.out 2 1 0 2)))) (.at 10 (.at 11 (.hit 3584) (.at 8 (.at 4 (.hit 1840) (.at 6 (.hit 1856) (.out 2 1 0 2))) (.out 2 0 2 2))) (.at 7 (.at 8 (.at 4 (.hit 432) (.at 6 (.hit 448) (.at 11 (.hit 2976) (.out 2 1 0 2)))) (.out 2 0 2 1)) (.out 2 0 1 1)))) (.at 10 (.at 11 (.hit 3584) (.at 6 (.at 8 (.hit 1856) (.out 2 2 2 2)) (.out 2 2 0 2))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 2 2 2 1)) (.out 2 2 1 1)) (.out 2 2 0 1)))) (.at 4 (.at 5 (.at 3 (.hit 56) (.at 7 (.at 8 (.hit 432) (.out 2 0 2 0)) (.out 2 0 1 0))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 2 2 2 0)) (.out 2 2 1 0)) (.out 2 2 0 0))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 2 1 2 0)) (.out 2 1 1 0)) (.out 2 1 0 0)))),
  .at 2 (.at 5 (.at 4 (.at 1 (.hit 54) (.at 3 (.hit 56) (.at 11 (.hit 2100) (.at 7 (.at 8 (.hit 436) (.out 1 0 2 2)) (.out 1 0 1 2))))) (.at 8 (.at 1 (.hit 294) (.at 6 (.at 3 (.hit 360) (.at 7 (.hit 448) (.at 11 (.hit 2404) (.out 1 0 1 2)))) (.at 10 (.at 3 (.hit 1324) (.at 7 (.hit 1412) (.at 11 (.hit 3364) (.out 1 0 1 2)))) (.out 1 1 0 1)))) (.at 0 (.at 1 (.hit 7) (.at 10 (.at 11 (.hit 3077) (.out 1 1 2 2)) (.out 1 1 2 1))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 0 1 2 2)) (.out 0 1 2 1)) (.out 0 1 2 0))))) (.at 7 (.at 8 (.at 1 (.hit 390) (.at 6 (.hit 448) (.at 10 (.hit 1412) (.out 1 2 0 1)))) (.at 0 (.at 1 (.hit 7) (.at 10 (.at 11 (.hit 3077) (.out 1 2 2 2)) (.out 1 2 2 1))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 0 2 2 2)) (.out 0 2 2 1)) (.out 0 2 2 0)))) (.at 0 (.at 1 (.hit 7) (.at 10 (.at 11 (.hit 3077) (.out 1 2 1 2)) (.out 1 2 1 1))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 0 2 1 2)) (.out 0 2 1 1)) (.out 0 2 1 0))))) (.at 9 (.at 4 (.at 5 (.at 3 (.hit 56) (.at 11 (.hit 2608) (.at 7 (.at 8 (.hit 944) (.out 2 0 2 2)) (.out 2 0 1 2)))) (.at 10 (.at 11 (.hit 3584) (.at 7 (.at 8 (.hit 1920) (.out 2 2 2 2)) (.out 2 2 1 2))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 2 2 2 1)) (.out 2 2 1 1)) (.out 2 2 0 1)))) (.at 10 (.at 11 (.hit 3584) (.at 8 (.at 7 (.hit 1920) (.at 3 (.at 5 (.hit 1832) (.out 2 2 1 2)) (.out 2 0 1 2))) (.out 2 1 2 2))) (.at 6 (.at 8 (.at 7 (.hit 448) (.at 5 (.at 3 (.hit 360) (.at 11 (.hit 2912) (.out 2 0 1 2))) (.out 2 2 1 1))) (.out 2 1 2 1)) (.out 2 1 0 1)))) (.at 3 (.at 6 (.at 5 (.at 4 (.hit 56) (.at 8 (.hit 360) (.out 2 1 2 0))) (.at 7 (.at 8 (.hit 448) (.out 2 2 2 0)) (.out 2 2 1 0))) (.at 4 (.at 5 (.hit 56) (.out 2 2 0 0)) (.out 2 1 0 0))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 2 0 2 0)) (.out 2 0 1 0)) (.out 2 0 0 0)))),
  .at 2 (.at 8 (.at 1 (.at 0 (.hit 7) (.at 5 (.hit 294) (.at 7 (.hit 390) (.at 10 (.at 11 (.hit 3332) (.out 0 2 1 2)) (.out 0 2 1 1))))) (.at 6 (.at 7 (.hit 448) (.at 5 (.at 3 (.hit 360) (.at 11 (.hit 2400) (.out 1 0 1 2))) (.at 10 (.at 11 (.hit 3332) (.out 1 2 1 2)) (.out 1 2 1 1)))) (.at 4 (.at 5 (.at 3 (.hit 56) (.at 11 (.hit 2100) (.out 1 0 0 2))) (.at 10 (.at 11 (.hit 3332) (.out 1 2 0 2)) (.out 1 2 0 1))) (.at 10 (.at 11 (.hit 3332) (.out 1 1 0 2)) (.out 1 1 0 1))))) (.at 4 (.at 5 (.at 1 (.hit 54) (.at 3 (.hit 56) (.at 11 (.hit 2100) (.out 1 0 2 2)))) (.at 0 (.at 1 (.hit 7) (.at 10 (.at 11 (.hit 3077) (.out 1 2 2 2)) (.out 1 2 2 1))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 0 2 2 2)) (.out 0 2 2 1)) (.out 0 2 2 0)))) (.at 0 (.at 1 (.hit 7) (.at 10 (.at 11 (.hit 3077) (.out 1 1 2 2)) (.out 1 1 2 1))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 0 1 2 2)) (.out 0 1 2 1)) (.out 0 1 2 0))))) (.at 6 (.at 8 (.at 7 (.hit 448) (.at 5 (.at 3 (.hit 360) (.at 11 (.hit 2400) (.out 2 0 1 2))) (.at 10 (.at 11 (.hit 3392) (.out 2 2 1 2)) (.out 2 2 1 1)))) (.at 9 (.at 4 (.at 5 (.at 3 (.hit 56) (.at 11 (.hit 2608) (.out 2 0 2 2))) (.at 10 (.at 11 (.hit 3584) (.out 2 2 2 2)) (.out 2 2 2 1))) (.at 10 (.at 11 (.hit 3584) (.out 2 1 2 2)) (.out 2 1 2 1))) (.at 3 (.at 4 (.at 5 (.hit 56) (.out 2 2 2 0)) (.out 2 1 2 0)) (.out 2 0 2 0)))) (.at 9 (.at 4 (.at 5 (.at 3 (.hit 56) (.at 11 (.hit 2608) (.out 2 0 0 2))) (.at 10 (.at 11 (.hit 3584) (.out 2 2 0 2)) (.out 2 2 0 1))) (.at 10 (.at 11 (.hit 3584) (.out 2 1 0 2)) (.out 2 1 0 1))) (.at 3 (.at 4 (.at 5 (.hit 56) (.out 2 2 0 0)) (.out 2 1 0 0)) (.out 2 0 0 0)))),
  .at 2 (.at 5 (.at 4 (.at 1 (.hit 54) (.at 3 (.hit 56) (.at 11 (.hit 2100) (.at 6 (.at 8 (.hit 356) (.out 1 0 2 2)) (.out 1 0 0 2))))) (.at 8 (.at 1 (.hit 294) (.at 6 (.hit 356) (.at 10 (.at 11 (.hit 3364) (.out 1 1 0 2)) (.out 1 1 0 1)))) (.at 0 (.at 1 (.hit 7) (.at 10 (.at 11 (.hit 3077) (.out 1 1 2 2)) (.out 1 1 2 1))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 0 1 2 2)) (.out 0 1 2 1)) (.out 0 1 2 0))))) (.at 0 (.at 1 (.hit 7) (.at 10 (.at 11 (.hit 3077) (.at 6 (.at 8 (.hit 1349) (.out 1 2 2 2)) (.out 1 2 0 2))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 1 2 2 1)) (.out 1 2 1 1)) (.out 1 2 0 1)))) (.at 7 (.at 8 (.at 1 (.hit 390) (.at 6 (.hit 448) (.at 10 (.at 11 (.hit 3460) (.out 1 2 0 2)) (.out 1 2 0 1)))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 0 2 2 2)) (.out 0 2 2 1)) (.out 0 2 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.at 8 (.at 1 (.hit 1798) (.at 6 (.hit 1856) (.out 1 2 0 2))) (.out 0 2 2 2))) (.out 0 2 1 1)) (.out 0 2 1 0))))) (.at 6 (.at 9 (.at 5 (.at 8 (.hit 864) (.at 4 (.at 3 (.hit 56) (.at 11 (.hit 2608) (.out 2 0 2 2))) (.at 10 (.at 11 (.hit 3584) (.out 2 1 2 2)) (.out 2 1 2 1)))) (.at 10 (.at 8 (.hit 1856) (.at 11 (.hit 3584) (.out 2 2 2 2))) (.at 7 (.at 8 (.hit 448) (.out 2 2 2 1)) (.out 2 2 1 1)))) (.at 3 (.at 5 (.at 4 (.hit 56) (.at 8 (.hit 360) (.out 2 1 2 0))) (.at 7 (.at 8 (.hit 448) (.out 2 2 2 0)) (.out 2 2 1 0))) (.at 7 (.at 8 (.hit 448) (.out 2 0 2 0)) (.out 2 0 1 0)))) (.at 9 (.at 4 (.at 5 (.at 3 (.hit 56) (.at 11 (.hit 2608) (.out 2 0 0 2))) (.at 10 (.at 11 (.hit 3584) (.out 2 2 0 2)) (.out 2 2 0 1))) (.at 10 (.at 11 (.hit 3584) (.out 2 1 0 2)) (.out 2 1 0 1))) (.at 3 (.at 4 (.at 5 (.hit 56) (.out 2 2 0 0)) (.out 2 1 0 0)) (.out 2 0 0 0)))),
  .at 2 (.at 5 (.at 4 (.at 1 (.hit 54) (.at 3 (.hit 56) (.at 11 (.hit 2100) (.at 6 (.at 7 (.hit 244) (.out 1 0 1 2)) (.out 1 0 0 2))))) (.at 8 (.at 1 (.hit 294) (.at 6 (.at 3 (.hit 360) (.at 7 (.hit 448) (.at 11 (.hit 2404) (.out 1 0 1 2)))) (.at 10 (.at 11 (.hit 3364) (.out 1 1 0 2)) (.out 1 1 0 1)))) (.at 0 (.at 1 (.hit 7) (.at 10 (.at 11 (.hit 3077) (.at 6 (.at 3 (.hit 1133) (.at 7 (.hit 1221) (.out 1 0 1 2))) (.out 1 1 0 2))) (.out 1 1 2 1))) (.at 9 (.at 10 (.at 1 (.hit 1574) (.at 11 (.hit 3584) (.at 6 (.at 3 (.hit 1640) (.at 7 (.hit 1728) (.out 1 0 1 2))) (.out 1 1 0 2)))) (.out 0 1 2 1)) (.out 0 1 2 0))))) (.at 0 (.at 1 (.hit 7) (.at 10 (.at 11 (.hit 3077) (.at 6 (.at 7 (.hit 1221) (.out 1 2 1 2)) (.out 1 2 0 2))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 1 2 2 1)) (.out 1 2 1 1)) (.out 1 2 0 1)))) (.at 7 (.at 8 (.at 1 (.hit 390) (.at 6 (.hit 448) (.at 10 (.at 11 (.hit 3460) (.out 1 2 0 2)) (.out 1 2 0 1)))) (.at 9 (.at 10 (.at 1 (.hit 1670) (.at 6 (.hit 1728) (.at 11 (.hit 3584) (.out 1 2 0 2)))) (.out 0 2 2 1)) (.out 0 2 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 0 2 1 2)) (.out 0 2 1 1)) (.out 0 2 1 0))))) (.at 6 (.at 7 (.at 8 (.hit 448) (.at 9 (.at 10 (.hit 1728) (.at 4 (.at 5 (.hit 752) (.out 2 2 2 1)) (.out 2 1 2 1))) (.at 3 (.at 4 (.at 5 (.hit 56) (.out 2 2 2 0)) (.out 2 1 2 0)) (.out 2 0 2 0)))) (.at 3 (.at 5 (.at 4 (.hit 56) (.at 8 (.hit 360) (.at 9 (.at 10 (.hit 1640) (.out 2 1 2 1)) (.out 2 1 2 0)))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 2 1 2)) (.out 2 2 1 1)) (.out 2 2 1 0))) (.at 9 (.at 11 (.at 10 (.hit 3584) (.at 5 (.at 4 (.hit 2608) (.at 8 (.hit 2912) (.out 2 1 2 1))) (.out 2 2 1 1))) (.out 2 0 1 2)) (.out 2 0 1 0)))) (.at 9 (.at 4 (.at 5 (.at 3 (.hit 56) (.at 11 (.hit 2608) (.out 2 0 0 2))) (.at 10 (.at 11 (.hit 3584) (.out 2 2 0 2)) (.out 2 2 0 1))) (.at 10 (.at 11 (.hit 3584) (.out 2 1 0 2)) (.out 2 1 0 1))) (.at 3 (.at 4 (.at 5 (.hit 56) (.out 2 2 0 0)) (.out 2 1 0 0)) (.out 2 0 0 0)))),
  .at 2 (.at 5 (.at 1 (.at 0 (.hit 7) (.at 4 (.hit 54) (.at 8 (.hit 294) (.at 11 (.hit 2086) (.out 0 1 2 2))))) (.at 3 (.at 4 (.hit 56) (.at 11 (.hit 2092) (.at 6 (.at 8 (.hit 360) (.out 1 1 2 2)) (.out 1 1 0 2)))) (.at 10 (.at 11 (.hit 3108) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 1 0 2 2)) (.out 1 0 1 2)) (.out 1 0 0 2))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 1 0 2 1)) (.out 1 0 1 1)) (.out 1 0 0 1))))) (.at 7 (.at 1 (.at 0 (.hit 7) (.at 8 (.hit 390) (.at 10 (.at 11 (.hit 3204) (.out 0 2 2 2)) (.out 0 2 2 1)))) (.at 6 (.at 8 (.hit 448) (.at 10 (.at 11 (.hit 3204) (.out 1 2 2 2)) (.out 1 2 2 1))) (.at 10 (.at 11 (.hit 3204) (.out 1 2 0 2)) (.out 1 2 0 1)))) (.at 0 (.at 1 (.hit 7) (.at 10 (.at 11 (.hit 3077) (.out 1 2 1 2)) (.out 1 2 1 1))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 0 2 1 2)) (.out 0 2 1 1)) (.out 0 2 1 0))))) (.at 3 (.at 6 (.at 5 (.at 4 (.hit 56) (.at 8 (.hit 360) (.at 11 (.hit 2152) (.out 2 1 2 2)))) (.at 7 (.at 8 (.hit 448) (.at 10 (.at 11 (.hit 3264) (.out 2 2 2 2)) (.out 2 2 2 1))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 2 1 2)) (.out 2 2 1 1)) (.out 2 2 1 0)))) (.at 9 (.at 5 (.at 4 (.hit 56) (.at 11 (.hit 2600) (.out 2 1 0 2))) (.at 10 (.at 11 (.hit 3584) (.out 2 2 0 2)) (.out 2 2 0 1))) (.at 4 (.at 5 (.hit 56) (.out 2 2 0 0)) (.out 2 1 0 0)))) (.at 6 (.at 7 (.at 8 (.hit 448) (.at 10 (.at 11 (.hit 3264) (.out 2 0 2 2)) (.out 2 0 2 1))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 0 1 2)) (.out 2 0 1 1)) (.out 2 0 1 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 0 0 2)) (.out 2 0 0 1)) (.out 2 0 0 0)))),
  .at 2 (.at 5 (.at 8 (.at 1 (.hit 294) (.at 3 (.at 4 (.hit 56) (.at 6 (.hit 360) (.at 11 (.hit 2348) (.out 1 1 0 2)))) (.at 6 (.at 7 (.hit 448) (.at 10 (.at 11 (.hit 3364) (.out 1 0 1 2)) (.out 1 0 1 1))) (.at 10 (.at 11 (.hit 3364) (.out 1 0 0 2)) (.out 1 0 0 1))))) (.at 4 (.at 1 (.hit 54) (.at 3 (.hit 56) (.at 10 (.at 11 (.hit 3124) (.at 6 (.at 7 (.hit 1268) (.out 1 0 1 2)) (.out 1 0 0 2))) (.out 1 0 2 1)))) (.at 0 (.at 1 (.hit 7) (.at 3 (.at 6 (.hit 109) (.at 11 (.hit 2093) (.out 1 1 0 2))) (.at 10 (.at 11 (.hit 3077) (.at 6 (.at 7 (.hit 1221) (.out 1 0 1 2)) (.out 1 0 0 2))) (.out 1 0 2 1)))) (.at 9 (.at 1 (.hit 550) (.at 3 (.at 6 (.hit 616) (.at 11 (.hit 2600) (.out 1 1 0 2))) (.at 10 (.at 11 (.hit 3584) (.at 6 (.at 7 (.hit 1728) (.out 1 0 1 2)) (.out 1 0 0 2))) (.out 1 0 2 1)))) (.out 0 1 2 0))))) (.at 0 (.at 1 (.hit 7) (.at 10 (.at 11 (.hit 3077) (.at 6 (.at 7 (.hit 1221) (.out 1 2 1 2)) (.out 1 2 0 2))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 1 2 2 1)) (.out 1 2 1 1)) (.out 1 2 0 1)))) (.at 7 (.at 8 (.at 1 (.hit 390) (.at 6 (.hit 448) (.at 10 (.at 11 (.hit 3460) (.out 1 2 0 2)) (.out 1 2 0 1)))) (.at 9 (.at 10 (.at 1 (.hit 1670) (.at 6 (.hit 1728) (.at 11 (.hit 3584) (.out 1 2 0 2)))) (.out 0 2 2 1)) (.out 0 2 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 0 2 1 2)) (.out 0 2 1 1)) (.out 0 2 1 0))))) (.at 3 (.at 6 (.at 5 (.at 4 (.hit 56) (.at 8 (.hit 360) (.at 9 (.hit 616) (.out 2 1 2 0)))) (.at 7 (.at 8 (.hit 448) (.at 9 (.at 10 (.hit 1728) (.out 2 2 2 1)) (.out 2 2 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 2 1 2)) (.out 2 2 1 1)) (.out 2 2 1 0)))) (.at 9 (.at 5 (.at 4 (.hit 56) (.at 11 (.hit 2600) (.out 2 1 0 2))) (.at 10 (.at 11 (.hit 3584) (.out 2 2 0 2)) (.out 2 2 0 1))) (.at 4 (.at 5 (.hit 56) (.out 2 2 0 0)) (.out 2 1 0 0)))) (.at 6 (.at 7 (.at 8 (.hit 448) (.at 9 (.at 10 (.hit 1728) (.out 2 0 2 1)) (.out 2 0 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 0 1 2)) (.out 2 0 1 1)) (.out 2 0 1 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 0 0 2)) (.out 2 0 0 1)) (.out 2 0 0 0)))),
  .at 2 (.at 5 (.at 4 (.at 1 (.hit 54) (.at 3 (.hit 56) (.at 6 (.at 7 (.at 8 (.hit 448) (.at 11 (.hit 2292) (.out 1 0 2 2))) (.at 10 (.at 11 (.hit 3124) (.out 1 0 1 2)) (.out 1 0 1 1))) (.at 10 (.at 11 (.hit 3124) (.out 1 0 0 2)) (.out 1 0 0 1))))) (.at 8 (.at 1 (.hit 294) (.at 6 (.at 3 (.hit 360) (.at 7 (.hit 448) (.at 10 (.at 11 (.hit 3364) (.out 1 0 1 2)) (.out 1 0 1 1)))) (.at 10 (.at 11 (.hit 3364) (.out 1 1 0 2)) (.out 1 1 0 1)))) (.at 0 (.at 1 (.hit 7) (.at 11 (.at 10 (.hit 3077) (.at 6 (.at 3 (.hit 2125) (.at 7 (.hit 2245) (.out 1 0 1 1))) (.out 1 1 0 1))) (.out 1 1 2 2))) (.at 9 (.at 11 (.at 1 (.hit 2566) (.at 10 (.hit 3584) (.at 6 (.at 3 (.hit 2632) (.at 7 (.hit 2752) (.out 1 0 1 1))) (.out 1 1 0 1)))) (.out 0 1 2 2)) (.out 0 1 2 0))))) (.at 0 (.at 1 (.hit 7) (.at 11 (.at 10 (.hit 3077) (.at 3 (.at 4 (.hit 2077) (.at 6 (.hit 2125) (.out 1 1 0 1))) (.at 6 (.at 7 (.hit 2245) (.out 1 0 1 1)) (.out 1 0 0 1)))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 1 2 2 2)) (.out 1 2 1 2)) (.out 1 2 0 2)))) (.at 9 (.at 11 (.at 1 (.hit 2566) (.at 10 (.hit 3584) (.at 3 (.at 4 (.hit 2584) (.at 6 (.hit 2632) (.out 1 1 0 1))) (.at 6 (.at 7 (.hit 2752) (.out 1 0 1 1)) (.out 1 0 0 1))))) (.at 7 (.at 8 (.at 1 (.hit 390) (.at 6 (.hit 448) (.out 1 2 0 2))) (.out 0 2 2 2)) (.out 0 2 1 2))) (.at 7 (.at 8 (.at 1 (.hit 390) (.at 6 (.hit 448) (.at 11 (.at 10 (.hit 3460) (.at 3 (.at 4 (.hit 2460) (.out 1 1 0 1)) (.out 1 0 0 1))) (.out 1 2 0 2)))) (.out 0 2 2 0)) (.out 0 2 1 0))))) (.at 3 (.at 6 (.at 5 (.at 4 (.hit 56) (.at 8 (.hit 360) (.at 9 (.at 11 (.hit 2632) (.out 2 1 2 2)) (.out 2 1 2 0)))) (.at 7 (.at 8 (.hit 448) (.at 9 (.at 11 (.hit 2632) (.out 2 2 2 2)) (.out 2 2 2 0))) (.at 9 (.at 11 (.hit 2632) (.out 2 2 1 2)) (.out 2 2 1 0)))) (.at 4 (.at 5 (.hit 56) (.at 9 (.at 11 (.hit 2584) (.out 2 2 0 2)) (.out 2 2 0 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 1 0 2)) (.out 2 1 0 1)) (.out 2 1 0 0)))) (.at 6 (.at 7 (.at 8 (.hit 448) (.at 9 (.at 11 (.hit 2752) (.out 2 0 2 2)) (.out 2 0 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 0 1 2)) (.out 2 0 1 1)) (.out 2 0 1 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 0 0 2)) (.out 2 0 0 1)) (.out 2 0 0 0)))),
  .at 2 (.at 5 (.at 4 (.at 1 (.hit 54) (.at 3 (.hit 56) (.at 10 (.at 11 (.hit 3124) (.at 6 (.at 7 (.hit 1268) (.out 1 0 1 2)) (.out 1 0 0 2))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 1 0 2 1)) (.out 1 0 1 1)) (.out 1 0 0 1))))) (.at 8 (.at 1 (.hit 294) (.at 6 (.at 3 (.hit 360) (.at 7 (.hit 448) (.at 10 (.at 11 (.hit 3364) (.out 1 0 1 2)) (.out 1 0 1 1)))) (.at 10 (.at 11 (.hit 3364) (.out 1 1 0 2)) (.out 1 1 0 1)))) (.at 0 (.at 1 (.hit 7) (.at 10 (.at 11 (.hit 3077) (.at 6 (.at 3 (.hit 1133) (.at 7 (.hit 1221) (.out 1 0 1 2))) (.out 1 1 0 2))) (.out 1 1 2 1))) (.at 9 (.at 10 (.at 1 (.hit 1574) (.at 11 (.hit 3584) (.at 6 (.at 3 (.hit 1640) (.at 7 (.hit 1728) (.out 1 0 1 2))) (.out 1 1 0 2)))) (.out 0 1 2 1)) (.out 0 1 2 0))))) (.at 0 (.at 1 (.hit 7) (.at 6 (.at 7 (.at 8 (.hit 448) (.at 10 (.hit 1221) (.at 3 (.at 4 (.hit 221) (.out 1 1 2 1)) (.out 1 0 2 1)))) (.at 11 (.at 10 (.hit 3077) (.at 3 (.at 4 (.hit 2077) (.at 8 (.hit 2381) (.out 1 1 2 1))) (.out 1 0 1 1))) (.out 1 2 1 2))) (.at 11 (.at 10 (.hit 3077) (.at 3 (.at 4 (.hit 2077) (.out 1 1 0 1)) (.out 1 0 0 1))) (.out 1 2 0 2)))) (.at 7 (.at 8 (.at 1 (.hit 390) (.at 6 (.hit 448) (.at 11 (.at 10 (.hit 3460) (.at 3 (.at 4 (.hit 2460) (.out 1 1 0 1)) (.out 1 0 0 1))) (.out 1 2 0 2)))) (.at 9 (.at 10 (.at 1 (.hit 1670) (.at 6 (.hit 1728) (.at 11 (.hit 3584) (.out 1 2 0 2)))) (.at 4 (.at 1 (.hit 662) (.at 3 (.at 6 (.hit 728) (.at 11 (.hit 2584) (.out 1 2 0 2))) (.out 1 0 2 1))) (.out 0 1 2 1))) (.out 0 2 2 0))) (.at 9 (.at 11 (.at 10 (.hit 3584) (.at 1 (.at 4 (.hit 2582) (.at 8 (.hit 2822) (.out 0 1 2 1))) (.at 3 (.at 4 (.hit 2584) (.at 6 (.at 8 (.hit 2888) (.out 0 1 2 1)) (.out 1 1 0 1))) (.out 1 0 1 1)))) (.out 0 2 1 2)) (.out 0 2 1 0))))) (.at 3 (.at 4 (.at 5 (.hit 56) (.at 9 (.at 11 (.hit 2584) (.at 6 (.at 7 (.hit 728) (.out 2 2 1 2)) (.out 2 2 0 2))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 2 2 2 0)) (.out 2 2 1 0)) (.out 2 2 0 0)))) (.at 6 (.at 8 (.at 5 (.hit 360) (.at 7 (.hit 448) (.at 9 (.at 11 (.hit 2888) (.out 2 2 1 2)) (.out 2 2 1 0)))) (.at 9 (.at 10 (.at 5 (.hit 1640) (.at 7 (.hit 1728) (.at 11 (.hit 3584) (.out 2 2 1 2)))) (.out 2 1 2 1)) (.out 2 1 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 1 0 2)) (.out 2 1 0 1)) (.out 2 1 0 0)))) (.at 6 (.at 7 (.at 8 (.hit 448) (.at 9 (.at 10 (.hit 1728) (.out 2 0 2 1)) (.out 2 0 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 0 1 2)) (.out 2 0 1 1)) (.out 2 0 1 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 2 0 0 2)) (.out 2 0 0 1)) (.out 2 0 0 0)))),
  .at 0 (.at 1 (.at 2 (.hit 7) (.at 3 (.at 4 (.at 5 (.hit 56) (.at 11 (.hit 2075) (.at 6 (.at 7 (.hit 219) (.out 2 2 1 2)) (.out 2 2 0 2)))) (.at 10 (.at 11 (.hit 3075) (.at 6 (.at 5 (.hit 1131) (.at 7 (.hit 1219) (.out 2 2 1 2))) (.out 2 1 0 2))) (.at 6 (.at 8 (.at 5 (.hit 360) (.at 7 (.hit 448) (.at 11 (.hit 2379) (.out 2 2 1 2)))) (.out 2 1 2 1)) (.out 2 1 0 1)))) (.at 10 (.at 11 (.hit 3075) (.at 6 (.at 7 (.hit 1219) (.out 2 0 1 2)) (.out 2 0 0 2))) (.at 6 (.at 7 (.at 8 (.hit 448) (.out 2 0 2 1)) (.out 2 0 1 1)) (.out 2 0 0 1))))) (.at 3 (.at 5 (.at 4 (.hit 56) (.at 8 (.at 2 (.hit 301) (.at 6 (.hit 360) (.at 10 (.at 11 (.hit 3369) (.out 2 1 0 2)) (.out 2 1 0 1)))) (.at 9 (.at 10 (.at 2 (.hit 1581) (.at 6 (.hit 1640) (.at 11 (.hit 3584) (.out 2 1 0 2)))) (.out 1 1 2 1)) (.out 1 1 2 0)))) (.at 7 (.at 8 (.at 2 (.hit 389) (.at 6 (.hit 448) (.at 11 (.at 4 (.hit 2457) (.at 10 (.hit 3457) (.out 2 1 0 1))) (.out 2 2 0 2)))) (.at 9 (.at 4 (.at 2 (.hit 669) (.at 6 (.hit 728) (.at 11 (.hit 2584) (.out 2 2 0 2)))) (.at 10 (.at 2 (.hit 1669) (.at 6 (.hit 1728) (.at 11 (.hit 3584) (.out 2 1 0 2)))) (.out 1 1 2 1))) (.out 1 2 2 0))) (.at 9 (.at 11 (.at 4 (.hit 2584) (.at 10 (.hit 3584) (.at 8 (.at 2 (.hit 2829) (.at 6 (.hit 2888) (.out 2 1 0 1))) (.out 1 1 2 1)))) (.out 1 2 1 2)) (.out 1 2 1 0)))) (.at 7 (.at 8 (.at 2 (.hit 389) (.at 6 (.hit 448) (.at 10 (.at 11 (.hit 3457) (.out 2 0 0 2)) (.out 2 0 0 1)))) (.at 9 (.at 10 (.at 2 (.hit 1669) (.at 6 (.hit 1728) (.at 11 (.hit 3584) (.out 2 0 0 2)))) (.out 1 0 2 1)) (.out 1 0 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 1 0 1 2)) (.out 1 0 1 1)) (.out 1 0 1 0))))) (.at 6 (.at 7 (.at 8 (.hit 448) (.at 9 (.at 10 (.hit 1728) (.at 4 (.at 3 (.hit 728) (.at 1 (.at 2 (.hit 726) (.out 2 0 2 1)) (.out 1 0 2 1))) (.out 0 1 2 1))) (.at 4 (.at 5 (.at 3 (.hit 56) (.at 1 (.at 2 (.hit 54) (.at 10 (.hit 1266) (.out 2 0 2 1))) (.out 1 0 2 0))) (.out 0 2 2 0)) (.out 0 1 2 0)))) (.at 5 (.at 3 (.at 4 (.hit 56) (.at 8 (.hit 360) (.at 9 (.at 10 (.hit 1640) (.out 0 1 2 1)) (.out 0 1 2 0)))) (.at 1 (.at 2 (.at 4 (.hit 54) (.at 8 (.hit 358) (.at 9 (.at 10 (.hit 1638) (.out 0 1 2 1)) (.out 0 1 2 0)))) (.at 10 (.at 11 (.at 4 (.hit 3122) (.at 8 (.hit 3426) (.at 9 (.hit 3584) (.out 0 1 2 0)))) (.out 2 0 1 2)) (.out 2 0 1 1))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 1 0 1 2)) (.out 1 0 1 1)) (.out 1 0 1 0)))) (.at 9 (.at 11 (.at 10 (.hit 3584) (.at 3 (.at 4 (.hit 2584) (.at 8 (.hit 2888) (.out 0 1 2 1))) (.at 1 (.at 2 (.at 4 (.hit 2582) (.at 8 (.hit 2886) (.out 0 1 2 1))) (.out 2 0 1 1)) (.out 1 0 1 1)))) (.out 0 2 1 2)) (.out 0 2 1 0)))) (.at 4 (.at 5 (.at 3 (.hit 56) (.at 2 (.at 1 (.hit 54) (.at 7 (.at 8 (.hit 436) (.at 9 (.at 10 (.hit 1716) (.out 1 0 2 1)) (.out 1 0 2 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 1 0 1 2)) (.out 1 0 1 1)) (.out 1 0 1 0)))) (.at 10 (.at 11 (.at 1 (.hit 3122) (.at 9 (.hit 3584) (.at 7 (.at 8 (.hit 3504) (.out 1 0 2 0)) (.out 1 0 1 0)))) (.out 2 0 0 2)) (.out 2 0 0 1)))) (.at 9 (.at 11 (.at 3 (.hit 2584) (.at 10 (.hit 3584) (.at 2 (.at 1 (.hit 2582) (.at 7 (.at 8 (.hit 2964) (.out 1 0 2 1)) (.out 1 0 1 1))) (.out 2 0 0 1)))) (.out 0 2 0 2)) (.out 0 2 0 0))) (.at 9 (.at 10 (.at 11 (.hit 3584) (.out 0 1 0 2)) (.out 0 1 0 1)) (.out 0 1 0 0))))]

end FourLoose
