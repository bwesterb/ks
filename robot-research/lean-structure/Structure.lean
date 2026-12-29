/-
The main theorems, with the axioms they use.  Definitions: the `Statement.lean` of each folder.
-/
import ThreeSquares.Examples
import ThreeSquares.General
import ThreeSquares.GeneralFits
import ThreeSquares.Main
import Exchange.Examples
import Exchange.General
import Exchange.Main
import BowTies.Examples
import BowTies.General
import BowTies.Main
import Balance.Examples
import Balance.General
import Balance.Main
import StarBases.Examples
import StarBases.General
import StarBases.Main
import Fields.Examples
import Fields.General
import Fields.Main
import Fields.Moving

#print axioms ThreeSquares.threeSquares
#print axioms ThreeSquares.baseSum
#print axioms ThreeSquares.pathRule
#print axioms ThreeSquares.baseFits
#print axioms ThreeSquares.baseFitsAngles
#print axioms ThreeSquares.baseFitsAlways
#print axioms ThreeSquares.sound
#print axioms ThreeSquares.eleven
#print axioms ThreeSquares.whole
#print axioms ThreeSquares.General.eleven_complex
#print axioms ThreeSquares.General.whole_complex
#print axioms ThreeSquares.General.base_fits_abs
#print axioms ThreeSquares.General.path_exact
#print axioms ThreeSquares.General.dim_squares

#print axioms Exchange.loose_bases
#print axioms Exchange.eleven_bases
#print axioms Exchange.exchange
#print axioms Exchange.common_defect_part
#print axioms Exchange.linked_gaps
#print axioms Exchange.linked_gaps_strict
#print axioms Exchange.linked_gaps_strict_fails
#print axioms Exchange.lemmaH
#print axioms Exchange.half_gap_covers
#print axioms Exchange.Examples.ck_isKS
#print axioms Exchange.General.loose_exact
#print axioms Exchange.General.star_29
#print axioms Exchange.General.star_30

#print axioms BowTies.bases_pairs_le_one
#print axioms BowTies.base_bowtie_pairs_le_two
#print axioms BowTies.bowties_pairs_le_three
#print axioms BowTies.cell_lemma
#print axioms BowTies.cross_always_zero
#print axioms BowTies.always_one
#print axioms BowTies.hung_base_stops
#print axioms BowTies.General.fans_le
#print axioms BowTies.General.fans_lt
#print axioms BowTies.General.always_zero_iff

#print axioms Balance.negative_triple
#print axioms Balance.base_on_negative_triple
#print axioms Balance.ks_of_balanced
#print axioms Balance.flexible_by_counting

#print axioms StarBases.theoremS
#print axioms StarBases.theoremS_count
#print axioms StarBases.no_five_star
#print axioms StarBases.theoremS_graph
#print axioms StarBases.no_five_star_graph
#print axioms StarBases.star_component
#print axioms StarBases.fake30_uncolourable
#print axioms StarBases.fake30_square_free

#print axioms Fields.odd_prime_over_Q
#print axioms Fields.odd_prime_over_number_field
#print axioms Fields.twin
#print axioms Fields.rational_system
#print axioms Fields.parity_over_Q
#print axioms Fields.parity
#print axioms Fields.twin_or_dyadic
#print axioms Fields.system_twin_or_dyadic
#print axioms Fields.moving36_isKS
#print axioms Fields.moving36_moves
