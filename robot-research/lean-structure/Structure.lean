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
import Cutting.Examples
import Cutting.General
import Cutting.Main
import PatternRule.Examples
import PatternRule.Excluded
import PatternRule.General
import PatternRule.Main
import PatternRule.Original
import PatternRule.Pairs
import OneMistake.Examples
import OneMistake.General
import OneMistake.Main
import OneMistake.Rules
import ThreeLoose.Examples
import ThreeLoose.General
import ThreeLoose.Main
import FourGraphs.Examples
import FourGraphs.Main
import TakeOver.Examples
import Polygon.Examples
import CapRule.Examples
import CapRule.Order25
import Mates.Examples
import Interval.Untouched
import Interval.Forced
import Interval.Examples
import Interval.Crit
import Linear.Built0
import Linear.CapPasses0
import Linear.CapPasses1
import Linear.CapPasses2
import Linear.CapPasses3
import Linear.Controls
import Linear.Eleven0
import Linear.Eleven1
import Linear.Eleven2
import Linear.Eleven3
import Linear.Eleven4
import Linear.Least0
import Linear.Order280
import SharedWinner.Examples
import SharedWinner.Main
import FourBodyDiagonals.Lines
import FourBodyDiagonals.Main
import FourBodyDiagonals.Signs
import FourBodyDiagonals.Tests
import FourBodyDiagonals.Three
import ComponentsAtThree.Colour
import ComponentsAtThree.Contacts
import ComponentsAtThree.Main
import ComponentsAtThree.Phases
import ConnectedUnits.Junction
import ConnectedUnits.Local
import ConnectedUnits.Main
import ConnectedUnits.Rep
import ConnectedUnits.Square
import RankFourTable.Main
import RankFourTable.Phase
import RankFourTable.Witness
import TwoForests.Count
import TwoForests.Forests
import TwoForests.Heights
import TwoForests.Pentagons
import TwoForests.Real
import TwoForests.Setting
import GeneratingCap.Main
import LimitedExceptional.Main
import FewExceptional.Main
import NotAPower.Main
import PrescribedRay.Main
import PrescribedRay.Two
import SixToEight.Main
import TwoPrimePentagons.Block
import TwoPrimePentagons.Descent
import TwoPrimePentagons.Geometry
import TwoPrimePentagons.Labels
import TwoPrimePentagons.Lift
import TwoPrimePentagons.Main
import TwoPrimePentagons.Occur
import TwoPrimePentagons.Rows
import TwoPrimePentagons.Table
import CapThrough.Angle
import CapThrough.Inner
import CapThrough.Main
import CapThrough.Mass
import CapThrough.Poly
import PrimeClearing.Main
import PrimeClearing.Rational
import PrimeClearing.Row
import PrimeClearing.Star
import PrimeClearing.Two
import GenerationFifteen.Main
import GenerationFifteen.Statement
import TwoPrescribed.Main
import TwoPrescribed.Statement
import NoFullBases.Main
import NoFullBases.Statement
import NoFullBases.Table
import FlatThirteen.Main
import FlatThirteen.Statement
import ManyMisses.Exceptional
import ManyMisses.Generating
import ManyMisses.Main
import ManyMisses.Protect
import DyadicBranches.Bits
import DyadicBranches.Local
import DyadicBranches.Main
import FrameTree.Main
import FrameTree.Metric
import FrameTree.Rays
import FrameTree.Subtree
import FrameTree.Tips
import OverlapCertificate.Angle
import OverlapCertificate.Chance
import OverlapCertificate.Check
import OverlapCertificate.Data
import OverlapCertificate.Main
import OverlapCertificate.Results
import OverlapCertificate.Sector
import PrimeRetraction.Frame
import PrimeRetraction.Main
import PrimeRetraction.Mink
import PrimeRetraction.Step
import DegreeAtTwentyTwo.Main
import TwentyAvailable.Main
import ThreeUnitLabels.Main
import NineteenAvailable.Main
import FiveExternalRays.Main
import DisjointAtTwentyThree.Main
import EightAtTwentyThree.Main
import OneIsolatedTriple.Main
import WeightTwentyThree.Graph
import WeightTwentyThree.Main
import ThreeMarks.Contacts
import ThreeMarks.Main
import OneDoubledRay.Apply
import OneDoubledRay.Count
import OneDoubledRay.Halves
import OneDoubledRay.Main
import OneDoubledRay.Nums
import OneDoubledRay.Pairs
import EdgeAdditions.Bound
import EdgeAdditions.Corner
import EdgeAdditions.Estimate
import EdgeAdditions.Local
import EdgeAdditions.Main
import EdgeAdditions.Ring
import EdgeAdditions.Share
import LayersOfWeight.Curve
import LayersOfWeight.Layers
import LayersOfWeight.Main
import LayersOfWeight.Repair
import WeightedCircle.Equal
import WeightedCircle.Lists
import WeightedCircle.Main
import WeightedCircle.Order
import WeightedCircle.Share
import WeightedCircle.Statement
import WeightedCircle.Window
import SqrtSixException.Main
import SqrtSixException.Statement
import PairsAtThirty.Main
import PairsAtThirty.Statement
import FourInteriors.Main
import FourInteriors.Statement
import ProjectChoice.Main
import ProjectChoice.Statement
import FourMarksRepair.Main
import FourMarksRepair.Statement
import MajorityOfCaps.Main
import MajorityOfCaps.Statement
import FifteenOff.Main
import FifteenOff.Statement
import FifteenOff.Weights
import OrdinaryPairsExtend.Main
import OrdinaryPairsExtend.Statement
import DoubleMisses.Graph
import DoubleMisses.Main
import DoubleMisses.Statement
import ThreeRepeats.Main
import ThreeRepeats.Statement
import RotatingSectors.Circle
import RotatingSectors.Curve
import RotatingSectors.Main
import RotatingSectors.Numbers
import RotatingSectors.Statement
import NoFourfoldRay.Main
import NoFourfoldRay.Statement
import GeneratingMinimum.Main
import GeneratingMinimum.Statement
import GeneratingMinimum.Two
import OptimalMiss.Main
import OptimalMiss.Statement
import FiveRepeats.Main
import FiveRepeats.Statement
import NineInPaths.Main
import NineInPaths.Reduce
import NineInPaths.Statement
import FourMarksNine.Main
import FourMarksNine.Plane
import FourMarksNine.Statement
import FewMarksFlat.Main
import FewMarksFlat.Statement
import FewMarksThirty.Main
import FewMarksThirty.Shape
import FewMarksThirty.Small
import FewMarksThirty.Statement
import FewMarksPair.Abstract
import FewMarksPair.Abstract3
import FewMarksPair.Closure
import FewMarksPair.Count
import FewMarksPair.Main
import FewMarksPair.Statement
import FieldThroughThirty.Main
import FieldThroughThirty.Statement
import FourPathTypes.Leaves
import FourPathTypes.Main
import FourPathTypes.Mid
import FourPathTypes.Sel
import FourPathTypes.Three
import FourPathTypes.Tri
import FourSignPaths.Arms
import FourSignPaths.Cases
import FourSignPaths.Four
import FourSignPaths.Kept
import FourSignPaths.Main
import FourSignPaths.Repeat
import MissingSignPaths.Count
import MissingSignPaths.Graph
import MissingSignPaths.Main
import MissingSignPaths.Numbers
import MissingSignPaths.Pairs
import MissingSignPaths.Statement
import MissingSignPaths.Three
import MissingSignPaths.Types
import FourGapGraphs.Block
import FourGapGraphs.Bridge
import FourGapGraphs.Graph
import FourGapGraphs.Main
import FourGapGraphs.Mat
import SharedPerpendiculars.Main
import SharedPerpendiculars.Matching
import SharedPerpendiculars.Statement
import SharedPerpendiculars.Table
import TwoInteriors.Main
import TwoInteriors.One
import TwoInteriors.Statement
import TwoInteriors.Zero
import ThreeChains.Chain
import ThreeChains.Count
import ThreeChains.Ends
import ThreeChains.Main
import ThreeChains.Real
import ThreeChains.Sides
import ThreeChains.Slopes
import ThreeChains.Statement
import FieldRecovered.Chain
import FieldRecovered.Diag
import FieldRecovered.Kept
import FieldRecovered.Ladder
import FieldRecovered.Main
import FieldRecovered.NoTurn
import FieldRecovered.Special
import FieldRecovered.Statement
import FieldRecovered.Two
import InteriorChoice.Main
import InteriorChoice.Statement
import InteriorChoice.Table
import SevenChoices.Main
import SevenChoices.Statement
import SevenChoices.Table
import NoSharedExtra.Count
import NoSharedExtra.Main
import NoSharedExtra.Odd
import NoSharedExtra.Statement
import NoSharedExtra.Table
import ThreeConnected.Frames
import ThreeConnected.Incidence
import ThreeConnected.Main
import ThreeConnected.Transfer
import FifteenForests.Forest
import FifteenForests.Main
import ThreePartnerPaths.Main
import EssentialActive.Main
import InteriorBases.Main
import NineFromFourteen.Main
import GeneratingClasses.Classes
import GeneratingClasses.Main
import GeneratingClasses.Statement
import SixtyNineAngles.Main
import CompletedPairs.Cliques
import CompletedPairs.Match
import CompletedPairs.Obstruction
import CompletedPairs.Rays
import OddCycleMoves.Count
import OddCycleMoves.Gaps
import OddCycleMoves.Main
import OddCycleMoves.Odd
import OddCycleMoves.Rays
import OddCycleMoves.Setup
import OddCycleMoves.Shape
import DoubleGroup.Edge
import DoubleGroup.Like
import DoubleGroup.LikeTests
import DoubleGroup.Low
import DoubleGroup.Main
import DoubleGroup.Opp
import DoubleGroup.OppTests
import DoubleGroup.Sectors
import DoubleGroup.Setup
import DoubleGroup.Tools
import DoubleGroup.Two
import OrdinaryExtra.Main
import OrdinaryExtra.Statement
import OrdinaryExtra.Table
import FiveIndependent.Main
import FiveIndependent.Table
import PendantPairs.Main
import PendantPairs.Statement
import PendantPairs.Table
import InternalRays.Main
import InternalRays.Statement
import InternalRays.Table
import SlidingBasis.Choice
import SlidingBasis.Main
import SlidingBasis.Path
import SlidingBasis.Statement
import MovingHole.Claim
import MovingHole.Examples
import MovingHole.Long
import MovingHole.Maximum
import MovingHole.Real
import MovingHole.Savings
import LastRange.Algebra
import LastRange.Main
import LastRange.Range
import LastRange.TestThree
import LastRange.TestTwo
import LastRange.Tests
import BasisGraph.Count
import BasisGraph.Examples
import BasisGraph.Place
import BasisGraph.Recover
import BasisGraph.Reduce
import BasisGraph.Statement
import RestorationChance.Examples
import RestorationChance.Law
import RestorationChance.Main
import RestorationChance.Region
import RestorationChance.Statement
import RestorationChance.Two
import RestorationChance.Volume
import SixForOneMiss.Main
import ThirdWitness.Large
import ThirdWitness.LargeEnd
import ThirdWitness.LargeLast
import ThirdWitness.Main
import ThirdWitness.Middle
import ThirdWitness.Negative
import ThirdWitness.NegativeEnd
import ThirdWitness.Tests
import PentagonsFromDegrees.Count
import PentagonsFromDegrees.Examples
import PentagonsFromDegrees.Main
import PentagonsFromDegrees.Statement
import ForcedZeroBound.Colour
import ForcedZeroBound.Example
import ForcedZeroBound.Examples
import ForcedZeroBound.Main
import ForcedZeroBound.Numbers
import ForcedZeroBound.Statement
import ForcedZeroBound.Tables
import PathTwoInteriors.Common
import PathTwoInteriors.Exclude
import PathTwoInteriors.Main
import PathTwoInteriors.NegOne
import PathTwoInteriors.NegThree
import PathTwoInteriors.NegTwo
import PathTwoInteriors.PosFour
import PathTwoInteriors.PosOne
import PathTwoInteriors.PosThree
import PathTwoInteriors.PosTwo
import PathTwoInteriors.Tests
import ThirteenBelowThirty.Examples
import ThirteenBelowThirty.Main
import ThirteenBelowThirty.Statement
import LowLines.Examples
import LowLines.Frame
import LowLines.Main
import LowLines.Statement
import ExtraPairThirty.Examples
import ExtraPairThirty.Main
import ExtraPairThirty.Statement
import LargePairs.Examples
import LargePairs.Hand
import LargePairs.Main
import LargePairs.Statement
import EightOffFrame.Examples
import EightOffFrame.Hand
import EightOffFrame.Main
import EightOffFrame.Statement
import CycleOfBlockers.Acute
import CycleOfBlockers.Exclude
import CycleOfBlockers.Interval
import CycleOfBlockers.Last
import CycleOfBlockers.Low
import CycleOfBlockers.Middle
import CycleOfBlockers.Positive
import CycleOfBlockers.Span
import CycleOfBlockers.Tests
import RestoredHoles.Count
import RestoredHoles.Examples
import RestoredHoles.Gaps
import RestoredHoles.Main
import RestoredHoles.Pair
import RestoredHoles.Restore
import RestoredHoles.Statement
import RestoredHoles.Sweep
import ActivatedGaps.Bound
import ActivatedGaps.Clip
import ActivatedGaps.Examples
import ActivatedGaps.Main
import ActivatedGaps.Poles
import ActivatedGaps.Select
import ActivatedGaps.Statement
import ConicBlockers.Exclude
import ConicBlockers.Ineq
import ConicBlockers.Mixed
import ConicBlockers.Rest
import ConicBlockers.Tests
import ExternalFourteen.Examples
import ExternalFourteen.Main
import ExternalFourteen.Statement
import ExternalFourteen.Sweep
import ExternalFourteen.Table
import RepeatedInterior.Cases
import RepeatedInterior.Exclude
import RepeatedInterior.Fourth
import RepeatedInterior.Middle
import RepeatedInterior.Tests
import RepeatedInterior.Third
import DenseStarts.Core
import DenseStarts.Count
import DenseStarts.Examples
import DenseStarts.Main
import DenseStarts.Numbers
import DenseStarts.Parts
import DenseStarts.Rows
import DenseStarts.Statement
import PathsAndCycle.Degree
import PathsAndCycle.Examples
import PathsAndCycle.Main
import PathsAndCycle.Shape
import PathsAndCycle.Statement
import OneTrigger.Examples
import OneTrigger.Geo
import OneTrigger.Main
import OneTrigger.Statement
import SameBlocker.Fourth
import SameBlocker.Signs
import SameBlocker.Tests
import SameBlocker.Third
import BridgeIntegral.Examples
import BridgeIntegral.Local
import BridgeIntegral.Main
import BridgeIntegral.Push
import BridgeIntegral.Reduce
import BridgeIntegral.Statement
import BothInteriors.Acute
import BothInteriors.Coplanar
import BothInteriors.Exclude
import BothInteriors.Meeting
import BothInteriors.Obtuse
import BothInteriors.Side
import BothInteriors.Tests
import BothInteriors.Third
import GapIntegrals.Arcs
import GapIntegrals.Event
import GapIntegrals.Examples
import GapIntegrals.Group
import GapIntegrals.Main
import GapIntegrals.Sphere
import GapIntegrals.Statement
import IndependentHoles.Comb
import IndependentHoles.Count
import IndependentHoles.Examples
import IndependentHoles.Geo
import IndependentHoles.Main
import IndependentHoles.Matching
import IndependentHoles.Relabel
import IndependentHoles.Statement
import SeventyFive.Alloc
import SeventyFive.Cyc
import SeventyFive.Examples
import SeventyFive.Heavy
import SeventyFive.Main
import SeventyFive.Ordinary
import SeventyFive.Sep
import SeventyFive.Statement
import SeventyFive.Sums
import SecondReturn.Abc
import SecondReturn.Back
import SecondReturn.Far
import SecondReturn.Large
import SecondReturn.Like
import SecondReturn.Positive
import SecondReturn.Tests
import SecondReturn.Three
import IndividualDescents.Bound
import IndividualDescents.Core
import IndividualDescents.Examples
import IndividualDescents.External
import IndividualDescents.Main
import IndividualDescents.Select
import IndividualDescents.Statement
import ExternalFifteen.Examples
import ExternalFifteen.Main
import ExternalFifteen.Order
import ExternalFifteen.Signs
import ExternalFifteen.Statement
import ExternalFifteen.Table
import ExternalSeven.Core
import ExternalSeven.Count
import ExternalSeven.Examples
import ExternalSeven.Main
import ExternalSeven.Statement
import ExternalSeven.Sweep
import ExternalSeven.Tight
import SamePairTwice.Like
import SamePairTwice.Negative
import SamePairTwice.Opposite
import SamePairTwice.Sectors
import SamePairTwice.Tests
import NineOffAny.Examples
import NineOffAny.Main
import NineOffAny.Statement
import LooseFull.Cycles
import LooseFull.Examples
import LooseFull.Family
import LooseFull.Graph
import LooseFull.Main
import LooseFull.Statement
import HoleLimits.Arc
import HoleLimits.Circle
import HoleLimits.Coord
import HoleLimits.Cost
import HoleLimits.Examples
import HoleLimits.Main
import HoleLimits.Mean
import HoleLimits.Prob
import HoleLimits.Statement
import HoleLimits.Turn
import ReturnTypes.Cases
import ReturnTypes.Eight
import ReturnTypes.EightEnd
import ReturnTypes.EightType
import ReturnTypes.Far
import ReturnTypes.Front
import ReturnTypes.Scalars
import ReturnTypes.Sectors
import UnequalIntervals.Frame
import UnequalIntervals.Main
import UnequalIntervals.Star
import SeventyTwo.Centres
import SeventyTwo.Core
import SeventyTwo.Euler
import SeventyTwo.Examples
import SeventyTwo.Faces
import SeventyTwo.Geometry
import SeventyTwo.Main
import SeventyTwo.Statement
import SeventyTwo.Vectors
import SeventyTwo.Walk
import SmallThreeColours.Check15x0
import SmallThreeColours.Check15x1
import SmallThreeColours.Check16x0
import SmallThreeColours.Check16x1
import SmallThreeColours.Check16x2
import SmallThreeColours.Check16x3
import SmallThreeColours.Check16x4
import SmallThreeColours.Check16x5
import SmallThreeColours.Check16x6
import SmallThreeColours.Check16x7
import SmallThreeColours.Check16x8
import SmallThreeColours.Check16x9
import SmallThreeColours.Closure
import SmallThreeColours.Data15x0
import SmallThreeColours.Data15x1
import SmallThreeColours.Data16x0
import SmallThreeColours.Data16x1
import SmallThreeColours.Data16x2
import SmallThreeColours.Data16x3
import SmallThreeColours.Data16x4
import SmallThreeColours.Data16x5
import SmallThreeColours.Data16x6
import SmallThreeColours.Data16x7
import SmallThreeColours.Data16x8
import SmallThreeColours.Data16x9
import SmallThreeColours.Examples
import SmallThreeColours.Interval
import SmallThreeColours.Join16x0
import SmallThreeColours.Join16x1
import SmallThreeColours.Join16x2
import SmallThreeColours.Join16x3
import SmallThreeColours.Main
import SmallThreeColours.Order1
import SmallThreeColours.Order10
import SmallThreeColours.Order11
import SmallThreeColours.Order12
import SmallThreeColours.Order13
import SmallThreeColours.Order14
import SmallThreeColours.Order15
import SmallThreeColours.Order16
import SmallThreeColours.Order2
import SmallThreeColours.Order3
import SmallThreeColours.Order4
import SmallThreeColours.Order5
import SmallThreeColours.Order6
import SmallThreeColours.Order7
import SmallThreeColours.Order8
import SmallThreeColours.Order9
import SmallThreeColours.Start16x0
import SmallThreeColours.Start16x1
import SmallThreeColours.Start16x2
import SmallThreeColours.Start16x3
import SmallThreeColours.Tree15
import SmallThreeColours.Tree16
import EvenPatterns.Checker
import EvenPatterns.Examples
import EvenPatterns.Main
import EvenPatterns.SixCopies
import EvenPatterns.Sound
import EvenPatterns.Split
import EvenPatterns.Statement
import EvenPatterns.Tables
import ChainOfThree.Choice
import ChainOfThree.Middle
import ChainOfThree.Negative
import ChainOfThree.Sectors
import ChainOfThree.Signs
import ChainOfThree.Tests
import SameInteriors.Scalars
import SameInteriors.Sectors
import SameInteriors.Signs
import SameInteriors.Tests
import NineTrees.Examples
import NineTrees.Lines
import NineTrees.Main
import NineTrees.Normals
import NineTrees.Part0
import NineTrees.Part1
import NineTrees.Part10
import NineTrees.Part11
import NineTrees.Part12
import NineTrees.Part13
import NineTrees.Part14
import NineTrees.Part15
import NineTrees.Part16
import NineTrees.Part17
import NineTrees.Part18
import NineTrees.Part19
import NineTrees.Part2
import NineTrees.Part20
import NineTrees.Part21
import NineTrees.Part22
import NineTrees.Part23
import NineTrees.Part24
import NineTrees.Part25
import NineTrees.Part3
import NineTrees.Part4
import NineTrees.Part5
import NineTrees.Part6
import NineTrees.Part7
import NineTrees.Part8
import NineTrees.Part9
import NineTrees.Rigid
import NineTrees.Statement
import SecondInterior.End
import SecondInterior.Inner
import SecondInterior.Last
import SecondInterior.Outer
import SecondInterior.Signs
import SecondInterior.Tests
import PointsBack.Back
import PointsBack.Narrow
import PointsBack.Signs
import PointsBack.Tests
import PointsBack.Three
import PairTypes.Coordinates
import PairTypes.Five
import PairTypes.FiveEnd
import PairTypes.Middle
import FirstTypes.Interval
import FirstTypes.One
import FirstTypes.OneEnd
import FirstTypes.Tests
import FirstTypes.Zero
import FirstTypes.ZeroEnd
import FirstTypes.ZeroFar
import FiveTools.Drop
import FiveTools.Lift
import FiveTools.Types
import ThreeProjections.Fill
import ThreeProjections.Main
import ThreeProjections.Numbers
import Extension.Main
import ExceptionalBases.Examples
import ExceptionalBases.Main
import ExceptionalBases.Rays
import ExceptionalBases.Reduce
import ExceptionalBases.Slots
import ExceptionalBases.Statement
import Widening.Main
import Widening.Plane
import LeafMeasure.Mass
import LeafMeasure.Pay
import LeafMeasure.Steps
import LeafMeasure.Tree
import SeventeenPairs.Core
import SeventeenPairs.Main
import SeventeenPairs.Numbers
import SeventeenPairs.Track
import SeventeenPairs.Walk
import FiveShared.Bare
import FiveShared.Basics
import FiveShared.Examples
import FiveShared.Form
import FiveShared.Free
import FiveShared.FreeStatement
import FiveShared.Main
import FiveShared.Statement
import FiveShared.Test
import FiveShared.Three
import FiveFurther.Count
import FiveFurther.Main
import FiveFurther.Matching
import FiveFurther.Needed
import FiveFurther.Rigid
import FiveFurther.Table
import HorizontalCentres.Chain
import HorizontalCentres.Main
import HorizontalCentres.Seven
import HorizontalCentres.Turns
import StarsAndBases.Closure
import StarsAndBases.Forbidden
import StarsAndBases.Main
import StarsAndBases.Numbers
import StarsAndBases.Slots
import StarsAndBases.Statement
import FourteenContacts.Basic
import FourteenContacts.Bound
import FourteenContacts.Charge
import FourteenContacts.Code
import FourteenContacts.Converse
import FourteenContacts.Examples
import FourteenContacts.Exception
import FourteenContacts.Large0
import FourteenContacts.Large1
import FourteenContacts.Large2
import FourteenContacts.Main
import FourteenContacts.Places
import FourteenContacts.Product
import FourteenContacts.Real
import FourteenContacts.Rigid
import FourteenContacts.Section5
import FourteenContacts.Statement
import FourteenContacts.Table
import FourteenContacts.TableUse
import FourBases.Chain
import FourBases.Main
import FourBases.Rows
import TwoUses.Constant
import TwoUses.Inequality
import TwoUses.Main
import TwoUses.Statement
import ThreeBases.Main
import ThreeBases.Sharp
import ThreeBases.Statement
import RepeatedNine.Bases
import RepeatedNine.Bases0
import RepeatedNine.Bases1
import RepeatedNine.Bases2
import RepeatedNine.Checks
import RepeatedNine.Closures
import RepeatedNine.Examples
import RepeatedNine.Exceptional
import RepeatedNine.Field
import RepeatedNine.Graphs
import RepeatedNine.Main
import RepeatedNine.Occur
import RepeatedNine.Orders
import RepeatedNine.Slots
import RepeatedNine.Sources
import RepeatedNine.Statement
import MissedAngles.Bridge
import MissedAngles.Energy
import MissedAngles.Examples
import MissedAngles.Field
import MissedAngles.Statement
import MissedAngles.Systems
import MissedAngles.Three
import MissedAngles.Two
import EightyAngles.Average
import EightyAngles.Count
import EightyAngles.Degrees
import EightyAngles.Examples
import EightyAngles.Identity
import EightyAngles.Local
import EightyAngles.Main
import EightyAngles.Signs
import EightyAngles.Statement
import NineOff.Count
import NineOff.Examples
import NineOff.Main
import NineOff.Spread
import NineOff.Statement
import NineOff.Thirteen
import FivePath.Control
import FivePath.Count
import FivePath.Data
import FivePath.DataC
import FivePath.Examples
import FivePath.Falls
import FivePath.Frame
import FivePath.Main
import FivePath.Rules
import FivePath.Shape
import FivePath.Starts
import FivePath.Statement
import MissThree.Examples
import MissThree.Exceptional
import MissThree.ExceptionalTwo
import MissThree.Main
import MissThree.Setting
import MissThree.TwoCommon
import ForcedConway.Colour
import ForcedConway.Examples
import ForcedConway.Formula
import ForcedConway.Graphs
import ForcedConway.Kochen
import ForcedConway.Main
import ForcedConway.Search
import ForcedConway.Statement
import ForcedConway.Values
import StarFilling.Examples
import StarFilling.Fill
import StarFilling.Main
import StarFilling.Normal
import StarFilling.Octants
import StarFilling.OneMiss
import StarFilling.Statement
import StarFilling.Tools
import TwoColumns.Columns
import TwoColumns.Cut
import TwoColumns.Examples
import TwoColumns.Fano
import TwoColumns.Few
import TwoColumns.FewRigid
import TwoColumns.FourMarks
import TwoColumns.Least
import TwoColumns.Main
import TwoColumns.Metric
import TwoColumns.MetricData
import TwoColumns.Model
import TwoColumns.Pair
import TwoColumns.Points
import TwoColumns.Sides
import TwoColumns.Statement
import TwoColumns.Strings
import SharedRays.Examples
import SharedRays.Main
import SharedRays.Statement
import EveryRay.Count
import EveryRay.Examples
import EveryRay.Gap
import EveryRay.Geometry
import EveryRay.Main
import EveryRay.Selection
import EveryRay.Slack
import EveryRay.Statement
import CommonVertex.Examples
import CommonVertex.Graphs
import CommonVertex.Main
import CommonVertex.Minimal
import CommonVertex.Shared
import CommonVertex.Small
import CommonVertex.Statement
import ThreeNeighbours.Check
import ThreeNeighbours.Data
import ThreeNeighbours.DataA
import ThreeNeighbours.DataB
import ThreeNeighbours.DataC
import ThreeNeighbours.DataD
import ThreeNeighbours.Examples
import ThreeNeighbours.Identity
import ThreeNeighbours.Matching
import ThreeNeighbours.Pair
import ThreeNeighbours.Rows
import ThreeNeighbours.Small
import ThreeNeighbours.Span
import ThreeNeighbours.Statement
import AcyclicContacts.Capacity
import AcyclicContacts.Examples
import AcyclicContacts.Hitting
import AcyclicContacts.Main
import AcyclicContacts.Position
import AcyclicContacts.Sharp
import AcyclicContacts.Statement
import AcyclicContacts.Weighted
import TwelveOff29.Examples
import TwelveOff29.Forms
import TwelveOff29.Graph
import TwelveOff29.Lines
import TwelveOff29.Main
import TwelveOff29.Neighbours
import TwelveOff29.Path
import TwelveOff29.Rules
import TwelveOff29.Statement
import TwelveOff29.StatementForms
import RootedFrames.Examples
import RootedFrames.Forms
import RootedFrames.Labels
import RootedFrames.Main
import RootedFrames.Statement
import CaseTrees.Bits
import CaseTrees.Checks
import CaseTrees.EightAAll
import CaseTrees.EightACert0
import CaseTrees.EightACert1
import CaseTrees.EightACert2
import CaseTrees.EightACert3
import CaseTrees.EightACert4
import CaseTrees.EightACert5
import CaseTrees.EightACert6
import CaseTrees.EightACert7
import CaseTrees.EightACert8
import CaseTrees.EightACert9
import CaseTrees.EightATables
import CaseTrees.EightBAll
import CaseTrees.EightBCert0
import CaseTrees.EightBCert1
import CaseTrees.EightBCert10
import CaseTrees.EightBCert2
import CaseTrees.EightBCert3
import CaseTrees.EightBCert4
import CaseTrees.EightBCert5
import CaseTrees.EightBCert6
import CaseTrees.EightBCert7
import CaseTrees.EightBCert8
import CaseTrees.EightBCert9
import CaseTrees.EightBTables
import CaseTrees.Eights
import CaseTrees.Engine
import CaseTrees.Examples
import CaseTrees.Frame
import CaseTrees.Main
import CaseTrees.Sound
import CaseTrees.Statement
import CaseTrees.Steps
import CrossedStars.Data
import CrossedStars.Equality
import CrossedStars.Examples
import CrossedStars.Frame
import CrossedStars.Logs
import CrossedStars.Main
import CrossedStars.Moves
import CrossedStars.Nine
import CrossedStars.Stars
import CrossedStars.Statement
import CrossedStars.Touch
import SignedOrders.Check
import SignedOrders.Examples
import SignedOrders.Main
import SignedOrders.Octants
import SignedOrders.Refusals
import SignedOrders.Rules
import SignedOrders.Statement
import TwoOmitted.Basic
import TwoOmitted.Examples
import TwoOmitted.Geometry
import TwoOmitted.Main
import TwoOmitted.Move
import TwoOmitted.Route
import TwoOmitted.Statement
import TwoOmitted.Table
import TwoFailures.Check
import TwoFailures.Counts
import TwoFailures.Data
import TwoFailures.DataA
import TwoFailures.DataB
import TwoFailures.DataC
import TwoFailures.DataD
import TwoFailures.Examples
import TwoFailures.Form
import TwoFailures.Main
import TwoFailures.Signs
import TwoFailures.Statement
import EqualPairs.Chart
import EqualPairs.Chart10
import EqualPairs.Chart11
import EqualPairs.Chart16
import EqualPairs.Chart5
import EqualPairs.Chart6
import EqualPairs.Chart7
import EqualPairs.Chart8
import EqualPairs.Chart9
import EqualPairs.Checks
import EqualPairs.Data
import EqualPairs.Eight
import EqualPairs.Examples
import EqualPairs.Exist
import EqualPairs.Extend
import EqualPairs.Field
import EqualPairs.Main
import EqualPairs.Odd
import EqualPairs.OddData
import EqualPairs.OddStatement
import EqualPairs.Rigid
import EqualPairs.Shape
import EqualPairs.Statement
import Tetrahedra.Colour
import Tetrahedra.Copy
import Tetrahedra.Data
import Tetrahedra.Examples
import Tetrahedra.Main
import Tetrahedra.Pattern
import Tetrahedra.Place
import Tetrahedra.Statement
import TwoDeletions.Check
import TwoDeletions.Data12061
import TwoDeletions.Data14734
import TwoDeletions.Data19899
import TwoDeletions.Data3365
import TwoDeletions.Data798
import TwoDeletions.Graph
import TwoDeletions.Main
import TwoDeletions.Search
import TwoDeletions.Statement
import DisjointObstructions.Crossing
import DisjointObstructions.Examples
import DisjointObstructions.Main
import DisjointObstructions.Statement
import SmallestTwoFailures.Count
import SmallestTwoFailures.Examples
import SmallestTwoFailures.Failures
import SmallestTwoFailures.Families
import SmallestTwoFailures.Lists
import SmallestTwoFailures.Main
import SmallestTwoFailures.Position
import SmallestTwoFailures.Statement
import FlexibleEighteen.Colour
import FlexibleEighteen.Even
import FlexibleEighteen.Examples
import FlexibleEighteen.Field
import FlexibleEighteen.Main
import FlexibleEighteen.Odd
import FlexibleEighteen.Place
import FlexibleEighteen.Statement
import FlexibleEighteen.Three
import FlexibleEighteen.Tools
import UsefulAngles.Count
import UsefulAngles.Data
import UsefulAngles.Examples
import UsefulAngles.Frame
import UsefulAngles.Lines
import UsefulAngles.Main
import UsefulAngles.Statement
import LineFifty.Examples
import LineFifty.Facts
import LineFifty.Line
import LineFifty.Main
import LineFifty.Rows
import LineFifty.Statement
import LineFifty.Table
import SharedRaySix.Classify
import SharedRaySix.Core
import SharedRaySix.Examples
import SharedRaySix.Forms
import SharedRaySix.Integer
import SharedRaySix.Labels
import SharedRaySix.Main
import SharedRaySix.Seventh
import SharedRaySix.Shapes
import SharedRaySix.Statement
import SharedRaySix.Steps
import OrdinaryMatching.Check
import OrdinaryMatching.Counts
import OrdinaryMatching.Data
import OrdinaryMatching.DataA
import OrdinaryMatching.DataB
import OrdinaryMatching.DataC
import OrdinaryMatching.Examples
import OrdinaryMatching.Form
import OrdinaryMatching.Frame
import OrdinaryMatching.Main
import OrdinaryMatching.Statement
import AveragedFrames.CellsH
import AveragedFrames.CellsM
import AveragedFrames.Complete
import AveragedFrames.Data
import AveragedFrames.Energy
import AveragedFrames.Examples
import AveragedFrames.Legendre
import AveragedFrames.Link
import AveragedFrames.Main
import AveragedFrames.Pair
import AveragedFrames.Spectral
import AveragedFrames.Sphere
import AveragedFrames.Statement
import AveragedFrames.Tests
import AveragedFrames.Triangle
import AveragedFrames.Zonal
import FourTests.Cert
import FourTests.Examples
import FourTests.Exposed
import FourTests.Face
import FourTests.Helly
import FourTests.Lists
import FourTests.Logs
import FourTests.Main
import FourTests.Nudge
import FourTests.Poles
import FourTests.Quat
import FourTests.Rays
import FourTests.Sharp
import FourTests.Spectra
import FourTests.Statement
import SingleBit.Chain
import SingleBit.Examples
import SingleBit.Lists
import SingleBit.Main
import SingleBit.Minimal
import SingleBit.Statement
import SingleBit.Tab_s25C0
import SingleBit.Tab_s25P0
import SingleBit.Tab_s25P1
import SingleBit.Tab_s25S0
import SingleBit.Tab_s25S1
import SingleBit.Tab_s25T0
import SingleBit.Tab_s26C0
import SingleBit.Tab_s26C1
import SingleBit.Tab_s26C10
import SingleBit.Tab_s26C11
import SingleBit.Tab_s26C12
import SingleBit.Tab_s26C13
import SingleBit.Tab_s26C14
import SingleBit.Tab_s26C15
import SingleBit.Tab_s26C16
import SingleBit.Tab_s26C17
import SingleBit.Tab_s26C18
import SingleBit.Tab_s26C19
import SingleBit.Tab_s26C2
import SingleBit.Tab_s26C20
import SingleBit.Tab_s26C21
import SingleBit.Tab_s26C22
import SingleBit.Tab_s26C23
import SingleBit.Tab_s26C24
import SingleBit.Tab_s26C25
import SingleBit.Tab_s26C26
import SingleBit.Tab_s26C27
import SingleBit.Tab_s26C3
import SingleBit.Tab_s26C4
import SingleBit.Tab_s26C5
import SingleBit.Tab_s26C6
import SingleBit.Tab_s26C7
import SingleBit.Tab_s26C8
import SingleBit.Tab_s26C9
import SingleBit.Tab_s26P0
import SingleBit.Tab_s26S0
import SingleBit.Tab_s26S1
import SingleBit.Tab_s26S2
import SingleBit.Tab_s26T0
import SingleBit.Tab_s26T1
import SingleBit.Tab_s26T2
import SingleBit.Tab_s26T3
import SingleBit.Tab_s26T4
import SingleBit.Tab_s26T5
import SingleBit.Tab_s26T6
import SingleBit.Tab_s26T7
import SingleBit.Tab_s26T8
import SingleBit.Tab_s26T9
import NineContacts.Examples
import NineContacts.Main
import NineContacts.Statement
import CoincidentFailures.Cost
import CoincidentFailures.Data
import CoincidentFailures.Examples
import CoincidentFailures.Main
import CoincidentFailures.Statement
import CoincidentFailures.Systems
import SharpContacts.Colour
import SharpContacts.Examples
import SharpContacts.Main
import SharpContacts.Outside
import SharpContacts.Reduce
import SharpContacts.Statement
import OneCopy.Axis
import OneCopy.Cover
import OneCopy.Descriptions
import OneCopy.Examples
import OneCopy.Facts
import OneCopy.Generated
import OneCopy.Geometry
import OneCopy.Main
import OneCopy.Matched
import OneCopy.Matrices
import OneCopy.Moves
import OneCopy.Position
import OneCopy.Pure
import OneCopy.Reach
import OneCopy.Signs
import OneCopy.Spare
import OneCopy.Statement
import OneCopy.Units
import ThreeColours.Algebra
import ThreeColours.Bits
import ThreeColours.Coord
import ThreeColours.Data17
import ThreeColours.Data17b
import ThreeColours.Data18
import ThreeColours.Data4
import ThreeColours.Data5
import ThreeColours.Eighteen
import ThreeColours.Embed
import ThreeColours.Examples
import ThreeColours.Field
import ThreeColours.Four
import ThreeColours.Main
import ThreeColours.Marks
import ThreeColours.Rows
import ThreeColours.Search
import ThreeColours.Seventeen
import ThreeColours.Shapes
import ThreeColours.Spread
import ThreeColours.Statement
import ThreeColours.Statement18
import ThreeColours.Thirteen
import RigidFifteen.Apart
import RigidFifteen.Colour
import RigidFifteen.Copied
import RigidFifteen.Cover
import RigidFifteen.Disjoint
import RigidFifteen.Examples
import RigidFifteen.Field
import RigidFifteen.Main
import RigidFifteen.Numbers
import RigidFifteen.PairChecks
import RigidFifteen.PairData
import RigidFifteen.PairGeo
import RigidFifteen.Place
import RigidFifteen.Statement
import ExtremeEights.Averaging
import ExtremeEights.Examples
import ExtremeEights.Four
import ExtremeEights.Main
import ExtremeEights.Restore
import ExtremeEights.Signs
import ExtremeEights.Statement
import CoveredGraphs.Examples
import CoveredGraphs.Fast
import CoveredGraphs.Main
import CoveredGraphs.Order1
import CoveredGraphs.Order10
import CoveredGraphs.Order11
import CoveredGraphs.Order12
import CoveredGraphs.Order13
import CoveredGraphs.Order14
import CoveredGraphs.Order2
import CoveredGraphs.Order3
import CoveredGraphs.Order4
import CoveredGraphs.Order5
import CoveredGraphs.Order6
import CoveredGraphs.Order7
import CoveredGraphs.Order8
import CoveredGraphs.Order9
import CoveredGraphs.Sound
import CoveredGraphs.Statement
import CompleteSeven.Colour
import CompleteSeven.Data
import CompleteSeven.Examples
import CompleteSeven.Fixed
import CompleteSeven.Main
import CompleteSeven.Outside
import CompleteSeven.Statement
import ThreePoles.Classes
import ThreePoles.Examples
import ThreePoles.Main
import ThreePoles.Statement
import NoSmallCompletion.Checks
import NoSmallCompletion.Conf
import NoSmallCompletion.Examples
import NoSmallCompletion.Facts
import NoSmallCompletion.Main
import NoSmallCompletion.Open
import NoSmallCompletion.PairsR
import NoSmallCompletion.PairsS
import NoSmallCompletion.Stable
import NoSmallCompletion.Support
import NoSmallCompletion.Table
import NoSmallCompletion.Tri
import WiderMargin.Contacts
import WiderMargin.Count
import WiderMargin.Examples
import WiderMargin.Main
import WiderMargin.Rows
import WiderMargin.Statement
import WiderMargin.Strip
import BalancedCuts.Basics
import BalancedCuts.Count
import BalancedCuts.Cut
import BalancedCuts.Examples
import BalancedCuts.Main
import BalancedCuts.Marks
import BalancedCuts.Nine
import BalancedCuts.One
import BalancedCuts.Statement
import BalancedCuts.Three
import BalancedCuts.Two
import StrongLinks.Count
import StrongLinks.Criterion
import StrongLinks.Examples
import StrongLinks.Harmonic
import StrongLinks.Losses
import StrongLinks.Main
import StrongLinks.Ninth
import StrongLinks.NinthCheck
import StrongLinks.NinthData
import StrongLinks.Rigid
import StrongLinks.Statement
import StrongLinks.Table
import StrongLinks.Winners
import ParityBlocks.Boundary
import ParityBlocks.Colour
import ParityBlocks.Example25
import ParityBlocks.Examples
import ParityBlocks.Final18
import ParityBlocks.Hard
import ParityBlocks.Lists
import ParityBlocks.Main
import ParityBlocks.Place
import ParityBlocks.Poly
import ParityBlocks.Prism
import ParityBlocks.PrismData
import ParityBlocks.Profiles
import ParityBlocks.Separate
import ParityBlocks.Statement
import ParityBlocks.Tab_pair16P0
import ParityBlocks.Tab_pair19P0
import ParityBlocks.Tab_pair19S0
import ParityBlocks.Tab_pair22P0
import ParityBlocks.Tab_pair22S0
import ParityBlocks.Tab_pair22T0
import ParityBlocks.Tab_pair23P0
import ParityBlocks.Tab_pair24P0
import ParityBlocks.Tab_pair24S0
import ParityBlocks.Tab_pair24T0
import ParityBlocks.Tab_prism14P0
import ParityBlocks.Tab_prism15P0
import ParityBlocks.Tab_prism17P0
import ParityBlocks.Tab_prism17S0
import ParityBlocks.Tab_prism17S1
import ParityBlocks.Tab_prism17S2
import ParityBlocks.Tab_prism17S3
import ParityBlocks.Tab_prism17S4
import ParityBlocks.Tab_prism17S5
import ParityBlocks.Tab_prism17S6
import ParityBlocks.Tab_prism17S7
import SphericalMixtures.Average
import SphericalMixtures.Check
import SphericalMixtures.Core
import SphericalMixtures.Defect
import SphericalMixtures.Examples
import SphericalMixtures.HullData
import SphericalMixtures.Main
import SphericalMixtures.Nine
import SphericalMixtures.Rules
import SphericalMixtures.Sharp
import SphericalMixtures.Statement
import SphericalMixtures.Strict
import SphericalMixtures.Table
import FivePrices.Bridge
import FivePrices.Checker
import FivePrices.DedTab
import FivePrices.Examples
import FivePrices.Local
import FivePrices.Main
import FivePrices.Prog
import FivePrices.RunA
import FivePrices.RunA0
import FivePrices.RunB
import FivePrices.RunB0
import FivePrices.RunN
import FivePrices.RunN0
import FivePrices.RunQ
import FivePrices.RunQ0
import FivePrices.RunS
import FivePrices.RunS0
import FivePrices.RunZ
import FivePrices.RunZ0
import FivePrices.RunZ1
import FivePrices.RunZ2
import FivePrices.Sound
import FivePrices.Statement
import ElevenOffTwo.Basic
import ElevenOffTwo.Counts
import ElevenOffTwo.Enlarge
import ElevenOffTwo.Examples
import ElevenOffTwo.Main
import ElevenOffTwo.Old
import ElevenOffTwo.Sixteen
import ElevenOffTwo.Small
import ElevenOffTwo.Statement
import IntegralRank.Binary
import IntegralRank.Components
import IntegralRank.Examples
import IntegralRank.Factor
import IntegralRank.Main
import IntegralRank.Profile
import IntegralRank.Smith
import IntegralRank.Statement
import SelectedAfterDeletion.Active
import SelectedAfterDeletion.Arith
import SelectedAfterDeletion.Bound
import SelectedAfterDeletion.Count
import SelectedAfterDeletion.Examples
import SelectedAfterDeletion.Exchange
import SelectedAfterDeletion.Main
import SelectedAfterDeletion.Prices
import SelectedAfterDeletion.Random
import SelectedAfterDeletion.Statement
import NineTriples.Bounds
import NineTriples.Chart
import NineTriples.Contradiction
import NineTriples.Critical
import NineTriples.Data
import NineTriples.Examples
import NineTriples.Field
import NineTriples.Main
import NineTriples.Patterns
import NineTriples.Placements
import NineTriples.Statement
import NineTriples.Two
import ModularRank.Density
import ModularRank.Examples
import ModularRank.Kernel
import ModularRank.Lifts
import ModularRank.Main
import ModularRank.Normals
import ModularRank.Planes
import ModularRank.Rank
import ModularRank.Sparse
import ModularRank.Statement
import ModularRank.Ternary
import FiveLabels.Angles
import FiveLabels.Bridge
import FiveLabels.Core
import FiveLabels.Examples
import FiveLabels.Five
import FiveLabels.FourAngles
import FiveLabels.Main
import FiveLabels.Numbers
import FiveLabels.Residue
import FiveLabels.Six
import FiveLabels.Statement
import Dodecahedral.Colours
import Dodecahedral.Examples
import Dodecahedral.Linear
import Dodecahedral.Model
import Dodecahedral.Pentagon
import Dodecahedral.Rank
import Dodecahedral.Statement
import Dodecahedral.Unique
import TwoPartitions.Counts
import TwoPartitions.Examples
import TwoPartitions.Exclude
import TwoPartitions.Graph
import TwoPartitions.Main
import TwoPartitions.Place
import TwoPartitions.PlaceData
import TwoPartitions.Shifts
import TwoPartitions.Sizes
import TwoPartitions.Statement
import HigherCounts.Averaging
import HigherCounts.Centre
import HigherCounts.CentreRows
import HigherCounts.Checks
import HigherCounts.Combine
import HigherCounts.Costs
import HigherCounts.Count
import HigherCounts.Data
import HigherCounts.Examples
import HigherCounts.Facts
import HigherCounts.High
import HigherCounts.HighRuns
import HigherCounts.HighWin
import HigherCounts.Main
import HigherCounts.Part
import HigherCounts.Prices
import HigherCounts.Private
import HigherCounts.Rows
import HigherCounts.RunQ
import HigherCounts.RunQ0
import HigherCounts.RunQp
import HigherCounts.RunQp0
import HigherCounts.RunQq
import HigherCounts.RunQq0
import HigherCounts.Section3
import HigherCounts.Special
import HigherCounts.Split
import HigherCounts.Statement
import HigherCounts.System
import LoopSeries.Component
import LoopSeries.Exact
import LoopSeries.Examples
import LoopSeries.Expand
import LoopSeries.Loops
import LoopSeries.Main
import LoopSeries.Open
import LoopSeries.Plane
import LoopSeries.Positive
import LoopSeries.Private
import LoopSeries.Ring
import LoopSeries.Space
import LoopSeries.Statement
import LoopSeries.Thirds
import SelectionCode.Code
import SelectionCode.Colour
import SelectionCode.Cut
import SelectionCode.Equal
import SelectionCode.Examples
import SelectionCode.Flat
import SelectionCode.FourBits
import SelectionCode.Girth
import SelectionCode.Lines
import SelectionCode.Main
import SelectionCode.Rado
import SelectionCode.Short
import SelectionCode.Sites
import SelectionCode.Statement
import SelectionCode.Twelve
import ListedSigns.Examples
import ListedSigns.Main
import ListedSigns.Statement
import ListedSigns.Tables
import ExcludedRows.Box
import ExcludedRows.BoxSound
import ExcludedRows.Chain
import ExcludedRows.ChainCharge
import ExcludedRows.Data
import ExcludedRows.Deduct
import ExcludedRows.Enum
import ExcludedRows.Examples
import ExcludedRows.Fast
import ExcludedRows.FirstChecks
import ExcludedRows.FirstRows
import ExcludedRows.FirstRowsB
import ExcludedRows.FirstRuns
import ExcludedRows.Geo
import ExcludedRows.LabTools
import ExcludedRows.LeafData
import ExcludedRows.LeafOne
import ExcludedRows.LeafOneB
import ExcludedRows.LeafSum
import ExcludedRows.LeafTwo
import ExcludedRows.LeafTwoB
import ExcludedRows.Line
import ExcludedRows.Main
import ExcludedRows.Nums
import ExcludedRows.Paths
import ExcludedRows.Ring
import ExcludedRows.RowChecks
import ExcludedRows.Rows
import ExcludedRows.Runs0
import ExcludedRows.Runs1
import ExcludedRows.Runs2
import ExcludedRows.Runs3
import ExcludedRows.Runs4
import ExcludedRows.Runs5
import ExcludedRows.Runs6
import ExcludedRows.Runs7
import ExcludedRows.Runs8
import ExcludedRows.SecondChecks
import ExcludedRows.Section
import ExcludedRows.Statement
import ExcludedRows.Strict
import ExcludedRows.Sum
import ExcludedRows.Ticks
import RepairPaths.Angles
import RepairPaths.Basic
import RepairPaths.Examples
import RepairPaths.Frame
import RepairPaths.Main
import RepairPaths.Private
import RepairPaths.Repair
import RepairPaths.Return
import RepairPaths.Short
import RepairPaths.Statement
import EvenBases.Dodecahedron
import EvenBases.Examples
import EvenBases.High
import EvenBases.Once
import EvenBases.Rigid
import EvenBases.Rotation
import EvenBases.Star
import EvenBases.Statement
import TwentySevenExtra.Block
import TwentySevenExtra.Choices
import TwentySevenExtra.Drop
import TwentySevenExtra.Examples
import TwentySevenExtra.Inside
import TwentySevenExtra.Main
import TwentySevenExtra.Paths
import TwentySevenExtra.Price
import TwentySevenExtra.Rebate
import TwentySevenExtra.Records
import TwentySevenExtra.Second
import TwentySevenExtra.Shape
import TwentySevenExtra.Statement
import TwentySevenExtra.Tree
import TwentySevenExtra.TreeCheck
import PathSigns.Autos
import PathSigns.Checker
import PathSigns.Examples
import PathSigns.Power
import PathSigns.Rank
import PathSigns.Rays
import PathSigns.Reorient
import PathSigns.Sample
import PathSigns.Sound
import PathSigns.Statement
import SevenAndThree.Checks
import SevenAndThree.Cover
import SevenAndThree.Data
import SevenAndThree.Examples
import SevenAndThree.Fail
import SevenAndThree.Main
import SevenAndThree.Masks
import SevenAndThree.Repair
import SevenAndThree.Rigid
import SevenAndThree.Ring
import SevenAndThree.Shapes
import SevenAndThree.Statement
import SevenAndThree.Triples
import TightFrame.Comb
import TightFrame.Conf
import TightFrame.Examples
import TightFrame.Geometry
import TightFrame.Main
import TightFrame.Split
import TightFrame.Statement
import TightFrame.Sums
import TenAway.Examples
import TenAway.Main
import TenAway.Statement
import FourTrees.Examples
import FourTrees.Groups
import FourTrees.Main
import FourTrees.Statement
import FourTrees.Steer
import FourTrees.Three
import FourTrees.Walks
import ThirtyContacts.Count
import ThirtyContacts.Exact
import ThirtyContacts.Examples
import ThirtyContacts.Main
import ThirtyContacts.Signs
import ThirtyContacts.Statement
import EightHinges.Bridge
import EightHinges.Contacts
import EightHinges.Count
import EightHinges.Examples
import EightHinges.Field
import EightHinges.Gadget
import EightHinges.Join
import EightHinges.Kernel
import EightHinges.Links
import EightHinges.Main
import EightHinges.Reconstruct
import EightHinges.Statement
import FiveClasses.Classes
import FiveClasses.Colour
import FiveClasses.Examples
import FiveClasses.Form
import FiveClasses.FourLabels
import FiveClasses.Independence
import FiveClasses.Main
import FiveClasses.Metric
import FiveClasses.Model
import FiveClasses.Parity
import FiveClasses.Statement
import IntegralTurns.Algebra
import IntegralTurns.Colour
import IntegralTurns.Dyadic
import IntegralTurns.Euler
import IntegralTurns.Examples
import IntegralTurns.Forest
import IntegralTurns.General
import IntegralTurns.Main
import IntegralTurns.Rings
import IntegralTurns.Space
import IntegralTurns.Statement
import IntegralTurns.Table
import IntegralTurns.Tables
import TwoGrams.Apply
import TwoGrams.Completion
import TwoGrams.Examples
import TwoGrams.Far
import TwoGrams.Isolated
import TwoGrams.Motions
import TwoGrams.Near
import TwoGrams.Order
import TwoGrams.Rows
import TwoGrams.Speed
import TwoGrams.Statement
import TwoGrams.Twist
import TwelveUnknown.Angles
import TwelveUnknown.Bridge
import TwelveUnknown.Completion
import TwelveUnknown.Count
import TwelveUnknown.Examples
import TwelveUnknown.Local
import TwelveUnknown.Main
import TwelveUnknown.Marked
import TwelveUnknown.Moving
import TwelveUnknown.Nine
import TwelveUnknown.Rays
import TwelveUnknown.Reduce
import TwelveUnknown.Six
import TwelveUnknown.Statement
import TwelveUnknown.Step
import TwelveUnknown.Unique
import TwelveUnknown.Wing
import QuarticPencil.Algebra
import QuarticPencil.Examples
import QuarticPencil.Family
import QuarticPencil.Five
import QuarticPencil.Four
import QuarticPencil.Octic
import QuarticPencil.Pencil
import QuarticPencil.Statement
import Hinges.Blocks
import Hinges.Main
import Hinges.Span
import Hinges.Statement
import Hinges.Vector
import Hinges.Velocity
import RamseyTest.Colour
import RamseyTest.Converse
import RamseyTest.Derivation
import RamseyTest.Examples
import RamseyTest.Fit
import RamseyTest.Main
import RamseyTest.Statement
import RamseyTest.Systems
import RamseyTest.Weights
import UnavoidablePairs.Checker
import UnavoidablePairs.Ends
import UnavoidablePairs.Ends9
import UnavoidablePairs.Examples
import UnavoidablePairs.Extend
import UnavoidablePairs.Facts
import UnavoidablePairs.Fields
import UnavoidablePairs.Goals
import UnavoidablePairs.Main
import UnavoidablePairs.Nine
import UnavoidablePairs.Roots
import UnavoidablePairs.Statement
import UnavoidablePairs.Tests
import UnavoidablePairs.Trees7
import UnavoidablePairs.Trees8
import UnavoidablePairs.Trees9a
import UnavoidablePairs.Trees9b
import TwoConflicts.Examples
import TwoConflicts.Main
import TwoConflicts.Statement
import EveryDeletion.Examples
import EveryDeletion.Field
import EveryDeletion.Generate
import EveryDeletion.Main
import EveryDeletion.Quadratic
import EveryDeletion.Second
import EveryDeletion.Statement
import RepeatedSupports.Conics
import RepeatedSupports.Examples
import RepeatedSupports.Field
import RepeatedSupports.Seven
import RepeatedSupports.Statement
import RepeatedSupports.Test
import RepeatedSupports.YuOh
import FiveBowties.Bases
import FiveBowties.Examples
import FiveBowties.Main
import FiveBowties.Moves
import FiveBowties.Shape
import FiveBowties.Slopes
import FiveBowties.Statement
import FiveBowties.Three
import QuarticMaximum.Examples
import QuarticMaximum.Main
import QuarticMaximum.Statement
import NoMatchingPartition.Contacts
import NoMatchingPartition.Critical
import NoMatchingPartition.Examples
import NoMatchingPartition.Main
import NoMatchingPartition.Statement
import AbsoluteDegree.Chart
import AbsoluteDegree.Count
import AbsoluteDegree.Examples
import AbsoluteDegree.Graph
import AbsoluteDegree.Main
import AbsoluteDegree.Place
import AbsoluteDegree.Statement
import SmallDegreeZeros.Eliminate
import SmallDegreeZeros.Examples
import SmallDegreeZeros.Limit
import SmallDegreeZeros.Main
import SmallDegreeZeros.Minimum
import SmallDegreeZeros.Statement
import TwoBaseMatrix.Examples
import TwoBaseMatrix.Forms
import TwoBaseMatrix.Main
import TwoBaseMatrix.Minors
import TwoBaseMatrix.Param
import TwoBaseMatrix.Statement
import ForcedProjections.Avoid
import ForcedProjections.Coplanar
import ForcedProjections.Examples
import ForcedProjections.Pairings
import ForcedProjections.Projections
import ForcedProjections.Statement
import ForcedProjections.Third
import EightOutsiders.Checker
import EightOutsiders.Examples
import EightOutsiders.Main
import EightOutsiders.Reduce
import EightOutsiders.Statement
import EightOutsiders.Trees
import ElevenRays.Coordinates
import ElevenRays.Cycles
import ElevenRays.Descent
import ElevenRays.Dodecahedron
import ElevenRays.Examples
import ElevenRays.Gram
import ElevenRays.Main
import ElevenRays.Main1
import ElevenRays.Main2
import ElevenRays.Main3
import ElevenRays.Plane
import ElevenRays.Statement
import ElevenRays.Switch
import ElevenRays.Triple
import MateConic.Conic
import MateConic.Examples
import MateConic.Main
import MateConic.Statement
import LinkedWings.Cores
import LinkedWings.Examples
import LinkedWings.Main
import LinkedWings.Polys
import LinkedWings.Space
import LinkedWings.Statement
import RaySign.Closing
import RaySign.Conic
import RaySign.Core
import RaySign.Examples
import RaySign.Germs
import RaySign.Main
import RaySign.Nine
import RaySign.Parity
import RaySign.Sign
import RaySign.Slope
import RaySign.Statement
import RaySign.Wings
import FourAngles.Adjoin
import FourAngles.Angle
import FourAngles.Cap
import FourAngles.Conic
import FourAngles.Examples
import FourAngles.Family
import FourAngles.FieldCore
import FourAngles.FieldMain
import FourAngles.Main
import FourAngles.Numbers
import FourAngles.Partition
import FourAngles.Perturb
import FourAngles.Quartic
import FourAngles.Sharp
import FourAngles.Statement
import TwentyFiveExtra.Checks
import TwentyFiveExtra.Cone
import TwentyFiveExtra.Examples
import TwentyFiveExtra.Grid
import TwentyFiveExtra.Main
import TwentyFiveExtra.MarkArc
import TwentyFiveExtra.MarkTab
import TwentyFiveExtra.Pent
import TwentyFiveExtra.Plane
import TwentyFiveExtra.Ring
import TwentyFiveExtra.RingCost
import TwentyFiveExtra.Rows
import TwentyFiveExtra.Statement
import OppositeSlots.Core
import OppositeSlots.Examples
import OppositeSlots.Main
import OppositeSlots.Statement
import AnyDeletion.Chain
import AnyDeletion.Eleven
import AnyDeletion.Examples
import AnyDeletion.Labels
import AnyDeletion.Main
import AnyDeletion.Many
import AnyDeletion.One
import AnyDeletion.Overlap
import AnyDeletion.Signs
import AnyDeletion.Single
import AnyDeletion.Statement
import AnyDeletion.Twelve
import AnyDeletion.Two
import OneOffPlanes.Core
import OneOffPlanes.Examples
import OneOffPlanes.Field
import OneOffPlanes.Forms
import OneOffPlanes.Main
import OneOffPlanes.Motion
import OneOffPlanes.Statement
import FourOrdinary.ControlData
import FourOrdinary.Count
import FourOrdinary.Examples
import FourOrdinary.Main
import FourOrdinary.Statement
import FourPairContexts.ControlData
import FourPairContexts.Examples
import FourPairContexts.Main
import FourPairContexts.Shapes
import FourPairContexts.Statement
import FourPairContexts.Table
import ForcedOne24.Cells
import ForcedOne24.Cuts
import ForcedOne24.Examples
import ForcedOne24.Main
import ForcedOne24.Pairs
import ForcedOne24.Perp
import ForcedOne24.Statement
import ForcedOne24.Wings
import Specialize.Examples1
import Specialize.Examples2
import Specialize.Extend
import Specialize.Finite
import Specialize.Heights
import Specialize.Main1
import Specialize.Main2
import Specialize.Main3
import Specialize.Order
import Specialize.Orders
import Specialize.PoleStatement
import Specialize.Rational
import Specialize.Reduction
import Specialize.Select
import Specialize.Statement
import Specialize.Table
import OddTransversal.Caps
import OddTransversal.Classes
import OddTransversal.Examples1
import OddTransversal.Examples2
import OddTransversal.Generation
import OddTransversal.Gram
import OddTransversal.Hubs
import OddTransversal.Main
import OddTransversal.Main1
import OddTransversal.Main2
import OddTransversal.Main3
import OddTransversal.Poles
import OddTransversal.Roots
import OddTransversal.Shape
import OddTransversal.Statement
import ThreeContacts.Consequences
import ThreeContacts.Count
import ThreeContacts.Examples
import ThreeContacts.Fields
import ThreeContacts.LooseBase
import ThreeContacts.Main
import ThreeContacts.Poly
import ThreeContacts.Rot
import ThreeContacts.Sharp
import ThreeContacts.Statement
import ThreeContacts.Vec
import EightPattern.Check
import EightPattern.Examples
import EightPattern.Finite
import EightPattern.Load
import EightPattern.Main
import EightPattern.Pilot
import EightPattern.Reduction
import EightPattern.Sound
import EightPattern.Statement
import EightPattern.Strict
import FourBlockers.Arc
import FourBlockers.Check
import FourBlockers.Count
import FourBlockers.Delete
import FourBlockers.Examples
import FourBlockers.Final
import FourBlockers.Fine
import FourBlockers.FineData
import FourBlockers.First
import FourBlockers.Graph
import FourBlockers.GraphData
import FourBlockers.Joint
import FourBlockers.Last
import FourBlockers.Link
import FourBlockers.Low
import FourBlockers.LowData
import FourBlockers.LowDef
import FourBlockers.LowPair
import FourBlockers.LowSlice
import FourBlockers.LowSums1
import FourBlockers.LowSums2
import FourBlockers.LowSums3
import FourBlockers.LowSums4
import FourBlockers.LowSums5
import FourBlockers.LowSums6
import FourBlockers.LowTable
import FourBlockers.Main
import FourBlockers.Statement
import FourBlockers.Steps
import DyadicAngles.Examples
import DyadicAngles.Frames
import DyadicAngles.General
import DyadicAngles.Main
import DyadicAngles.Patch
import DyadicAngles.Place
import DyadicAngles.Small
import DyadicAngles.Statement
import ForcedTwentyEight.Budget
import ForcedTwentyEight.Case
import ForcedTwentyEight.Charge
import ForcedTwentyEight.Count
import ForcedTwentyEight.Cover
import ForcedTwentyEight.Examples
import ForcedTwentyEight.Main
import ForcedTwentyEight.Sep
import ForcedTwentyEight.Seven
import ForcedTwentyEight.Statement
import ForcedTwentyEight.Terminal
import SignedWinners.Count
import SignedWinners.Examples
import SignedWinners.Main
import SignedWinners.Sphere
import SignedWinners.Statement
import SignField.Blockers
import SignField.Classes
import SignField.Deletion
import SignField.Examples
import SignField.Four
import SignField.FrameSigns
import SignField.Main
import SignField.Octant
import SignField.OneLabel
import SignField.Planes
import SignField.SecondRoot
import SignField.Signs
import SignField.SixRays
import SignField.Space
import SignField.Statement
import SignField.TwoLabels
import SignField.Zero
import LowOverlap.Checks
import LowOverlap.Count
import LowOverlap.Examples
import LowOverlap.Gap
import LowOverlap.Half
import LowOverlap.Local
import LowOverlap.Main
import LowOverlap.Poly
import LowOverlap.Price
import LowOverlap.Sector
import LowOverlap.Statement
import LowOverlap.Tables
import LowOverlap.Taylor
import LowOverlap.Total
import VirtualContact.Bounds
import VirtualContact.Budget
import VirtualContact.Costs
import VirtualContact.Count
import VirtualContact.Cut
import VirtualContact.Examples
import VirtualContact.Far
import VirtualContact.Main
import VirtualContact.One1
import VirtualContact.OneDef
import VirtualContact.Price
import VirtualContact.Reduce
import VirtualContact.RunANN
import VirtualContact.RunANNN
import VirtualContact.RunBNN
import VirtualContact.RunNNN
import VirtualContact.RunNNNN
import VirtualContact.Statement
import VirtualContact.Terminal
import VirtualContact.Total
import VirtualContact.Turn
import VirtualContact.TwentySeven
import VirtualContact.Unmarked
import OrdinaryInteriors.Control
import OrdinaryInteriors.Data
import OrdinaryInteriors.Examples
import OrdinaryInteriors.Lists
import OrdinaryInteriors.Main
import OrdinaryInteriors.Patterns
import OrdinaryInteriors.Statement
import CubicSelections.Diag
import CubicSelections.Examples
import CubicSelections.Main
import CubicSelections.NormalForm
import CubicSelections.Potential
import CubicSelections.SpecialRay
import CubicSelections.StarHit
import CubicSelections.StarRule
import CubicSelections.Statement
import CubicSelections.Trig
import SavingsProof.Angle
import SavingsProof.Area
import SavingsProof.Bounds
import SavingsProof.Cells
import SavingsProof.Data
import SavingsProof.Examples
import SavingsProof.General
import SavingsProof.Main
import SavingsProof.Poly
import SavingsProof.Reflect
import SavingsProof.Statement
import SavingsProof.Table
import FlatTwelve.Control
import FlatTwelve.Data
import FlatTwelve.Examples
import FlatTwelve.Frame
import FlatTwelve.General
import FlatTwelve.Main
import FlatTwelve.Numbers
import FlatTwelve.Statement
import FrameCubics.Basic
import FrameCubics.Examples
import FrameCubics.Families
import FrameCubics.Forced
import FrameCubics.Gram
import FrameCubics.Local
import FrameCubics.Main
import FrameCubics.Octant
import FrameCubics.Space
import FrameCubics.Statement
import FrameCubics.Systems
import TwoExceptions.Examples
import TwoExceptions.General
import TwoExceptions.Graph28
import TwoExceptions.Interface
import TwoExceptions.Main
import TwoExceptions.Numbers
import TwoExceptions.Peres
import TwoExceptions.Real
import TwoExceptions.Statement
import CubicCurve.Closest
import CubicCurve.Curve
import CubicCurve.Examples
import CubicCurve.Frames
import CubicCurve.Main
import CubicCurve.Model
import CubicCurve.Pairs
import CubicCurve.Petersen
import CubicCurve.Quad
import CubicCurve.Statement
import TwoCycles.Choice
import TwoCycles.Cycles
import TwoCycles.Examples
import TwoCycles.General
import TwoCycles.Graph
import TwoCycles.Main
import TwoCycles.Partition
import TwoCycles.Pole
import TwoCycles.Rings
import TwoCycles.Statement
import SharedInteriors.Application
import SharedInteriors.Attain
import SharedInteriors.Data
import SharedInteriors.Examples
import SharedInteriors.General
import SharedInteriors.Lines
import SharedInteriors.Main
import SharedInteriors.Pair
import SharedInteriors.Statement
import ThirteenThreefold.Cases
import ThirteenThreefold.Check3
import ThirteenThreefold.Check4
import ThirteenThreefold.Check5
import ThirteenThreefold.Check6
import ThirteenThreefold.Check7
import ThirteenThreefold.Control
import ThirteenThreefold.Count
import ThirteenThreefold.Data
import ThirteenThreefold.Examples
import ThirteenThreefold.Flat
import ThirteenThreefold.FromSearches
import ThirteenThreefold.Local
import ThirteenThreefold.Main
import ThirteenThreefold.Statement
import ThirteenThreefold.Systems
import ArcCharges.Arc
import ArcCharges.CertCK
import ArcCharges.CertCubic
import ArcCharges.CertPeres
import ArcCharges.Certificates
import ArcCharges.Checker
import ArcCharges.Count
import ArcCharges.CubicTable
import ArcCharges.Data
import ArcCharges.Examples
import ArcCharges.General
import ArcCharges.Graph
import ArcCharges.GraphLoops
import ArcCharges.Main
import ArcCharges.Prices
import ArcCharges.Statement
import ArcCharges.Words
import OutsideTwoPlanes.Adjoin
import OutsideTwoPlanes.Blocks
import OutsideTwoPlanes.Examples
import OutsideTwoPlanes.General
import OutsideTwoPlanes.Geometry
import OutsideTwoPlanes.Inequality
import OutsideTwoPlanes.Main
import OutsideTwoPlanes.Statement
import OutsideTwoPlanes.Twelve
import OutsideTwoPlanes.Types
import UnreachedComponent.Combine
import UnreachedComponent.Costs
import UnreachedComponent.Examples
import UnreachedComponent.Exclude
import UnreachedComponent.General
import UnreachedComponent.Geometry
import UnreachedComponent.Hand
import UnreachedComponent.Interface
import UnreachedComponent.Label
import UnreachedComponent.Main
import UnreachedComponent.Rules
import UnreachedComponent.Signs
import UnreachedComponent.Sound
import UnreachedComponent.Statement
import PrescribedCuts.Blocks
import PrescribedCuts.Cover
import PrescribedCuts.Deleted
import PrescribedCuts.Examples
import PrescribedCuts.Failures
import PrescribedCuts.Forced
import PrescribedCuts.Main
import PrescribedCuts.Octants
import PrescribedCuts.Pair
import PrescribedCuts.Penalties
import PrescribedCuts.Ring
import PrescribedCuts.Slots
import PrescribedCuts.Statement
import PrescribedCuts.Weights
import AlternatingPaths.Bounds
import AlternatingPaths.Chain
import AlternatingPaths.Combi
import AlternatingPaths.Data
import AlternatingPaths.Examples
import AlternatingPaths.General
import AlternatingPaths.Geometry
import AlternatingPaths.Integer
import AlternatingPaths.Main
import AlternatingPaths.Statement
import AngularCost.Arcs
import AngularCost.Back
import AngularCost.Bound
import AngularCost.Classify
import AngularCost.Cycle
import AngularCost.Examples
import AngularCost.General
import AngularCost.Main
import AngularCost.Pack
import AngularCost.Price
import AngularCost.Rings
import AngularCost.Shape
import AngularCost.Spin
import AngularCost.Statement
import AngularCost.Trig
import AngularCost.Turn
import ThreeZeros.Big3
import ThreeZeros.Big3a
import ThreeZeros.Big3b
import ThreeZeros.Big3c
import ThreeZeros.Big3d
import ThreeZeros.Big3e
import ThreeZeros.Big7
import ThreeZeros.Defs3
import ThreeZeros.Enum
import ThreeZeros.Examples
import ThreeZeros.Five
import ThreeZeros.FiveAll
import ThreeZeros.FourTerminals
import ThreeZeros.General
import ThreeZeros.Levels
import ThreeZeros.Main
import ThreeZeros.Search3a
import ThreeZeros.Search4a
import ThreeZeros.Search4b
import ThreeZeros.Search4c
import ThreeZeros.Search5a
import ThreeZeros.Search5b
import ThreeZeros.Search6a
import ThreeZeros.Search7a
import ThreeZeros.Small
import ThreeZeros.Statement
import ThreeCentres.Big
import ThreeCentres.Checker
import ThreeCentres.Counts
import ThreeCentres.Data
import ThreeCentres.Enum
import ThreeCentres.Examples
import ThreeCentres.Main
import ThreeCentres.Pictures
import ThreeCentres.Shapes
import ThreeCentres.Statement
import ThreeCentres.Systems
import ThreeCuts.Cases
import ThreeCuts.Check0
import ThreeCuts.Check1
import ThreeCuts.Check2
import ThreeCuts.Check3
import ThreeCuts.Control
import ThreeCuts.Count
import ThreeCuts.Data
import ThreeCuts.Examples
import ThreeCuts.Frame
import ThreeCuts.FromSearches
import ThreeCuts.Local
import ThreeCuts.Main
import ThreeCuts.Statement
import SwitchOffCap.Bits
import SwitchOffCap.Blocks
import SwitchOffCap.Checker
import SwitchOffCap.Core
import SwitchOffCap.Examples
import SwitchOffCap.Finite
import SwitchOffCap.General
import SwitchOffCap.Grow
import SwitchOffCap.Integer
import SwitchOffCap.Isos
import SwitchOffCap.Lists
import SwitchOffCap.Main
import SwitchOffCap.Pentagon
import SwitchOffCap.Runs
import SwitchOffCap.RunsRef
import SwitchOffCap.Statement
import SwitchOffCap.Tree
import SwitchOffCap.Trees
import IslandAreas.Area
import IslandAreas.Cert12
import IslandAreas.Cert13
import IslandAreas.Cert14
import IslandAreas.Cert15
import IslandAreas.Cert16
import IslandAreas.Cert17
import IslandAreas.Examples
import IslandAreas.Main
import IslandAreas.Moments
import IslandAreas.Statement
import SixUntouched.Chain
import SixUntouched.Consequences
import SixUntouched.Cut
import SixUntouched.Examples
import SixUntouched.External
import SixUntouched.Family
import SixUntouched.Main
import SixUntouched.Normalise
import SixUntouched.Numbers
import SixUntouched.Reduce
import SixUntouched.Ring
import SixUntouched.Statement
import SixPairs.Contacts
import SixPairs.Examples
import SixPairs.General
import SixPairs.Main
import SixPairs.Slopes
import IslandField.Algebra
import IslandField.Completions
import IslandField.ConwayKochen
import IslandField.Double
import IslandField.Examples
import IslandField.Main
import IslandField.Sharp
import IslandField.Single
import IslandField.Statement
import IslandField.Thirty
import OneFailure.Check
import OneFailure.ConwayKochen
import OneFailure.Examples
import OneFailure.Main
import OneFailure.More
import OneFailure.Obstacle
import OneFailure.Pairs
import OneFailure.Product
import OneFailure.Reach
import OneFailure.Statement
import SeparatedIslands.Arc
import SeparatedIslands.Caps
import SeparatedIslands.Diameter
import SeparatedIslands.Distance
import SeparatedIslands.Examples
import SeparatedIslands.Main
import SeparatedIslands.Path
import SeparatedIslands.Rotation
import SeparatedIslands.Statement
import AlmostAllContacts.Bounds
import AlmostAllContacts.CertSound
import AlmostAllContacts.Check
import AlmostAllContacts.Complement
import AlmostAllContacts.Eight
import AlmostAllContacts.Examples
import AlmostAllContacts.Family
import AlmostAllContacts.General
import AlmostAllContacts.Graph
import AlmostAllContacts.GraphNine
import AlmostAllContacts.Main
import AlmostAllContacts.Nine
import AlmostAllContacts.SevenList
import AlmostAllContacts.Statement
import AlmostAllContacts.Terms
import AlmostAllContacts.TreeSound
import ManyInOneCap.Azimuth
import ManyInOneCap.Examples
import ManyInOneCap.Floor
import ManyInOneCap.Large1
import ManyInOneCap.Large2
import ManyInOneCap.Law
import ManyInOneCap.Main
import ManyInOneCap.Middle1
import ManyInOneCap.Middle2
import ManyInOneCap.Minorants
import ManyInOneCap.Prescribe
import ManyInOneCap.Rows
import ManyInOneCap.Statement
import ManyInOneCap.Variance
import NineCover.Active
import NineCover.Consequences
import NineCover.Count
import NineCover.Examples
import NineCover.FormOf
import NineCover.Main
import NineCover.Space
import NineCover.Statement
import EveryDirection.Blocker
import EveryDirection.Cells
import EveryDirection.Counts
import EveryDirection.Cyl
import EveryDirection.Examples
import EveryDirection.Fourteen
import EveryDirection.Main
import EveryDirection.Moments
import EveryDirection.Quadratic
import EveryDirection.Rule
import EveryDirection.Simplex
import EveryDirection.Statement
import DirectContacts.Bound
import DirectContacts.Count
import DirectContacts.Estimate
import DirectContacts.Examples
import DirectContacts.Forest
import DirectContacts.Main
import DirectContacts.Statement
import DirectContacts.Table
import DirectContacts.TableCheck
import PathsGenerate.Checker
import PathsGenerate.ConwayKochen
import PathsGenerate.Criterion
import PathsGenerate.Deletion
import PathsGenerate.Examples
import PathsGenerate.IntSys
import PathsGenerate.Main
import PathsGenerate.Moving
import PathsGenerate.Order
import PathsGenerate.Statement
import StarsApart.Angles
import StarsApart.Contacts
import StarsApart.Examples
import StarsApart.Main
import StarsApart.Nine
import StarsApart.Realise
import StarsApart.Select
import StarsApart.Space
import StarsApart.Statement
import NineTransfer.Control
import NineTransfer.ControlData
import NineTransfer.Count
import NineTransfer.Examples
import NineTransfer.FormOf
import NineTransfer.Main
import NineTransfer.Names
import NineTransfer.Statement
import ThreeWings.Control
import ThreeWings.Data
import ThreeWings.Examples
import ThreeWings.Frame
import ThreeWings.General
import ThreeWings.Main
import ThreeWings.Numbers
import ThreeWings.Projection
import ThreeWings.Sources
import ThreeWings.Statement
import FourPairs.Count
import FourPairs.Examples
import FourPairs.Finite
import FourPairs.General
import FourPairs.Main
import FourPairs.Nogood
import FourPairs.Poly
import FourPairs.Space
import FourPairs.Statement
import FourPairs.Tables
import FourPairs.Tree
import RingsOfTransfers.Examples
import RingsOfTransfers.Main
import RingsOfTransfers.Pentagon
import RingsOfTransfers.Rings
import RingsOfTransfers.Signs
import RingsOfTransfers.Statement
import RingsOfTransfers.Touch
import RingsOfTransfers.Walk
import TouchingIslands.Count
import TouchingIslands.Examples
import TouchingIslands.Graph
import TouchingIslands.Main
import TouchingIslands.Space
import TouchingIslands.Statement
import TouchingIslands.Tangent
import TouchingIslands.Three
import TouchingIslands.Touch
import TouchingIslands.Triple
import TouchingIslands.Vec
import ProjectedSigns.Checker
import ProjectedSigns.Eleven
import ProjectedSigns.Examples
import ProjectedSigns.Five
import ProjectedSigns.General
import ProjectedSigns.Main
import ProjectedSigns.Order
import ProjectedSigns.OrderStatement
import ProjectedSigns.Perturb
import ProjectedSigns.QuadrantSigns
import ProjectedSigns.Rules
import ProjectedSigns.Signs
import ProjectedSigns.Sound
import ProjectedSigns.Statement
import ProjectedSigns.Sweep
import ProjectedSigns.Systems
import TenDetermine.CaseData
import TenDetermine.CaseExample
import TenDetermine.Cases
import TenDetermine.Controls
import TenDetermine.Cosines
import TenDetermine.ExampleTrees
import TenDetermine.Main
import TenDetermine.Order
import TenDetermine.Statement
import TenDetermine.Steps
import TenDetermine.Trees
import TwoFullTriples.Cells
import TwoFullTriples.Examples
import TwoFullTriples.Existence
import TwoFullTriples.Final
import TwoFullTriples.General
import TwoFullTriples.Height
import TwoFullTriples.LowPairs
import TwoFullTriples.Main
import TwoFullTriples.Private
import TwoFullTriples.Rays
import TwoFullTriples.Repairs
import TwoFullTriples.Statement
import OddFive.Examples
import OddFive.Geometry
import OddFive.Main
import OddFive.Paths
import OddFive.Plane
import OddFive.Select
import OddFive.Statement
import OddFive.Uses
import ForcedCosts.Contacts
import ForcedCosts.Core
import ForcedCosts.Degree
import ForcedCosts.Examples
import ForcedCosts.Loose
import ForcedCosts.Main
import ForcedCosts.Nine
import ForcedCosts.Statement
import ForcedCosts.Ten
import ForcedCosts.Tree
import ForcedCosts.Triangle
import ForcedCosts.Twenty
import ForcedCosts.Variant
import TwoSidedRepairs.Circle
import TwoSidedRepairs.Count
import TwoSidedRepairs.Cover
import TwoSidedRepairs.Examples
import TwoSidedRepairs.Split
import TwoSidedRepairs.Gaps
import TwoSidedRepairs.Main
import TwoSidedRepairs.Mono
import TwoSidedRepairs.MonoE0
import TwoSidedRepairs.MonoE1
import TwoSidedRepairs.MonoE2
import TwoSidedRepairs.MonoE3
import TwoSidedRepairs.MonoT
import TwoSidedRepairs.Price
import TwoSidedRepairs.Repair
import TwoSidedRepairs.Sides
import TwoSidedRepairs.Slots
import TwoSidedRepairs.Statement
import TwoSidedRepairs.Tab
import TwoSidedRepairs.Thin
import TwoSidedRepairs.Widths
import AngularRecords.Cert15
import AngularRecords.Cert16
import AngularRecords.Check
import AngularRecords.Examples
import AngularRecords.Lift
import AngularRecords.Main
import AngularRecords.Reduction
import AngularRecords.Share
import AngularRecords.Statement
import AngularRecords.Text
import SplitSlots.Check
import SplitSlots.Compare
import SplitSlots.Core
import SplitSlots.Examples
import SplitSlots.Incidence
import SplitSlots.Kernel
import SplitSlots.Main
import SplitSlots.Rings
import SplitSlots.Sharp
import SplitSlots.Statement
import SplitSlots.Uses
import FiveMoreRays.Bits
import FiveMoreRays.Chunk
import FiveMoreRays.Consequences
import FiveMoreRays.Data
import FiveMoreRays.Examples
import FiveMoreRays.Facts
import FiveMoreRays.Geo
import FiveMoreRays.Leaf
import FiveMoreRays.Machine
import FiveMoreRays.Main
import FiveMoreRays.Numbers
import FiveMoreRays.Pairs
import FiveMoreRays.Push
import FiveMoreRays.Reduce
import FiveMoreRays.Reduce2
import FiveMoreRays.RunA
import FiveMoreRays.RunA0
import FiveMoreRays.RunA1
import FiveMoreRays.RunA2
import FiveMoreRays.RunA3
import FiveMoreRays.RunA4
import FiveMoreRays.RunA5
import FiveMoreRays.RunA6
import FiveMoreRays.RunA7
import FiveMoreRays.RunA8
import FiveMoreRays.RunA9
import FiveMoreRays.RunB
import FiveMoreRays.RunB0
import FiveMoreRays.RunB1
import FiveMoreRays.RunB2
import FiveMoreRays.RunB3
import FiveMoreRays.RunB4
import FiveMoreRays.RunB5
import FiveMoreRays.RunB6
import FiveMoreRays.RunC
import FiveMoreRays.RunC0
import FiveMoreRays.RunC1
import FiveMoreRays.RunC2
import FiveMoreRays.RunC3
import FiveMoreRays.RunC4
import FiveMoreRays.RunC5
import FiveMoreRays.RunC6
import FiveMoreRays.RunD
import FiveMoreRays.RunD0
import FiveMoreRays.RunD1
import FiveMoreRays.RunD10
import FiveMoreRays.RunD11
import FiveMoreRays.RunD12
import FiveMoreRays.RunD13
import FiveMoreRays.RunD14
import FiveMoreRays.RunD2
import FiveMoreRays.RunD3
import FiveMoreRays.RunD4
import FiveMoreRays.RunD5
import FiveMoreRays.RunD6
import FiveMoreRays.RunD7
import FiveMoreRays.RunD8
import FiveMoreRays.RunD9
import FiveMoreRays.Search
import FiveMoreRays.Start
import FiveMoreRays.State
import FiveMoreRays.Statement
import FiveMoreRays.Systems
import FiveMoreRays.Tables
import FiveMoreRays.Tests
import CubicArrows.Data
import CubicArrows.Equal
import CubicArrows.Examples
import CubicArrows.Facts
import CubicArrows.Kernel
import CubicArrows.Main
import CubicArrows.Mutual
import CubicArrows.One
import CubicArrows.Restore
import CubicArrows.Sizes
import CubicArrows.Statement
import CubicArrows.Twelve
import CubicArrows.Union
import SixNeighbours.Bounds
import SixNeighbours.Choices
import SixNeighbours.Common
import SixNeighbours.Contacts
import SixNeighbours.Coordinates
import SixNeighbours.Examples
import SixNeighbours.Figure
import SixNeighbours.Main
import SixNeighbours.Numbers
import SixNeighbours.Order
import SixNeighbours.Paths
import SixNeighbours.Recover
import SixNeighbours.Statement
import SixNeighbours.Words
import SixPaths.Examples
import SixPaths.Labels
import SixPaths.Main
import SixPaths.Many
import SixPaths.Overlap
import SixPaths.Path
import SixPaths.Rings
import SixPaths.Space
import SixPaths.Statement
import SixPaths.StatementSpace
import SixPaths.Transport
import ActiveProblem.Classify
import ActiveProblem.Control
import ActiveProblem.ControlData
import ActiveProblem.Examples
import ActiveProblem.FormOf
import ActiveProblem.LocalCuts
import ActiveProblem.Main
import ActiveProblem.Pairs
import ActiveProblem.Reduction
import ActiveProblem.ShapeData
import ActiveProblem.Shapes
import ActiveProblem.Statement
import LensEstimate.Cap
import LensEstimate.Cases
import LensEstimate.Errors
import LensEstimate.Exact
import LensEstimate.Examples
import LensEstimate.Final
import LensEstimate.Free
import LensEstimate.Jensen
import LensEstimate.Lens
import LensEstimate.Local
import LensEstimate.Loss2
import LensEstimate.Main
import LensEstimate.MarkLoss
import LensEstimate.Numbers
import LensEstimate.Overlap
import LensEstimate.Project
import LensEstimate.Reals
import LensEstimate.Rewards
import LensEstimate.Rotation
import LensEstimate.Statement
import LensEstimate.Three
import BlockedCandidates.Angle
import BlockedCandidates.Base
import BlockedCandidates.Check
import BlockedCandidates.CheckSound
import BlockedCandidates.Count
import BlockedCandidates.Delete
import BlockedCandidates.Drop
import BlockedCandidates.Examples
import BlockedCandidates.First
import BlockedCandidates.Frames
import BlockedCandidates.Full
import BlockedCandidates.General
import BlockedCandidates.Lab
import BlockedCandidates.Main
import BlockedCandidates.Marks
import BlockedCandidates.Offers
import BlockedCandidates.Plain
import BlockedCandidates.Rebate
import BlockedCandidates.Ring
import BlockedCandidates.Runok29
import BlockedCandidates.Runok30
import BlockedCandidates.Runpl29
import BlockedCandidates.Runpl30
import BlockedCandidates.Save
import BlockedCandidates.Second
import BlockedCandidates.SixRing
import BlockedCandidates.Statement
import BlockedCandidates.Targets
import BlockedCandidates.Turn
import OneFullTriple.Compare
import OneFullTriple.Eight
import OneFullTriple.Examples
import OneFullTriple.Full
import OneFullTriple.Main
import OneFullTriple.Numbers
import OneFullTriple.Projection
import OneFullTriple.Rays
import OneFullTriple.Sharp
import OneFullTriple.Statement
import OneFullTriple.Turns
import NegativeSixth.Constant
import NegativeSixth.Count
import NegativeSixth.Examples
import NegativeSixth.Final
import NegativeSixth.Integral
import NegativeSixth.Main
import NegativeSixth.Moment
import NegativeSixth.Product
import NegativeSixth.Statement
import NegativeSixth.Symmetry
import NegativeSixth.Vector
import FifthNeighbour.Angles
import FifthNeighbour.Completion
import FifthNeighbour.Conf
import FifthNeighbour.Cubic
import FifthNeighbour.Examples
import FifthNeighbour.Extra
import FifthNeighbour.Main
import FifthNeighbour.Quadratic
import FifthNeighbour.RightAngles
import FifthNeighbour.Selections
import FifthNeighbour.Shape
import FifthNeighbour.Statement
import FifthNeighbour.TwoLines
import OneLowPair.Core
import OneLowPair.Count
import OneLowPair.Examples
import OneLowPair.Local
import OneLowPair.Main
import OneLowPair.Seven
import OneLowPair.Statement
import TwoHighStars.Cases
import TwoHighStars.Control
import TwoHighStars.Data
import TwoHighStars.Examples
import TwoHighStars.Frame
import TwoHighStars.Main
import TwoHighStars.Pair
import TwoHighStars.Statement
import TwoHighStars.Table
import ThirtySixContacts.Centre
import ThirtySixContacts.Cone
import ThirtySixContacts.Delete
import ThirtySixContacts.Examples
import ThirtySixContacts.Gaps
import ThirtySixContacts.Loss
import ThirtySixContacts.Main
import ThirtySixContacts.Quarter
import ThirtySixContacts.Rays
import ThirtySixContacts.Rows
import ThirtySixContacts.Statement
import ThirtySixContacts.Table
import ThirtySixContacts.Turn
import DirectedContacts.Core
import DirectedContacts.Examples
import DirectedContacts.General
import DirectedContacts.Main
import DirectedContacts.Pairs
import DirectedContacts.Statement
import HeightSupports.Bounds
import HeightSupports.Examples
import HeightSupports.Intervals
import HeightSupports.Main
import HeightSupports.Moving
import HeightSupports.Records
import HeightSupports.Statement
import TwelveEquality.Arrange
import TwelveEquality.Cert1335
import TwelveEquality.Cert1344
import TwelveEquality.Cert2235
import TwelveEquality.Cert2244
import TwelveEquality.Certificates
import TwelveEquality.Chain
import TwelveEquality.Clauses
import TwelveEquality.Completion
import TwelveEquality.Conditional
import TwelveEquality.Consequences
import TwelveEquality.Critical
import TwelveEquality.Data
import TwelveEquality.Examples
import TwelveEquality.Main
import TwelveEquality.Search
import TwelveEquality.Search1335
import TwelveEquality.Search1344
import TwelveEquality.Search2235
import TwelveEquality.Search2244a
import TwelveEquality.Search2244b
import TwelveEquality.SearchSmall
import TwelveEquality.Solve
import TwelveEquality.Sound
import TwelveEquality.Statement
import ActivePairs.Arcs
import ActivePairs.Cost
import ActivePairs.Examples
import ActivePairs.General
import ActivePairs.Main
import ActivePairs.Price
import ActivePairs.Repair
import ActivePairs.Statement
import ActivePairs.Tab
import ActivePairs.Twelve
import OneHighRay.Choose
import OneHighRay.Close
import OneHighRay.Examples
import OneHighRay.Main
import OneHighRay.Setup
import OneHighRay.Special
import OneHighRay.Statement
import DenseFifteen.Cert0
import DenseFifteen.Cert1
import DenseFifteen.Cert10
import DenseFifteen.Cert11
import DenseFifteen.Cert12
import DenseFifteen.Cert13
import DenseFifteen.Cert14
import DenseFifteen.Cert15
import DenseFifteen.Cert2
import DenseFifteen.Cert3
import DenseFifteen.Cert4
import DenseFifteen.Cert5
import DenseFifteen.Cert6
import DenseFifteen.Cert7
import DenseFifteen.Cert8
import DenseFifteen.Cert9
import DenseFifteen.CertAll
import DenseFifteen.CertH0
import DenseFifteen.CertH1
import DenseFifteen.CertH2
import DenseFifteen.Checks
import DenseFifteen.Controls
import DenseFifteen.Cover
import DenseFifteen.Data
import DenseFifteen.Edges
import DenseFifteen.Eleven
import DenseFifteen.ExRays
import DenseFifteen.Examples
import DenseFifteen.Fifteen
import DenseFifteen.General
import DenseFifteen.Main
import DenseFifteen.Near
import DenseFifteen.Num24
import DenseFifteen.Rows
import DenseFifteen.Statement
import DenseFifteen.Tab18
import DenseFifteen.TabH0
import DenseFifteen.TabH1
import DenseFifteen.TabH2
import DenseFifteen.Three
import WindingNumber.Compare
import WindingNumber.Contract
import WindingNumber.Examples
import WindingNumber.Graph
import WindingNumber.Main
import WindingNumber.Pole
import WindingNumber.Rays
import WindingNumber.Slots
import WindingNumber.Statement
import WindingNumber.Winding
import SmallCuts.Angle
import SmallCuts.Basics
import SmallCuts.Clifton
import SmallCuts.Equal
import SmallCuts.EqualAll
import SmallCuts.Examples
import SmallCuts.Four
import SmallCuts.FourEdges
import SmallCuts.FourSound
import SmallCuts.FourTools
import SmallCuts.Implies
import SmallCuts.Main
import SmallCuts.Small
import SmallCuts.Statement
import SmallCuts.ThreeEdges
import SmallCuts.TwoRays
import TwelveThroughThirty.Budget
import TwelveThroughThirty.Edge
import TwelveThroughThirty.Eight
import TwelveThroughThirty.Examples
import TwelveThroughThirty.Family
import TwelveThroughThirty.Frame
import TwelveThroughThirty.General
import TwelveThroughThirty.Main
import TwelveThroughThirty.Numbers
import TwelveThroughThirty.Path
import TwelveThroughThirty.Patterns
import TwelveThroughThirty.Restore
import TwelveThroughThirty.Row
import TwelveThroughThirty.Statement
import TwelveThroughThirty.Three
import ThirtySevenContacts.Bins
import ThirtySevenContacts.Count
import ThirtySevenContacts.Examples
import ThirtySevenContacts.Fold
import ThirtySevenContacts.Joint
import ThirtySevenContacts.Main
import ThirtySevenContacts.Rows
import ThirtySevenContacts.Statement
import ThirtySevenContacts.Third
import ExceptionalTurn.Contacts
import ExceptionalTurn.Count
import ExceptionalTurn.Entries
import ExceptionalTurn.Examples
import ExceptionalTurn.General
import ExceptionalTurn.Harmonic
import ExceptionalTurn.Later
import ExceptionalTurn.Main
import ExceptionalTurn.Normal
import ExceptionalTurn.Pay
import ExceptionalTurn.Rays
import ExceptionalTurn.Repeat
import ExceptionalTurn.Reward
import ExceptionalTurn.Statement
import ExceptionalTurn.Thirty
import ExceptionalTurn.Weights
import SwitchCycles.Angle
import SwitchCycles.Assign
import SwitchCycles.Board
import SwitchCycles.Duality
import SwitchCycles.Exact
import SwitchCycles.Examples
import SwitchCycles.Five
import SwitchCycles.Flow
import SwitchCycles.Generic
import SwitchCycles.GenericMain
import SwitchCycles.Groups
import SwitchCycles.Main
import SwitchCycles.Statement
import SwitchCycles.Walk
import CommonMate.Contacts
import CommonMate.Core
import CommonMate.Examples
import CommonMate.Main
import CommonMate.Private
import CommonMate.Statement
import CommonMate.Sum
import MarkovOrbit.Bound
import MarkovOrbit.Check
import MarkovOrbit.Count
import MarkovOrbit.DB33
import MarkovOrbit.Examples
import MarkovOrbit.Ext
import MarkovOrbit.ExtSound
import MarkovOrbit.Last
import MarkovOrbit.Main
import MarkovOrbit.Numbers
import MarkovOrbit.Rays
import MarkovOrbit.Reduce
import MarkovOrbit.Search30
import MarkovOrbit.Search33
import MarkovOrbit.Search33_0
import MarkovOrbit.Search33_1
import MarkovOrbit.Search33_2
import MarkovOrbit.Search33_3
import MarkovOrbit.Sound
import MarkovOrbit.Statement
import MarkovOrbit.Symm
import MarkovOrbit.System
import MarkovOrbit.Tables
import MarkovOrbit.Test
import MarkovOrbit.Trees
import ThirtyFiveContacts.Average
import ThirtyFiveContacts.Core
import ThirtyFiveContacts.Count
import ThirtyFiveContacts.Examples
import ThirtyFiveContacts.Fold
import ThirtyFiveContacts.Limit
import ThirtyFiveContacts.Main
import ThirtyFiveContacts.Range
import ThirtyFiveContacts.Reduce
import ThirtyFiveContacts.Score
import ThirtyFiveContacts.Six
import ThirtyFiveContacts.Slice
import ThirtyFiveContacts.Statement
import ThirtyFiveContacts.Ties
import SeparatedTargets.Basic
import SeparatedTargets.Count
import SeparatedTargets.Examples
import SeparatedTargets.Four
import SeparatedTargets.Main
import SeparatedTargets.One
import SeparatedTargets.Statement
import SeparatedTargets.Three
import SeparatedTargets.Two
import FourLoose.Approx
import FourLoose.Bits
import FourLoose.Canon
import FourLoose.CanonData
import FourLoose.CaseAll
import FourLoose.CaseII
import FourLoose.Cert0_0
import FourLoose.Cert0_1
import FourLoose.Cert0_10
import FourLoose.Cert0_11
import FourLoose.Cert0_12
import FourLoose.Cert0_13
import FourLoose.Cert0_14
import FourLoose.Cert0_15
import FourLoose.Cert0_2
import FourLoose.Cert0_3
import FourLoose.Cert0_4
import FourLoose.Cert0_5
import FourLoose.Cert0_6
import FourLoose.Cert0_7
import FourLoose.Cert0_8
import FourLoose.Cert0_9
import FourLoose.Cert1_0
import FourLoose.Cert1_1
import FourLoose.Cert1_10
import FourLoose.Cert1_11
import FourLoose.Cert1_12
import FourLoose.Cert1_13
import FourLoose.Cert1_14
import FourLoose.Cert1_15
import FourLoose.Cert1_2
import FourLoose.Cert1_3
import FourLoose.Cert1_4
import FourLoose.Cert1_5
import FourLoose.Cert1_6
import FourLoose.Cert1_7
import FourLoose.Cert1_8
import FourLoose.Cert1_9
import FourLoose.CertAll
import FourLoose.Config
import FourLoose.Contacts
import FourLoose.Controls
import FourLoose.Cover
import FourLoose.Dfs
import FourLoose.Examples
import FourLoose.Family
import FourLoose.GenData
import FourLoose.Generic
import FourLoose.Graphs
import FourLoose.Main
import FourLoose.Need
import FourLoose.Numeric
import FourLoose.PartI
import FourLoose.Poly
import FourLoose.PolyData
import FourLoose.Reduce
import FourLoose.Rows0
import FourLoose.Rows1
import FourLoose.Space
import FourLoose.Statement
import FourLoose.Tab0
import FourLoose.Tab1
import FourLoose.Three
import FourLoose.Types
import FourLoose.Types0
import FourLoose.Types1
import FourLoose.Types2
import FourLoose.Types3
import FourLoose.Types4
import FourLoose.Types5
import FourLoose.TypesDef
import FrameCover.Closed
import FrameCover.Count
import FrameCover.Examples
import FrameCover.Exists
import FrameCover.Frames
import FrameCover.Local
import FrameCover.Main
import FrameCover.Rows
import FrameCover.RowsCK
import FrameCover.RowsPeres
import FrameCover.Single
import FrameCover.Spin
import FrameCover.Statement
import FrameCover.Sys
import FrameCover.Table
import FrameCover.Volume
import OrdinaryStars.Arrows
import OrdinaryStars.Band
import OrdinaryStars.Basic
import OrdinaryStars.Cases
import OrdinaryStars.CostAny
import OrdinaryStars.CostStars
import OrdinaryStars.Examples
import OrdinaryStars.Extra
import OrdinaryStars.General
import OrdinaryStars.Main
import OrdinaryStars.Places
import OrdinaryStars.Range
import OrdinaryStars.Statement
import OrdinaryStars.Total
import ElevenThrough28.All
import ElevenThrough28.Budget
import ElevenThrough28.Cases
import ElevenThrough28.Certs
import ElevenThrough28.Checker
import ElevenThrough28.Chk10
import ElevenThrough28.Chk11
import ElevenThrough28.Chk12
import ElevenThrough28.Chk13
import ElevenThrough28.Chk14
import ElevenThrough28.Chk15
import ElevenThrough28.Chk16
import ElevenThrough28.Chk5
import ElevenThrough28.Chk6
import ElevenThrough28.Chk7
import ElevenThrough28.Chk8
import ElevenThrough28.Chk9
import ElevenThrough28.Costs
import ElevenThrough28.Enum
import ElevenThrough28.Examples
import ElevenThrough28.Ext0_0
import ElevenThrough28.Ext10_0
import ElevenThrough28.Ext10_120
import ElevenThrough28.Ext10_180
import ElevenThrough28.Ext10_60
import ElevenThrough28.Ext11_0
import ElevenThrough28.Ext11_120
import ElevenThrough28.Ext11_180
import ElevenThrough28.Ext11_240
import ElevenThrough28.Ext11_60
import ElevenThrough28.Ext12_0
import ElevenThrough28.Ext12_120
import ElevenThrough28.Ext12_180
import ElevenThrough28.Ext12_60
import ElevenThrough28.Ext13_0
import ElevenThrough28.Ext13_120
import ElevenThrough28.Ext13_60
import ElevenThrough28.Ext14_0
import ElevenThrough28.Ext15_0
import ElevenThrough28.Ext1_0
import ElevenThrough28.Ext2_0
import ElevenThrough28.Ext3_0
import ElevenThrough28.Ext4_0
import ElevenThrough28.Ext5_0
import ElevenThrough28.Ext6_0
import ElevenThrough28.Ext7_0
import ElevenThrough28.Ext8_0
import ElevenThrough28.Ext8_60
import ElevenThrough28.Ext9_0
import ElevenThrough28.Ext9_120
import ElevenThrough28.Ext9_60
import ElevenThrough28.General
import ElevenThrough28.Graphs
import ElevenThrough28.Lab
import ElevenThrough28.Main
import ElevenThrough28.Number
import ElevenThrough28.Pentagon
import ElevenThrough28.Sound
import ElevenThrough28.Sound2
import ElevenThrough28.Sound3
import ElevenThrough28.Statement
import ElevenThrough28.System
import ThreeForced.Centre
import ThreeForced.Centres
import ThreeForced.Contacts
import ThreeForced.Count
import ThreeForced.Delete
import ThreeForced.Examples
import ThreeForced.Main
import ThreeForced.Octant
import ThreeForced.Restrict
import ThreeForced.Sector
import ThreeForced.Statement
import ThreeForced.Strips
import ThreeForced.System
import ThreeForced.Table
import ThreeForced.TableData
import ThreeForced.Thirty
import ThreeForced.ThirtyOne
import ThreeForced.Three
import ThreeForced.Total
import ThreeForced.Winners
import SevenFrames.Arrange
import SevenFrames.CasesA
import SevenFrames.CasesB
import SevenFrames.CasesC
import SevenFrames.CasesD
import SevenFrames.CasesE
import SevenFrames.CasesF
import SevenFrames.CasesG
import SevenFrames.CasesH
import SevenFrames.CasesI
import SevenFrames.Certs
import SevenFrames.Contact
import SevenFrames.Examples
import SevenFrames.Frames
import SevenFrames.General
import SevenFrames.Logs
import SevenFrames.Main
import SevenFrames.Orders
import SevenFrames.Search
import SevenFrames.Signs
import SevenFrames.Solve
import SevenFrames.Sound
import SevenFrames.Statement
import SevenFrames.Tables
import SevenFrames.TwoCentres
import PentagonCut.Angles
import PentagonCut.Budget
import PentagonCut.Cut
import PentagonCut.Eleven
import PentagonCut.Examples
import PentagonCut.Graph
import PentagonCut.Incidence
import PentagonCut.Main
import PentagonCut.Octants
import PentagonCut.Pair
import PentagonCut.Rows
import PentagonCut.Run3
import PentagonCut.Run4
import PentagonCut.Run5
import PentagonCut.Run6
import PentagonCut.Small
import PentagonCut.Statement
import PentagonCut.StatementPair
import PentagonCut.StatementTwelve
import PentagonCut.Table
import PentagonCut.TableMain
import PentagonCut.TableSound
import PentagonCut.Twelve
import PentagonCut.Vertex
import NineCuts.Add
import NineCuts.Budget
import NineCuts.Cut
import NineCuts.Exact
import NineCuts.Examples
import NineCuts.General
import NineCuts.Main
import NineCuts.Six
import NineCuts.Statement
import NineCuts.TableM
import NineCuts.Trees
import NineCuts.Uses
import FourTiesColour.All_c10
import FourTiesColour.All_c11
import FourTiesColour.All_c20
import FourTiesColour.All_c21
import FourTiesColour.All_c22
import FourTiesColour.All_c30
import FourTiesColour.All_c31
import FourTiesColour.All_c40
import FourTiesColour.All_l10
import FourTiesColour.All_l11
import FourTiesColour.All_l20
import FourTiesColour.All_l21
import FourTiesColour.All_l22
import FourTiesColour.All_l30
import FourTiesColour.All_l31
import FourTiesColour.All_l32
import FourTiesColour.All_l40
import FourTiesColour.All_l41
import FourTiesColour.All_l50
import FourTiesColour.All_w10
import FourTiesColour.All_w11
import FourTiesColour.All_w20
import FourTiesColour.All_w21
import FourTiesColour.All_w22
import FourTiesColour.All_w30
import FourTiesColour.All_w31
import FourTiesColour.All_w40
import FourTiesColour.Bounds
import FourTiesColour.Bridge
import FourTiesColour.Checker
import FourTiesColour.Costs
import FourTiesColour.Count
import FourTiesColour.Examples
import FourTiesColour.Final
import FourTiesColour.Local
import FourTiesColour.LocalBounds
import FourTiesColour.Main
import FourTiesColour.Pack
import FourTiesColour.Prog
import FourTiesColour.Round
import FourTiesColour.Run_c10_0
import FourTiesColour.Run_c11_0
import FourTiesColour.Run_c20_0
import FourTiesColour.Run_c21_0
import FourTiesColour.Run_c21_1
import FourTiesColour.Run_c22_0
import FourTiesColour.Run_c30_0
import FourTiesColour.Run_c30_1
import FourTiesColour.Run_c30_10
import FourTiesColour.Run_c30_11
import FourTiesColour.Run_c30_12
import FourTiesColour.Run_c30_13
import FourTiesColour.Run_c30_14
import FourTiesColour.Run_c30_15
import FourTiesColour.Run_c30_16
import FourTiesColour.Run_c30_17
import FourTiesColour.Run_c30_18
import FourTiesColour.Run_c30_19
import FourTiesColour.Run_c30_2
import FourTiesColour.Run_c30_20
import FourTiesColour.Run_c30_21
import FourTiesColour.Run_c30_22
import FourTiesColour.Run_c30_23
import FourTiesColour.Run_c30_3
import FourTiesColour.Run_c30_4
import FourTiesColour.Run_c30_5
import FourTiesColour.Run_c30_6
import FourTiesColour.Run_c30_7
import FourTiesColour.Run_c30_8
import FourTiesColour.Run_c30_9
import FourTiesColour.Run_c31_0
import FourTiesColour.Run_c31_1
import FourTiesColour.Run_c31_10
import FourTiesColour.Run_c31_11
import FourTiesColour.Run_c31_12
import FourTiesColour.Run_c31_13
import FourTiesColour.Run_c31_14
import FourTiesColour.Run_c31_15
import FourTiesColour.Run_c31_16
import FourTiesColour.Run_c31_17
import FourTiesColour.Run_c31_18
import FourTiesColour.Run_c31_19
import FourTiesColour.Run_c31_2
import FourTiesColour.Run_c31_20
import FourTiesColour.Run_c31_21
import FourTiesColour.Run_c31_22
import FourTiesColour.Run_c31_23
import FourTiesColour.Run_c31_24
import FourTiesColour.Run_c31_25
import FourTiesColour.Run_c31_26
import FourTiesColour.Run_c31_27
import FourTiesColour.Run_c31_28
import FourTiesColour.Run_c31_29
import FourTiesColour.Run_c31_3
import FourTiesColour.Run_c31_30
import FourTiesColour.Run_c31_31
import FourTiesColour.Run_c31_32
import FourTiesColour.Run_c31_33
import FourTiesColour.Run_c31_34
import FourTiesColour.Run_c31_35
import FourTiesColour.Run_c31_36
import FourTiesColour.Run_c31_37
import FourTiesColour.Run_c31_38
import FourTiesColour.Run_c31_39
import FourTiesColour.Run_c31_4
import FourTiesColour.Run_c31_40
import FourTiesColour.Run_c31_41
import FourTiesColour.Run_c31_42
import FourTiesColour.Run_c31_43
import FourTiesColour.Run_c31_44
import FourTiesColour.Run_c31_45
import FourTiesColour.Run_c31_46
import FourTiesColour.Run_c31_47
import FourTiesColour.Run_c31_48
import FourTiesColour.Run_c31_49
import FourTiesColour.Run_c31_5
import FourTiesColour.Run_c31_50
import FourTiesColour.Run_c31_51
import FourTiesColour.Run_c31_6
import FourTiesColour.Run_c31_7
import FourTiesColour.Run_c31_8
import FourTiesColour.Run_c31_9
import FourTiesColour.Run_c40_0
import FourTiesColour.Run_c40_1
import FourTiesColour.Run_c40_10
import FourTiesColour.Run_c40_11
import FourTiesColour.Run_c40_12
import FourTiesColour.Run_c40_13
import FourTiesColour.Run_c40_14
import FourTiesColour.Run_c40_15
import FourTiesColour.Run_c40_16
import FourTiesColour.Run_c40_17
import FourTiesColour.Run_c40_18
import FourTiesColour.Run_c40_19
import FourTiesColour.Run_c40_2
import FourTiesColour.Run_c40_20
import FourTiesColour.Run_c40_21
import FourTiesColour.Run_c40_22
import FourTiesColour.Run_c40_23
import FourTiesColour.Run_c40_24
import FourTiesColour.Run_c40_25
import FourTiesColour.Run_c40_26
import FourTiesColour.Run_c40_27
import FourTiesColour.Run_c40_28
import FourTiesColour.Run_c40_29
import FourTiesColour.Run_c40_3
import FourTiesColour.Run_c40_30
import FourTiesColour.Run_c40_31
import FourTiesColour.Run_c40_32
import FourTiesColour.Run_c40_33
import FourTiesColour.Run_c40_34
import FourTiesColour.Run_c40_35
import FourTiesColour.Run_c40_36
import FourTiesColour.Run_c40_37
import FourTiesColour.Run_c40_38
import FourTiesColour.Run_c40_39
import FourTiesColour.Run_c40_4
import FourTiesColour.Run_c40_40
import FourTiesColour.Run_c40_41
import FourTiesColour.Run_c40_42
import FourTiesColour.Run_c40_43
import FourTiesColour.Run_c40_44
import FourTiesColour.Run_c40_45
import FourTiesColour.Run_c40_46
import FourTiesColour.Run_c40_47
import FourTiesColour.Run_c40_48
import FourTiesColour.Run_c40_49
import FourTiesColour.Run_c40_5
import FourTiesColour.Run_c40_50
import FourTiesColour.Run_c40_51
import FourTiesColour.Run_c40_52
import FourTiesColour.Run_c40_53
import FourTiesColour.Run_c40_54
import FourTiesColour.Run_c40_55
import FourTiesColour.Run_c40_56
import FourTiesColour.Run_c40_57
import FourTiesColour.Run_c40_58
import FourTiesColour.Run_c40_59
import FourTiesColour.Run_c40_6
import FourTiesColour.Run_c40_60
import FourTiesColour.Run_c40_61
import FourTiesColour.Run_c40_62
import FourTiesColour.Run_c40_63
import FourTiesColour.Run_c40_64
import FourTiesColour.Run_c40_65
import FourTiesColour.Run_c40_66
import FourTiesColour.Run_c40_67
import FourTiesColour.Run_c40_68
import FourTiesColour.Run_c40_69
import FourTiesColour.Run_c40_7
import FourTiesColour.Run_c40_70
import FourTiesColour.Run_c40_71
import FourTiesColour.Run_c40_72
import FourTiesColour.Run_c40_73
import FourTiesColour.Run_c40_74
import FourTiesColour.Run_c40_75
import FourTiesColour.Run_c40_76
import FourTiesColour.Run_c40_77
import FourTiesColour.Run_c40_78
import FourTiesColour.Run_c40_79
import FourTiesColour.Run_c40_8
import FourTiesColour.Run_c40_80
import FourTiesColour.Run_c40_81
import FourTiesColour.Run_c40_9
import FourTiesColour.Run_l10_0
import FourTiesColour.Run_l11_0
import FourTiesColour.Run_l20_0
import FourTiesColour.Run_l21_0
import FourTiesColour.Run_l22_0
import FourTiesColour.Run_l30_0
import FourTiesColour.Run_l31_0
import FourTiesColour.Run_l31_1
import FourTiesColour.Run_l31_2
import FourTiesColour.Run_l32_0
import FourTiesColour.Run_l40_0
import FourTiesColour.Run_l41_0
import FourTiesColour.Run_l50_0
import FourTiesColour.Run_w10_0
import FourTiesColour.Run_w11_0
import FourTiesColour.Run_w20_0
import FourTiesColour.Run_w21_0
import FourTiesColour.Run_w22_0
import FourTiesColour.Run_w30_0
import FourTiesColour.Run_w31_0
import FourTiesColour.Run_w31_1
import FourTiesColour.Run_w31_2
import FourTiesColour.Run_w40_0
import FourTiesColour.Run_w40_1
import FourTiesColour.Sound
import FourTiesColour.Statement
import FourTiesColour.TabData
import FourTiesColour.Tables
import FourTiesColour.Tasks
import FourTiesColour.Total
import ThreeTerminals.Check
import ThreeTerminals.Cubic
import ThreeTerminals.Examples
import ThreeTerminals.Five
import ThreeTerminals.Frame
import ThreeTerminals.Hand
import ThreeTerminals.Integer
import ThreeTerminals.Main
import ThreeTerminals.Quadratic
import ThreeTerminals.Reduce
import ThreeTerminals.Rigid
import ThreeTerminals.Search
import ThreeTerminals.Small
import ThreeTerminals.Sound
import ThreeTerminals.Statement
import ThreeTerminals.Table
import ThreeStars.Checked
import ThreeStars.Costs
import ThreeStars.Examples
import ThreeStars.General
import ThreeStars.Main
import ThreeStars.Pairs
import ThreeStars.Stars
import ThreeStars.Statement
import ThreeStars.System
import ThreeStars.Total
import PolePair.Count
import PolePair.Examples
import PolePair.Extend
import PolePair.General
import PolePair.Main
import PolePair.Statement
import PolePair.System
import PolePair.Table
import SecondSphere.Basic
import SecondSphere.Cost
import SecondSphere.Count
import SecondSphere.Cover
import SecondSphere.Examples
import SecondSphere.Main
import SecondSphere.Pairs
import SecondSphere.Seven
import SecondSphere.Six
import SecondSphere.Statement
import SecondSphere.Step
import SecondSphere.Swap
import SecondSphere.Three
import SingleOrbit.Core
import SingleOrbit.Eight
import SingleOrbit.Examples
import SingleOrbit.Local
import SingleOrbit.Main
import SingleOrbit.Orbit
import SingleOrbit.Statement
import TwoThreefold.Count
import TwoThreefold.Examples
import TwoThreefold.General
import TwoThreefold.Graph
import TwoThreefold.Main
import TwoThreefold.Place
import TwoThreefold.Statement
import TwoThreefold.System
import TwoThreefold.Table
import ThirteenHoles.Check
import ThirteenHoles.Contacts
import ThirteenHoles.Direct
import ThirteenHoles.Examples
import ThirteenHoles.Main
import ThirteenHoles.Rows
import ThirteenHoles.Runs
import ThirteenHoles.Runs01
import ThirteenHoles.Runs02
import ThirteenHoles.Runs03
import ThirteenHoles.Runs04
import ThirteenHoles.Runs05
import ThirteenHoles.Runs06
import ThirteenHoles.Runs07
import ThirteenHoles.Runs08
import ThirteenHoles.Runs09
import ThirteenHoles.Runs10
import ThirteenHoles.Runs11
import ThirteenHoles.Sound
import ThirteenHoles.Statement
import ThirteenHoles.Thirteen
import EightPairs.Coordinates
import EightPairs.Core
import EightPairs.Eight
import EightPairs.ExampleData
import EightPairs.Examples
import EightPairs.Main
import EightPairs.Order
import EightPairs.Signs
import EightPairs.Statement
import EightPairs.Steps
import SevenApart30.Budget
import SevenApart30.Centre
import SevenApart30.Counts
import SevenApart30.Examples
import SevenApart30.Frame
import SevenApart30.General
import SevenApart30.Groups
import SevenApart30.Main
import SevenApart30.Moves
import SevenApart30.Seven
import SevenApart30.SevenMain
import SevenApart30.Star
import SevenApart30.Statement
import SevenApart30.Table
import LastPattern.Eight
import LastPattern.Examples
import LastPattern.Forms
import LastPattern.Main
import LastPattern.Nine
import LastPattern.Place
import LastPattern.Profile
import LastPattern.Quadrants
import LastPattern.Rays
import LastPattern.Rows
import LastPattern.Statement
import TwoRings.Cores
import TwoRings.Cut
import TwoRings.Examples
import TwoRings.Incidence
import TwoRings.Lift
import TwoRings.Main
import TwoRings.Polygons
import TwoRings.Simple
import TwoRings.Statement
import TwoRings.Suppress
import TwoRings.Switch
import HalfTurn.Bound
import HalfTurn.Bridge
import HalfTurn.Counts
import HalfTurn.Equality
import HalfTurn.Examples
import HalfTurn.Five
import HalfTurn.FiveLow
import HalfTurn.FiveRing
import HalfTurn.FiveTurn
import HalfTurn.Loop
import HalfTurn.Main
import HalfTurn.Pentagon
import HalfTurn.Potential
import HalfTurn.Slope
import HalfTurn.Step
import HalfTurn.Strict
import HalfTurn.Tables
import HalfTurn.Words
import TwoTerminals.CertFour
import TwoTerminals.CertFourData
import TwoTerminals.Chain
import TwoTerminals.Classes
import TwoTerminals.Classified
import TwoTerminals.Dag
import TwoTerminals.Examples
import TwoTerminals.FiveBases
import TwoTerminals.FiveMain
import TwoTerminals.Four
import TwoTerminals.Gen
import TwoTerminals.Hand
import TwoTerminals.HandFour
import TwoTerminals.Lists
import TwoTerminals.Main
import TwoTerminals.Patterns
import TwoTerminals.Places
import TwoTerminals.Root
import TwoTerminals.Sharp
import TwoTerminals.Sources
import TwoTerminals.Statement
import TwoTerminals.Table
import TwoTerminals.TableData
import OddRings.Bridge
import OddRings.Equality
import OddRings.Examples
import OddRings.Main
import OddRings.Move
import OddRings.Negative
import OddRings.Overlap
import OddRings.Path
import OddRings.Regular
import OddRings.Rotation
import OddRings.Scalar
import OddRings.Space
import OddRings.Statement
import EssentialBases.Coordinates
import EssentialBases.Examples
import EssentialBases.Extend
import EssentialBases.Family
import EssentialBases.Main
import EssentialBases.PatternData
import EssentialBases.Rows
import EssentialBases.Search
import EssentialBases.SearchSides
import EssentialBases.SearchTriples
import EssentialBases.Six
import EssentialBases.Solve
import EssentialBases.Statement
import EssentialBases.Systems
import TwoMoreLines.Contacts
import TwoMoreLines.Examples
import TwoMoreLines.High
import TwoMoreLines.HighRuns
import TwoMoreLines.Lines
import TwoMoreLines.Main
import TwoMoreLines.Private
import TwoMoreLines.Rest
import TwoMoreLines.Statement
import TwoMoreLines.Types
import EightMargin.Cases
import EightMargin.CheckerN
import EightMargin.Conf
import EightMargin.Count
import EightMargin.Examples
import EightMargin.General
import EightMargin.Main
import EightMargin.Rows
import EightMargin.SignCheck
import EightMargin.SignComplete
import EightMargin.SignModel
import EightMargin.SignSound
import EightMargin.SignTables
import EightMargin.Statement
import EightMargin.Tables
import EightMargin.TablesN
import EightMargin.Winners
import FrameRings.Circles
import FrameRings.Controls
import FrameRings.Examples
import FrameRings.Frames
import FrameRings.GraphLemma
import FrameRings.Links
import FrameRings.Main
import FrameRings.Rings
import FrameRings.Space
import FrameRings.Statement
import SevenPairs.Cert
import SevenPairs.Closure
import SevenPairs.Examples
import SevenPairs.Graphs
import SevenPairs.Main
import SevenPairs.Patterns
import SevenPairs.Runs
import SevenPairs.Search
import SevenPairs.Seven
import SevenPairs.Statement
import SevenPairs.Terminals
import LowMates.Cover
import LowMates.Data
import LowMates.Examples
import LowMates.Extend
import LowMates.General
import LowMates.Kernel
import LowMates.Main
import LowMates.Pairs
import LowMates.Sizes
import LowMates.Statement
import AngleTables.Bridge
import AngleTables.Centres
import AngleTables.Checker
import AngleTables.Estimates
import AngleTables.Examples
import AngleTables.Labels
import AngleTables.Local
import AngleTables.Main
import AngleTables.Pack
import AngleTables.Packed
import AngleTables.Partial
import AngleTables.Private
import AngleTables.Prog
import AngleTables.Round
import AngleTables.Rows
import AngleTables.Run_c0_nnnn
import AngleTables.Run_c0_nnnn_0
import AngleTables.Run_c0_nnnn_1
import AngleTables.Run_c0_nnnn_10
import AngleTables.Run_c0_nnnn_11
import AngleTables.Run_c0_nnnn_12
import AngleTables.Run_c0_nnnn_13
import AngleTables.Run_c0_nnnn_14
import AngleTables.Run_c0_nnnn_15
import AngleTables.Run_c0_nnnn_16
import AngleTables.Run_c0_nnnn_17
import AngleTables.Run_c0_nnnn_18
import AngleTables.Run_c0_nnnn_19
import AngleTables.Run_c0_nnnn_2
import AngleTables.Run_c0_nnnn_20
import AngleTables.Run_c0_nnnn_21
import AngleTables.Run_c0_nnnn_22
import AngleTables.Run_c0_nnnn_23
import AngleTables.Run_c0_nnnn_3
import AngleTables.Run_c0_nnnn_4
import AngleTables.Run_c0_nnnn_5
import AngleTables.Run_c0_nnnn_6
import AngleTables.Run_c0_nnnn_7
import AngleTables.Run_c0_nnnn_8
import AngleTables.Run_c0_nnnn_9
import AngleTables.Run_c0_p
import AngleTables.Run_c0_p_0
import AngleTables.Run_c0_p_1
import AngleTables.Run_c0_pp
import AngleTables.Run_c0_pp_0
import AngleTables.Run_c0_pp_1
import AngleTables.Run_c0_ppp
import AngleTables.Run_c0_ppp_0
import AngleTables.Run_c0_ppp_1
import AngleTables.Run_c0_ppp_10
import AngleTables.Run_c0_ppp_11
import AngleTables.Run_c0_ppp_12
import AngleTables.Run_c0_ppp_13
import AngleTables.Run_c0_ppp_14
import AngleTables.Run_c0_ppp_15
import AngleTables.Run_c0_ppp_16
import AngleTables.Run_c0_ppp_17
import AngleTables.Run_c0_ppp_2
import AngleTables.Run_c0_ppp_3
import AngleTables.Run_c0_ppp_4
import AngleTables.Run_c0_ppp_5
import AngleTables.Run_c0_ppp_6
import AngleTables.Run_c0_ppp_7
import AngleTables.Run_c0_ppp_8
import AngleTables.Run_c0_ppp_9
import AngleTables.Run_c0_q
import AngleTables.Run_c0_q_0
import AngleTables.Run_c0_q_1
import AngleTables.Run_c0_qnn
import AngleTables.Run_c0_qnn_0
import AngleTables.Run_c0_qnn_1
import AngleTables.Run_c0_qnn_10
import AngleTables.Run_c0_qnn_11
import AngleTables.Run_c0_qnn_12
import AngleTables.Run_c0_qnn_13
import AngleTables.Run_c0_qnn_14
import AngleTables.Run_c0_qnn_15
import AngleTables.Run_c0_qnn_16
import AngleTables.Run_c0_qnn_17
import AngleTables.Run_c0_qnn_18
import AngleTables.Run_c0_qnn_19
import AngleTables.Run_c0_qnn_2
import AngleTables.Run_c0_qnn_3
import AngleTables.Run_c0_qnn_4
import AngleTables.Run_c0_qnn_5
import AngleTables.Run_c0_qnn_6
import AngleTables.Run_c0_qnn_7
import AngleTables.Run_c0_qnn_8
import AngleTables.Run_c0_qnn_9
import AngleTables.Run_c0_qp
import AngleTables.Run_c0_qp_0
import AngleTables.Run_c0_qp_1
import AngleTables.Run_c0_qq
import AngleTables.Run_c0_qq_0
import AngleTables.Run_c0_qq_1
import AngleTables.Run_c1_nnn
import AngleTables.Run_c1_nnn_0
import AngleTables.Run_c1_nnn_1
import AngleTables.Run_c1_nnn_2
import AngleTables.Run_c1_nnn_3
import AngleTables.Run_c1_nnn_4
import AngleTables.Run_c1_nnn_5
import AngleTables.Run_c1_nnn_6
import AngleTables.Run_c1_nnn_7
import AngleTables.Run_c1_p
import AngleTables.Run_c1_p_0
import AngleTables.Run_c1_p_1
import AngleTables.Run_c1_pp
import AngleTables.Run_c1_pp_0
import AngleTables.Run_c1_pp_1
import AngleTables.Run_c1_q
import AngleTables.Run_c1_q_0
import AngleTables.Run_c1_q_1
import AngleTables.Run_c1_qn
import AngleTables.Run_c1_qn_0
import AngleTables.Run_c1_qn_1
import AngleTables.Run_c1_qn_2
import AngleTables.Run_p_an
import AngleTables.Run_p_ar
import AngleTables.Run_p_bb
import AngleTables.Run_p_bbn
import AngleTables.Run_p_bdn
import AngleTables.Run_p_bdr
import AngleTables.Run_p_bn
import AngleTables.Run_p_bnnn
import AngleTables.Run_p_br
import AngleTables.Run_p_btn
import AngleTables.Run_p_btr
import AngleTables.Run_p_ddb
import AngleTables.Run_p_dddd
import AngleTables.Run_p_dddt
import AngleTables.Run_p_ddn
import AngleTables.Run_p_ddr
import AngleTables.Run_p_ddtt
import AngleTables.Run_p_dttt
import AngleTables.Run_p_nn
import AngleTables.Run_p_nnnnn
import AngleTables.Run_p_rn
import AngleTables.Run_p_rr
import AngleTables.Run_p_tdb
import AngleTables.Run_p_tdn
import AngleTables.Run_p_tdr
import AngleTables.Run_p_ttb
import AngleTables.Run_p_ttn
import AngleTables.Run_p_ttr
import AngleTables.Run_p_tttt
import AngleTables.Run_q_bnn
import AngleTables.Run_q_bnr
import AngleTables.Run_q_bnr_0
import AngleTables.Run_q_bnr_1
import AngleTables.Run_q_brr
import AngleTables.Sound
import AngleTables.TabData
import AngleTables.Tables
import AngleTables.Tasks
import TwoAxes.Chart
import TwoAxes.Degree
import TwoAxes.Examples
import TwoAxes.Few
import TwoAxes.Formula
import TwoAxes.Local
import TwoAxes.Main
import TwoAxes.Motion
import TwoAxes.Odd
import TwoAxes.Statement
import ExceptionalProducts.Basic
import ExceptionalProducts.CK31
import ExceptionalProducts.CKData
import ExceptionalProducts.CKStiff
import ExceptionalProducts.CosField
import ExceptionalProducts.Examples
import ExceptionalProducts.ExamplesC
import ExceptionalProducts.Extension
import ExceptionalProducts.Hall
import ExceptionalProducts.Incidence
import ExceptionalProducts.Linear
import ExceptionalProducts.Main
import ExceptionalProducts.Matrix
import ExceptionalProducts.Params
import ExceptionalProducts.Placements
import ExceptionalProducts.Quadratic
import ExceptionalProducts.Results
import ExceptionalProducts.Rigid
import ExceptionalProducts.Shapes
import ExceptionalProducts.Statement
import SixResidual.Certs
import SixResidual.Criterion
import SixResidual.Examples
import SixResidual.Few
import SixResidual.Main
import SixResidual.Multiplicities
import SixResidual.Octants
import SixResidual.Patterns
import SixResidual.Peres
import SixResidual.Profiles
import SixResidual.Reduction
import SixResidual.Search
import SixResidual.SearchSide
import SixResidual.SearchTriple
import SixResidual.Solve
import SixResidual.Sound
import SixResidual.Statement
import SixResidual.World
import TypeCosts.Costs
import TypeCosts.Equality
import TypeCosts.Examples
import TypeCosts.Family
import TypeCosts.Finite
import TypeCosts.Graph
import TypeCosts.Graph17
import TypeCosts.Main
import TypeCosts.Patterns
import TypeCosts.Quad
import TypeCosts.Rays
import TypeCosts.RowsG
import TypeCosts.RowsI
import TypeCosts.RowsJ
import TypeCosts.RowsK
import TypeCosts.RowsP
import TypeCosts.Sharp
import TypeCosts.Six
import TypeCosts.SixMain
import TypeCosts.Statement
import TypeCosts.Table17
import TypeCosts.Table57c
import ClosedNeighbourhood.Basic
import ClosedNeighbourhood.Criterion
import ClosedNeighbourhood.Drop
import ClosedNeighbourhood.Examples
import ClosedNeighbourhood.Main
import ClosedNeighbourhood.Masks
import ClosedNeighbourhood.Rows
import ClosedNeighbourhood.Sizes
import ClosedNeighbourhood.Statement
import ClosedNeighbourhood.Trees
import OnePair.Big146
import OnePair.Big207
import OnePair.Big212
import OnePair.Big278
import OnePair.Checks
import OnePair.Closure
import OnePair.Component
import OnePair.Data
import OnePair.Examples
import OnePair.Few
import OnePair.Fifteen
import OnePair.Fifteen2
import OnePair.Machine
import OnePair.Main
import OnePair.Pairs
import OnePair.Reduce
import OnePair.Sixteen
import OnePair.Small
import OnePair.Sound
import OnePair.Statement
import LinearRelations.Cosines
import LinearRelations.Examples
import LinearRelations.Flex
import LinearRelations.Global
import LinearRelations.KRay
import LinearRelations.Main
import LinearRelations.Pairs
import LinearRelations.Size
import LinearRelations.Statement
import LinearRelations.Twelve
import LinearRelations.Walk
import Pentagons.BoxCheck
import Pentagons.BoxSound
import Pentagons.Cells
import Pentagons.Discharge
import Pentagons.Eleven
import Pentagons.Examples
import Pentagons.Flat
import Pentagons.Formula
import Pentagons.Global
import Pentagons.Local
import Pentagons.Main
import Pentagons.Statement
import Pentagons.Systems
import Pentagons.Three
import Pentagons.Triangle
import CubicSystem.Boundary
import CubicSystem.BoundaryStatement
import CubicSystem.Central
import CubicSystem.Examples
import CubicSystem.Field
import CubicSystem.Main
import CubicSystem.Mask
import CubicSystem.Model
import CubicSystem.Rigidity
import CubicSystem.Statement
import CubicSystem.System
import SharedPair.Base
import SharedPair.Both
import SharedPair.Common
import SharedPair.Examples
import SharedPair.Fam
import SharedPair.Forced
import SharedPair.Joined
import SharedPair.Main
import SharedPair.Nine
import SharedPair.Parts
import SharedPair.RowP
import SharedPair.RowPCheck1
import SharedPair.RowPCheck2
import SharedPair.RowPData
import SharedPair.RowS
import SharedPair.RowSCheck1
import SharedPair.RowSData
import SharedPair.RowW
import SharedPair.RowWCheck1
import SharedPair.RowWCheck2
import SharedPair.RowWData
import SharedPair.Singles
import SharedPair.Sole
import SharedPair.Special
import SharedPair.Split
import SharedPair.Statement
import TwoHoles.Angles
import TwoHoles.Check
import TwoHoles.Eleven
import TwoHoles.Energy
import TwoHoles.Examples
import TwoHoles.Flat
import TwoHoles.Graph
import TwoHoles.High
import TwoHoles.Local
import TwoHoles.Main
import TwoHoles.NoFive
import TwoHoles.Odd
import TwoHoles.Rows
import TwoHoles.Runs
import TwoHoles.Runs29
import TwoHoles.Runs29a
import TwoHoles.Runs30
import TwoHoles.Second
import TwoHoles.Select
import TwoHoles.Slack
import TwoHoles.Sound
import TwoHoles.Sphere
import TwoHoles.Statement
import TwoHoles.Transversal
import TwoHoles.Trees
import TwoHoles.Twelve
import FiveOnAPlane.Blocks
import FiveOnAPlane.Box
import FiveOnAPlane.Count
import FiveOnAPlane.DataSeven
import FiveOnAPlane.DataSix
import FiveOnAPlane.ExampleFive
import FiveOnAPlane.ExampleSeven
import FiveOnAPlane.ExampleSix
import FiveOnAPlane.Examples
import FiveOnAPlane.FieldFive
import FiveOnAPlane.FieldSeven
import FiveOnAPlane.FieldSevenData
import FiveOnAPlane.Five
import FiveOnAPlane.Main
import FiveOnAPlane.Quintic
import FiveOnAPlane.RigidSeven
import FiveOnAPlane.Seven
import FiveOnAPlane.SevenTable
import FiveOnAPlane.SixChecks
import FiveOnAPlane.Statement
import FiveOnAPlane.StatementSeven
import FiveOnAPlane.StatementSix
import FiveOnAPlane.Types
import RealEmbeddings.Algebraic
import RealEmbeddings.Embed
import RealEmbeddings.Examples
import RealEmbeddings.Main
import RealEmbeddings.Metric
import RealEmbeddings.Minimum
import RealEmbeddings.Plane
import RealEmbeddings.Radicals
import RealEmbeddings.Rigid
import RealEmbeddings.Row
import RealEmbeddings.Sign
import RealEmbeddings.Single
import RealEmbeddings.Statement
import OneSide.Basic
import OneSide.Board
import OneSide.Boards
import OneSide.Bridge
import OneSide.Combine
import OneSide.Count
import OneSide.Examples
import OneSide.Fifteen
import OneSide.Final
import OneSide.FiveSix
import OneSide.Graphs
import OneSide.Link
import OneSide.Lists
import OneSide.Machine
import OneSide.Main
import OneSide.Pars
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
import OneSide.Sound
import OneSide.Statement
import OneSide.Ups
import ManyMates.Bridge
import ManyMates.Cases
import ManyMates.Checker
import ManyMates.Costs
import ManyMates.Count
import ManyMates.DedTab
import ManyMates.Examples
import ManyMates.Flat
import ManyMates.Grid
import ManyMates.Harmonic
import ManyMates.HighRow
import ManyMates.Local
import ManyMates.Main
import ManyMates.Plain
import ManyMates.Prog
import ManyMates.Reserve
import ManyMates.Run1
import ManyMates.Run2
import ManyMates.Run3
import ManyMates.Run4
import ManyMates.Run5
import ManyMates.Run6
import ManyMates.Run7
import ManyMates.Run8
import ManyMates.Runs
import ManyMates.Sound
import ManyMates.Split
import ManyMates.Statement
import ManyMates.Table
import ManyMates.Tasks
import ManyMates.Total
import MarkedComparisons.Costs
import MarkedComparisons.Count
import MarkedComparisons.Examples
import MarkedComparisons.Local
import MarkedComparisons.Main
import MarkedComparisons.Matrix
import MarkedComparisons.Poly
import MarkedComparisons.Reserve
import MarkedComparisons.Statement
import MarkedComparisons.Tangent
import MarkedComparisons.Total
import HighReflections.Cert
import HighReflections.Eight
import HighReflections.Erase
import HighReflections.Examples
import HighReflections.Fine
import HighReflections.FineRows
import HighReflections.Lone
import HighReflections.Main
import HighReflections.Offer
import HighReflections.Paths
import HighReflections.Price
import HighReflections.Rings
import HighReflections.Rows
import HighReflections.Statement
import HighReflections.Table
import QuadrantSwitches.Core
import QuadrantSwitches.Count
import QuadrantSwitches.Examples
import QuadrantSwitches.Five
import QuadrantSwitches.Groups
import QuadrantSwitches.Main
import QuadrantSwitches.Path
import QuadrantSwitches.Plane
import QuadrantSwitches.Statement
import QuadrantSwitches.Turns
import SevenApart.Cert
import SevenApart.CertData
import SevenApart.Chain
import SevenApart.Examples
import SevenApart.Forced
import SevenApart.Four
import SevenApart.Linked
import SevenApart.Main
import SevenApart.Pairs
import SevenApart.Random
import SevenApart.Residual
import SevenApart.Search
import SevenApart.Six
import SevenApart.SixA
import SevenApart.SixB
import SevenApart.Small
import SevenApart.Split
import SevenApart.Statement
import SevenApart.Table
import NineRequired.Arc
import NineRequired.Average
import NineRequired.Checker
import NineRequired.Conf
import NineRequired.Count
import NineRequired.Examples
import NineRequired.FourPairs
import NineRequired.General
import NineRequired.Grid
import NineRequired.Main
import NineRequired.Planar
import NineRequired.Rows
import NineRequired.Search
import NineRequired.Select
import NineRequired.Shape
import NineRequired.SignCheck
import NineRequired.SignComplete
import NineRequired.SignComplete2
import NineRequired.SignSound
import NineRequired.SignTables
import NineRequired.Statement
import NineRequired.Tables
import ThreeExtraEnds.Avoid
import ThreeExtraEnds.Choice
import ThreeExtraEnds.Core
import ThreeExtraEnds.Examples
import ThreeExtraEnds.Five
import ThreeExtraEnds.Fives
import ThreeExtraEnds.Fives2
import ThreeExtraEnds.Fives3
import ThreeExtraEnds.Graph
import ThreeExtraEnds.Lists
import ThreeExtraEnds.Loose
import ThreeExtraEnds.Main
import ThreeExtraEnds.Narrow
import ThreeExtraEnds.OneRay
import ThreeExtraEnds.Pentagon
import ThreeExtraEnds.Reduce
import ThreeExtraEnds.RowA
import ThreeExtraEnds.RowACheck1
import ThreeExtraEnds.RowAData
import ThreeExtraEnds.RowB
import ThreeExtraEnds.RowBCheck1
import ThreeExtraEnds.RowBCheck2
import ThreeExtraEnds.RowBCheck3
import ThreeExtraEnds.RowBCheck4
import ThreeExtraEnds.RowBCheck5
import ThreeExtraEnds.RowBCheck6
import ThreeExtraEnds.RowBData
import ThreeExtraEnds.RowC
import ThreeExtraEnds.RowCCheck1
import ThreeExtraEnds.RowCData
import ThreeExtraEnds.RowD
import ThreeExtraEnds.RowDCheck1
import ThreeExtraEnds.RowDData
import ThreeExtraEnds.RowE0
import ThreeExtraEnds.RowE0Check1
import ThreeExtraEnds.RowE0Data
import ThreeExtraEnds.RowE1
import ThreeExtraEnds.RowE1Check1
import ThreeExtraEnds.RowE1Data
import ThreeExtraEnds.RowE2
import ThreeExtraEnds.RowE2Check1
import ThreeExtraEnds.RowE2Data
import ThreeExtraEnds.RowF
import ThreeExtraEnds.RowFCheck1
import ThreeExtraEnds.RowFData
import ThreeExtraEnds.RowG0
import ThreeExtraEnds.RowG0Check1
import ThreeExtraEnds.RowG0Check2
import ThreeExtraEnds.RowG0Check3
import ThreeExtraEnds.RowG0Data
import ThreeExtraEnds.RowG1
import ThreeExtraEnds.RowG1Check1
import ThreeExtraEnds.RowG1Check2
import ThreeExtraEnds.RowG1Check3
import ThreeExtraEnds.RowG1Check4
import ThreeExtraEnds.RowG1Data
import ThreeExtraEnds.RowG2
import ThreeExtraEnds.RowG2Check1
import ThreeExtraEnds.RowG2Check2
import ThreeExtraEnds.RowG2Check3
import ThreeExtraEnds.RowG2Check4
import ThreeExtraEnds.RowG2Check5
import ThreeExtraEnds.RowG2Check6
import ThreeExtraEnds.RowG2Data
import ThreeExtraEnds.RowH
import ThreeExtraEnds.RowHCheck1
import ThreeExtraEnds.RowHData
import ThreeExtraEnds.RowK
import ThreeExtraEnds.RowKCheck1
import ThreeExtraEnds.RowKData
import ThreeExtraEnds.RowT
import ThreeExtraEnds.RowTCheck1
import ThreeExtraEnds.RowTData
import ThreeExtraEnds.RowUse
import ThreeExtraEnds.Rows
import ThreeExtraEnds.Same
import ThreeExtraEnds.Statement
import ThreeExtraEnds.Tight
import ThreeExtraEnds.TightA
import ThreeExtraEnds.TightB
import ThreeExtraEnds.TightBase
import ThreeExtraEnds.TightC
import OddCycleMean.Approx
import OddCycleMean.Basis
import OddCycleMean.Cert
import OddCycleMean.Check
import OddCycleMean.Data
import OddCycleMean.Edges
import OddCycleMean.Eval
import OddCycleMean.Examples
import OddCycleMean.Grid
import OddCycleMean.Main
import OddCycleMean.Small
import OddCycleMean.Sphere
import OddCycleMean.Statement
import EqualProducts.Check
import EqualProducts.Colour
import EqualProducts.Core
import EqualProducts.Corollaries
import EqualProducts.Examples
import EqualProducts.Facts
import EqualProducts.Finite
import EqualProducts.Geometry
import EqualProducts.Grid
import EqualProducts.Main
import EqualProducts.Meets
import EqualProducts.Minimal
import EqualProducts.Search
import EqualProducts.Sound
import EqualProducts.Statement
import EqualProducts.Symm
import EqualProducts.Tables
import EqualProducts.TwoEleven
import EqualProducts.Vec
import ThreeOnAPlane.Certs
import ThreeOnAPlane.Classify
import ThreeOnAPlane.Cores
import ThreeOnAPlane.Cosine
import ThreeOnAPlane.ExampleB
import ThreeOnAPlane.Examples
import ThreeOnAPlane.Integer
import ThreeOnAPlane.Main
import ThreeOnAPlane.Merge
import ThreeOnAPlane.Rigid
import ThreeOnAPlane.Statement
import ThreeOnAPlane.Table
import SixCycles.Box
import SixCycles.BoxA
import SixCycles.BoxB
import SixCycles.BoxC
import SixCycles.BoxCells
import SixCycles.BoxD
import SixCycles.BoxRun
import SixCycles.BoxSound
import SixCycles.Classify
import SixCycles.Costs
import SixCycles.Data
import SixCycles.Degrees
import SixCycles.Examples
import SixCycles.Four
import SixCycles.General
import SixCycles.Hexagon
import SixCycles.Local
import SixCycles.Loose
import SixCycles.Main
import SixCycles.Odd4
import SixCycles.Pentagon
import SixCycles.Rule
import SixCycles.Shadow
import SixCycles.Statement
import SixCycles.Table
import SixCycles.Turn
import TwelveInterior.Arrange
import TwelveInterior.Certificates
import TwelveInterior.Chain
import TwelveInterior.Clauses
import TwelveInterior.Consequences
import TwelveInterior.Criterion
import TwelveInterior.Examples
import TwelveInterior.Facts
import TwelveInterior.Main
import TwelveInterior.Rup
import TwelveInterior.Search1334
import TwelveInterior.Search2225
import TwelveInterior.Search2234
import TwelveInterior.Search2333
import TwelveInterior.Search2333a
import TwelveInterior.Search2333b
import TwelveInterior.SearchSmall
import TwelveInterior.Solve
import TwelveInterior.Sound
import TwelveInterior.Statement
import HighMultiplicity.Branch
import HighMultiplicity.Candidates
import HighMultiplicity.Check
import HighMultiplicity.Circle
import HighMultiplicity.Examples
import HighMultiplicity.Forks
import HighMultiplicity.Joint
import HighMultiplicity.Last
import HighMultiplicity.Main
import HighMultiplicity.Mates
import HighMultiplicity.Numbers
import HighMultiplicity.Paid
import HighMultiplicity.Paths
import HighMultiplicity.Raw
import HighMultiplicity.Rows
import HighMultiplicity.Sat
import HighMultiplicity.Statement
import HighMultiplicity.Table
import HighMultiplicity.Transfer
import TwoZeros.Examples
import TwoZeros.Lower
import TwoZeros.Main
import TwoZeros.Statement
import TwoZeros.TwentyRays
import TwoZeros.Unique
import LocalAngles.Attach
import LocalAngles.Cycle
import LocalAngles.Edge
import LocalAngles.Examples
import LocalAngles.Field
import LocalAngles.Hidden
import LocalAngles.Local
import LocalAngles.Main
import LocalAngles.Pentagon
import LocalAngles.Roots
import LocalAngles.Rot
import LocalAngles.Statement
import LocalAngles.Vec
import OddHoles.Average
import OddHoles.Cost
import OddHoles.Count
import OddHoles.Examples
import OddHoles.Few
import OddHoles.Kempe
import OddHoles.Levy
import OddHoles.Local
import OddHoles.Main
import OddHoles.Rays
import OddHoles.Statement
import OddHoles.Weights
import TangentTurns.Bridge
import TangentTurns.Checker
import TangentTurns.Costs
import TangentTurns.Count
import TangentTurns.Examples
import TangentTurns.Giant
import TangentTurns.Local
import TangentTurns.Main
import TangentTurns.Matrix
import TangentTurns.Poly
import TangentTurns.Prog
import TangentTurns.Run1
import TangentTurns.Run10
import TangentTurns.Run11
import TangentTurns.Run12
import TangentTurns.Run2
import TangentTurns.Run3
import TangentTurns.Run4
import TangentTurns.Run5
import TangentTurns.Run6
import TangentTurns.Run7
import TangentTurns.Run8
import TangentTurns.Run9
import TangentTurns.Runs
import TangentTurns.Sound
import TangentTurns.Statement
import TangentTurns.Table
import TangentTurns.TanTab
import TangentTurns.TanTables
import TangentTurns.Tangent
import TangentTurns.Tasks
import TangentTurns.Total
import TangentTurns.Turn
import OneCut.Examples
import OneCut.Graph
import OneCut.Main
import OneCut.Rotate
import OneCut.Sides
import OneCut.Small
import OneCut.Statement
import ForcedOne.Avoid
import ForcedOne.Closers
import ForcedOne.Closing
import ForcedOne.Degree
import ForcedOne.Examples
import ForcedOne.Extend
import ForcedOne.Main
import ForcedOne.Pairs
import ForcedOne.PairsCheck1
import ForcedOne.PairsCheck2
import ForcedOne.PairsCheck3
import ForcedOne.PairsCheck4
import ForcedOne.PairsCheck5
import ForcedOne.PairsCheck6
import ForcedOne.PairsCheck7
import ForcedOne.PairsCheck8
import ForcedOne.PairsData
import ForcedOne.PairsMain
import ForcedOne.Planar
import ForcedOne.Prescribe
import ForcedOne.Seventeen
import ForcedOne.Statement
import ForcedOne.Vectors
import EighteenActive.Average
import EighteenActive.Cert
import EighteenActive.Examples
import EighteenActive.Extension
import EighteenActive.Graphs
import EighteenActive.Main
import EighteenActive.MainFew
import EighteenActive.Nine
import EighteenActive.Nonflat
import EighteenActive.OneMore
import EighteenActive.Statement
import EighteenActive.Witness
import FiveLoose.Binary
import FiveLoose.Build
import FiveLoose.Chain
import FiveLoose.Cond
import FiveLoose.Examples
import FiveLoose.Five1
import FiveLoose.Five2
import FiveLoose.Five3
import FiveLoose.Four1
import FiveLoose.Groups
import FiveLoose.Hand
import FiveLoose.Labels
import FiveLoose.Main
import FiveLoose.Partner
import FiveLoose.Reduce
import FiveLoose.Refute
import FiveLoose.Search
import FiveLoose.Statement
import FiveLoose.Struct
import FiveLoose.Tree1
import TurnsHarmonic.Angles
import TurnsHarmonic.Bridge
import TurnsHarmonic.Checker
import TurnsHarmonic.Costs
import TurnsHarmonic.Count
import TurnsHarmonic.Energy
import TurnsHarmonic.Estimates
import TurnsHarmonic.Examples
import TurnsHarmonic.Harmonic
import TurnsHarmonic.Joint
import TurnsHarmonic.Local
import TurnsHarmonic.Main
import TurnsHarmonic.Pack
import TurnsHarmonic.Prog
import TurnsHarmonic.Round
import TurnsHarmonic.Rules
import TurnsHarmonic.RunC1
import TurnsHarmonic.RunC2
import TurnsHarmonic.RunC3
import TurnsHarmonic.RunC4
import TurnsHarmonic.RunP
import TurnsHarmonic.Select
import TurnsHarmonic.Small
import TurnsHarmonic.Sound
import TurnsHarmonic.Statement
import TurnsHarmonic.TabData
import TurnsHarmonic.Tables
import TurnsHarmonic.Tasks
import TurnsHarmonic.Total
import TurnsHarmonic.Wide
import SinksCandidates.Angle
import SinksCandidates.Data
import SinksCandidates.Examples
import SinksCandidates.General
import SinksCandidates.Main
import SinksCandidates.Mirror
import SinksCandidates.Moore
import SinksCandidates.Odd
import SinksCandidates.Save
import SinksCandidates.Sink
import SinksCandidates.Statement
import SinksCandidates.Sums
import SinksCandidates.Table
import OneGenerator.Colouring
import OneGenerator.Examples
import OneGenerator.Fields
import OneGenerator.Main
import OneGenerator.Statement
import OneGenerator.Sufficient
import OneGenerator.Trinomial
import CriticalFields.Degrees
import CriticalFields.Examples
import CriticalFields.Graphs
import CriticalFields.Install
import CriticalFields.Leaf
import CriticalFields.Main
import CriticalFields.Motion
import CriticalFields.MotionMain
import CriticalFields.Six
import CriticalFields.Statement
import CriticalFields.Turn
import CosineField.Controls
import CosineField.Core
import CosineField.Degree
import CosineField.Examples
import CosineField.Frames
import CosineField.General
import CosineField.Main
import CosineField.Statement
import CosineField.Units
import ReflectedRepairs.Azimuth
import ReflectedRepairs.Bad
import ReflectedRepairs.Centre
import ReflectedRepairs.CheckB
import ReflectedRepairs.CheckC
import ReflectedRepairs.Count
import ReflectedRepairs.Cover
import ReflectedRepairs.Data
import ReflectedRepairs.Data2
import ReflectedRepairs.Data3
import ReflectedRepairs.Estimates
import ReflectedRepairs.Examples
import ReflectedRepairs.Interp
import ReflectedRepairs.Main
import ReflectedRepairs.Pack
import ReflectedRepairs.Pay
import ReflectedRepairs.Reflect
import ReflectedRepairs.Replace
import ReflectedRepairs.Statement
import ReflectedRepairs.Table
import ReflectedRepairs.Tables
import SharedOnce.Cand
import SharedOnce.Colour
import SharedOnce.Core
import SharedOnce.Count
import SharedOnce.Examples
import SharedOnce.Main
import SharedOnce.Mean
import SharedOnce.Paths
import SharedOnce.Statement
import SharedOnce.Ten
import SharedOnce.Types
import SharedOnce.Win
import PromotedCentres.Angular
import PromotedCentres.AngularOne
import PromotedCentres.Arch
import PromotedCentres.Check
import PromotedCentres.Chunk
import PromotedCentres.Cos
import PromotedCentres.Cost
import PromotedCentres.Examples
import PromotedCentres.Gain
import PromotedCentres.General
import PromotedCentres.Main
import PromotedCentres.Net
import PromotedCentres.Net1536
import PromotedCentres.Net256
import PromotedCentres.Net768
import PromotedCentres.Net96
import PromotedCentres.One
import PromotedCentres.Pair768
import PromotedCentres.Pole
import PromotedCentres.Row
import PromotedCentres.Rows256
import PromotedCentres.Rows256a
import PromotedCentres.Rows256b
import PromotedCentres.Rows256c
import PromotedCentres.Rows256d
import PromotedCentres.Rows256e
import PromotedCentres.Rows96
import PromotedCentres.Select
import PromotedCentres.SingleC
import PromotedCentres.SingleL
import PromotedCentres.SingleW
import PromotedCentres.Statement
import PromotedCentres.Table
import PromotedCentres.Three
import PromotedCentres.Total
import TwoExtraEnds.Cover
import TwoExtraEnds.Examples
import TwoExtraEnds.Factor
import TwoExtraEnds.Fill
import TwoExtraEnds.Hits
import TwoExtraEnds.Inside
import TwoExtraEnds.Main
import TwoExtraEnds.Outside
import TwoExtraEnds.Statement
import TwoExtraEnds.Strict
import OddCycles.Area
import OddCycles.Branch
import OddCycles.Cases
import OddCycles.Count
import OddCycles.Data
import OddCycles.Examples
import OddCycles.Graph
import OddCycles.Local
import OddCycles.Main
import OddCycles.Mean
import OddCycles.Ring
import OddCycles.Rings
import OddCycles.Statement
import TwoAverages.Charge
import TwoAverages.Count
import TwoAverages.Data
import TwoAverages.Examples
import TwoAverages.Gaps
import TwoAverages.Height
import TwoAverages.Local
import TwoAverages.Main
import TwoAverages.Represent
import TwoAverages.Shape
import TwoAverages.Statement
import TwoAverages.Table
import FourStarts.Charge
import FourStarts.Check
import FourStarts.Count
import FourStarts.Data
import FourStarts.Examples
import FourStarts.Facts
import FourStarts.Graph
import FourStarts.ListsA
import FourStarts.ListsB
import FourStarts.ListsC
import FourStarts.ListsC0
import FourStarts.ListsC1
import FourStarts.ListsC2
import FourStarts.ListsC3
import FourStarts.ListsD
import FourStarts.ListsD0
import FourStarts.ListsD1
import FourStarts.ListsD2
import FourStarts.ListsE
import FourStarts.ListsE0
import FourStarts.ListsE1
import FourStarts.ListsE2
import FourStarts.Main
import FourStarts.Sound
import FourStarts.Statement
import FourStarts.Steps
import FourStarts.Table
import AtMost36.Cap
import AtMost36.Check38a
import AtMost36.Check38b
import AtMost36.Check38c
import AtMost36.Classify
import AtMost36.Copy
import AtMost36.Data38
import AtMost36.Ends
import AtMost36.ExampleData
import AtMost36.Examples
import AtMost36.Lines38
import AtMost36.Main
import AtMost36.Rules
import AtMost36.Search
import AtMost36.Seven
import AtMost36.Statement
import AtMost36.Table
import TwoWinners.Angular
import TwoWinners.Cert
import TwoWinners.ConeUpper
import TwoWinners.Corner
import TwoWinners.Count
import TwoWinners.Examples
import TwoWinners.Final
import TwoWinners.Forms
import TwoWinners.Gap
import TwoWinners.Lost
import TwoWinners.Main
import TwoWinners.Poly
import TwoWinners.Select
import TwoWinners.Sharp
import TwoWinners.SharpEnd
import TwoWinners.Split
import TwoWinners.Statement
import TwoWinners.Tetra
import OneException.Count
import OneException.Equality
import OneException.Examples
import OneException.Lists
import OneException.Main
import OneException.Matching
import OneException.Omit
import OneException.Repair
import OneException.Statement
import ThreeBowTies.Arith
import ThreeBowTies.Blocks
import ThreeBowTies.Boxes
import ThreeBowTies.Costs
import ThreeBowTies.Cycle
import ThreeBowTies.Ends
import ThreeBowTies.Examples
import ThreeBowTies.Family
import ThreeBowTies.First
import ThreeBowTies.Gains
import ThreeBowTies.Graphs
import ThreeBowTies.Last
import ThreeBowTies.LastCases
import ThreeBowTies.Main
import ThreeBowTies.Numbers
import ThreeBowTies.Pay
import ThreeBowTies.Profiles
import ThreeBowTies.Rows
import ThreeBowTies.Statement
import ThreeBowTies.Total
import ThreeBowTies.Triangles
import FiveUntouched.Board
import FiveUntouched.Box
import FiveUntouched.BoxB
import FiveUntouched.Cert0
import FiveUntouched.Cert0H
import FiveUntouched.Cert0H_0
import FiveUntouched.Cert0_0
import FiveUntouched.Cert0_1
import FiveUntouched.Cert0_10
import FiveUntouched.Cert0_11
import FiveUntouched.Cert0_12
import FiveUntouched.Cert0_2
import FiveUntouched.Cert0_3
import FiveUntouched.Cert0_4
import FiveUntouched.Cert0_5
import FiveUntouched.Cert0_6
import FiveUntouched.Cert0_7
import FiveUntouched.Cert0_8
import FiveUntouched.Cert0_9
import FiveUntouched.Cert1
import FiveUntouched.Cert1H
import FiveUntouched.Cert1H_0
import FiveUntouched.Cert1_0
import FiveUntouched.Cert1_1
import FiveUntouched.Cert1_10
import FiveUntouched.Cert1_11
import FiveUntouched.Cert1_12
import FiveUntouched.Cert1_2
import FiveUntouched.Cert1_3
import FiveUntouched.Cert1_4
import FiveUntouched.Cert1_5
import FiveUntouched.Cert1_6
import FiveUntouched.Cert1_7
import FiveUntouched.Cert1_8
import FiveUntouched.Cert1_9
import FiveUntouched.Cert2
import FiveUntouched.Cert2H
import FiveUntouched.Cert2H_0
import FiveUntouched.Cert2_0
import FiveUntouched.Cert2_1
import FiveUntouched.Cert2_10
import FiveUntouched.Cert2_11
import FiveUntouched.Cert2_12
import FiveUntouched.Cert2_13
import FiveUntouched.Cert2_14
import FiveUntouched.Cert2_15
import FiveUntouched.Cert2_16
import FiveUntouched.Cert2_17
import FiveUntouched.Cert2_18
import FiveUntouched.Cert2_19
import FiveUntouched.Cert2_2
import FiveUntouched.Cert2_20
import FiveUntouched.Cert2_21
import FiveUntouched.Cert2_22
import FiveUntouched.Cert2_23
import FiveUntouched.Cert2_24
import FiveUntouched.Cert2_25
import FiveUntouched.Cert2_3
import FiveUntouched.Cert2_4
import FiveUntouched.Cert2_5
import FiveUntouched.Cert2_6
import FiveUntouched.Cert2_7
import FiveUntouched.Cert2_8
import FiveUntouched.Cert2_9
import FiveUntouched.Cert3
import FiveUntouched.Cert3H
import FiveUntouched.Cert3H_0
import FiveUntouched.Cert3H_1
import FiveUntouched.Cert3H_2
import FiveUntouched.Cert3H_3
import FiveUntouched.Cert3H_4
import FiveUntouched.Cert3H_5
import FiveUntouched.Cert3H_6
import FiveUntouched.Cert3H_7
import FiveUntouched.Cert3H_8
import FiveUntouched.Cert3_0
import FiveUntouched.Cert3_1
import FiveUntouched.Cert3_10
import FiveUntouched.Cert3_11
import FiveUntouched.Cert3_2
import FiveUntouched.Cert3_3
import FiveUntouched.Cert3_4
import FiveUntouched.Cert3_5
import FiveUntouched.Cert3_6
import FiveUntouched.Cert3_7
import FiveUntouched.Cert3_8
import FiveUntouched.Cert3_9
import FiveUntouched.Cert4
import FiveUntouched.Cert4H
import FiveUntouched.Cert4H_0
import FiveUntouched.Cert4_0
import FiveUntouched.Cert4_1
import FiveUntouched.Cert4_2
import FiveUntouched.Cert4_3
import FiveUntouched.Cert4_4
import FiveUntouched.Cert4_5
import FiveUntouched.Chain
import FiveUntouched.Check
import FiveUntouched.Choose
import FiveUntouched.Complete
import FiveUntouched.Core
import FiveUntouched.Count
import FiveUntouched.Examples
import FiveUntouched.Extra
import FiveUntouched.Flat
import FiveUntouched.Info
import FiveUntouched.LeafB
import FiveUntouched.Main
import FiveUntouched.Metric
import FiveUntouched.Numbers
import FiveUntouched.Orbit
import FiveUntouched.ProofA
import FiveUntouched.ProofB
import FiveUntouched.Reduce
import FiveUntouched.Reduce1
import FiveUntouched.Statement
import FiveUntouched.Sweep
import FiveUntouched.TwoShared
import FiveUntouched.Values
import FiveUntouched.Words0
import FiveUntouched.Words1
import FiveUntouched.Words2
import FiveUntouched.Words3
import FiveUntouched.Words4
import RigidCorner.Boxes
import RigidCorner.Cost
import RigidCorner.Enclose
import RigidCorner.Examples
import RigidCorner.Exists
import RigidCorner.Labels
import RigidCorner.Main
import RigidCorner.Normal
import RigidCorner.Numbers
import RigidCorner.Statement
import RigidCorner.Table
import TenRequired.Angles
import TenRequired.Check
import TenRequired.Contact
import TenRequired.Count
import TenRequired.Data
import TenRequired.Examples
import TenRequired.Gap
import TenRequired.Harmonic
import TenRequired.Kernel
import TenRequired.Main
import TenRequired.Marks
import TenRequired.Mesh
import TenRequired.Pairs
import TenRequired.Plug
import TenRequired.Quarter
import TenRequired.Select
import TenRequired.Statement
import CentreDegrees.Bounds
import CentreDegrees.Count
import CentreDegrees.Data
import CentreDegrees.Ends
import CentreDegrees.Examples
import CentreDegrees.First
import CentreDegrees.Lines
import CentreDegrees.Main
import CentreDegrees.Plan
import CentreDegrees.Price
import CentreDegrees.Quarter
import CentreDegrees.Rules
import CentreDegrees.Second
import CentreDegrees.SingleNum
import CentreDegrees.Slack
import CentreDegrees.Statement
import CentreDegrees.Two
import OverlapIslands.Area
import OverlapIslands.Cert10
import OverlapIslands.Cert11
import OverlapIslands.Cert12
import OverlapIslands.Cert13
import OverlapIslands.Energy
import OverlapIslands.Examples
import OverlapIslands.Helpers
import OverlapIslands.Legendre
import OverlapIslands.Lens
import OverlapIslands.Main
import OverlapIslands.Moments
import OverlapIslands.Poly
import OverlapIslands.Sectors
import OverlapIslands.Spread
import OverlapIslands.Statement
import Turns.Examples
import Turns.Main
import Turns.Matrix
import Turns.Rays
import Turns.Scalar
import Turns.Sharp
import Turns.Statement
import Turns.Sum
import SharedDegree.Examples
import SharedDegree.Fit
import SharedDegree.FiveFive
import SharedDegree.General
import SharedDegree.Main
import SharedDegree.Matching
import SharedDegree.Parts
import SharedDegree.Reduction
import SharedDegree.Statement
import SevenCaps.Cells
import SevenCaps.Chart
import SevenCaps.Checker
import SevenCaps.Chord
import SevenCaps.Config
import SevenCaps.Core
import SevenCaps.Examples
import SevenCaps.General
import SevenCaps.Main
import SevenCaps.Rows
import SevenCaps.Slots
import SevenCaps.Statement
import SevenCaps.Transport
import SevenCaps.Vertex
import FiveStarts.Claim
import FiveStarts.Examples
import FiveStarts.Fort
import FiveStarts.Greedy
import FiveStarts.Main
import FiveStarts.Statement
import FiveStarts.Steps
import Islands.Cells
import Islands.Count
import Islands.Examples
import Islands.Local
import Islands.Main
import Islands.Numbers
import Islands.Sharp
import Islands.Slice
import Islands.Statement
import SixStarts.Angles
import SixStarts.Block
import SixStarts.Charge
import SixStarts.Contacts
import SixStarts.Count
import SixStarts.Examples
import SixStarts.Main
import SixStarts.Realify
import SixStarts.Run
import SixStarts.Small
import SixStarts.Statement
import NoFourTies.Certificate
import NoFourTies.Examples
import NoFourTies.Main
import NoFourTies.Sign
import NoFourTies.Statement
import SharedMate.Abstract
import SharedMate.Arc
import SharedMate.Cells
import SharedMate.Certs
import SharedMate.Charge
import SharedMate.Estimate
import SharedMate.Examples
import SharedMate.Finite
import SharedMate.Gaps
import SharedMate.General
import SharedMate.Graph
import SharedMate.Leaf
import SharedMate.Main
import SharedMate.Pattern
import SharedMate.Rows
import SharedMate.Statement
import EndpointCaps.Arcs
import EndpointCaps.Centres
import EndpointCaps.Certificate
import EndpointCaps.Count
import EndpointCaps.Examples
import EndpointCaps.Lines
import EndpointCaps.Main
import EndpointCaps.MainA
import EndpointCaps.Rows
import EndpointCaps.Statement
import EndpointCaps.Three
import EndpointCaps.Unequal
import FrameForest.Average
import FrameForest.Counts
import FrameForest.Eleven
import FrameForest.Examples
import FrameForest.Few
import FrameForest.Forest
import FrameForest.Link
import FrameForest.Main
import FrameForest.Space
import FrameForest.Sparse
import FrameForest.Statement
import FrameForest.Test
import WeightedWinners.Angle
import WeightedWinners.Angular
import WeightedWinners.Check
import WeightedWinners.Count
import WeightedWinners.Data
import WeightedWinners.Examples
import WeightedWinners.Final
import WeightedWinners.General
import WeightedWinners.Graph
import WeightedWinners.Grid
import WeightedWinners.Local
import WeightedWinners.Main
import WeightedWinners.PairGeo
import WeightedWinners.Pairs
import WeightedWinners.Price
import WeightedWinners.Rows
import WeightedWinners.Select
import WeightedWinners.Single
import WeightedWinners.SingleNum
import WeightedWinners.Statement
import WeightedWinners.Sums
import WeightedWinners.Turn
import WeightedWinners.Wave
import SevenStarts.Blocks
import SevenStarts.Charge
import SevenStarts.Closure
import SevenStarts.Examples
import SevenStarts.General
import SevenStarts.Listed
import SevenStarts.Main
import SevenStarts.Statement
import SevenStarts.Table
import SeventeenActive.Examples
import SeventeenActive.Fifteen
import SeventeenActive.Five
import SeventeenActive.Main
import SeventeenActive.Outside
import SeventeenActive.Rigidity
import SeventeenActive.Sixteen
import SeventeenActive.Statement
import SeventeenActive.Table
import SeventeenActive.TableFacts
import SeventeenActive.Tables
import AtMost37.Blocks
import AtMost37.Counting
import AtMost37.Examples
import AtMost37.Linear
import AtMost37.Local
import AtMost37.Main
import AtMost37.RowB
import AtMost37.Rows
import AtMost37.Statement
import FifteenActive.Colouring
import FifteenActive.Contexts
import FifteenActive.Coords
import FifteenActive.Examples
import FifteenActive.Main
import FifteenActive.Price
import FifteenActive.Reduction
import FifteenActive.Rigidity
import FifteenActive.Statement
import JoinedStars.Charge
import JoinedStars.Common
import JoinedStars.Count
import JoinedStars.Examples
import JoinedStars.Heights
import JoinedStars.Leaf
import JoinedStars.Main
import JoinedStars.Rows
import JoinedStars.Saturate
import JoinedStars.Single
import JoinedStars.Statement
import TwoStarsOut.Centres
import TwoStarsOut.Examples
import TwoStarsOut.General
import TwoStarsOut.Joined
import TwoStarsOut.Loss
import TwoStarsOut.Main
import TwoStarsOut.Orbit
import TwoStarsOut.Pattern
import TwoStarsOut.Rows
import TwoStarsOut.Statement
import BowtieWings.Centre
import BowtieWings.Examples
import BowtieWings.Gap
import BowtieWings.General
import BowtieWings.Main
import BowtieWings.Nums
import BowtieWings.Pair
import BowtieWings.Pen
import BowtieWings.Quarter
import BowtieWings.Select
import BowtieWings.Simplex
import BowtieWings.Statement
import TwoStars.Count
import TwoStars.Main
import TwoStars.Numbers
import TwoStars.Stars
import TwoStars.Statement
import FlatFits.Bad
import FlatFits.Check
import FlatFits.CheckLists
import FlatFits.Classify
import FlatFits.Cores
import FlatFits.Eight
import FlatFits.ExampleData
import FlatFits.Examples
import FlatFits.Generic
import FlatFits.Lines
import FlatFits.Lists
import FlatFits.Loose
import FlatFits.Main
import FlatFits.Obstructions
import FlatFits.Placed
import FlatFits.Positions
import FlatFits.Prune
import FlatFits.Runs
import FlatFits.Statement
import FlatFits.System
import FlatFits.Table
import CapCircles.Checker
import CapCircles.Circle
import CapCircles.Cosine
import CapCircles.Cover
import CapCircles.Examples
import CapCircles.GeneralTable
import CapCircles.Main
import CapCircles.Statement
import CapCircles.TouchedTable
import EndPrices.Count
import EndPrices.Examples
import EndPrices.General
import EndPrices.Main
import EndPrices.Price
import EndPrices.Rows
import EndPrices.Statement
import StrictOrder.Cases
import StrictOrder.Checker
import StrictOrder.Eleven
import StrictOrder.Examples
import StrictOrder.Force22
import StrictOrder.General
import StrictOrder.Main
import StrictOrder.One
import StrictOrder.Order
import StrictOrder.Order25
import StrictOrder.Order26
import StrictOrder.Order27
import StrictOrder.Others
import StrictOrder.Plane
import StrictOrder.Statement
import StrictOrder.Touched
import Independent.ArcTools
import Independent.Arcs
import Independent.Azimuth
import Independent.Choice
import Independent.Cylinder
import Independent.Examples
import Independent.General
import Independent.Incidence
import Independent.Loss
import Independent.Main
import Independent.Ring
import Independent.Same
import Independent.Series
import Independent.Sharp
import Independent.Statement
import Independent.Two
import Independent.Value
import Independent.Widths
import TwoChoices.Angles
import TwoChoices.Bases
import TwoChoices.Core
import TwoChoices.Estimate
import TwoChoices.Examples
import TwoChoices.General
import TwoChoices.Main
import TwoChoices.Statement
import TwoChoices.Table
import TwoChoices.Turn
import TwoChoices.TurnCore
import TwoChoices.Walk
import Pentagon.Checker
import Pentagon.CheckerSound
import Pentagon.Examples
import Pentagon.General
import Pentagon.Graphs
import Pentagon.Hull
import Pentagon.Main
import Pentagon.OldCheck
import Pentagon.Overlap
import Pentagon.Ring
import Pentagon.Sign
import Pentagon.Statement
import Pentagon.Tuple
import NoFourfold.Circle
import NoFourfold.Count
import NoFourfold.Examples
import NoFourfold.General
import NoFourfold.Main
import NoFourfold.Numbers
import NoFourfold.Select
import NoFourfold.Statement
import FlatBudget.Budget
import FlatBudget.Control
import FlatBudget.Cover
import FlatBudget.Examples
import FlatBudget.General
import FlatBudget.Main
import FlatBudget.Match
import FlatBudget.Pair
import FlatBudget.Share
import FlatBudget.Stability
import FlatBudget.Statement
import YuOh.Check
import YuOh.Cube
import YuOh.Eleven
import YuOh.ElevenFour
import YuOh.Every
import YuOh.Examples
import YuOh.Further
import YuOh.General
import YuOh.Inner
import YuOh.Main
import YuOh.Moment
import YuOh.Order28
import YuOh.Statement
import Partial.Average
import Partial.Blocked
import Partial.Classes
import Partial.Controls
import Partial.Examples
import Partial.Graph
import Partial.Main
import Partial.Moment
import Partial.Selection
import Partial.Sharper
import Partial.Splitting
import Partial.Statement
import Partial.TenList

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

section
#print axioms Cutting.always_zero
#print axioms Cutting.forced
#print axioms Cutting.always_zero_iff_forced
#print axioms Cutting.three_sets
#print axioms Cutting.isKS_iff_three_sets
#print axioms Cutting.covers_cap
#print axioms Cutting.covers_cap_angle
#print axioms Cutting.price_of_rays
#print axioms Cutting.through_le
#print axioms Cutting.dropped_together
#print axioms Cutting.once_each
#print axioms Cutting.needed_iff_in_all
#print axioms Cutting.needed_iff_one
#print axioms Cutting.spare_pair
#print axioms Cutting.closed_family
#print axioms Cutting.closed_family_count
#print axioms Cutting.leaves_closed
#print axioms Cutting.leaves_count
#print axioms Cutting.needed_base_one
#print axioms Cutting.needed_base
#print axioms Cutting.needed_angle
#print axioms Cutting.needed_angle_private
#print axioms Cutting.needed_loose_base
#print axioms Cutting.Examples.colourable
#print axioms Cutting.Examples.border
#print axioms Cutting.Examples.closed24
#print axioms Cutting.Examples.forced24
#print axioms Cutting.Examples.shared_ray
#print axioms Cutting.Examples.loose36
#print axioms Cutting.Examples.spare_not_together
#print axioms Cutting.General.cut
#print axioms Cutting.General.local_iff
#print axioms Cutting.General.one_set
#print axioms Cutting.General.closed
#print axioms Cutting.General.needed_edge
#print axioms Cutting.General.cover_weights
#print axioms Cutting.General.cosSq_add
#print axioms Cutting.General.cover_space
#print axioms Cutting.General.basePrice_three
#print axioms Cutting.General.closed_family_three
#print axioms Cutting.General.outside_one
#print axioms Cutting.General.needed_base_three
end

section
open PatternRule
#print axioms core
#print axioms pattern_rule_measure
#print axioms pattern_rule_dir
#print axioms pattern_rule_graph
#print axioms pattern_rule
#print axioms excluded
#print axioms more_right_angles
#print axioms J_range
#print axioms certificate
#print axioms three_areas
#print axioms no_rays
#print axioms eleven_bases
#print axioms twelve_bases
#print axioms rays_29
#print axioms needs_seven
#print axioms covers_of_check
#print axioms f27_8
#print axioms f27_16
#print axioms f26_1
#print axioms e29_0
#print axioms pattern_rule_space
#print axioms star_iff
#print axioms mistakes_star
#print axioms greedy_rule
#print axioms excluded_hom
#print axioms Examples.ck_star
#print axioms Examples.gaps_cover
#print axioms Examples.star_needed
#print axioms Examples.right_angles_needed
#print axioms Examples.ck_no_charges
#print axioms Examples.cover_needed
end

section
open OneMistake
#print axioms move_mistake
#print axioms exactly_one
#print axioms mistake_at_iff_needed
#print axioms exists_minimal_family
#print axioms critical_mistake
#print axioms critical_has_mistake
#print axioms ks_move_mistake
#print axioms smallest_has_mistake
#print axioms outside_circle
#print axioms just_outside
#print axioms island_caps
#print axioms island_mirror
#print axioms island_convex
#print axioms island_same
#print axioms islands_touch
#print axioms islands_share_no_arc
#print axioms greedy_free
#print axioms greedy_sum
#print axioms select_and_split
#print axioms coin_star
#print axioms allBlocked_local
#print axioms swap_star
#print axioms failing_add_stuck
#print axioms coin_two_star
#print axioms swap_and_coin_star
#print axioms repair_star
#print axioms chain_star
#print axioms chain_and_coin_star
#print axioms chain_zero
#print axioms chain_succ
#print axioms chain_one_of_repairable
#print axioms repair_iff_chain
#print axioms repair_and_coin
#print axioms ks_star
#print axioms least_exchange
#print axioms free_count
#print axioms just_outside_general
#print axioms component_eq_cell
#print axioms cell_convex
#print axioms cell_union_neg
#print axioms same_caps
#print axioms touch
#print axioms count_star
#print axioms successive_star
#print axioms repair_step
#print axioms OneMistake.Examples.ck_I
#print axioms OneMistake.Examples.ck_J
#print axioms OneMistake.Examples.ck_chain_alone_fails
#print axioms OneMistake.Examples.ck_single
#print axioms OneMistake.Examples.ck_touching_point
#print axioms OneMistake.Examples.critical_two_mistakes
#print axioms OneMistake.Examples.k4_swap_false
end

section
open ThreeLoose ThreeLoose.Examples
#print axioms score_lemma
#print axioms special_ray
#print axioms score_lemma_space
#print axioms one_scores_a_third
#print axioms no_low_ring
#print axioms low_of_degree
#print axioms no_ring_of_degree_three
#print axioms extra_pairs
#print axioms fourteen
#print axioms bowtie_centre
#print axioms at_most_43
#print axioms between_14_and_43
#print axioms price_le
#print axioms seven_bases
#print axioms forces_of_isKS
#print axioms at_most_T_sub_seven
#print axioms score_general
#print axioms extend
#print axioms TriangleRules.Critical.no_piece
#print axioms TriangleRules.Critical.chosen
#print axioms low_count
#print axioms pieces_of_count
#print axioms between_le
#print axioms weighted_blocked
#print axioms nine_of_balanced
#print axioms extra_count_shared
#print axioms extra_ge_pieces
#print axioms between_15_and_43
#print axioms extra_le_pieces
#print axioms bases_of_price
#print axioms few_common
#print axioms one_needs
#print axioms score_sharp
#print axioms special_needed
#print axioms one_pair_needed
#print axioms eight_bases_stopped
#print axioms score36
#print axioms degree_three_needs_space
#print axioms critical8
#print axioms critical_needed
#print axioms uncolourable_needed
#print axioms price_at_most_30
end

section
#print axioms FourGraphs.no_embedding0
#print axioms FourGraphs.no_embedding1
#print axioms FourGraphs.no_embedding2
#print axioms FourGraphs.no_embedding3
#print axioms FourGraphs.no_solution0
#print axioms FourGraphs.no_solution1
#print axioms FourGraphs.no_solution2
#print axioms FourGraphs.no_solution3
#print axioms FourGraphs.last_not_orth0
#print axioms FourGraphs.last_not_orth1
#print axioms FourGraphs.last_not_orth2
#print axioms FourGraphs.last_not_orth3
#print axioms FourGraphs.no_copy0
#print axioms FourGraphs.no_copy1
#print axioms FourGraphs.no_copy2
#print axioms FourGraphs.no_copy3
#print axioms FourGraphs.Examples.open_embeds0
#print axioms FourGraphs.Examples.open_embeds1
#print axioms FourGraphs.Examples.open_embeds2
#print axioms FourGraphs.Examples.open_embeds3
#print axioms FourGraphs.Examples.needs_different0
#print axioms FourGraphs.Examples.needs_different1
#print axioms FourGraphs.Examples.needs_different2
#print axioms FourGraphs.Examples.needs_different3
#print axioms FourGraphs.Examples.count0
#print axioms FourGraphs.Examples.count1
#print axioms FourGraphs.Examples.count2
#print axioms FourGraphs.Examples.count3
#print axioms FourGraphs.to_coords
#print axioms FourGraphs.reference
#print axioms FourGraphs.satellite
#print axioms FourGraphs.pole_base
#print axioms FourGraphs.On.cross
#print axioms FourGraphs.On.lin
#print axioms FourGraphs.On.last
end

#print axioms TakeOver.procedure
#print axioms TakeOver.procedure_step
#print axioms TakeOver.take_over_order
#print axioms TakeOver.private_iff
#print axioms TakeOver.counts_iff
#print axioms TakeOver.take_over_point
#print axioms TakeOver.ties_null
#print axioms TakeOver.procedure_ae
#print axioms TakeOver.take_over_ae
#print axioms TakeOver.groups_cover
#print axioms TakeOver.theorem_A
#print axioms TakeOver.theorem_B
#print axioms TakeOver.ks_take_over
#print axioms TakeOver.ks_theorem_A
#print axioms TakeOver.ks_theorem_B
#print axioms TakeOver.levels_valid
#print axioms TakeOver.half_valid
#print axioms TakeOver.half_cost
#print axioms TakeOver.two_sided
#print axioms TakeOver.three_numbers
#print axioms TakeOver.value_lt_one
#print axioms TakeOver.cost_ge_one
#print axioms TakeOver.half_excludes
#print axioms TakeOver.event_le
#print axioms TakeOver.table_sum
#print axioms TakeOver.ks_table_sum
#print axioms TakeOver.table_gap
#print axioms TakeOver.numbers_exist
#print axioms TakeOver.many_mistakes
#print axioms TakeOver.levels_value
#print axioms TakeOver.lp_value_ge_one
#print axioms TakeOver.sum_least_ge
#print axioms TakeOver.Examples.ck_theorem_A
#print axioms TakeOver.Examples.ck_table_sum
#print axioms TakeOver.Examples.uncolourable_needed
#print axioms TakeOver.Examples.mates_needed
#print axioms TakeOver.Examples.ties_matter
#print axioms TakeOver.Examples.volume_needed
#print axioms TakeOver.Examples.half_needed

#print axioms Polygon.polygon_le
#print axioms Polygon.isTable
#print axioms Polygon.two
#print axioms Polygon.bisectors
#print axioms Polygon.number
#print axioms Polygon.two_lt
#print axioms Polygon.table_two
#print axioms Polygon.isTable_two
#print axioms Polygon.eleven_bases
#print axioms Polygon.sharp

section
open CapRule
#print axioms rule_inside_measure
#print axioms rule_inside
#print axioms cap_share
#print axioms cap_rule_measure
#print axioms cap_rule
#print axioms cap_rule_all
#print axioms ks_cap_rule
#print axioms cap_charges
#print axioms numbers_lean
#print axioms numbers_half
#print axioms numbers_exact
#print axioms no_rays_of
#print axioms no_rays_quarter
#print axioms no_rays_half
#print axioms no_rays_exact
#print axioms candidate25_quarter
#print axioms order25
#print axioms take_over_inside
#print axioms take_over_cap
#print axioms cap_take_over
#print axioms cap_take_over_all
#print axioms ks_cap_take_over
#print axioms sh_tri_le
#print axioms lens
#print axioms q_convex
#print axioms one_exact
#print axioms bisector
#print axioms k_exact
#print axioms kx_eq
#print axioms kx_bounds
#print axioms Examples.ck_cap
#print axioms Examples.ck_charges_cost
#print axioms Examples.ck_cheap
#print axioms Examples.contains_needed
#print axioms Examples.share_sharp
#print axioms Examples.uncolourable_needed
end

#print axioms Mates.theoremC
#print axioms Mates.mates_le
#print axioms Mates.countTheorem
#print axioms Mates.extra_ge
#print axioms Mates.twentyNine
#print axioms Mates.twentyNineSmallest
#print axioms Mates.sh_tri_eq
#print axioms Mates.polygon_eq
#print axioms Mates.f_convex
#print axioms Mates.q_le_Qstar
#print axioms Mates.Qstar_eq
#print axioms Mates.Qstar_even
#print axioms Mates.Qstar_ge
#print axioms Mates.more_shapes
#print axioms Mates.eleven
#print axioms Mates.table_two
#print axioms Mates.d_one'
#print axioms Mates.uncolourable_needed

#print axioms Interval.row
#print axioms Interval.edge
#print axioms Interval.pathUnit
#print axioms Interval.path
#print axioms Interval.pathLe
#print axioms Interval.phi1
#print axioms Interval.phi2
#print axioms Interval.phi3
#print axioms Interval.fiveVectors
#print axioms Interval.fiveGraph
#print axioms Interval.fiveUntouched
#print axioms Interval.residueCount
#print axioms Interval.halvesSound
#print axioms Interval.ninth_sharp
#print axioms Interval.fifth_sharp
#print axioms Interval.three_needs_more
#print axioms Interval.ck_passes
#print axioms Interval.Crit.no0
#print axioms Interval.Crit.no216

#print axioms Linear.ring5
#print axioms Linear.linearSound
#print axioms Linear.linearSoundEmb
#print axioms Linear.ck_passes
#print axioms Linear.Eleven0.no0
#print axioms Linear.Least0.no0

#print axioms SharedWinner.selection_point
#print axioms SharedWinner.selectionTheorem
#print axioms SharedWinner.good_three
#print axioms SharedWinner.loss_three
#print axioms SharedWinner.loss_le
#print axioms SharedWinner.shareTheorem
#print axioms SharedWinner.count_graph
#print axioms SharedWinner.countTheorem
#print axioms SharedWinner.thirtyTwo
#print axioms SharedWinner.thirtyTwoPieces
#print axioms SharedWinner.thirtyTwoSmallest
#print axioms SharedWinner.twelve
#print axioms SharedWinner.accountingTheorem
#print axioms SharedWinner.accounting_sharp
#print axioms SharedWinner.exists_flat
#print axioms SharedWinner.uncolourable_needed
#print axioms SharedWinner.shared_one
#print axioms SharedWinner.shared_two
#print axioms SharedWinner.shared_four
#print axioms SharedWinner.private_two

#print axioms TwoChoices.oddWalk
#print axioms TwoChoices.oddWalk_turn
#print axioms TwoChoices.two_choices
#print axioms TwoChoices.two_choices_least
#print axioms TwoChoices.two_le_card
#print axioms TwoChoices.two_choices_linear
#print axioms TwoChoices.not_half_row
#print axioms TwoChoices.forced_zero
#print axioms TwoChoices.forced_zero_least
#print axioms TwoChoices.ks_frame_bound
#print axioms TwoChoices.eleven
#print axioms TwoChoices.frameBound_pos
#print axioms TwoChoices.frameBound_le_half
#print axioms TwoChoices.linear
#print axioms TwoChoices.frame_bound
#print axioms TwoChoices.frame_bound_forced
#print axioms TwoChoices.half_le
#print axioms TwoChoices.frame_bound_dim
#print axioms TwoChoices.linear_dim
#print axioms TwoChoices.forced_dim
#print axioms TwoChoices.turn_core
#print axioms TwoChoices.turn_budget_T
#print axioms TwoChoices.turn_budget
#print axioms TwoChoices.turn_budget_all
#print axioms TwoChoices.arrow_increases
#print axioms TwoChoices.paths_finite
#print axioms TwoChoices.paths_one
#print axioms TwoChoices.table_bound
#print axioms TwoChoices.table_bound_T
#print axioms TwoChoices.nine_four
#print axioms TwoChoices.omitted_rays
#print axioms TwoChoices.one_untouched
#print axioms TwoChoices.IsShortest.clause_le_two
#print axioms TwoChoices.complete_or_contradiction
#print axioms TwoChoices.sum_turn_le
#print axioms TwoChoices.Examples.oddWalk_sharp
#print axioms TwoChoices.Examples.even_fails
#print axioms TwoChoices.Examples.ck_frame
#print axioms TwoChoices.Examples.ck_forced
#print axioms TwoChoices.Examples.colourable_fails

#print axioms Pentagon.fourInARow
#print axioms Pentagon.product
#print axioms Pentagon.defectLe
#print axioms Pentagon.defectEq
#print axioms Pentagon.tangentH
#print axioms Pentagon.twoTangents
#print axioms Pentagon.leastSum
#print axioms Pentagon.param
#print axioms Pentagon.tangent
#print axioms Pentagon.tangent2
#print axioms Pentagon.hullTheorem
#print axioms Pentagon.hullFolded
#print axioms Pentagon.hullPoly
#print axioms Pentagon.hullOpen
#print axioms Pentagon.separation
#print axioms Pentagon.overlap
#print axioms Pentagon.strongOverlap
#print axioms Pentagon.strongOverlapAll
#print axioms Pentagon.strongOverlapSharp
#print axioms Pentagon.checkSound
#print axioms Pentagon.not_embeddable
#print axioms Pentagon.angle38_no
#print axioms Pentagon.order28_09_no
#print axioms Pentagon.order28_33_no
#print axioms Pentagon.angle38_not_embeddable
#print axioms Pentagon.order28_09_not_embeddable
#print axioms Pentagon.order28_33_not_embeddable
#print axioms Pentagon.angle38_old
#print axioms Pentagon.order28_09_old
#print axioms Pentagon.order28_33_old
#print axioms Pentagon.folded_eq
#print axioms Pentagon.IsRingK.tup
#print axioms Pentagon.IsRingK.mem_folded
#print axioms Pentagon.strongOverlapK
#print axioms Pentagon.hull_complex
#print axioms Pentagon.sum_le_two
#print axioms Pentagon.dimension_four
#print axioms Pentagon.rings_exist
#print axioms Pentagon.hull_is_stronger
#print axioms Pentagon.overlap_is_new
#print axioms Pentagon.closure_needed
#print axioms Pentagon.refused
#print axioms Pentagon.ck_passes

section
open NoFourfold
#print axioms selection
#print axioms selection_ae
#print axioms bounds
#print axioms F_eq
#print axioms charging
#print axioms star_out
#print axioms private_bound
#print axioms no_fourfold_graph
#print axioms no_fourfold
#print axioms one_star
#print axioms ks_charging
#print axioms Examples.colourable
#print axioms Examples.more_bases
#print axioms Examples.charging36
end

section
open FlatBudget
#print axioms budget_theorem
#print axioms table_theorem
#print axioms stability_theorem
#print axioms both_win
#print axioms both_win_eq
#print axioms matching
#print axioms ks_budget
#print axioms ks_stability
#print axioms rule23
#print axioms eleven_29
#print axioms three_counting
#print axioms disjoint_33
#print axioms ks_copies_33
#print axioms Examples.budget_met
#print axioms Examples.budget_uncolourable_needed
#print axioms Examples.matching_met
#print axioms Examples.stability_uncolourable_needed
end

section
open YuOh
#print axioms gadgetBound
#print axioms gadgetNotOrth
#print axioms gadgetEqual
#print axioms gadgetUnique
#print axioms fourShort
#print axioms noOrthogonalPair
#print axioms bijection
#print axioms edgeDisjoint
#print axioms noOutside
#print axioms fiveShort
#print axioms fiveEqual
#print axioms fiveNinths
#print axioms notThreeMoves
#print axioms moment
#print axioms simplex
#print axioms forcedProduct
#print axioms forcedBound
#print axioms sound
#print axioms soundEmb
#print axioms cube_four
#print axioms cube_not_excluded
#print axioms cube_equality
#print axioms coinciding
#print axioms five_ninths_needs
#print axioms allEleven
#print axioms allElevenFour
#print axioms allOrder28
end

section
open Partial
#print axioms Main.moment
#print axioms Main.three_rings
#print axioms Main.three_rings_5
#print axioms Main.moment_4
#print axioms Main.three_rings_family
#print axioms Main.three_rings_all
#print axioms Main.colour_price
#print axioms Main.selection_exists
#print axioms Main.three_blocked
#print axioms Main.three_hit
#print axioms Main.list_012
#print axioms Main.splitting
#print axioms Main.row_test
#print axioms Main.base_class
#print axioms Main.graph_test
#print axioms Main.field_propagation
#print axioms class_root
#print axioms direction_price
#print axioms pairsNotEnough
#print axioms coefficientBound
#print axioms bad_row
#print axioms good_row
#print axioms distance_two_needed
#print axioms system_blocked
#print axioms colourPrice_fails36
end

section
open StrictOrder
#print axioms matesSum
#print axioms crossSum
#print axioms arrowLt
#print axioms noCycle
#print axioms noCycle_real
#print axioms mateUnique
#print axioms Cert.sound
#print axioms eleven
#print axioms order25
#print axioms order26
#print axioms order27
#print axioms others
#print axioms forcingUp
#print axioms touchedNeverForce
#print axioms chain_bound
#print axioms three_roots'
#print axioms oneUntouched
#print axioms productRule
#print axioms stepUp
#print axioms pairBound
#print axioms oneUntouchedZero
#print axioms ten_not
#print axioms ten_no_square
#print axioms ten_vectors
#print axioms Force22.force22
#print axioms force22_ten
end

section
#print axioms Independent.all
#print axioms Independent.noRing_core
#print axioms Independent.noRing_average
#print axioms Independent.deg_sum_ge
#print axioms Independent.ring_ge
#print axioms Independent.incidence
#print axioms Independent.General.few_low
#print axioms Independent.General.conflict
#print axioms Independent.General.numbers_decimal
#print axioms Independent.General.polygon
#print axioms Independent.Examples.ck_not_forced
#print axioms Independent.Examples.selection_needs_independence
#print axioms Independent.Examples.regular_ring
end

section
open EndPrices
#print axioms touchedTheorem
#print axioms pairTheorem
#print axioms pathsTheorem
#print axioms priceTheorem
#print axioms tableTheorem
#print axioms piecesTheorem
#print axioms piecesSmallest
#print axioms nearThirteen
#print axioms nearPieces
#print axioms table_graph
#print axioms bowties_graph
#print axioms touched_general
#print axioms pair_any
#print axioms paths_general
#print axioms price_general
#print axioms smallest_table
#print axioms Examples.with_rule
#print axioms Examples.without_rule
#print axioms Examples.general_36
end

section
open CapCircles in
#print axioms general_bound
#print axioms CapCircles.touched_bound
#print axioms CapCircles.weight_ge
#print axioms CapCircles.weight_loss
#print axioms CapCircles.seven_of_cover
#print axioms CapCircles.loss_of_cover
#print axioms CapCircles.five_smallest
#print axioms CapCircles.fifth_smallest
#print axioms CapCircles.touched_count
#print axioms CapCircles.three_untouched_of_cover
#print axioms CapCircles.basePrice_seven
#print axioms CapCircles.three_untouched
#print axioms CapCircles.through_le
#print axioms CapCircles.system_three_untouched
#print axioms CapCircles.Examples.cover22
#print axioms CapCircles.Examples.near_zero
#print axioms CapCircles.Examples.near_one
#print axioms CapCircles.Examples.wrong_line
end

section
#print axioms FlatFits.main_graph
#print axioms FlatFits.main_system
#print axioms FlatFits.main_table
#print axioms FlatFits.main_sharp
#print axioms FlatFits.main_four
#print axioms FlatFits.main_lists
#print axioms FlatFits.main_cores
#print axioms FlatFits.main_98
#print axioms FlatFits.main_classification
#print axioms FlatFits.bad14_29
#print axioms FlatFits.bad14_30
#print axioms FlatFits.flat_needed
#print axioms FlatFits.different_needed
#print axioms FlatFits.minimal
#print axioms FlatFits.edges_sq_le
end

section
#print axioms TwoStars.twoStars
#print axioms TwoStars.corollary
#print axioms TwoStars.savings
#print axioms TwoStars.not_six
end

section
#print axioms BowtieWings.selectionTheorem
#print axioms BowtieWings.jointBound
#print axioms BowtieWings.thirtyThree
#print axioms BowtieWings.thirtyThreeKS
#print axioms BowtieWings.simplex_share
#print axioms BowtieWings.linear
#print axioms BowtieWings.thirtyThree_general
#print axioms BowtieWings.two_each
#print axioms BowtieWings.gap_ge
#print axioms BowtieWings.Examples.stars_need
#print axioms BowtieWings.Examples.wings_need
end

section
#print axioms TwoStarsOut.orbitLemma
#print axioms TwoStarsOut.atMostFour
#print axioms TwoStarsOut.full
#print axioms TwoStarsOut.main
#print axioms TwoStarsOut.no_two_stars
#print axioms TwoStarsOut.noTriangle
#print axioms TwoStarsOut.jointHeights
#print axioms TwoStarsOut.Examples.structure_exists
#print axioms TwoStarsOut.Examples.four_attained
#print axioms TwoStarsOut.Examples.joint_exists
end

section
#print axioms JoinedStars.joinedStars
#print axioms JoinedStars.commonSaturation
#print axioms JoinedStars.singleTheorem
#print axioms JoinedStars.rows
#print axioms JoinedStars.elimination
#print axioms JoinedStars.at_most_one_threefold
#print axioms JoinedStars.Examples.structure_exists
#print axioms JoinedStars.Examples.more_bases
#print axioms JoinedStars.Examples.rows_occur
#print axioms JoinedStars.table
#print axioms JoinedStars.finish
#print axioms JoinedStars.Conf.low_save
end

section
open FifteenActive
#print axioms IsGHZ.active
#print axioms ghz_of_isKS
#print axioms rigidity
#print axioms contexts_unique
#print axioms Placement.isGHZ
#print axioms context_needed
#print axioms never_fifteen
#print axioms sixteen_active
#print axioms degree_add_17_le
#print axioms degree_of_atLeast
#print axioms zeroNeeds_of_atLeast
#print axioms zeroNeeds_19
#print axioms zeroNeeds_20
#print axioms fifteen_attained
#print axioms not_atLeast_16
#print axioms extra_needed
#print axioms ck_control
end

section
open AtMost37
#print axioms layoutTheorem
#print axioms untouchedTheorem
#print axioms atMost37Theorem
#print axioms atMost37Smallest
#print axioms with_two
#print axioms without_two
#print axioms Examples.can_be_met
#print axioms Examples.pair_needed
end

section
open SeventeenActive
#print axioms Zero.colouring
#print axioms two_outside
#print axioms never_one_more
#print axioms Placement16.rigid
#print axioms Placement16.extra
#print axioms never_second_graph
#print axioms seventeen_active
#print axioms degree_add_18_le
#print axioms four_sides16
#print axioms noSixteenTwo
#print axioms zeroNeeds_twenty
#print axioms second_graph
#print axioms ZeroV.colouring
#print axioms five_outside
#print axioms twenty_active
#print axioms degree_add_21_le
end

section
open SevenStarts
#print axioms graph_lemma
#print axioms interior_starts
#print axioms table6
#print axioms charge
#print axioms seven
#print axioms sharper
#print axioms seven_critical
#print axioms seven_smallest
#print axioms determined
#print axioms third_starts
#print axioms critical_met
#print axioms k4_sharp
#print axioms three_needed
#print axioms critical_needed
end

section
open WeightedWinners
#print axioms selectionTheorem
#print axioms angularTheorem
#print axioms thirtyThreeGraph
#print axioms thirtyThree
#print axioms thirtyFourGraph
#print axioms thirtyFour
#print axioms thirtyFourSmallest
#print axioms fiveBowTies
#print axioms share_pair_strong
#print axioms hit_single
#print axioms pair_gain
#print axioms edge_rel
#print axioms selection_any
#print axioms two_bow_ties
#print axioms Examples.weights_one
#print axioms Examples.selection_needs_uncolourable
#print axioms Examples.margins
#print axioms Examples.phi_three_sharp
#print axioms Examples.phi_base_sharp
#print axioms Examples.edge_rel_restricts
end

section
#print axioms FrameForest.main_forest
#print axioms FrameForest.main_forest_general
#print axioms FrameForest.main_forest_complex
#print axioms FrameForest.main_reconstruct
#print axioms FrameForest.main_counts
#print axioms FrameForest.main_peeling
#print axioms FrameForest.main_test
#print axioms FrameForest.uncolourable_iff
#print axioms FrameForest.main_inequality
#print axioms FrameForest.main_few
#print axioms FrameForest.main_few_smallest
#print axioms FrameForest.flip_unit
#print axioms FrameForest.markov
#print axioms FrameForest.vieta
#print axioms FrameForest.gen_of_reachable
#print axioms FrameForest.Gen.determined
#print axioms FrameForest.different_lines_needed
#print axioms FrameForest.needed_needed
end

section
#print axioms EndpointCaps.profile_theorem
#print axioms EndpointCaps.cap_theorem
#print axioms EndpointCaps.lineSix_theorem
#print axioms EndpointCaps.lineFourFive_theorem
#print axioms EndpointCaps.cap_lines
#print axioms EndpointCaps.cap_graph
#print axioms EndpointCaps.cert
#print axioms EndpointCaps.arcs
#print axioms EndpointCaps.ls_mate
#print axioms EndpointCaps.cost_pair
#print axioms EndpointCaps.unequal_theorem
#print axioms EndpointCaps.unequal_embedding
#print axioms EndpointCaps.unequal_examples
#print axioms EndpointCaps.two_imbalance
#print axioms EndpointCaps.Examples.facts_met
#print axioms EndpointCaps.Examples.pair_needed
#print axioms EndpointCaps.Examples.unequal_met
#print axioms EndpointCaps.Examples.unequal_uncolourable_needed
end

section
#print axioms SharedMate.sharedMate
#print axioms SharedMate.wingEstimate
#print axioms SharedMate.three_wings
#print axioms SharedMate.isolated_not_three
#print axioms SharedMate.arc_le
#print axioms SharedMate.gap_small
#print axioms SharedMate.total_lt
#print axioms SharedMate.Conf.total
#print axioms SharedMate.apart
#print axioms SharedMate.mate_or_joined
#print axioms SharedMate.joined
#print axioms SharedMate.sharedMate_of
#print axioms SharedMate.Examples.eleven_apart
#print axioms SharedMate.Examples.eleven_joined
#print axioms SharedMate.Examples.colouring_needed
#print axioms SharedMate.Examples.colouring_needed_joined
end

section
#print axioms NoFourTies.signTest
#print axioms NoFourTies.alwaysColouring_of
#print axioms NoFourTies.alwaysColouring
#print axioms NoFourTies.alwaysColouring34
#print axioms NoFourTies.notThreeLoose
#print axioms NoFourTies.Eqn.contradiction_of_check
#print axioms NoFourTies.Examples.sign_needed
#print axioms NoFourTies.alwaysColouring_on
#print axioms NoFourTies.alwaysColouring_of_crowded
end

section
open SixStarts
#print axioms real_of_one
#print axioms no_complex
#print axioms le_ff
#print axioms new_le
#print axioms start_block
#print axioms run
#print axioms no_queue
#print axioms charge_all
#print axioms charge_loose
#print axioms charge_flat
#print axioms six
#print axioms six_critical
#print axioms six_smallest
#print axioms two_not_real
#print axioms one_met
#print axioms ten_attained
#print axioms critical_needed'
end

section
#print axioms Islands.localBound
#print axioms Islands.closedForm
#print axioms Islands.valueOne
#print axioms Islands.island_constant
#print axioms Islands.one_sector
#print axioms Islands.oneIsland
#print axioms Islands.oneSector
#print axioms Islands.count
#print axioms Islands.repetition
#print axioms Islands.table
#print axioms Islands.elevenBases
#print axioms Islands.tenBases
#print axioms Islands.elevenKS
#print axioms Islands.attained
#print axioms Islands.Examples.ck_uncolourable
#print axioms Islands.Examples.ck_island
#print axioms Islands.Examples.copies_none
end

section
open FiveStarts
#print axioms claim
#print axioms run
#print axioms late
#print axioms count_thirty
#print axioms no_count
#print axioms five_graph
#print axioms five
#print axioms five_small
#print axioms five_critical
#print axioms five_smallest
#print axioms three_can_be_needed
#print axioms critical36
#print axioms cost36
#print axioms three_for_eight
#print axioms critical_needed
#print axioms critical_met
end

section
#print axioms SevenCaps.transport
#print axioms SevenCaps.transport_bases
#print axioms SevenCaps.chain
#print axioms SevenCaps.row_pieces
#print axioms SevenCaps.tri_sound
#print axioms SevenCaps.eight_of_cover_of_check
#print axioms SevenCaps.basePrice_eight_of_check
#print axioms SevenCaps.finiteCheck
#print axioms SevenCaps.eight_of_cover
#print axioms SevenCaps.uncovered
#print axioms SevenCaps.basePrice_eight
#print axioms SevenCaps.members_le
#print axioms SevenCaps.through_le
#print axioms SevenCaps.uncovered_family
#print axioms SevenCaps.not_forced
#print axioms SevenCaps.Examples.met
#print axioms SevenCaps.Examples.not_23
#print axioms SevenCaps.Examples.one_direction
#print axioms SevenCaps.Examples.refuses
#print axioms SevenCaps.Examples.no_skip
#print axioms SevenCaps.Examples.bases_needed
end

section
open SharedDegree
#print axioms decomposition
#print axioms swap
#print axioms reduction
#print axioms colourable_iff
#print axioms shared_five_29
#print axioms shared_five
#print axioms shared_five_loose
#print axioms text_29
#print axioms text_31
#print axioms system_29
#print axioms system_31
#print axioms graph_form
#print axioms extra_or_ten
#print axioms Examples.met
#print axioms Examples.needs_uncolourable
#print axioms Examples.needs_only
#print axioms Examples.odd_needed
end

section
open Turns
#print axioms fact_one
#print axioms fact_two
#print axioms factOne_iff
#print axioms least_coefficient
#print axioms constant_sharp
#print axioms factOne_equality
#print axioms turn_theorem
#print axioms turn_theorem_general
#print axioms turn_theorem_weak
#print axioms mate_irrelevant
#print axioms ray_sum
#print axioms ray_sum_general
#print axioms low_sum
#print axioms low_sum_general
#print axioms low_sum_text
#print axioms nine_equality
#print axioms once_needed
#print axioms not_orth_needed
end

section
#print axioms OverlapIslands.areaEleven
#print axioms OverlapIslands.islandsEleven
#print axioms OverlapIslands.sectorsEleven
#print axioms OverlapIslands.elevenKS
#print axioms OverlapIslands.tight
#print axioms OverlapIslands.legendre_psd
#print axioms OverlapIslands.lens_ge
#print axioms OverlapIslands.spread
#print axioms OverlapIslands.blocker2
#print axioms OverlapIslands.occupied_charge
#print axioms OverlapIslands.otherRows
end

section
#print axioms CentreDegrees.firstCount
#print axioms CentreDegrees.secondStep
#print axioms CentreDegrees.rowRules
#print axioms CentreDegrees.programRows
#print axioms CentreDegrees.centreTable
#print axioms CentreDegrees.holdsForSystems
#print axioms CentreDegrees.alwaysColouring
#print axioms CentreDegrees.notThreeLoose
end

section
#print axioms TenRequired.leg_psd
#print axioms TenRequired.contact
#print axioms TenRequired.no_mark
#print axioms TenRequired.lost
#print axioms TenRequired.takeover
#print axioms TenRequired.total
#print axioms TenRequired.ten
#print axioms TenRequired.ten_graph
#print axioms TenRequired.eleven_required
#print axioms TenRequired.eleven_bases
#print axioms TenRequired.colourPrice
#print axioms TenRequired.shared_five_31
#print axioms TenRequired.shared_system_31
#print axioms TenRequired.Examples.std_base
#print axioms TenRequired.Examples.ckb_base
#print axioms TenRequired.Examples.seventeen_fails
#print axioms TenRequired.Examples.ck_meets
#print axioms TenRequired.Examples.not_base_fails
end

section
open RigidCorner
#print axioms arrow_excludes
#print axioms two_forms
#print axioms three_rigid
#print axioms three_unique
#print axioms rigid_exists
#print axioms forms_occur
#print axioms cost_bound
#print axioms endCost_centre
#print axioms exception
#print axioms hypotheses_met
#print axioms occurs_BC
#print axioms occurs_BG
#print axioms occurs_AG
#print axioms extra_needed
end

section
#print axioms FiveUntouched.single_orbit
#print axioms FiveUntouched.two_shared
#print axioms FiveUntouched.fiveUntouched_three
#print axioms FiveUntouched.fiveUntouched30
#print axioms FiveUntouched.Examples.not_31
#print axioms FiveUntouched.Examples.ck_sharp
end

section
open ThreeBowTies
#print axioms thirtyThree
#print axioms sixtySix
#print axioms thirtyThreeFlat
#print axioms Fam.extra
#print axioms Fam.edges
#print axioms Fam.four_touch
#print axioms Fam.gains
#print axioms only_334
#print axioms last_334
#print axioms double
#print axioms tri_all
#print axioms tri_centre
#print axioms pair_pay
#print axioms Examples.needs_uncolourable
#print axioms Examples.double_sharp
#print axioms Examples.margins
end

section
open OneException
#print axioms basesMatter
#print axioms thirtyRays
#print axioms oddCycle
#print axioms twoExtraOrCycle
#print axioms twoExtraBipartite
#print axioms twoExtra_29
#print axioms two_degree_five
#print axioms equalityCase
#print axioms omission
#print axioms equalitySizes
#print axioms at_least_thirty
#print axioms exception_extra
#print axioms Setup.eight_free
#print axioms Setup.no_leaf
#print axioms odd_cycle
#print axioms exists_max_superset
#print axioms thirty_of_bipartite
#print axioms Examples.met
#print axioms Examples.needs_minimal
#print axioms Examples.path_exposed
end

section
open TwoWinners
#print axioms selection_theorem
#print axioms selection_theorem_iff
#print axioms fixed_one_theorem
#print axioms separate_of_no_square
#print axioms separate_of_rays
#print axioms angular_theorem
#print axioms sharp_theorem
#print axioms KK_closed
#print axioms gg_closed
#print axioms count_theorem
#print axioms thirty_three
#print axioms thirty_three_ks
#print axioms Examples.hypotheses_met
#print axioms Examples.separate_needed
#print axioms Examples.uncolourable_needed
#print axioms Examples.right_angle_needed
end

section
#print axioms AtMost36.classificationTheorem
#print axioms AtMost36.rulesTheorem
#print axioms AtMost36.endCountsTheorem
#print axioms AtMost36.reduce
#print axioms AtMost36.excluded
#print axioms AtMost36.cap38
#print axioms AtMost36.runs39
#print axioms AtMost36.atMost38
#print axioms AtMost36.atMost37
#print axioms AtMost36.atMost36
#print axioms AtMost36.atMost36_one
#print axioms AtMost36.rules_hold
end

section
open FourStarts
#print axioms Valid.step
#print axioms valid_15
#print axioms all_facts
#print axioms small_facts
#print axioms charge_three
#print axioms charge_loose'
#print axioms count
#print axioms no_five
#print axioms four_graph_of
#print axioms four_graph
#print axioms four
#print axioms four_critical
#print axioms four_smallest
#print axioms critical_needed
#print axioms critical_met
end

section
open TwoAverages
#print axioms representatives
#print axioms charge
#print axioms localBound
#print axioms contact_inequality
#print axioms thirtyFive
#print axioms elevenBases
#print axioms disjointBases
#print axioms elevenKS
#print axioms Examples.noChoice_met
#print axioms Examples.met_contacts
#print axioms Examples.cycles_matter
#print axioms Examples.ck_oddCycle
#print axioms Examples.uncolourable_needed
#print axioms Examples.charge_sharp
#print axioms Examples.charge_needed
#print axioms Examples.local_met
end

section
open OddCycles
#print axioms main_diameter
#print axioms main_share
#print axioms main_inequality
#print axioms main_fewCycles
#print axioms main
#print axioms main_systems
#print axioms Examples.ring_met
#print axioms Examples.odd_needed
#print axioms Examples.cycle_met
#print axioms Examples.inequality_met
#print axioms Examples.uncolourable_needed
end

section
#print axioms TwoExtraEnds.avoidEdge
#print axioms TwoExtraEnds.no_exc
#print axioms TwoExtraEnds.twoEnds
#print axioms TwoExtraEnds.textForm
#print axioms TwoExtraEnds.systemForm
#print axioms TwoExtraEnds.Examples.ck_ends
#print axioms TwoExtraEnds.Examples.needs_uncolourable
#print axioms TwoExtraEnds.Examples.ring_met
#print axioms TwoExtraEnds.Examples.ring_unsafe
#print axioms TwoExtraEnds.Examples.degree_needed
#print axioms TwoExtraEnds.Examples.critical_needed
end

section
#print axioms PromotedCentres.winnerRule
#print axioms PromotedCentres.winnerSum
#print axioms PromotedCentres.projection
#print axioms PromotedCentres.angular
#print axioms PromotedCentres.thirtyFiveGraph
#print axioms PromotedCentres.thirtyFive
#print axioms PromotedCentres.thirtyFiveSmallest
#print axioms PromotedCentres.winnerSum_extra
#print axioms PromotedCentres.bounds_sum
#print axioms PromotedCentres.Examples.rule_applies
#print axioms PromotedCentres.Examples.rule_needs_uncolourable
#print axioms PromotedCentres.Examples.rule_needs_rivals
#print axioms PromotedCentres.Examples.thirtyFive_not_excluded
end

section
#print axioms SharedOnce.charge
#print axioms SharedOnce.identity
#print axioms SharedOnce.winner
#print axioms SharedOnce.winner_position
#print axioms SharedOnce.candidate
#print axioms SharedOnce.candidateSharper
#print axioms SharedOnce.four
#print axioms SharedOnce.five_cycles
#print axioms SharedOnce.fourRings
#print axioms SharedOnce.thirtySix
#print axioms SharedOnce.thirtyFiveGeneral
#print axioms SharedOnce.thirtyFive
#print axioms SharedOnce.systemsThirtyFive
#print axioms SharedOnce.Examples.charge_met
#print axioms SharedOnce.Examples.odd_needed
#print axioms SharedOnce.Examples.winner_met
#print axioms SharedOnce.Examples.thirtySix_uncolourable_needed
#print axioms SharedOnce.Examples.thirtyFive_uncolourable_needed
end

section
#print axioms ReflectedRepairs.replacement_theorem
#print axioms ReflectedRepairs.local_theorem
#print axioms ReflectedRepairs.main_theorem
#print axioms ReflectedRepairs.critical_theorem
#print axioms ReflectedRepairs.two_centre_bounds
#print axioms ReflectedRepairs.reflection_estimates
#print axioms ReflectedRepairs.main_embedding
#print axioms ReflectedRepairs.Examples.hypotheses_met
#print axioms ReflectedRepairs.Examples.critical_met
#print axioms ReflectedRepairs.Examples.uncolourable_needed
#print axioms ReflectedRepairs.Examples.critical_needed
#print axioms ReflectedRepairs.Examples.pattern_29_13
#print axioms ReflectedRepairs.Examples.pattern_29_14
end

section
open CosineField
#print axioms coordField_eq
#print axioms quotient_mem
#print axioms ratio_sq
#print axioms degree
#print axioms cosField_le
#print axioms exists_interior
#print axioms interior_pair
#print axioms coordField_eq_outside
#print axioms scaled
#print axioms scale_exists
#print axioms closed_walk_mem
#print axioms diagonal_form
#print axioms exists_minimalList
#print axioms MinimalList.disjoint_base
#print axioms gamma_sum_one
#print axioms MinimalList.one_add_sq
#print axioms MinimalList.ratio_not_unit
#print axioms congruent
#print axioms rational_of_rigid
#print axioms Examples.ck_sharp
#print axioms Examples.uncolourable_needed
#print axioms Examples.ck_frame
#print axioms Examples.congruent_needs
#print axioms Examples.axes_rigid
end

section
open CriticalFields
#print axioms motion36
#print axioms dot_zw
#print axioms rays36_over
#print axioms rays36_degree
#print axioms rays36_transcendental
#print axioms cosField_eq_ratios
#print axioms one_graph
#print axioms text_count
#print axioms fields_exactly
#print axioms fifty_two_generators
#print axioms fifty_number_fields
#print axioms start36_edges
#print axioms leaf_edges
#print axioms Examples.delete_colourable
#print axioms Examples.critical_not_smallest
#print axioms Examples.six_needed
#print axioms Examples.start_field
#print axioms Examples.mixed_field
end

section
#print axioms OneGenerator.finite_ks_iff
#print axioms OneGenerator.finite_ks_interior_iff
#print axioms OneGenerator.colouring
#print axioms OneGenerator.side_bases
#print axioms OneGenerator.allRays_isKS
#print axioms OneGenerator.Col.false
#print axioms OneGenerator.irreducible_rat
#print axioms OneGenerator.pair_unique
#print axioms OneGenerator.two_or_sqrt_two
#print axioms OneGenerator.two_or_sqrt_two'
#print axioms OneGenerator.half_or_sqrt_half
#print axioms OneGenerator.interior_half_or_sqrt_half
#print axioms OneGenerator.coordField_eq_closure
#print axioms OneGenerator.sameParity_of_gamma
#print axioms OneGenerator.Examples.exists_gamma
#print axioms OneGenerator.Examples.two_occurs
#print axioms OneGenerator.Examples.sqrt_two_occurs
#print axioms OneGenerator.Examples.golden_colourable
#print axioms OneGenerator.Examples.golden_orthogonal
#print axioms OneGenerator.Examples.third_colourable
#print axioms OneGenerator.Examples.two_three
end

section
open SinksCandidates
#print axioms main_orientation
#print axioms main_joint
#print axioms main_one
#print axioms main_search
#print axioms main_few
#print axioms main_eight
#print axioms main_mirror
#print axioms main_table
#print axioms main_critical
#print axioms more_rows
#print axioms Examples.orientation_met
#print axioms Examples.arrows_needed
#print axioms Examples.orientation_uncolourable_needed
#print axioms Examples.one_uncolourable_needed
#print axioms Examples.moore_sharp
#print axioms Examples.eight_exists
end

section
open TurnsHarmonic
#print axioms jointBound
#print axioms inequality_two
#print axioms untouched_eq
#print axioms total_raw
#print axioms total_count
#print axioms Eleven.part_one
#print axioms Eleven.part_two
#print axioms extraPairs
#print axioms centreTable
#print axioms privateTable
#print axioms localEstimates
#print axioms extraPairsTheorem
#print axioms lattice
#print axioms prog_sound
#print axioms joint_at_one
#print axioms joint_needs_orth
#print axioms centre_empty_sharp
#print axioms checker_refuses
end

section
open FiveLoose
#print axioms noTight
#print axioms oddCycle30
#print axioms twoExtraOrCycle30
#print axioms twoExtra30
#print axioms pick_three
#print axioms pick_four
#print axioms two_choices
#print axioms noTight_of
#print axioms FiveLoose.Examples.not_pick_fifth
end

section
open EighteenActive
#print axioms Selection.colouring
#print axioms no_selection
#print axioms one_more_colouring
#print axioms never_second_plus_one
#print axioms selectionAt17_of
#print axioms eighteen_active
#print axioms degree_add_19_le
#print axioms degree_add_19_le_of_list
#print axioms second_graph_selection
#print axioms pairs_ff
#print axioms sixty_seven
#print axioms nonflat_frame
#print axioms nonflat_few
#print axioms few_any
#print axioms few_smallest
#print axioms run_sound
#print axioms selection_of
#print axioms inequality
end

section
#print axioms ForcedOne.closing_direction
#print axioms ForcedOne.closers
#print axioms ForcedOne.fivePairs
#print axioms ForcedOne.avoid
#print axioms ForcedOne.zero_at
#print axioms ForcedOne.one_at_perp
#print axioms ForcedOne.eighteen_of_one
#print axioms ForcedOne.degree_add_18_of_one
#print axioms ForcedOne.degree_add_19_of_one
#print axioms ForcedOne.oneNeeds_21
#print axioms ForcedOne.oneNeeds_22
#print axioms ForcedOne.oneNeeds_23
#print axioms ForcedOne.prescribedAt17_of
#print axioms ForcedOne.oneNeeds_23_of_searches
#print axioms ForcedOne.not_oneNeeds_32
#print axioms ForcedOne.fivePairs_needs_noSquare
end

section
#print axioms OneCut.choose_one_zero
#print axioms OneCut.oneZeroNeeds_ten
#print axioms OneCut.zeroZeroNeeds_of
#print axioms OneCut.Sides.cut_types
#print axioms OneCut.Sides.base_types
#print axioms OneCut.Sides.apart_types
#print axioms OneCut.connected_41
#print axioms OneCut.connected_31
#print axioms OneCut.cycle_31
#print axioms OneCut.no_base_bridge_38
#print axioms OneCut.bridge_32
#print axioms OneCut.from_three_searches
#print axioms OneCut.from_two_searches
#print axioms OneCut.from_one_search
#print axioms OneCut.collapse
#print axioms OneCut.smallest_connected
#print axioms OneCut.Examples.exists_critical
#print axioms OneCut.Examples.critical_needed
#print axioms OneCut.Examples.not_oneZeroNeeds_11
#print axioms OneCut.Examples.not_zeroZeroNeeds_32
#print axioms OneCut.Examples.noSquare_needed
end

section
open TangentTurns
#print axioms matrixBound
#print axioms matrixBound_sharp
#print axioms inequality_two_t
#print axioms localEstimates
#print axioms total_raw
#print axioms total_count
#print axioms extraPairs
#print axioms matrix_at_one
#print axioms matrix_needs_orth
#print axioms penalty_tan
#print axioms product_inequality
#print axioms checker_refuses
#print axioms half_refused
end

section
#print axioms OddHoles.cover
#print axioms OddHoles.marginal
#print axioms OddHoles.cost
#print axioms OddHoles.hole_of_antihole
#print axioms OddHoles.recolour
#print axioms OddHoles.holesDecide_slim
#print axioms OddHoles.threeColour_of_spg
#print axioms OddHoles.decide_spg
#print axioms OddHoles.decide_small
#print axioms OddHoles.slim_of_few
#print axioms OddHoles.ks_small
#print axioms OddHoles.ks_flat
#print axioms OddHoles.hitting_form
#print axioms OddHoles.disjoint_hole
#print axioms OddHoles.plane_cut
#print axioms OddHoles.ray_cut
#print axioms OddHoles.ks_plane_cut
#print axioms OddHoles.component_cost
#print axioms OddHoles.component_type
#print axioms OddHoles.at_ray
#print axioms OddHoles.after_deletion
#print axioms OddHoles.eleven
#print axioms OddHoles.nine
#print axioms OddHoles.holeMean_levy
#print axioms OddHoles.cell_diam
#print axioms OddHoles.mean_two
#print axioms OddHoles.Examples.met
#print axioms OddHoles.Examples.ck_small
#print axioms OddHoles.Examples.ring_five
#print axioms OddHoles.Examples.one_base
end

section
open LocalAngles
#print axioms path_three
#print axioms path_three_mem
#print axioms edge_field
#print axioms two_starts
#print axioms generators_tfae
#print axioms multiquadratic
#print axioms degree_two_pow
#print axioms isRot_iff
#print axioms local_isometry
#print axioms consecutive
#print axioms cycle_lemma
#print axioms Ring.word_ne
#print axioms two_neighbours
#print axioms field_eq_of_class
#print axioms field_eq
#print axioms degree_bound
#print axioms field_eq_of_one_class
#print axioms field_of_generators
#print axioms criterion_of_pentagon
#print axioms hidden_signs
#print axioms fifty_rays
#print axioms Examples.eight_fails
#print axioms Examples.eight_conjugate
#print axioms Examples.critical_not_local
#print axioms Examples.ck_generates
end

section
#print axioms TwoZeros.colouring_iff
#print axioms TwoZeros.colouring_count
#print axioms TwoZeros.twenty_rays
#print axioms TwoZeros.twenty_forbids
#print axioms TwoZeros.twenty_type
#print axioms TwoZeros.twenty_cos
#print axioms TwoZeros.twenty_pairs
#print axioms TwoZeros.twenty_bases
#print axioms TwoZeros.twenty_needed
#print axioms TwoZeros.with_perpendicular
#print axioms TwoZeros.not_zeroZeroNeeds_21
#print axioms TwoZeros.known_of_fifteen
#print axioms TwoZeros.IsTwenty.zero_zero
#print axioms TwoZeros.three_clash
#print axioms TwoZeros.noTwoThirds17_of
#print axioms TwoZeros.zeroZeroNeeds_of_check
#print axioms TwoZeros.zeroZeroNeeds_twenty
#print axioms TwoZeros.exactly_twenty
#print axioms TwoZeros.both_zero
#print axioms TwoZeros.sublist
#print axioms TwoZeros.forced_twenty_unique
#print axioms TwoZeros.Examples.pair_needed
#print axioms TwoZeros.Examples.extra_contact
#print axioms TwoZeros.Examples.known_isTwenty
#print axioms TwoZeros.Examples.known_forced
#print axioms TwoZeros.Examples.not_zeroNeeds_21
end

section
#print axioms HighMultiplicity.raw_inequality
#print axioms HighMultiplicity.paid_inequality
#print axioms HighMultiplicity.sharper_inequality
#print axioms HighMultiplicity.mates_theorem
#print axioms HighMultiplicity.path_theorem
#print axioms HighMultiplicity.six_bases
#print axioms HighMultiplicity.universal_bound
#print axioms HighMultiplicity.high_table
#print axioms HighMultiplicity.high_table_critical
#print axioms HighMultiplicity.more_rows
#print axioms HighMultiplicity.Examples.critical_met
#print axioms HighMultiplicity.Examples.uncolourable_needed
#print axioms HighMultiplicity.branching_charge
#print axioms HighMultiplicity.joint_raw_inequality
#print axioms HighMultiplicity.joint_paid_inequality
#print axioms HighMultiplicity.joint_sharper_inequality
#print axioms HighMultiplicity.Examples.uncolourable_needed_two
end

section
open TwelveInterior
#print axioms search
#print axioms main_general
#print axioms main_twelve
#print axioms main_degree_base
#print axioms main_degree_pair
#print axioms Examples.sharp
#print axioms Examples.needs_uncolourable
end

section
open SixCycles
#print axioms turn_well_defined
#print axioms local_savings
#print axioms saving_bounds
#print axioms hexagon
#print axioms six_cycle_rule
#print axioms four_rings
#print axioms four_graphs
#print axioms classification
#print axioms loose_choice
#print axioms thirty
#print axioms twenty_nine
#print axioms the_theorem
#print axioms the_theorem_critical
#print axioms hexagon_all
#print axioms Examples.savings_met
#print axioms Examples.hexagon_near_sharp
#print axioms Examples.four_valid
#print axioms Examples.four_different
end

section
#print axioms ThreeOnAPlane.raysZ_rays
#print axioms ThreeOnAPlane.colouringZ_iff
#print axioms ThreeOnAPlane.colouringZ_count
#print axioms ThreeOnAPlane.raysZ_forced
#print axioms ThreeOnAPlane.raysZ_free
#print axioms ThreeOnAPlane.raysZ_pairs
#print axioms ThreeOnAPlane.raysZ_copy
#print axioms ThreeOnAPlane.forced_unique
#print axioms ThreeOnAPlane.forced_no_base
#print axioms ThreeOnAPlane.cos_ex
#print axioms ThreeOnAPlane.forced_sqrt2
#print axioms ThreeOnAPlane.rational_exactly
#print axioms ThreeOnAPlane.integer_exactly
#print axioms ThreeOnAPlane.raysOff_rational
#print axioms ThreeOnAPlane.raysB_rays
#print axioms ThreeOnAPlane.raysB_pairs
#print axioms ThreeOnAPlane.cosB
#print axioms ThreeOnAPlane.fieldB
#print axioms ThreeOnAPlane.rigidA
#print axioms ThreeOnAPlane.rigidB
#print axioms ThreeOnAPlane.lists_ways
#print axioms ThreeOnAPlane.excluded_ref
#print axioms ThreeOnAPlane.only_two
#print axioms ThreeOnAPlane.classification
#print axioms ThreeOnAPlane.sizes
#print axioms ThreeOnAPlane.at_most_one
#print axioms ThreeOnAPlane.detects
#print axioms ThreeOnAPlane.two_marked
#print axioms ThreeOnAPlane.three_marked
#print axioms ThreeOnAPlane.four_marked
#print axioms ThreeOnAPlane.eighteen
#print axioms ThreeOnAPlane.nineteen
#print axioms ThreeOnAPlane.pairs_see
#print axioms ThreeOnAPlane.rational_pairs
#print axioms ThreeOnAPlane.raysB_irredundant
#print axioms ThreeOnAPlane.raysB_counts
#print axioms ThreeOnAPlane.raysA_counts
#print axioms ThreeOnAPlane.raysB_pairs_free
#print axioms ThreeOnAPlane.raysFour_irredundant
#print axioms ThreeOnAPlane.raysFour_type
#print axioms ThreeOnAPlane.two_exactly
#print axioms ThreeOnAPlane.three_exactly
#print axioms ThreeOnAPlane.four_exactly
#print axioms ThreeOnAPlane.Examples.base_irredundant
#print axioms ThreeOnAPlane.Examples.graphA_type
#print axioms ThreeOnAPlane.Examples.graphB_type
#print axioms ThreeOnAPlane.Examples.met
#print axioms ThreeOnAPlane.irredundant_iff
end

section
open EqualProducts
#print axioms contains_ck
#print axioms at_least_31
#print axioms exactly_31
#print axioms three_different
#print axioms twoEqual_of_gamma
#print axioms unequal_sum
#print axioms powers_of_two
#print axioms cyclic_totally_real
#print axioms two_and_eleven
#print axioms ck_meets
#print axioms frame_matters
#print axioms bound_32_sharp
end

section
#print axioms OddCycleMean.odd_cycle_mean
#print axioms OddCycleMean.holeMean_basis
#print axioms OddCycleMean.basis_mean
#print axioms OddCycleMean.all_positions
#print axioms OddCycleMean.near
#print axioms OddCycleMean.same_label
#print axioms OddCycleMean.of_positions
#print axioms OddCycleMean.check1
#print axioms OddCycleMean.check2
#print axioms OddCycleMean.sixteen
#print axioms OddCycleMean.ks_sixteen
#print axioms OddCycleMean.ks_flat_eight
#print axioms OddCycleMean.ks_sixteen_spg
#print axioms OddCycleMean.Examples.even_fails
#print axioms OddCycleMean.Examples.sharp
#print axioms OddCycleMean.Examples.ck
#print axioms OddCycleMean.Examples.rejects
end

section
#print axioms ThreeExtraEnds.oneRay
#print axioms ThreeExtraEnds.Min.S_empty
#print axioms ThreeExtraEnds.Loose.split_fives
#print axioms ThreeExtraEnds.Loose.same_fives
#print axioms ThreeExtraEnds.Loose.same_two
#print axioms ThreeExtraEnds.soleBoundary_of
#print axioms ThreeExtraEnds.no_min
#print axioms ThreeExtraEnds.twoRays_of
#print axioms ThreeExtraEnds.threeEnds_of
#print axioms ThreeExtraEnds.textForm_of
#print axioms ThreeExtraEnds.Examples.ck_ends
#print axioms ThreeExtraEnds.Examples.needs_uncolourable
end

section
#print axioms NineRequired.select
#print axioms NineRequired.average
#print axioms NineRequired.Data.OK.isTable
#print axioms NineRequired.table3_ok
#print axioms NineRequired.table4_ok
#print axioms NineRequired.table5_ok
#print axioms NineRequired.SignModel.refute_sound
#print axioms NineRequired.no_A
#print axioms NineRequired.no_B
#print axioms NineRequired.no_C
#print axioms NineRequired.no_D
#print axioms NineRequired.no_four
#print axioms NineRequired.count
#print axioms NineRequired.not_forces
#print axioms NineRequired.basePrice_nine
#print axioms NineRequired.exists_choice
#print axioms NineRequired.members_le
#print axioms NineRequired.eleven_flat
#print axioms NineRequired.through_le
#print axioms NineRequired.exists_choice_through
#print axioms NineRequired.Examples.met
#print axioms NineRequired.Examples.not_23
#print axioms NineRequired.Examples.bases_needed
#print axioms NineRequired.Examples.search_finds
#print axioms NineRequired.Examples.table_refuses
end

section
#print axioms SevenApart.four_edges
#print axioms SevenApart.four_triples
#print axioms SevenApart.linked
#print axioms SevenApart.not_blocked
#print axioms SevenApart.searchSix
#print axioms SevenApart.angularTable
#print axioms SevenApart.margin_one
#print axioms SevenApart.margin_two
#print axioms SevenApart.margin_three
#print axioms SevenApart.margin_four
#print axioms SevenApart.margin_five
#print axioms SevenApart.margin_six
#print axioms SevenApart.margin_seven
#print axioms SevenApart.cap_misses
#print axioms SevenApart.apart
#print axioms SevenApart.twenty_degrees
#print axioms SevenApart.occurrences
#print axioms SevenApart.eleven_bases
#print axioms SevenApart.twelve_bases
#print axioms SevenApart.pair_one
#print axioms SevenApart.pair_two
#print axioms SevenApart.margin_one_sharp
#print axioms SevenApart.margin_two_sharp
#print axioms SevenApart.five_fail
#print axioms SevenApart.square_needed
#print axioms SevenApart.uncolourable_of_isKS
end

section
#print axioms QuadrantSwitches.ks_blocks
#print axioms QuadrantSwitches.ks_cannotBeZero
#print axioms QuadrantSwitches.four_selections
#print axioms QuadrantSwitches.inequality_two
#print axioms QuadrantSwitches.formula_three
#print axioms QuadrantSwitches.unpaired_bound
#print axioms QuadrantSwitches.paired_bound
#print axioms QuadrantSwitches.multiplicity
#print axioms QuadrantSwitches.multiplicity_unique
#print axioms QuadrantSwitches.five_untouched
#print axioms QuadrantSwitches.own_pair
#print axioms QuadrantSwitches.five_weights
#print axioms QuadrantSwitches.four_untouched
#print axioms QuadrantSwitches.directed_path
#print axioms QuadrantSwitches.arrows_increase
#print axioms QuadrantSwitches.ks_summary
#print axioms QuadrantSwitches.selection
#print axioms QuadrantSwitches.weights_of_groups
#print axioms QuadrantSwitches.switch
#print axioms QuadrantSwitches.path
#print axioms QuadrantSwitches.three_groups
#print axioms QuadrantSwitches.top_structure
#print axioms QuadrantSwitches.used_rays
#print axioms QuadrantSwitches.Examples.sharp_five
#print axioms QuadrantSwitches.Examples.sharp_six
#print axioms QuadrantSwitches.Examples.forced_needed
#print axioms QuadrantSwitches.Examples.ck_met
end

section
#print axioms HighReflections.improved
#print axioms HighReflections.improved_critical
#print axioms HighReflections.first_table
#print axioms HighReflections.offer_inequality
#print axioms HighReflections.offer_joint_inequality
#print axioms HighReflections.ordinary_cycles
#print axioms HighReflections.two_ordinary_rings
#print axioms HighReflections.mate_paths_theorem
#print axioms HighReflections.no_eight_theorem
#print axioms HighReflections.Examples.critical_met
#print axioms HighReflections.Examples.table_check
#print axioms HighReflections.Examples.uncolourable_needed_joint
end

section
open MarkedComparisons
#print axioms matrixBound
#print axioms reserve_inequality
#print axioms reserve_scaled
#print axioms cost_private
#print axioms cost_centre
#print axioms total_raw
#print axioms total_count
#print axioms extraPairs
#print axioms localBounds
#print axioms extraPairs_rest
#print axioms private_one
#print axioms centre_mate
#print axioms line_six
#print axioms sharp_to
#print axioms needs_orth
#print axioms ends
#print axioms margins
end

section
open ManyMates
#print axioms Jp_exact
#print axioms harmonic_corr
#print axioms sum_dv_le
#print axioms cost_private
#print axioms cost_centre
#print axioms total_raw
#print axioms count_main
#print axioms line_two
#print axioms extraPairs
#print axioms complete
#print axioms edges
#print axioms total
#print axioms localBounds
#print axioms extraPairs_rest
#print axioms correction_one
#print axioms ded_sharp
#print axioms centre_sharp
#print axioms margins
#print axioms centreTable
#print axioms ManyMatesHigh.row_h21
#print axioms plain_table
#print axioms extra_plain
#print axioms lines_plain
#print axioms total_unconditional
end

section
#print axioms OneSide.component_triangle
#print axioms OneSide.exists_forcing
#print axioms OneSide.components_of_twenty
#print axioms OneSide.Machine.hasList
#print axioms OneSide.smallSides
#print axioms OneSide.twenty_three_on_one_side_of
#print axioms OneSide.twenty_three_on_one_side'
#print axioms OneSide.twenty_three_on_one_side
#print axioms OneSide.forcing_unique
#print axioms OneSide.Examples.exists_side
#print axioms OneSide.Examples.critical_needed
#print axioms OneSide.Examples.geo_needed
end

section
open RealEmbeddings
#print axioms every_embedding
#print axioms rigid_system
#print axioms projective_field
#print axioms plane_critical
#print axioms row_smallest
#print axioms definite_of_noColouring
#print axioms image_bounds
#print axioms exists_image
#print axioms cosField_eq_invariants
#print axioms card_real_extensions
#print axioms algebraic_placement
#print axioms exists_number_field
#print axioms single_generator
#print axioms even_of_conjugate_outside
#print axioms totally_real_norm
#print axioms Rigid.one_conjugate
#print axioms Rigid.integer_coordinates
#print axioms Turns.trace_mem
#print axioms Turns.unique
#print axioms aut_trace
#print axioms card_dvd_24
#print axioms metric_unique
#print axioms metric_unique_projective
#print axioms five_equations
#print axioms crossField_eq
#print axioms uniform_gap
#print axioms uniform_gap_embeddings
#print axioms uniform_positive
#print axioms max_edges
#print axioms uniform_cross
#print axioms even_of_cross_ratio
#print axioms even_of_transcendental_cosine
#print axioms row_multiquadratic
#print axioms row_degree
#print axioms row_finrank
#print axioms row_generates
#print axioms Rigid.row_generates
#print axioms rational_row
#print axioms Rigid.integer_of_rational_row
#print axioms roots_degree
#print axioms plane_generators
#print axioms plane_degree
#print axioms plane_eq
#print axioms rowField_le_plane
#print axioms radicals
#print axioms radicals_degree
#print axioms FrameAt.edge
#print axioms FrameAt.link_one
#print axioms FrameAt.link_two
#print axioms steps_connect
#print axioms radicals_critical
#print axioms row_eq_iff
#print axioms Examples.ck_rational
#print axioms Examples.smallest_exists
#print axioms Examples.embedding_needs_ks
#print axioms Examples.row_needs_connected
#print axioms Examples.rational_row_not_enough
end

section
#print axioms FiveOnAPlane.raysFive_rays
#print axioms FiveOnAPlane.raysFive_pairs
#print axioms FiveOnAPlane.raysFive_irredundant
#print axioms FiveOnAPlane.raysFive_pairsFull
#print axioms FiveOnAPlane.raysFive_count
#print axioms FiveOnAPlane.raysFive_missing
#print axioms FiveOnAPlane.text_coordinates
#print axioms FiveOnAPlane.text_algebra
#print axioms FiveOnAPlane.rigid13
#print axioms FiveOnAPlane.raysFive_field
#print axioms FiveOnAPlane.field13
#print axioms FiveOnAPlane.sqrt13_not_rat
#print axioms FiveOnAPlane.count
#print axioms FiveOnAPlane.five_or
#print axioms FiveOnAPlane.five_marked
#print axioms FiveOnAPlane.six_up
#print axioms FiveOnAPlane.five_exactly
#print axioms FiveOnAPlane.two_equations
#print axioms FiveOnAPlane.quintic_unique
#print axioms FiveOnAPlane.Y7_bounds
#print axioms FiveOnAPlane.forced7
#print axioms FiveOnAPlane.rigid7
#print axioms FiveOnAPlane.kept_pairs
#print axioms FiveOnAPlane.one_with_seven
#print axioms FiveOnAPlane.seven_graph
#print axioms FiveOnAPlane.seven_marked
#print axioms FiveOnAPlane.eight_up
#print axioms FiveOnAPlane.box_exists
#print axioms FiveOnAPlane.box_table
#print axioms FiveOnAPlane.isTable7
#print axioms FiveOnAPlane.raysSeven_rays
#print axioms FiveOnAPlane.raysSeven_pairs
#print axioms FiveOnAPlane.raysSeven_plane
#print axioms FiveOnAPlane.raysSeven_irredundant
#print axioms FiveOnAPlane.raysSeven_pairsFull
#print axioms FiveOnAPlane.raysSeven_count
#print axioms FiveOnAPlane.no_symmetry
#print axioms FiveOnAPlane.raysSeven_different
#print axioms FiveOnAPlane.same_type_other_angle
#print axioms FiveOnAPlane.irreducibleQ
#print axioms FiveOnAPlane.degree5
#print axioms FiveOnAPlane.norm7
#print axioms FiveOnAPlane.disc7_not_square
#print axioms FiveOnAPlane.degree2
#print axioms FiveOnAPlane.degree10
#print axioms FiveOnAPlane.field7_eq
#print axioms FiveOnAPlane.field7_degree
#print axioms FiveOnAPlane.raysSeven_field
#print axioms FiveOnAPlane.seven_exactly
#print axioms FiveOnAPlane.eight_needs
#print axioms FiveOnAPlane.seven_field
#print axioms FiveOnAPlane.isTable6'
#print axioms FiveOnAPlane.ex6_near
#print axioms FiveOnAPlane.raysSix_rays
#print axioms FiveOnAPlane.raysSix_count
#print axioms FiveOnAPlane.raysSix_types
#print axioms FiveOnAPlane.six_types
#print axioms FiveOnAPlane.six_exactly
#print axioms FiveOnAPlane.Examples.not_in_a_plane
#print axioms FiveOnAPlane.Examples.met
#print axioms FiveOnAPlane.Examples.seven_needs_last_pair
#print axioms FiveOnAPlane.Examples.box_rejects
end

section
#print axioms TwoHoles.eleven_bases
#print axioms TwoHoles.twelve_bases
#print axioms TwoHoles.four_ineq
#print axioms TwoHoles.slack
#print axioms TwoHoles.no_leftover
#print axioms TwoHoles.pentagon_of_twelve
#print axioms TwoHoles.flat
#print axioms TwoHoles.second_check
#print axioms TwoHoles.Examples.met
#print axioms TwoHoles.Examples.uncolourable_needed
end

section
#print axioms SharedPair.noSharedPair_of
#print axioms SharedPair.threeAlways_of'
#print axioms SharedPair.threeExtra_of'
#print axioms SharedPair.threeAlways_of
#print axioms SharedPair.threeExtra_of
#print axioms SharedPair.core_of
#print axioms SharedPair.Least.inside_part
#print axioms SharedPair.Least.connected
#print axioms SharedPair.Examples.only_pair_met
#print axioms SharedPair.Examples.needs_uncolourable
#print axioms SharedPair.sameNines
#print axioms SharedPair.five_boundary
#print axioms SharedPair.soleRay
#print axioms SharedPair.avoid_both
#print axioms SharedPair.soleBoundary_of_21
#print axioms SharedPair.soleBoundary_of_search
#print axioms SharedPair.common_safe
#print axioms SharedPair.joint_three
#print axioms SharedPair.theta
#print axioms SharedPair.avoid8
#print axioms SharedPair.sameSingles
#print axioms SharedPair.twoRays_of_sole
#print axioms SharedPair.twoRays_of_search
end

section
open CubicSystem
#print axioms cubic_system
#print axioms cubic_rigid
#print axioms cubic_field
#print axioms rigid_exists
#print axioms criterion
#print axioms private_rays
#print axioms consequences
#print axioms minpoly_t
#print axioms Places.classify
#print axioms placeable_iff
#print axioms embedding_congruent
#print axioms all_essential
#print axioms central_rows
#print axioms central_count
#print axioms six_left
#print axioms slopes
#print axioms right_angles
#print axioms Boundary.extends_iff
#print axioms Boundary.can_be_zero
#print axioms Boundary.planes
#print axioms Boundary.table
#print axioms Boundary.two_clean
#print axioms Boundary.three_clean
#print axioms Boundary.one_shared
#print axioms Boundary.private_one
#print axioms Examples.not_rational
#print axioms Examples.private_example
#print axioms Examples.single_needed
#print axioms Examples.uncol_needed
end

section
open Pentagons
#print axioms section_one
#print axioms section_two
#print axioms total_identity
#print axioms total_four
#print axioms total_flat
#print axioms total_six
#print axioms pentagon_iff_hole
#print axioms critical_pentagons
#print axioms eleven_flat
#print axioms eleven_bases
#print axioms eleven_critical
#print axioms walls_ge
#print axioms three_rays
#print axioms third_ray
#print axioms odd_cycle_from_eight
#print axioms odd_cycle
#print axioms thirteen
#print axioms Examples.sharp
#print axioms Examples.four_needed
#print axioms Examples.eight_basis
#print axioms Examples.refuses
end

section
#print axioms LinearRelations.linear_relations
#print axioms LinearRelations.component_quadratic
#print axioms LinearRelations.two_placements
#print axioms LinearRelations.conjugate_placement
#print axioms LinearRelations.onKPlane_iff
#print axioms LinearRelations.cosines_of_frame
#print axioms LinearRelations.independent_coordinates
#print axioms LinearRelations.totally_real
#print axioms LinearRelations.five_independent
#print axioms LinearRelations.piece_ten
#print axioms LinearRelations.piece_fourteen
#print axioms LinearRelations.piece_ne_twelve
#print axioms LinearRelations.piece_normals_span
#print axioms LinearRelations.known_component
#print axioms LinearRelations.known_thirty
#print axioms LinearRelations.relative_cosines
#print axioms LinearRelations.exists_frame
#print axioms LinearRelations.forcedZeroRule_of_searches
#print axioms LinearRelations.Examples.smallest_with_frame
#print axioms LinearRelations.Examples.needs_smallest
#print axioms LinearRelations.Examples.ten_not_enough
end

section
#print axioms OnePair.small_side
#print axioms OnePair.eighteen_of_few
#print axioms OnePair.eighteen_component'
#print axioms OnePair.fifteen_pairs
#print axioms OnePair.sixteen_both
#print axioms OnePair.prescribedAt17_of_pairs
#print axioms OnePair.horizontalPairs
#print axioms OnePair.eighteen_component
#print axioms OnePair.connected_active
#print axioms OnePair.Examples.attained
#print axioms OnePair.Examples.none_false_at_17
#print axioms OnePair.Examples.orth_forbid
#print axioms OnePair.Examples.exists_component
#print axioms OnePair.Examples.sign_needed
#print axioms OnePair.Examples.outs_length
end

section
#print axioms ClosedNeighbourhood.partner_unique
#print axioms ClosedNeighbourhood.horizontal_unique
#print axioms ClosedNeighbourhood.contact_disjoint
#print axioms ClosedNeighbourhood.pair_unique
#print axioms ClosedNeighbourhood.contacts_not_orth
#print axioms ClosedNeighbourhood.base_cases
#print axioms ClosedNeighbourhood.obstructions_disjoint
#print axioms ClosedNeighbourhood.extendsOne_iff
#print axioms ClosedNeighbourhood.extendsZero_iff
#print axioms ClosedNeighbourhood.one_possible_iff
#print axioms ClosedNeighbourhood.zero_possible_iff
#print axioms ClosedNeighbourhood.hit_iff
#print axioms ClosedNeighbourhood.active_test
#print axioms ClosedNeighbourhood.row_blocked
#print axioms ClosedNeighbourhood.delete_one_iff
#print axioms ClosedNeighbourhood.delete_zero_iff
#print axioms ClosedNeighbourhood.single_witness
#print axioms ClosedNeighbourhood.without_v_iff
#print axioms ClosedNeighbourhood.only_zz
#print axioms ClosedNeighbourhood.degree_le_states
#print axioms ClosedNeighbourhood.unpaired_le_states
#print axioms ClosedNeighbourhood.least_one
#print axioms ClosedNeighbourhood.least_zero
#print axioms ClosedNeighbourhood.bases_count
#print axioms ClosedNeighbourhood.unpaired_count
#print axioms ClosedNeighbourhood.zero_bases
#print axioms ClosedNeighbourhood.oneDegree_19
#print axioms ClosedNeighbourhood.zeroInBase_21
#print axioms ClosedNeighbourhood.restore
#print axioms ClosedNeighbourhood.forced_one
#print axioms ClosedNeighbourhood.kept_compl
#print axioms ClosedNeighbourhood.kept_card
#print axioms ClosedNeighbourhood.kept_bases
#print axioms ClosedNeighbourhood.colouring_without
#print axioms ClosedNeighbourhood.kept_one_iff
#print axioms ClosedNeighbourhood.kept_zero_iff
#print axioms ClosedNeighbourhood.sizes_one
#print axioms ClosedNeighbourhood.sizes_one_low
#print axioms ClosedNeighbourhood.sizes_zero
#print axioms ClosedNeighbourhood.failed_test
#print axioms ClosedNeighbourhood.pair_exists
#print axioms ClosedNeighbourhood.card_le_lostBases
#print axioms ClosedNeighbourhood.deletion_bounds_general
#print axioms ClosedNeighbourhood.deletion_bounds
#print axioms ClosedNeighbourhood.zero_unchanged
#print axioms ClosedNeighbourhood.deletion_bound_low
#print axioms ClosedNeighbourhood.lostRays_single
#print axioms ClosedNeighbourhood.pointsTo_unique
#print axioms ClosedNeighbourhood.PointsTo.removable
#print axioms ClosedNeighbourhood.lostBases_pointers
#print axioms ClosedNeighbourhood.pointers_le
#print axioms ClosedNeighbourhood.pointer_forces
#print axioms ClosedNeighbourhood.eleven_different
#print axioms ClosedNeighbourhood.eleven_private
#print axioms ClosedNeighbourhood.eleven_forced
#print axioms ClosedNeighbourhood.eleven_not_target
#print axioms ClosedNeighbourhood.deletion_bounds_of_searches
#print axioms ClosedNeighbourhood.Examples.ck_critical
#print axioms ClosedNeighbourhood.Examples.bases_card
#print axioms ClosedNeighbourhood.Examples.axis_z
#print axioms ClosedNeighbourhood.Examples.axis_y
#print axioms ClosedNeighbourhood.Examples.points
#print axioms ClosedNeighbourhood.Examples.pole
#print axioms ClosedNeighbourhood.Examples.condition_needed
#print axioms ClosedNeighbourhood.Examples.pole_removal
#print axioms ClosedNeighbourhood.Examples.uncolourable_needed
#print axioms ClosedNeighbourhood.eleven_removable
end

section
open TypeCosts
#print axioms minima
#print axioms implication
#print axioms equality_six
#print axioms equality_needs_six
#print axioms forbid_both
#print axioms row_one
#print axioms forbid_oneZero
#print axioms row_two
#print axioms never_one
#print axioms gadget_overlap
#print axioms family
#print axioms sharp_one
#print axioms sharp_two
#print axioms sharp_three
#print axioms zero_nine
#print axioms forbid_zeros
#print axioms zz_nine
#print axioms zz_ten
#print axioms one_ten
#print axioms table_lower
#print axioms identity_one
#print axioms identity_two
#print axioms none_eleven
#print axioms zero_cost
#print axioms one_cost
#print axioms identity_one_any
#print axioms zero_pair_rays
#print axioms rowP16
#print axioms rowP13
#print axioms rowP12
#print axioms rowP10
#print axioms rowP10_2
#print axioms rowP10_3
#print axioms rowJ20
#print axioms rowJ21
#print axioms rowJ21_2
#print axioms rowJ21_3
#print axioms rowJ23
#print axioms rowJ25
#print axioms rowK29
#print axioms rowI25
#print axioms rowI25_2
#print axioms rowI25_3
#print axioms rowI25_4
#print axioms rowI29
#print axioms rowI31
#print axioms rowG32
#print axioms rowG32_2
#print axioms rowG33
#print axioms six_bases
#print axioms row_three
#print axioms six_bases_iff
#print axioms seventh_forces
#print axioms six_met
#print axioms two_without_noSquare
end

section
open SixResidual
#print axioms six_residual
#print axioms six_residual_lines
#print axioms less_than_six
#print axioms four_residual
#print axioms not_selectable
#print axioms closed_octant
#print axioms blockers
#print axioms interior_triples
#print axioms residual_card
#print axioms main_one
#print axioms main_listed
#print axioms main_pair
#print axioms main_squares
#print axioms main_twelve_bases
#print axioms main_thirteen_bases
#print axioms main_ks
#print axioms listed_card
#print axioms pair_other
#print axioms six_left_other
#print axioms table
#print axioms table_proved
#print axioms three_triples
#print axioms Peres.sharp
#print axioms Peres.sharp_thirteen
#print axioms Peres.side_bases
#print axioms Examples.six_sharp
#print axioms Examples.needs_uncolourable
#print axioms Examples.selection_can_fail
#print axioms Examples.words_exist
#print axioms SixSearch.side.none
#print axioms SixSearch.triple.none
#print axioms SixSearch.world_of_family
#print axioms threePatterns
#print axioms at_least_six
#print axioms at_least_six_lines
#print axioms frame_multiplicities
#print axioms listed_multiplicities
#print axioms pair_multiplicities
#print axioms square_multiplicities
#print axioms twelve_bases
#print axioms thirteen_bases
#print axioms ks_at_least_six
end

section
open ExceptionalProducts
#print axioms homog_const
#print axioms homog_zero
#print axioms rank_mat
#print axioms relation_30
#print axioms relation_or_ck
#print axioms relation_xor_ck
#print axioms ck_rigid
#print axioms ck_stiff
#print axioms all_edges
#print axioms certificate
#print axioms certificate_relation
#print axioms quantitative
#print axioms ratio_powers
#print axioms common_denominator
#print axioms placement_unique
#print axioms minimum_30
#print axioms rank_needs
#print axioms at_most_two
#print axioms finite_oneValue
#print axioms no_motion
#print axioms algebraic_of_one
#print axioms exc_mem_cosField
#print axioms cosField_eq
#print axioms field_of_one
#print axioms ck_every_frame
#print axioms ck_table
#print axioms table_bases
#print axioms ck_k
#print axioms ck_quarter
#print axioms stiff_needed
#print axioms connected_met
#print axioms connected_needed
#print axioms side_base
#print axioms interior_base
#print axioms base_kinds
#print axioms interior_isX
#print axioms edge_same
#print axioms exceptional_params
#print axioms unit_not_orth
#print axioms incidence
#print axioms exc_touches
#print axioms outside_nonempty
#print axioms component_two
#print axioms components_lt
#print axioms two_exceptions
#print axioms meets
#print axioms one_field
#print axioms no_triangle
#print axioms seven_bases
#print axioms fields_eq
#print axioms cosField_quadratic
#print axioms ck_meets_c
#print axioms needed_needed
end

section
#print axioms TwoAxes.exists_chart
#print axioms TwoAxes.ncard_boundary
#print axioms TwoAxes.hasOddWalk_iff
#print axioms TwoAxes.connected_odd
#print axioms TwoAxes.no_collision_degree
#print axioms TwoAxes.smallest_degree
#print axioms TwoAxes.smallest_components
#print axioms TwoAxes.Examples.ck_met
#print axioms TwoAxes.Examples.smallest_met
#print axioms TwoAxes.Examples.neighbours_needed
end

section
#print axioms AngleTables.private_rows
#print axioms AngleTables.centre_table_of
#print axioms AngleTables.restBounds
#print axioms AngleTables.localBounds
#print axioms AngleTables.extraPairs
#print axioms AngleTables.line_six
#print axioms AngleTables.piece_sound
#print axioms AngleTables.cov_sound
#print axioms AngleTables.private_task
#print axioms AngleTables.centre_task
#print axioms AngleTables.frame_exists
#print axioms AngleTables.row2_not_void
#print axioms AngleTables.refuses
end

section
open LowMates LowMates.Examples
#print axioms extends_iff
#print axioms zero_of_low
#print axioms lowMates_25
#print axioms exists_mate_four
#print axioms exists_mate_exactly_four
#print axioms exists_cover
#print axioms IsCover.covered
#print axioms IsCover.degree
#print axioms IsCover.private_row
#print axioms IsCover.private_contact
#print axioms IsCover.counts
#print axioms LeastOne.degree
#print axioms LeastOne.counts
#print axioms degree_four_24
#print axioms degree_four_mate
#print axioms ex25
#print axioms not_coverSearch_25
#print axioms ex47
#print axioms not_lowMatesNeed_48
#print axioms pairsSearch_21
#print axioms lowMates_25_top
#print axioms lowMates_23
end

section
#print axioms SevenPairs.three_graphs
#print axioms SevenPairs.large11
#print axioms SevenPairs.run_sound
#print axioms SevenPairs.Outside.shows
#print axioms SevenPairs.piece_independent
#print axioms SevenPairs.piece_normal
#print axioms SevenPairs.piece_pattern
#print axioms SevenPairs.bases_others
#print axioms SevenPairs.not_fourteen
#print axioms SevenPairs.piece_sixteen
#print axioms SevenPairs.nothing_outside_fifteen
#print axioms SevenPairs.reached_least
#print axioms SevenPairs.exists_order
#print axioms SevenPairs.recover
#print axioms SevenPairs.recover_fifteen
#print axioms SevenPairs.any_fifteen
#print axioms SevenPairs.any_nine
#print axioms SevenPairs.table
#print axioms SevenPairs.counts
#print axioms SevenPairs.seven_forbidden
#print axioms SevenPairs.known
#print axioms SevenPairs.cosines_fifteen
#print axioms SevenPairs.Examples.critical_exists
#print axioms SevenPairs.Examples.no_six
#print axioms SevenPairs.Examples.needs_critical
#print axioms SevenPairs.Examples.noPlacement_applies
#print axioms SevenPairs.Examples.bound_needed
end

section
#print axioms FrameRings.exists_consistent
#print axioms FrameRings.exists_consistent_iff
#print axioms FrameRings.extend_fixed
#print axioms FrameRings.all_but_two
#print axioms FrameRings.closed_walks
#print axioms FrameRings.frameTough_of_two_edges
#print axioms FrameRings.frameTough_of_noCut
#print axioms FrameRings.exists_frame_cycle
#print axioms FrameRings.exists_rayFrame_cycle
#print axioms FrameRings.colourable_iff
#print axioms FrameRings.ring_of_shortest
#print axioms FrameRings.ring_of_incidence
#print axioms FrameRings.isKS_iff_cycles
#print axioms FrameRings.ring_of_two_edges
#print axioms FrameRings.hasRings_of_smallest
#print axioms FrameRings.hasRings_41
#print axioms FrameRings.hasRings_38
#print axioms FrameRings.easy_bound
#print axioms FrameRings.exists_shortest
#print axioms FrameRings.frame_eq_of_sameFrame
#print axioms FrameRings.common_unique
#print axioms FrameRings.circles_apart
#print axioms FrameRings.circles_near
#print axioms FrameRings.Examples.exists_system
#print axioms FrameRings.Examples.half_sharp
#print axioms FrameRings.Examples.easy_sharp
#print axioms FrameRings.Examples.four_slots
#print axioms FrameRings.Examples.cut_point
#print axioms FrameRings.turning_add
end

section
#print axioms EightMargin.margin_eight
#print axioms EightMargin.margin_eight'
#print axioms EightMargin.cap_one_degree
#print axioms EightMargin.two_degrees
#print axioms EightMargin.larger_angle
#print axioms EightMargin.larger_cap
#print axioms EightMargin.nine_bases
#print axioms EightMargin.nine_bases_two
#print axioms EightMargin.eight_contexts
#print axioms EightMargin.not_forced
#print axioms EightMargin.contexts
#print axioms EightMargin.forces_met
#print axioms EightMargin.not_twentytwo
#print axioms EightMargin.normal_needed
#print axioms EightMargin.search_finds
#print axioms EightMargin.tables_refuse
end

section
open TwoMoreLines
#print axioms noTwoPairs
#print axioms noPath
#print axioms noLines
#print axioms five_lines
#print axioms extra_le_32
#print axioms extra_le_34
#print axioms extraPairs
#print axioms target_count
#print axioms centre_near_mate
#print axioms Cut.extra_le
#print axioms Labelled.extra_le
#print axioms Labelled.card_rays
#print axioms Examples.line3_colourable
#print axioms Examples.line5_colourable
#print axioms Examples.disjoint_met
#print axioms Examples.contactBound_two
#print axioms Examples.contactBound_nine
end

section
#print axioms EssentialBases.Srch.peres.none
#print axioms EssentialBases.Srch.cubic.none
#print axioms EssentialBases.equalitySearch
#print axioms EssentialBases.needed_listed
#print axioms EssentialBases.peres_needed
#print axioms EssentialBases.cubic_needed
#print axioms EssentialBases.contact_of_essential
#print axioms EssentialBases.kinds_six
#print axioms EssentialBases.rays_of_system
#print axioms EssentialBases.copy_of_rays
#print axioms EssentialBases.Copy.frame
#print axioms EssentialBases.classification
#print axioms EssentialBases.contact_iff
#print axioms EssentialBases.six_away
#print axioms EssentialBases.essential_six
#print axioms EssentialBases.essential_six_size
#print axioms EssentialBases.seven_through_32
#print axioms EssentialBases.seven_if_twelve
#print axioms EssentialBases.essential_of_minimal
#print axioms EssentialBases.essential_of_private
#print axioms EssentialBases.Copy.surjective
#print axioms EssentialBases.critical_six
#print axioms EssentialBases.private_seven
#print axioms EssentialBases.meeting_sum
#print axioms EssentialBases.four_untouched
#print axioms EssentialBases.meeting_thirteen
#print axioms EssentialBases.essential_of_disjoint
#print axioms EssentialBases.six_have_many
#print axioms EssentialBases.at_most_one
#print axioms EssentialBases.seven_but_one
#print axioms EssentialBases.essential_multiplicities
#print axioms EssentialBases.meeting_fourteen
#print axioms EssentialBases.six_through_thirty
#print axioms EssentialBases.Examples.peres_attains
#print axioms EssentialBases.Examples.peres_critical
#print axioms EssentialBases.Examples.optional_not_essential
#print axioms EssentialBases.Examples.two_sharp
#print axioms EssentialBases.Examples.needs_uncolourable
#print axioms EssentialBases.Examples.cubic_attains
end

section
open OddRings
#print axioms bounds_nonneg
#print axioms bounds
#print axioms bound_one
#print axioms total_gt
#print axioms exists_small
#print axioms negative_product
#print axioms negative_product_strict
#print axioms product_invariant
#print axioms regular_attains
#print axioms exists_regular
#print axioms equality_one
#print axioms equality_two
#print axioms equality_three
#print axioms regular_unique
#print axioms infimum
#print axioms best_gt
#print axioms best_lt
#print axioms best_anti
#print axioms best_limit
#print axioms half_concave
#print axioms quarter_turn
#print axioms quarter_turn_any
#print axioms regroup
#print axioms overlap
#print axioms overlap_price
#print axioms three_exact
#print axioms five_nonneg
#print axioms negative_exists
#print axioms nine_sharp
#print axioms even_fails
#print axioms positive_less
#print axioms zero_turns
#print axioms three_quarters
#print axioms isRing_iff
end

section
#print axioms TwoTerminals.thresholds
#print axioms TwoTerminals.one_base
#print axioms TwoTerminals.two_bases
#print axioms TwoTerminals.three_bases
#print axioms TwoTerminals.four_bases
#print axioms TwoTerminals.uncolourable_pairs
#print axioms TwoTerminals.root_unique
#print axioms TwoTerminals.p4_root
#print axioms TwoTerminals.sharp_two
#print axioms TwoTerminals.sharp_three
#print axioms TwoTerminals.sharp_four
#print axioms TwoTerminals.sharp_of_zero
#print axioms TwoTerminals.Blk.lt_645
#print axioms TwoTerminals.forced_start
#print axioms TwoTerminals.classification
#print axioms TwoTerminals.two_reduced
#print axioms TwoTerminals.necessary_patterns
#print axioms TwoTerminals.pattern_start
#print axioms TwoTerminals.five_bases
#print axioms TwoTerminals.five_bases_sqrt_two
#print axioms TwoTerminals.uncolourable_five
#print axioms TwoTerminals.uncolourable_five_angle
#print axioms TwoTerminals.Examples.three_fifths
#print axioms TwoTerminals.Examples.not_below
#print axioms TwoTerminals.Examples.hypotheses_met
#print axioms TwoTerminals.Examples.three_reduced_fail
end

section
#print axioms HalfTurn.within_val
#print axioms HalfTurn.pi_le_cost
#print axioms HalfTurn.loop_lt
#print axioms HalfTurn.equality
#print axioms HalfTurn.pi_le_turning
#print axioms HalfTurn.pi_lt_turning
#print axioms HalfTurn.halfTurn
#print axioms HalfTurn.ring_half
#print axioms HalfTurn.rings_of_noCut
#print axioms HalfTurn.rings_of_smallest
#print axioms HalfTurn.Examples.split_sharp
#print axioms HalfTurn.Examples.strict_needs_different
#print axioms HalfTurn.Examples.needs_pivot
#print axioms HalfTurn.Examples.needs_all
#print axioms HalfTurn.cycles_iff
#print axioms HalfTurn.can_cycle_iff
#print axioms HalfTurn.must_cycle_iff
#print axioms HalfTurn.five_bounds
#print axioms HalfTurn.more_than_190
#print axioms HalfTurn.exists_ring
#print axioms HalfTurn.five_pivots
#print axioms HalfTurn.lower_sharp
#print axioms HalfTurn.upper_sharp
#print axioms HalfTurn.not_all_cycle
#print axioms HalfTurn.turnSum_le
#print axioms HalfTurn.le_turnSum
#print axioms HalfTurn.loss_le
#print axioms HalfTurn.le_loss
#print axioms HalfTurn.ck_counts
#print axioms HalfTurn.peres_counts
#print axioms HalfTurn.ck_assignments
#print axioms HalfTurn.peres_assignments
end

section
#print axioms TwoRings.two_rings_shortest
#print axioms TwoRings.two_disjoint_rings
#print axioms TwoRings.cycle_off_plane
#print axioms TwoRings.cycle_off_two
#print axioms TwoRings.exists_core_off
#print axioms TwoRings.two_disjoint_cycles
#print axioms TwoRings.two_incidence_cycles
#print axioms TwoRings.switch_two
#print axioms TwoRings.IsPolygon.count
#print axioms TwoRings.path_simple
#print axioms TwoRings.turn_simple
#print axioms TwoRings.no_common_arc
#print axioms TwoRings.Examples.exists_system
#print axioms TwoRings.Examples.six_not_enough
#print axioms TwoRings.Examples.two_needed
end

section
#print axioms LastPattern.noPathAndPoint
#print axioms LastPattern.noLineFour
#print axioms LastPattern.reduction
#print axioms LastPattern.Position.conditions
#print axioms LastPattern.forms_complete
#print axioms LastPattern.Named.exists_frame
#print axioms LastPattern.four_lines
#print axioms LastPattern.two_lines
#print axioms LastPattern.triangle_of_centres
#print axioms LastPattern.line_six_ge
#print axioms LastPattern.lineSixAtMost35_of
#print axioms LastPattern.Examples.line4_colourable
#print axioms LastPattern.Examples.search_needs_conditions
end

section
#print axioms SevenApart30.blocked_of
#print axioms SevenApart30.weights_of
#print axioms SevenApart30.planes_of
#print axioms SevenApart30.table_six
#print axioms SevenApart30.words_six
#print axioms SevenApart30.paired_card
#print axioms SevenApart30.six_of
#print axioms SevenApart30.seven_remain
#print axioms SevenApart30.seven_away
#print axioms SevenApart30.base_sum
#print axioms SevenApart30.square_sum
#print axioms SevenApart30.pair_bound
#print axioms SevenApart30.seven_multiplicities
#print axioms SevenApart30.twelve_bullet
#print axioms SevenApart30.thirteen_bullet
#print axioms SevenApart30.fourteen_bullet
#print axioms SevenApart30.table_seven
#print axioms SevenApart30.words_seven
#print axioms SevenApart30.Centre.escape
#print axioms SevenApart30.Centre.contact
#print axioms SevenApart30.Centre.five
#print axioms SevenApart30.Centre.star
#print axioms SevenApart30.Centre.form
#print axioms SevenApart30.three_cases
#print axioms SevenApart30.private_ray
#print axioms SevenApart30.eight_left
#print axioms SevenApart30.shared_paths
#print axioms SevenApart30.outside_neighbour
#print axioms SevenApart30.private_large
#print axioms SevenApart30.Examples.order_needed
#print axioms SevenApart30.Examples.conditions_met
#print axioms SevenApart30.Examples.forms_needed
#print axioms SevenApart30.Examples.five_needed
#print axioms SevenApart30.Examples.contact_needed
end

section
#print axioms EightPairs.signsFit
#print axioms EightPairs.exists_inOrder
#print axioms EightPairs.built_core
#print axioms EightPairs.exists_case
#print axioms EightPairs.not_sixteen
#print axioms EightPairs.piece_eighteen
#print axioms EightPairs.Case.independent
#print axioms EightPairs.Case.disjoint_records
#print axioms EightPairs.Case.forced_adj
#print axioms EightPairs.both_one_iff
#print axioms EightPairs.reached_kRays
#print axioms EightPairs.allField_eq
#print axioms EightPairs.recover
#print axioms EightPairs.recover_seventeen
#print axioms EightPairs.twelve_of_twentynine
#print axioms EightPairs.thirteen_of_thirty
#print axioms EightPairs.any_seventeen
#print axioms EightPairs.coordinates_seventeen
#print axioms EightPairs.known
#print axioms EightPairs.cosines_seventeen
#print axioms EightPairs.Examples.good_case
#print axioms EightPairs.Examples.good_refuted
#print axioms EightPairs.Examples.two_normals_needed
end

section
#print axioms ThirteenHoles.thirteen_bases
#print axioms ThirteenHoles.pentagon_of_thirteen
#print axioms ThirteenHoles.two_holes_of_thirteen
#print axioms ThirteenHoles.no_all_thirteen
#print axioms ThirteenHoles.contacts
#print axioms ThirteenHoles.one_dir
#print axioms ThirteenHoles.Check.row_check
#print axioms ThirteenHoles.Check.all_runs
#print axioms ThirteenHoles.Examples.met
#print axioms ThirteenHoles.Examples.count_needed
#print axioms ThirteenHoles.Examples.pairs_needed
#print axioms ThirteenHoles.Examples.open28
#print axioms ThirteenHoles.Examples.conclusion_fails
end

section
#print axioms TwoThreefold.placed_of
#print axioms TwoThreefold.touched_card
#print axioms TwoThreefold.touched_pair
#print axioms TwoThreefold.load_bound
#print axioms TwoThreefold.pair_load_bound
#print axioms TwoThreefold.sides_add_free
#print axioms TwoThreefold.groups_of
#print axioms TwoThreefold.private_extra
#print axioms TwoThreefold.normal_extra
#print axioms TwoThreefold.Placed.one_normal
#print axioms TwoThreefold.Placed.one_side
#print axioms TwoThreefold.Placed.side_words
#print axioms TwoThreefold.Placed.triple_words
#print axioms TwoThreefold.Placed.blocked_octant
#print axioms TwoThreefold.Placed.card_rays
#print axioms TwoThreefold.Form.count
#print axioms TwoThreefold.Twelve.form_of
#print axioms TwoThreefold.Twelve.no_base_331
#print axioms TwoThreefold.Twelve.threefold_apart
#print axioms TwoThreefold.Twelve.seven_is_322
#print axioms TwoThreefold.Twelve.base_total
#print axioms TwoThreefold.side_of_many
#print axioms TwoThreefold.words_of
#print axioms TwoThreefold.Twelve.at_most_four
#print axioms TwoThreefold.Examples.geometry_met
#print axioms TwoThreefold.Examples.order_needed
end

section
open SingleOrbit
#print axioms extend
#print axioms local_test
#print axioms local_test_exact
#print axioms local_test_text
#print axioms central_exists
#print axioms Orbit.inv
#print axioms central_unique
#print axioms no_inverse
#print axioms no_ratio
#print axioms central_neighbour
#print axioms no_triple
#print axioms flip_sq
#print axioms no_obstruction
#print axioms odd_colourable
#print axioms no_chars
#print axioms odd_colourable_two
#print axioms half_colourable
#print axioms single_orbit
#print axioms single_orbit_from
#print axioms single_orbit_markov
#print axioms orbit_supports_iff
#print axioms met
#print axioms one_orbit_needed
#print axioms uncolourable_needed
#print axioms half_not_third
end

section
#print axioms SecondSphere.second_sphere
#print axioms SecondSphere.second_sphere_graph
#print axioms SecondSphere.two_far
#print axioms SecondSphere.price
#print axioms SecondSphere.Swap.eight
#print axioms SecondSphere.Sys.degree
#print axioms SecondSphere.second_sphere_eleven
#print axioms SecondSphere.Examples.met
#print axioms SecondSphere.Examples.uncolourable_needed
end

section
#print axioms PolePair.extra_pair_colourable
#print axioms PolePair.extra_pair_colourable'
#print axioms PolePair.exists_poles
#print axioms PolePair.Poles.form_of
#print axioms PolePair.Poles.section_one
#print axioms PolePair.extra_total
#print axioms PolePair.side_exists
#print axioms PolePair.load_bound4
#print axioms PolePair.missed_octant
#print axioms PolePair.Form.count
#print axioms PolePair.Form.side_words
#print axioms PolePair.Form.triple_words
#print axioms PolePair.Form.three_blocks
#print axioms PolePair.beside_maximal
#print axioms PolePair.not_both_maximal
#print axioms PolePair.not_both_maximal_all
#print axioms PolePair.Examples.hypotheses_met
#print axioms PolePair.Examples.geometry_met
#print axioms PolePair.Examples.twelve_needed
end

section
#print axioms ThreeStars.away_count
#print axioms ThreeStars.System.rule_V
#print axioms ThreeStars.System.rule_B
#print axioms ThreeStars.System.no_target
#print axioms ThreeStars.System.two_le
#print axioms ThreeStars.Stars.load_eq
#print axioms ThreeStars.Stars.wing_count
#print axioms ThreeStars.Stars.arrow
#print axioms ThreeStars.Stars.centre_le3
#print axioms ThreeStars.Stars.arrows_le
#print axioms ThreeStars.Stars.ineq_one
#print axioms ThreeStars.Stars.ineq_two
#print axioms ThreeStars.Stars.range
#print axioms ThreeStars.Stars.ones_ge
#print axioms ThreeStars.any_marks
#print axioms ThreeStars.cost_private
#print axioms ThreeStars.centre_angles
#print axioms ThreeStars.contacts_at
#print axioms ThreeStars.untouched_eq
#print axioms ThreeStars.Stars.total_raw
#print axioms ThreeStars.Stars.U_eq
#print axioms ThreeStars.Stars.private_total
#print axioms ThreeStars.no_stars
#print axioms ThreeStars.CheckedBound.all
#print axioms ThreeStars.atMostTwo
#print axioms ThreeStars.no_stars_caps
#print axioms ThreeStars.twofold
#print axioms ThreeStars.Examples.peres
#print axioms ThreeStars.Examples.cost_real
end

section
open ThreeTerminals
#print axioms ex111
#print axioms ex110
#print axioms ex100
#print axioms ex000
#print axioms ex17
#print axioms tt_unique
#print axioms ex15
#print axioms root_unique
#print axioms cubicQ_irreducible
#print axioms field15
#print axioms field15_degree
#print axioms all_ones_card
#print axioms four_bases
#print axioms lower000_bases'
#print axioms rigid15
#print axioms no13a
#print axioms no13b
#print axioms no13c
#print axioms no14
#print axioms signsPossible
#print axioms search14
#print axioms search15
#print axioms short_clauses
#print axioms clause_bases
#print axioms lower000_rays
#print axioms one_missing
#print axioms one_missing_sharp
#print axioms nae_bounds
#print axioms nae_sharp
#print axioms nae_tradeoff
#print axioms nae_unique
#print axioms pairs_needed
#print axioms four_sharp
#print axioms graph_thirteen
#print axioms search16_premises
end

section
#print axioms FourTiesColour.localBounds
#print axioms FourTiesColour.noSystem
#print axioms FourTiesColour.hasColouring
#print axioms FourTiesColour.notThreeLoose
end

section
open NineCuts
#print axioms six_bases
#print axioms budget
#print axioms two_crossing_edges
#print axioms connected_after_deletion
#print axioms ten_or_eleven_uses
#print axioms uncolourable_connected
#print axioms uncolourable_six
#print axioms TreeSuffices.add
#print axioms six_suffice
#print axioms first_at_45
#print axioms zero_from_thirteen
#print axioms thirteen
#print axioms tree_table
#print axioms six_optimal
#print axioms not_level_fourteen
#print axioms six_not_below
#print axioms forcing_needed
#print axioms tests_refuse
#print axioms exact_optimum
#print axioms Θ_unique
#print axioms level_of_bounds
#print axioms longest_list
#print axioms rest_excludes
#print axioms five_reach
#print axioms more_reach
end

section
#print axioms PentagonCut.pentagon_eleven
#print axioms PentagonCut.cut_sides
#print axioms PentagonCut.pentagon_twelve
#print axioms PentagonCut.pentagon_thirty
#print axioms PentagonCut.sixBases
#print axioms PentagonCut.typeTable
#print axioms PentagonCut.six_six
#print axioms PentagonCut.IsCut.three_ten
#print axioms PentagonCut.IsCut.special
#print axioms PentagonCut.two_components
#print axioms PentagonCut.octants
#print axioms PentagonCut.room
#print axioms PentagonCut.near_eq
#print axioms PentagonCut.forced_neighbour
#print axioms PentagonCut.connected_of_forcedPair
#print axioms PentagonCut.forcedPair_of_count
#print axioms PentagonCut.conflict_mass
#print axioms PentagonCut.incidences
#print axioms PentagonCut.extra_budget
#print axioms PentagonCut.all_but_nine
#print axioms PentagonCut.six_single
#print axioms PentagonCut.Examples.disconnected
#print axioms PentagonCut.Examples.table_refuses
end

section
open SevenFrames
#print axioms sevenApart
#print axioms sevenOnePair
#print axioms sevenBases
#print axioms linked_le_six
#print axioms cover_large
#print axioms pairs_large
#print axioms shown_shared
#print axioms shared_counts
#print axioms two_centres
#print axioms four_contacts
#print axioms contact_unique
#print axioms no_two_repetitions
#print axioms no_square
#print axioms mates_not_orth
#print axioms shared_equiv
#print axioms entry_eq_minor
#print axioms contact_signs
#print axioms shared_signs
#print axioms contact_costs
#print axioms count_contact
#print axioms count_shared
#print axioms both_signs
#print axioms certSound
#print axioms seven_without_contact
#print axioms five_linked
#print axioms six_linked_mixed
end

section
#print axioms ThreeForced.main_055d
#print axioms ThreeForced.main_055f
#print axioms ThreeForced.deleted_impossible
#print axioms ThreeForced.two_extra
#print axioms ThreeForced.rest_of_private
#print axioms ThreeForced.exists_deleted
#print axioms ThreeForced.three_winners
#print axioms ThreeForced.count_main_of
#print axioms ThreeForced.centres_lt
#print axioms ThreeForced.cover_false
#print axioms ThreeForced.cover_one
#print axioms ThreeForced.three_ok
#print axioms ThreeForced.third_sharp
end

section
#print axioms ElevenThrough28.colourable28
#print axioms ElevenThrough28.covered29
#print axioms ElevenThrough28.all_graphs
#print axioms ElevenThrough28.graphOk_sound
#print axioms ElevenThrough28.no_centres
#print axioms ElevenThrough28.pentagon
#print axioms ElevenThrough28.six_loose
#print axioms ElevenThrough28.total_count
#print axioms ElevenThrough28.centres_le_four
#print axioms ElevenThrough28.twelve_bases
#print axioms ElevenThrough28.Examples.bound_needed
#print axioms ElevenThrough28.Examples.pent_met
#print axioms ElevenThrough28.Examples.noTransverse_bites
end

section
#print axioms OrdinaryStars.Stars.load_eq
#print axioms OrdinaryStars.Stars.arrow
#print axioms OrdinaryStars.Stars.hi_le
#print axioms OrdinaryStars.Stars.s_le
#print axioms OrdinaryStars.Stars.values
#print axioms OrdinaryStars.Stars.big
#print axioms OrdinaryStars.Stars.bigs_le
#print axioms OrdinaryStars.Stars.sum_H
#print axioms OrdinaryStars.Stars.ineq
#print axioms OrdinaryStars.Stars.ineq_text
#print axioms OrdinaryStars.Stars.range
#print axioms OrdinaryStars.Stars.ones_ge
#print axioms OrdinaryStars.band_le
#print axioms OrdinaryStars.wloss_restore
#print axioms OrdinaryStars.cost_any
#print axioms OrdinaryStars.Stars.cost_high
#print axioms OrdinaryStars.Stars.cost_two
#print axioms OrdinaryStars.Stars.total_raw
#print axioms OrdinaryStars.Stars.U_eq
#print axioms OrdinaryStars.Stars.private_total
#print axioms OrdinaryStars.Stars.absurd_caps
#print axioms OrdinaryStars.exists_stars
#print axioms OrdinaryStars.atMostTwo29
#print axioms OrdinaryStars.atMostTwoBoth
#print axioms OrdinaryStars.no_stars_caps
#print axioms OrdinaryStars.twofold29
#print axioms OrdinaryStars.ineq_link
#print axioms OrdinaryStars.Examples.peres
#print axioms OrdinaryStars.Examples.margins
#print axioms OrdinaryStars.Examples.forced_needed
#print axioms OrdinaryStars.Examples.cost_real
end

section
open FrameCover
#print axioms item1
#print axioms item2
#print axioms δ_gt
#print axioms item3
#print axioms b_num
#print axioms b_eq
#print axioms exists_uniform
#print axioms covering'
#print axioms covering_25
#print axioms pole_tests
#print axioms pole_general
#print axioms exists_selection
#print axioms K_small
#print axioms weights
#print axioms spin_all
#print axioms double_cover
#print axioms sh_slice
#print axioms sharp
#print axioms uncolourable_needed
#print axioms Rows.ck_uncol
#print axioms Rows.pe_uncol
#print axioms Rows.row1
#print axioms Rows.row2
#print axioms Rows.row3
#print axioms Rows.row4
end

section
open FourLoose
#print axioms one_parameter
#print axioms failure_needs
#print axioms split_same
#print axioms pattern
#print axioms fail_block
#print axioms graph_zero
#print axioms cover_generic
#print axioms cover_root
#print axioms cover_test
#print axioms the_theorem
#print axioms at_most_three
#print axioms the_theorem_of
#print axioms at_most_three_of
#print axioms Examples.hypotheses_met
#print axioms Examples.three_forbidden
end

section
#print axioms SeparatedTargets.forced
#print axioms SeparatedTargets.forcesOne
#print axioms SeparatedTargets.target_neighbour
#print axioms SeparatedTargets.target_private
#print axioms SeparatedTargets.same_target
#print axioms SeparatedTargets.targets_distinct
#print axioms SeparatedTargets.mate_never
#print axioms SeparatedTargets.not_source_base
#print axioms SeparatedTargets.no_select
#print axioms SeparatedTargets.card_two
#print axioms SeparatedTargets.base_two
#print axioms SeparatedTargets.mate_two_extra
#print axioms SeparatedTargets.mate_one_extra
#print axioms SeparatedTargets.mate_cases
#print axioms SeparatedTargets.no_centre_of_ten
#print axioms SeparatedTargets.centre_two_extra
#print axioms SeparatedTargets.centre_isolated
#print axioms SeparatedTargets.deg_ge
#print axioms SeparatedTargets.source_deg
#print axioms SeparatedTargets.source_of
#print axioms SeparatedTargets.source_iff
#print axioms SeparatedTargets.four_of_two_extra
#print axioms SeparatedTargets.mate_deg
#print axioms SeparatedTargets.mate_deg_or
#print axioms SeparatedTargets.centre_deg
#print axioms SeparatedTargets.cubic_points_back
#print axioms SeparatedTargets.adjacent_mutual
#print axioms SeparatedTargets.base_ne
#print axioms SeparatedTargets.plane_general
#print axioms SeparatedTargets.margin_general
#print axioms SeparatedTargets.not_both_zero
#print axioms SeparatedTargets.card_dd
#print axioms SeparatedTargets.two_targets
#print axioms SeparatedTargets.still_in_base
#print axioms SeparatedTargets.common_outside
#print axioms SeparatedTargets.mutual_no_common
#print axioms SeparatedTargets.common_neighbour
#print axioms SeparatedTargets.disjoint_of_private
#print axioms SeparatedTargets.common_not_target
#print axioms SeparatedTargets.same_base_not_adj
#print axioms SeparatedTargets.no_common_base
#print axioms SeparatedTargets.exceptional_of
#print axioms SeparatedTargets.atMostTwo_of
#print axioms SeparatedTargets.same_base_of_path
#print axioms SeparatedTargets.not_three
#print axioms SeparatedTargets.target_deg_two
#print axioms SeparatedTargets.no_triangle
#print axioms SeparatedTargets.no_path_five
#print axioms SeparatedTargets.targets_paths
#print axioms SeparatedTargets.mutual_isolated
#print axioms SeparatedTargets.sources_apart
#print axioms SeparatedTargets.path_alternates
#print axioms SeparatedTargets.path_four_bases
#print axioms SeparatedTargets.mem_sources
#print axioms SeparatedTargets.mem_targets
#print axioms SeparatedTargets.card_targets
#print axioms SeparatedTargets.one_or_two
#print axioms SeparatedTargets.split_targets
#print axioms SeparatedTargets.count_one
#print axioms SeparatedTargets.mutual_le
#print axioms SeparatedTargets.count_two
#print axioms SeparatedTargets.degrees
#print axioms SeparatedTargets.count_three
#print axioms SeparatedTargets.no_exceptional
#print axioms SeparatedTargets.listed_of
#print axioms SeparatedTargets.Eleven.listed
#print axioms SeparatedTargets.Eleven.source_iff
#print axioms SeparatedTargets.Eleven.private_or_centre
#print axioms SeparatedTargets.Eleven.section_one
#print axioms SeparatedTargets.Eleven.section_two
#print axioms SeparatedTargets.Eleven.three_sources
#print axioms SeparatedTargets.Eleven.quantitative
#print axioms SeparatedTargets.Eleven.atMostTwo
#print axioms SeparatedTargets.Eleven.counts
#print axioms SeparatedTargets.Eleven.counts_text
#print axioms SeparatedTargets.Eleven.paths
#print axioms SeparatedTargets.Eleven.mutual_pair
#print axioms SeparatedTargets.Eleven.alternation
#print axioms SeparatedTargets.no_centre_target
#print axioms SeparatedTargets.loose_target
#print axioms SeparatedTargets.CentrePath.symm
#print axioms SeparatedTargets.CentrePath.linked
#print axioms SeparatedTargets.CentrePath.no_extra
#print axioms SeparatedTargets.bases_same
#print axioms SeparatedTargets.numBases_same
#print axioms SeparatedTargets.shared_same
#print axioms SeparatedTargets.rules
#print axioms SeparatedTargets.extra_low
#print axioms SeparatedTargets.contact_high
#print axioms SeparatedTargets.ends_not_both
#print axioms SeparatedTargets.line_three_count
#print axioms SeparatedTargets.line_three_aux
#print axioms SeparatedTargets.line_three
#print axioms SeparatedTargets.section_four
#print axioms SeparatedTargets.Examples.source_iff_pointsTo
#print axioms SeparatedTargets.Examples.ck_adj
#print axioms SeparatedTargets.Examples.ck_mk
#print axioms SeparatedTargets.Examples.ck_source
#print axioms SeparatedTargets.Examples.ck_forced
#print axioms SeparatedTargets.Examples.eleven_needed_private
#print axioms SeparatedTargets.Examples.eleven_needed_disjoint
#print axioms SeparatedTargets.Examples.uncolourable_needed
#print axioms SeparatedTargets.restore
end

section
open ThirtyFiveContacts
#print axioms average_theorem
#print axioms average_count_theorem
#print axioms score_smul
#print axioms score_map
#print axioms measurable_score
#print axioms ties_null
#print axioms strict_ranking
#print axioms frames_invariant
#print axioms reduction_theorem
#print axioms all_angles_theorem
#print axioms count_theorem
#print axioms thirty_five
#print axioms thirty_five_ks
#print axioms price_theorem
#print axioms thirty_five_price
#print axioms heights
#print axioms test_mono
#print axioms Six.cos_ω
#print axioms Six.C_six_neg
#print axioms Six.C_ge
#print axioms Six.irrational
#print axioms Six.steps
#print axioms Six.mean_spin
#print axioms Six.C_eq_mean
#print axioms Examples.hypotheses_met
#print axioms Examples.not_clash_zero
#print axioms Examples.clash_one
#print axioms Examples.no_colouring_needed
#print axioms Examples.cMax_lt
end

section
#print axioms MarkovOrbit.at_least_31
#print axioms MarkovOrbit.at_least_31_markov
#print axioms MarkovOrbit.classification
#print axioms MarkovOrbit.classification_markov
#print axioms MarkovOrbit.through_32
#print axioms MarkovOrbit.exactly_31
#print axioms MarkovOrbit.exactly_33
#print axioms MarkovOrbit.met31
#print axioms MarkovOrbit.met33
#print axioms MarkovOrbit.stops_at_33
#print axioms MarkovOrbit.one_orbit_needed
#print axioms MarkovOrbit.test
#print axioms MarkovOrbit.Sys.ineq
end

section
open CommonMate
#print axioms pole_bound
#print axioms first_inequality
#print axioms both_eq
#print axioms second_inequality
#print axioms tight_iff
#print axioms equality_extra
#print axioms equality_mate
#print axioms equality_loads
#print axioms high_common_mate
#print axioms high_le_mul
#print axioms five
#print axioms six
#print axioms one_end
#print axioms sum_inequality
#print axioms two_ends
#print axioms twelve_example
#print axioms twelve_example_private
#print axioms four_needs_three
#print axioms five_of_low
#print axioms inequality_three
#print axioms inequality_three_twelve
#print axioms inequality_three_all
#print axioms private_total
#print axioms private_ordinary
#print axioms nine_zero
#print axioms drop_private
#print axioms two_extra
#print axioms three_extra
#print axioms two_or_three
#print axioms low_contact
#print axioms low_contact_twelve
#print axioms Examples.ck_two
#print axioms Examples.ck_one
#print axioms Examples.ck_four
#print axioms Examples.none_sharp
#print axioms Examples.forced_needed
end

section
#print axioms SwitchCycles.optimum
#print axioms SwitchCycles.decompose
#print axioms SwitchCycles.min_eq_max
#print axioms SwitchCycles.board_cover
#print axioms SwitchCycles.explicit
#print axioms SwitchCycles.witness
#print axioms SwitchCycles.antichain
#print axioms SwitchCycles.min_assignment
#print axioms SwitchCycles.turn_eq
#print axioms SwitchCycles.edgePrice_eq
#print axioms SwitchCycles.min_price
#print axioms SwitchCycles.exists_pole
#print axioms SwitchCycles.cover_generic
#print axioms SwitchCycles.generic_rings
#print axioms SwitchCycles.long_ring
#print axioms SwitchCycles.generic_witness
#print axioms SwitchCycles.ks_rings
#print axioms SwitchCycles.ks_long_ring
#print axioms SwitchCycles.groups_selection
#print axioms SwitchCycles.groups_cover
#print axioms SwitchCycles.groups_witness
#print axioms SwitchCycles.demand_five
#print axioms SwitchCycles.five_cycle
#print axioms SwitchCycles.five_components
#print axioms SwitchCycles.components_le
#print axioms SwitchCycles.forced_cover
#print axioms SwitchCycles.can_be_zero
#print axioms SwitchCycles.five_untouched_cycle
#print axioms SwitchCycles.five_untouched_components
#print axioms SwitchCycles.two_of_repeated
#print axioms SwitchCycles.Examples.ck_thirteen
#print axioms SwitchCycles.Examples.bound_fails
#print axioms SwitchCycles.Examples.five_met
end

section
#print axioms ExceptionalTurn.part_one
#print axioms ExceptionalTurn.part_two
#print axioms ExceptionalTurn.part_two_sharp
#print axioms ExceptionalTurn.part_three
#print axioms ExceptionalTurn.sharp_weights
#print axioms ExceptionalTurn.examples
#print axioms ExceptionalTurn.turn_count
#print axioms ExceptionalTurn.turn_count_max
#print axioms ExceptionalTurn.term_le_max
#print axioms ExceptionalTurn.one_turn
#print axioms ExceptionalTurn.harmonic_count
#print axioms ExceptionalTurn.rule_count
#print axioms ExceptionalTurn.other_ge_psi
#print axioms ExceptionalTurn.F_lt_psi
#print axioms ExceptionalTurn.other_sharp
#print axioms ExceptionalTurn.rule_example
#print axioms ExceptionalTurn.JK_four
#print axioms ExceptionalTurn.D_four
#print axioms ExceptionalTurn.nine_count
#print axioms ExceptionalTurn.once_needed
#print axioms ExceptionalTurn.third_sharp
#print axioms ExceptionalTurn.cond_needed
#print axioms ExceptionalTurn.duplicates
#print axioms ExceptionalTurn.b_le_four
#print axioms ExceptionalTurn.summand_qE
#print axioms ExceptionalTurn.payments
#print axioms ExceptionalTurn.total_score
#print axioms ExceptionalTurn.inequality_general
#print axioms ExceptionalTurn.inequality_one
#print axioms ExceptionalTurn.thirty_six
#print axioms ExceptionalTurn.thirtySix_repeats
end

section
open ThirtySevenContacts
#print axioms joint_average
#print axioms edge_average
#print axioms joint_count
#print axioms winner_high
#print axioms two_choices
#print axioms almost_every_pole
#print axioms frames_row
#print axioms frames_any
#print axioms row_contacts
#print axioms rectangle
#print axioms row_many
#print axioms row_table_theorem
#print axioms any_order_theorem
#print axioms mates_in_two
#print axioms shape_36
#print axioms contacts_from
#print axioms thirty_seven_two_rows
#print axioms thirty_seven
#print axioms thirty_seven_searches
#print axioms thirty_seven_ks
#print axioms oneHighRay_of_text
#print axioms Examples.rect_one
#print axioms Examples.not_two_zero
#print axioms Examples.not_height_zero
#print axioms Examples.not_any_zero
#print axioms Examples.count_fails
#print axioms Examples.star_met
#print axioms Examples.margins
end

section
open TwelveThroughThirty
#print axioms twelve_bases
#print axioms colouring
#print axioms reduction
#print axioms eight_untouched
#print axioms row_1011
#print axioms noPath
#print axioms PathNames.extra_ge
#print axioms PathNames.extra_le
#print axioms PathNames.missed_five
#print axioms PathNames.form
#print axioms noThree
#print axioms Separate.missed_le
#print axioms Separate.good_wing
#print axioms Separate.form
#print axioms noEdge
#print axioms PairNames.missed_le
#print axioms PairNames.thirty
#print axioms PairNames.form
#print axioms missing_sum
#print axioms placed_swap
#print axioms placed_sign
end

section
#print axioms SmallCuts.three_edges
#print axioms SmallCuts.PrivateBase.card
#print axioms SmallCuts.PrivateBase.private
#print axioms SmallCuts.PrivateBase.cut
#print axioms SmallCuts.leave_out
#print axioms SmallCuts.clifton_inside
#print axioms SmallCuts.implies_exact
#print axioms SmallCuts.IsClifton.typ
#print axioms SmallCuts.IsImplies.typ
#print axioms SmallCuts.equal_search
#print axioms SmallCuts.equal_zero
#print axioms SmallCuts.two_rays
#print axioms SmallCuts.Table2.angle
#print axioms SmallCuts.three_of_four
#print axioms SmallCuts.triple_base
#print axioms SmallCuts.four_edges
#print axioms SmallCuts.four_edges_small
#print axioms SmallCuts.five_across
#print axioms SmallCuts.Examples.clifton_real
#print axioms SmallCuts.Examples.implies_real
#print axioms SmallCuts.Examples.shapes_real
#print axioms SmallCuts.Examples.system
#print axioms SmallCuts.Examples.critical_needed
end

section
open WindingNumber
#print axioms gallai
#print axioms gallai_flow
#print axioms gallai_order
#print axioms gallai_dual
#print axioms dual_below
#print axioms gallai_exact
#print axioms cover_of_flow
#print axioms along_cut
#print axioms winding_eq
#print axioms any_order
#print axioms order_witness
#print axioms dual_colours
#print axioms quarter_turn
#print axioms pole_cover
#print axioms pole_witness
#print axioms price_winding
#print axioms ks_pole
#print axioms ks_pole_old
#print axioms slot_cover
#print axioms slot_witness
#print axioms slots_from_pole
#print axioms zero_from_slots
#print axioms slot_edgePrice
#print axioms forced_ray
#print axioms one_cycle
#print axioms five_contacts
#print axioms forced_ray_five
#print axioms moves_iff_count
#print axioms lonely_ray
#print axioms six_outside
#print axioms old_from_new
#print axioms old_bound
#print axioms Examples.pentagon
#print axioms Examples.lonely
#print axioms Examples.not_obtainable
#print axioms Examples.ck_least
#print axioms Examples.five_met
end

section
open DenseFifteen
#print axioms edge_table
#print axioms fewest_rays
#print axioms equal_ten
#print axioms equal_eleven
#print axioms cover_test15
#print axioms the_theorem
#print axioms geometry_alone
#print axioms loose_count
#print axioms Examples.eleven_exist
#print axioms Examples.hypotheses_met
#print axioms Examples.uncolourable_needed
#print axioms Examples.eleven_sharp
#print axioms Controls.leaf_tight
#print axioms Controls.heads_needed
end

section
#print axioms OneHighRay.one_high_ray
#print axioms OneHighRay.three_at_high
#print axioms OneHighRay.three_meet
#print axioms OneHighRay.at_most_two
#print axioms OneHighRay.High.colouring
#print axioms OneHighRay.closing
#print axioms OneHighRay.Pos.choose
#print axioms OneHighRay.Pos.two_two
#print axioms OneHighRay.High.sole
#print axioms OneHighRay.High.tough
#print axioms OneHighRay.Examples.met
#print axioms OneHighRay.Examples.met_colouring
#print axioms OneHighRay.Examples.ck_control
end

section
open ActivePairs
#print axioms nine_le
#print axioms contacts_le
#print axioms one_le_deg_of_needed
#print axioms one_le_deg
#print axioms repair
#print axioms inequality_two
#print axioms table_le
#print axioms two_low
#print axioms table_exact
#print axioms degree_sum
#print axioms count
#print axioms missing_ge
#print axioms two_cost
#print axioms pairs_card
#print axioms surplus_eq
#print axioms twofold_le
#print axioms inequality_three
#print axioms order_eq
#print axioms five_missing
#print axioms mates_le
#print axioms pairs_le_four
#print axioms table_twelve
#print axioms two_low_twelve
#print axioms all_private
#print axioms Examples.twelve_needed
#print axioms Examples.forbid_needed
#print axioms Examples.ck_met
#print axioms Examples.prices_refuse
end

section
open TwelveEquality
#print axioms main_copy
#print axioms main_system
#print axioms main_critical
#print axioms main_thirteen
#print axioms main_degree_base
#print axioms main_degree_pair
#print axioms main_degree_sum
#print axioms search
#print axioms critical_system
#print axioms copy_of_search
#print axioms Examples.both_occur
#print axioms Examples.needs_uncolourable
#print axioms Examples.ck_no_peres
#print axioms Examples.peres_no_ck
end

section
open HeightSupports
#print axioms HeightSupports.main_interval
#print axioms HeightSupports.support_interval
#print axioms HeightSupports.support_interval_active
#print axioms HeightSupports.span_bound
#print axioms HeightSupports.pair_bound
#print axioms HeightSupports.perp_bound
#print axioms HeightSupports.forbidSize_anti
#print axioms HeightSupports.forceSize_anti
#print axioms HeightSupports.can_meet
#print axioms HeightSupports.two_le_forbidSize
#print axioms HeightSupports.three_le_forceSize
#print axioms HeightSupports.ten_le
#print axioms HeightSupports.mate_support
#print axioms HeightSupports.one_less
#print axioms HeightSupports.sizes_le
#print axioms HeightSupports.mem_visit
#print axioms HeightSupports.pivot
#print axioms HeightSupports.rest_iff_maximal
#print axioms HeightSupports.visit_maximal
#print axioms HeightSupports.mem_propagate
#print axioms HeightSupports.on_exact
#print axioms HeightSupports.off_exact
#print axioms HeightSupports.omit_outside
#print axioms HeightSupports.forbid_read
#print axioms HeightSupports.force_read
#print axioms HeightSupports.all_supports
#print axioms HeightSupports.base_sum
#print axioms HeightSupports.pair_sum
#print axioms HeightSupports.path_rule
#print axioms HeightSupports.sound
#print axioms HeightSupports.narrow_sound
#print axioms HeightSupports.no_realisation
#print axioms HeightSupports.cost_ge
#print axioms HeightSupports.ends_from_supports
#print axioms HeightSupports.needs_edge
#print axioms HeightSupports.loadF_le
#print axioms HeightSupports.mate_case
#print axioms HeightSupports.extra_case
#print axioms HeightSupports.reduced_bound
#print axioms HeightSupports.reduced_twelve
#print axioms HeightSupports.ordinary_count
#print axioms HeightSupports.four_active
#print axioms HeightSupports.once_away
#print axioms HeightSupports.slots_eq_load
#print axioms HeightSupports.slots_count
#print axioms HeightSupports.upper_sharp
#print axioms HeightSupports.lower_sharp
#print axioms HeightSupports.active_needed
#print axioms HeightSupports.inactive_zero
#print axioms HeightSupports.omit_needs_member
#print axioms HeightSupports.five_ring
#print axioms HeightSupports.four_joined
end

section
open DirectedContacts
#print axioms restore
#print axioms directed_iff
#print axioms extends_erase
#print axioms DirectedContacts.discard
#print axioms reduces_iff
#print axioms nine_remain
#print axioms discarded_le
#print axioms one_le_of_nine
#print axioms one_le_of_needed
#print axioms core_unique
#print axioms exists_core
#print axioms ks_discarded
#print axioms twelve_two
#print axioms twelve_one
#print axioms other_contacts
#print axioms neighbour_mem
#print axioms example_twelve
#print axioms directed_formula
#print axioms dirDeg_formula
#print axioms threefold_one_le
#print axioms enlarged_directed
#print axioms payers_sum
#print axioms repair_directed
#print axioms inequality_two_directed
#print axioms table_directed
#print axioms two_dirLow
#print axioms two_dirLow_remain
#print axioms ks_two_dirLow
#print axioms dirDeg_le_deg
#print axioms lowPairs_sub_dirLow
#print axioms Examples.ck_two_discards
#print axioms Examples.ck_core_not_least
#print axioms Examples.zero_and_active_needed
#print axioms Examples.ck_formula
#print axioms Examples.ck_eleven
#print axioms Examples.count_from_the_occurrence
end

section
#print axioms ThirtySixContacts.cone_mean
#print axioms ThirtySixContacts.gap_formula
#print axioms ThirtySixContacts.gap_list
#print axioms ThirtySixContacts.win_lose
#print axioms ThirtySixContacts.two_sets
#print axioms ThirtySixContacts.centre_formula
#print axioms ThirtySixContacts.beat_eq
#print axioms ThirtySixContacts.both_ge
#print axioms ThirtySixContacts.quarter_bound
#print axioms ThirtySixContacts.deletion_bound
#print axioms ThirtySixContacts.four_rows
#print axioms ThirtySixContacts.triangle_loss
#print axioms ThirtySixContacts.turn_le
#print axioms ThirtySixContacts.local_scores
#print axioms ThirtySixContacts.inequality_one
#print axioms ThirtySixContacts.thirty_six
#print axioms ThirtySixContacts.PP_ge
#print axioms ThirtySixContacts.turn_region
#print axioms ThirtySixContacts.turn_point
#print axioms ThirtySixContacts.turn_not_trivial
end

section
open TwoHighStars
#print axioms geo
#print axioms groups
#print axioms four_triples
#print axioms ordinary_extra
#print axioms rule_B
#print axioms exists_form
#print axioms notTwoApart_of
#print axioms notTwoApart
#print axioms atMostOne_of
#print axioms atMostOne
#print axioms Control.rules
#print axioms Control.rules_met_A
#print axioms Control.rules_met_B
#print axioms Control.rules_met_C
#print axioms Control.rules_met_D
#print axioms Control.colouring_needed
#print axioms geometry_met
#print notTwoApart
#print atMostOne
#print DoubleSearch
#print NoForm
#print Interiors
#print NotTwoApart
#print AtMostOne
end

section
open OneLowPair
#print axioms rule_B
#print axioms gap_loss
#print axioms mate_extra
#print axioms leaf
#print axioms stars
#print axioms losses
#print axioms split
#print axioms forest
#print axioms outer_contact
#print axioms drop_two
#print axioms Setting.M_ge
#print axioms Setting.missing_three
#print axioms Setting.seven
#print axioms Setting.eight
#print axioms Setting.in_pair
#print axioms Setting.in_full
#print axioms Setting.two_active
#print axioms Setting.core
#print axioms Setting.one_low
#print axioms Setting.one_dirLow
#print axioms Setting.directed_eq
#print axioms Setting.two_side_rays
#print axioms Setting.two_contacts
#print axioms Setting.private_contacts
#print axioms setting_of
#print axioms one_low_pair
#print axioms Examples.uncolourable_needed
#print axioms Examples.twelve_needed
#print axioms Examples.forest_five
end

section
open FifthNeighbour
#print axioms fifth_neighbour
#print axioms ks_fifth_neighbour
#print axioms fourteen_rays
#print axioms busy_neighbour
#print axioms exactly_five
#print axioms five_horizontals
#print axioms busy_horizontal
#print axioms exists_conf
#print axioms Conf.shapes
#print axioms Conf.out_slope
#print axioms Conf.inn_slope
#print axioms Conf.together_right
#print axioms Conf.apart_right
#print axioms Conf.together_heights
#print axioms Conf.apart_heights
#print axioms completion
#print axioms sector
#print axioms products
#print axioms quadratic
#print axioms parity
#print axioms cubic
#print axioms Conf.not_together
#print axioms Conf.not_apart
#print axioms Examples.first_shape
#print axioms Examples.second_shape
#print axioms Examples.hypotheses_met
#print axioms Examples.six_occur
#print axioms Examples.angles_first
#print axioms Examples.angles_second
#print axioms Examples.both_needed
end

section
#print axioms NegativeSixth.section_two
#print axioms NegativeSixth.section_one
#print axioms NegativeSixth.section_three
#print axioms NegativeSixth.five_exact
#print axioms NegativeSixth.moment_of
#print axioms NegativeSixth.inequalityThree
#print axioms NegativeSixth.payments
#print axioms NegativeSixth.rewards_le
#print axioms NegativeSixth.sum_prices
#print axioms NegativeSixth.EE_bound
#print axioms NegativeSixth.total
#print axioms NegativeSixth.selection_any
#print axioms NegativeSixth.disjointCase
#print axioms NegativeSixth.thirtyNine
#print axioms NegativeSixth.Examples.identity_one
#print axioms NegativeSixth.Examples.identity_thirds
#print axioms NegativeSixth.Examples.rows_needed
#print axioms NegativeSixth.Examples.quarter_crude
#print axioms NegativeSixth.Examples.ck_moment
#print axioms NegativeSixth.Examples.local_zero
#print axioms NegativeSixth.Examples.local_two
end

section
open OneFullTriple
#print axioms blocks_iff
#print axioms exists_chain
#print axioms two_le_card
#print axioms overlap_le
#print axioms blocks_iff_overlap
#print axioms attained
#print axioms overlap_rays
#print axioms three_long
#print axioms Triple.claim
#print axioms Triple.of_plane
#print axioms Blocks.omit
#print axioms exists_root
#print axioms select
#print axioms select_pairs
#print axioms one_full_triple
#print axioms not_forces
#print axioms two_full
#print axioms one_full_of_forces
#print axioms nine_pairs
#print axioms sharp_rays
#print axioms eighteen
#print axioms nineteen
#print axioms nine_needed
#print axioms oneUntouched_again
#print axioms forces_nineteen
#print axioms not_basePrice_20
end

section
open BlockedCandidates
#print axioms main_29
#print axioms main_30
#print axioms main_30_six
#print axioms main_unconditional
#print axioms main_first
#print axioms main_second
#print axioms main_deleted
#print axioms second_any
#print axioms deleted_any
#print axioms twenty_nine_any
#print axioms thirty_any
#print axioms second_turn
#print axioms delete_cover
#print axioms centre_zero
#print axioms Examples.three_weak
#print axioms Examples.paired_weak
#print axioms Examples.three_not_trivial
#print axioms Examples.paired_not_trivial
#print axioms Examples.mark_not_trivial
#print axioms Examples.uncolourable_needed
end

section
#print axioms LensEstimate.proj_area
#print axioms LensEstimate.overlap_ge
#print axioms LensEstimate.quart_le
#print axioms LensEstimate.lens_trace
#print axioms LensEstimate.lens_lemma
#print axioms LensEstimate.lens_lemma_general
#print axioms LensEstimate.charge
#print axioms LensEstimate.count_pay
#print axioms LensEstimate.zero_row
#print axioms LensEstimate.ineq_three
#print axioms LensEstimate.ineq_four
#print axioms LensEstimate.disjoint_case
#print axioms LensEstimate.thirty_eight
#print axioms LensEstimate.exactly_38
#print axioms LensEstimate.Examples.equal_bases
#print axioms LensEstimate.Examples.level_five_fails
#print axioms LensEstimate.Examples.factor_37_fails
#print axioms LensEstimate.Examples.beyond
#print axioms LensEstimate.Examples.eleven_met
#print axioms LensEstimate.Examples.uncolourable_needed
#print axioms LensEstimate.Examples.local_there
#print axioms LensEstimate.Examples.charge_met
#print axioms LensEstimate.missed_cap_quarter
#print axioms LensEstimate.text_radii
#print axioms LensEstimate.missed
#print axioms LensEstimate.two_ge
#print axioms LensEstimate.two_loss
#print axioms LensEstimate.win_le
#print axioms LensEstimate.score_quarters
#print axioms LensEstimate.local_from_numbers
#print axioms LensEstimate.disjoint_case_numbers
#print axioms LensEstimate.thirty_eight_numbers
#print axioms LensEstimate.exactly_38_numbers
#print axioms LensEstimate.Examples.radii_trivial
#print axioms LensEstimate.Examples.radii_not_all
end

section
open ActiveProblem
#print axioms load_pair
#print axioms Names.unc
#print axioms Names.exists_minimal
#print axioms Names.form
#print axioms Names.card_slots
#print axioms shapes_complete
#print axioms lists_iso
#print axioms exists_names
#print axioms exists_form_five
#print axioms exists_form_four
#print axioms not_connected
#print axioms not_connected_thirty
#print axioms not_connected_one_mate
#print axioms needs_ordinary_mate
#print axioms needs_ordinary_mate'
#print axioms all_pairs
#print axioms extra_pairs
#print axioms load_pair_general
#print axioms cut_full_general
#print axioms cut_full
#print axioms cut_slot_general
#print axioms cut_slot
#print axioms rules_met
#print axioms numbers_needed
#print axioms no_heights
#print axioms no_form
#print axioms ck_pair_sharp
end

section
#print axioms SixPaths.path_test
#print axioms SixPaths.path_iff
#print axioms SixPaths.next_disjoint
#print axioms SixPaths.paths_of_labels
#print axioms SixPaths.many
#print axioms SixPaths.many_iff
#print axioms SixPaths.le_degree
#print axioms SixPaths.one_le
#print axioms SixPaths.two_cycles
#print axioms SixPaths.different_pairs
#print axioms SixPaths.overlap
#print axioms SixPaths.six_paths
#print axioms SixPaths.four_labels
#print axioms SixPaths.each_slot
#print axioms SixPaths.critical_degree
#print axioms SixPaths.section_three
#print axioms SixPaths.return_iff
#print axioms SixPaths.simultaneous
#print axioms SixPaths.transport
#print axioms SixPaths.Examples.ck_six
#print axioms SixPaths.Examples.ck_section_three
#print axioms SixPaths.Examples.no_path
#print axioms SixPaths.Examples.square_needed
end

section
open SixNeighbours
#print axioms six_neighbours_31
#print axioms six_neighbours
#print axioms ks_six_neighbours
#print axioms thirty_six_rays
#print axioms fifth_elsewhere
#print axioms five_horizontals_many
#print axioms forced_completion
#print axioms steps_reverse
#print axioms shortest
#print axioms Shortest.card_rays
#print axioms Shortest.count
#print axioms Shortest.products
#print axioms exists_fig
#print axioms Fig.mirror
#print axioms Fig.contact
#print axioms Fig.order
#print axioms Fig.ratio_eq
#print axioms Fig.first
#print axioms Fig.second
#print axioms Fig.mixed
#print axioms Fig.none
#print axioms Fig.zero
#print axioms Fig.two
#print axioms Fig.common
#print axioms IsPath.recover
#print axioms IsPath.conflict
#print axioms IsPath.determined
#print axioms Examples.six_sharp
#print axioms Examples.zero_needed
#print axioms Examples.method_stops
end

section
#print axioms CubicArrows.Discharged.restore
#print axioms CubicArrows.Discharged.sub
#print axioms CubicArrows.Discharged.one_of
#print axioms CubicArrows.discharged_of_peel
#print axioms CubicArrows.restore_all
#print axioms CubicArrows.colours_mono
#print axioms CubicArrows.colours_trim
#print axioms CubicArrows.mem_pred
#print axioms CubicArrows.pred_sub
#print axioms CubicArrows.Marked.source
#print axioms CubicArrows.Marked.mono_source
#print axioms CubicArrows.pred_discharged
#print axioms CubicArrows.card_rest
#print axioms CubicArrows.base_rest
#print axioms CubicArrows.Discharged.card_le
#print axioms CubicArrows.Discharged.card_le_plane
#print axioms CubicArrows.never_rest
#print axioms CubicArrows.mult_rest
#print axioms CubicArrows.mult_rest_le
#print axioms CubicArrows.pred_forces
#print axioms CubicArrows.pred_card
#print axioms CubicArrows.rest_colours
#print axioms CubicArrows.pred_forcesOne
#print axioms CubicArrows.pred_neighbour
#print axioms CubicArrows.pred_neighbour_eq
#print axioms CubicArrows.private_of_direct
#print axioms CubicArrows.all_direct
#print axioms CubicArrows.step_avoids
#print axioms CubicArrows.one_neighbour
#print axioms CubicArrows.two_marks
#print axioms CubicArrows.two_marks_twelve
#print axioms CubicArrows.mutual_of_source
#print axioms CubicArrows.nonmutual_or
#print axioms CubicArrows.marked_union
#print axioms CubicArrows.pred_pair
#print axioms CubicArrows.union_forbids
#print axioms CubicArrows.union_plane
#print axioms CubicArrows.union_pair
#print axioms CubicArrows.union_normal
#print axioms CubicArrows.pair_present
#print axioms CubicArrows.no_entry
#print axioms CubicArrows.how_marked
#print axioms CubicArrows.slots_differ
#print axioms CubicArrows.mem_pairSets
#print axioms CubicArrows.star_le_three
#print axioms CubicArrows.star_or_triangle
#print axioms CubicArrows.union_card
#print axioms CubicArrows.pairSets_meet
#print axioms CubicArrows.pairSets_shape
#print axioms CubicArrows.triangle_direct
#print axioms CubicArrows.triangle
#print axioms SeparatedTargets.Source.slot
#print axioms CubicArrows.linked_disjoint
#print axioms CubicArrows.link_unique
#print axioms CubicArrows.two_cycle
#print axioms CubicArrows.no_directed_cycle
#print axioms CubicArrows.mutual_forest
#print axioms CubicArrows.root_never
#print axioms CubicArrows.root_card
#print axioms CubicArrows.MutualTree.boundary
#print axioms CubicArrows.free_never
#print axioms CubicArrows.free_mult
#print axioms CubicArrows.endpoint_source
#print axioms CubicArrows.MutualTree.has_endpoint
#print axioms CubicArrows.leaf_of
#print axioms CubicArrows.exists_leaf
#print axioms CubicArrows.tree_card
#print axioms CubicArrows.card_endpoints
#print axioms CubicArrows.free_gone
#print axioms CubicArrows.tree_apart
#print axioms CubicArrows.free_blocked
#print axioms CubicArrows.free_two
#print axioms CubicArrows.free_no_source
#print axioms CubicArrows.tree_source
#print axioms CubicArrows.extra_avoiding
#print axioms CubicArrows.residual_extra
#print axioms CubicArrows.no_arrow_in
#print axioms CubicArrows.single_avoids
#print axioms CubicArrows.card_free
#print axioms CubicArrows.three_bases
#print axioms CubicArrows.colours_of_col
#print axioms CubicArrows.basesIn_rest
#print axioms CubicArrows.pred_basesIn
#print axioms CubicArrows.tree_basesIn
#print axioms CubicArrows.pred_rays
#print axioms CubicArrows.pair_rays
#print axioms CubicArrows.tree_rays
#print axioms CubicArrows.sourceCritical_of
#print axioms CubicArrows.arrow_iff
#print axioms CubicArrows.section_one
#print axioms CubicArrows.section_one_twelve
#print axioms CubicArrows.section_two
#print axioms CubicArrows.section_two_pair
#print axioms CubicArrows.section_two_twelve
#print axioms CubicArrows.section_two_triangle
#print axioms CubicArrows.section_three
#print axioms CubicArrows.section_three_tree
#print axioms CubicArrows.section_four
#print axioms CubicArrows.section_four_twelve
#print axioms CubicArrows.Examples.sound_of
#print axioms CubicArrows.Examples.mem_sets
#print axioms CubicArrows.Examples.Good.orth
#print axioms CubicArrows.Examples.Good.isRays
#print axioms CubicArrows.Examples.Good.adj
#print axioms CubicArrows.Examples.Good.isBase
#print axioms CubicArrows.Examples.Good.bases_eq
#print axioms CubicArrows.Examples.Good.check_sound
#print axioms CubicArrows.Examples.Good.isKS
#print axioms CubicArrows.Examples.Good.colours
#print axioms CubicArrows.Examples.Good.critical
#print axioms CubicArrows.Examples.Good.arrow
#print axioms CubicArrows.Examples.fact_card
#print axioms CubicArrows.Examples.fact_A
#print axioms CubicArrows.Examples.fact_20
#print axioms CubicArrows.Examples.mem_listed
#print axioms CubicArrows.Examples.comp_35
#print axioms CubicArrows.Examples.fact_35
#print axioms CubicArrows.Examples.comp_two
#print axioms CubicArrows.Examples.fact_two
#print axioms CubicArrows.Examples.mem_rest
#print axioms CubicArrows.Examples.mem_duo
#print axioms CubicArrows.Examples.mem_trio
#print axioms CubicArrows.Examples.trio_card
#print axioms CubicArrows.Examples.trio_rays
#print axioms CubicArrows.Examples.four_le
#print axioms CubicArrows.Examples.tree_of
#print axioms CubicArrows.Examples.good41
#print axioms CubicArrows.Examples.x41_critical
#print axioms CubicArrows.Examples.listed41
#print axioms CubicArrows.Examples.arrows41
#print axioms CubicArrows.Examples.eB
#print axioms CubicArrows.Examples.eC
#print axioms CubicArrows.Examples.links41
#print axioms CubicArrows.Examples.x41_tree
#print axioms CubicArrows.Examples.mem_base41
#print axioms CubicArrows.Examples.sets41
#print axioms CubicArrows.Examples.equality_needed
#print axioms CubicArrows.Examples.x41_chain
#print axioms CubicArrows.Examples.own_source
#print axioms CubicArrows.Examples.union_needs_nonmutual
#print axioms CubicArrows.Examples.private_slot_needed
#print axioms CubicArrows.Examples.order_needed
#print axioms CubicArrows.Examples.good40
#print axioms CubicArrows.Examples.x40_isKS
#print axioms CubicArrows.Examples.critical_needed
end

section
open FiveMoreRays
#print axioms five_A
#print axioms five_B
#print axioms five_C
#print axioms five_D
#print axioms forced_zero_extends
#print axioms no_zero_on_twenty
#print axioms no_zero_on_twentyone
#print axioms neighbours_need_22
#print axioms planes_stay_free
#print axioms Least.not_three
#print axioms Least.not_four
#print axioms Least.not_five
#print axioms not_with_31_four
#print axioms met
#print axioms Machine.fact1
#print axioms Machine.second_row
#print axioms Machine.fact2_eight
#print axioms Machine.fact2_seven
#print axioms forced_met
end

section
#print axioms SplitSlots.kernel
#print axioms SplitSlots.resolve
#print axioms SplitSlots.resolve_iff
#print axioms SplitSlots.noOddRing_iff
#print axioms SplitSlots.noOddRing_of_cycles
#print axioms SplitSlots.split
#print axioms SplitSlots.split_at
#print axioms SplitSlots.split_two_full
#print axioms SplitSlots.split_disjoint_full
#print axioms SplitSlots.split_three_full
#print axioms SplitSlots.noOddRing_iff_of_three
#print axioms SplitSlots.rays_split
#print axioms SplitSlots.rays_split_at
#print axioms SplitSlots.rays_two_full
#print axioms SplitSlots.rays_disjoint_full
#print axioms SplitSlots.rays_three_full
#print axioms SplitSlots.rays_odd_ring
#print axioms SplitSlots.forces_iff_slots
#print axioms SplitSlots.slot_needs_contact
#print axioms SplitSlots.nine_seven
#print axioms SplitSlots.ks_slots
#print axioms SplitSlots.representatives
#print axioms SplitSlots.Sharp.three_full
#print axioms SplitSlots.Sharp.has_ring
#print axioms SplitSlots.Examples.ring_needed
#print axioms SplitSlots.Examples.separate_needed
#print axioms SplitSlots.Examples.same_everywhere
#print axioms SplitSlots.Examples.ck_prescribed
#print axioms SplitSlots.Examples.ck_full
#print axioms SplitSlots.Examples.met
end

section
open AngularRecords
#print axioms exists_records
#print axioms Records.turns
#print axioms Records.overlap_le
#print axioms Arm.upper
#print axioms Records.lower
#print axioms lead
#print axioms opposite
#print axioms pairShare
#print axioms text_R
#print axioms no_revolution
#print axioms equal_scan
#print axioms reduce_plane
#print axioms one_full_of_check
#print axioms finiteCheck_fifteen
#print axioms finiteCheck_sixteen
#print axioms select
#print axioms one_full_triple_sixteen
#print axioms one_full_triple
#print axioms not_forces
#print axioms two_full
#print axioms seventeen_pairs
#print axioms seventeen
#print axioms not_finiteCheck_seventeen
#print axioms eighteen
#print axioms seventeen_needed
#print axioms forces_eighteen
#print axioms least_eighteen
#print axioms not_basePrice_19
end

section
#print axioms TwoSidedRepairs.arctan_lower
#print axioms TwoSidedRepairs.one_sub_D
#print axioms TwoSidedRepairs.cross_of
#print axioms TwoSidedRepairs.wid_drop
#print axioms TwoSidedRepairs.repair_one
#print axioms TwoSidedRepairs.repair_both
#print axioms TwoSidedRepairs.thin_of_colour
#print axioms TwoSidedRepairs.thin_three
#print axioms TwoSidedRepairs.isSided
#print axioms TwoSidedRepairs.side3
#print axioms TwoSidedRepairs.side5
#print axioms TwoSidedRepairs.sided3
#print axioms TwoSidedRepairs.sided5
#print axioms TwoSidedRepairs.corr5
#print axioms TwoSidedRepairs.graph_bound
#print axioms TwoSidedRepairs.one_nat
#print axioms TwoSidedRepairs.both_nat
#print axioms TwoSidedRepairs.net_one
#print axioms TwoSidedRepairs.net_both
#print axioms TwoSidedRepairs.select_kept
#print axioms TwoSidedRepairs.nine_miss
#print axioms TwoSidedRepairs.exists_blocker_of_needed
#print axioms TwoSidedRepairs.exists_blocker
#print axioms TwoSidedRepairs.kept_le
#print axioms TwoSidedRepairs.table_le_kept
#print axioms TwoSidedRepairs.opposite_le_kept
#print axioms TwoSidedRepairs.exceptional_le_two
#print axioms TwoSidedRepairs.two_exceptional
#print axioms TwoSidedRepairs.one_exceptional_of_seven
#print axioms TwoSidedRepairs.twelve
#print axioms TwoSidedRepairs.row_of_mono
#print axioms TwoSidedRepairs.table3m_ok
#print axioms TwoSidedRepairs.sided3m
#print axioms TwoSidedRepairs.net_table
#print axioms TwoSidedRepairs.SlotsForbid.forces
#print axioms TwoSidedRepairs.slot_needed
#print axioms TwoSidedRepairs.slots_le
#print axioms TwoSidedRepairs.seven_binary
#print axioms TwoSidedRepairs.slots_exceptional
#print axioms TwoSidedRepairs.seven_forced
#print axioms TwoSidedRepairs.seven_forced'
#print axioms TwoSidedRepairs.Examples.nine_needed
#print axioms TwoSidedRepairs.Examples.forbid_needed
#print axioms TwoSidedRepairs.Examples.inequality_met
#print axioms TwoSidedRepairs.Examples.Omega_refused
end

section
#print axioms ForcedCosts.ns
#print axioms ForcedCosts.bow
#print axioms ForcedCosts.adj_in
#print axioms ForcedCosts.third_in
#print axioms ForcedCosts.cover_eq
#print axioms ForcedCosts.cover_finite
#print axioms ForcedCosts.mem_rayset
#print axioms ForcedCosts.mem_cover
#print axioms ForcedCosts.not_cover
#print axioms ForcedCosts.sum_mult
#print axioms ForcedCosts.mult_lift
#print axioms ForcedCosts.never_mult
#print axioms ForcedCosts.add_ray
#print axioms ForcedCosts.Never.hit
#print axioms ForcedCosts.allOne_of
#print axioms ForcedCosts.one_card
#print axioms ForcedCosts.one_deg
#print axioms ForcedCosts.le_degIn
#print axioms ForcedCosts.lift_bases
#print axioms ForcedCosts.card_sub
#print axioms ForcedCosts.mult_sub
#print axioms ForcedCosts.sub_rays
#print axioms ForcedCosts.sub_covered
#print axioms ForcedCosts.sub_colours
#print axioms ForcedCosts.sub_card
#print axioms ForcedCosts.two_zeros_upTo
#print axioms ForcedCosts.small_free
#print axioms ForcedCosts.three_five
#print axioms ForcedCosts.nineBases_iff
#print axioms ForcedCosts.ZeroBases.mono
#print axioms ForcedCosts.NineBases.upTo
#print axioms ForcedCosts.NineBasesUpTo.mono
#print axioms ForcedCosts.mem_nb
#print axioms ForcedCosts.frame_one
#print axioms ForcedCosts.meets_once
#print axioms ForcedCosts.nine_perp'
#print axioms ForcedCosts.cover_lift
#print axioms ForcedCosts.exists_third
#print axioms ForcedCosts.Never.lift
#print axioms ForcedCosts.nine_perp
#print axioms ForcedCosts.mem_mates
#print axioms ForcedCosts.mem_far
#print axioms ForcedCosts.card_rayset
#print axioms ForcedCosts.sum_rayset
#print axioms ForcedCosts.mult_erase_mem
#print axioms ForcedCosts.Ten.forces
#print axioms ForcedCosts.Ten.mem
#print axioms ForcedCosts.Ten.nb_mult
#print axioms ForcedCosts.Ten.mate_mult
#print axioms ForcedCosts.Ten.card_mates
#print axioms ForcedCosts.Ten.sum_star
#print axioms ForcedCosts.Ten.star_sub
#print axioms ForcedCosts.Ten.gone
#print axioms ForcedCosts.Ten.geo_erase
#print axioms ForcedCosts.Ten.card_erase
#print axioms ForcedCosts.Ten.ncard_erase
#print axioms ForcedCosts.Ten.far_mult
#print axioms ForcedCosts.Ten.forbids
#print axioms ForcedCosts.Ten.far_card
#print axioms ForcedCosts.Ten.far_out
#print axioms ForcedCosts.Ten.far_disjoint
#print axioms ForcedCosts.Ten.rest_card
#print axioms ForcedCosts.Ten.rest_sum
#print axioms ForcedCosts.Ten.sum_far
#print axioms ForcedCosts.Ten.le_three
#print axioms ForcedCosts.Ten.count
#print axioms ForcedCosts.Ten.one_base
#print axioms ForcedCosts.ten_one
#print axioms ForcedCosts.tenRays
#print axioms ForcedCosts.eq_of_two
#print axioms ForcedCosts.four_free
#print axioms ForcedCosts.geo_of
#print axioms ForcedCosts.pred_24
#print axioms ForcedCosts.pair_22
#print axioms ForcedCosts.lost
#print axioms ForcedCosts.tree_22
#print axioms ForcedCosts.tree_lost
#print axioms ForcedCosts.tree_rays_all
#print axioms ForcedCosts.tree_of_two
#print axioms ForcedCosts.component_eq
#print axioms ForcedCosts.component_star
#print axioms ForcedCosts.LooseBase.slot
#print axioms ForcedCosts.LooseBase.disjoint
#print axioms ForcedCosts.arrow_disjoint
#print axioms ForcedCosts.arrows_one
#print axioms ForcedCosts.two_into
#print axioms ForcedCosts.no_two_loose
#print axioms ForcedCosts.two_into_twelve
#print axioms ForcedCosts.not_both_loose
#print axioms ForcedCosts.targets_apart
#print axioms ForcedCosts.loose_irrefl
#print axioms ForcedCosts.loose_into
#print axioms ForcedCosts.loose_path
#print axioms ForcedCosts.star_size
#print axioms ForcedCosts.three_lost
#print axioms ForcedCosts.same_target_disjoint
#print axioms ForcedCosts.lost_part
#print axioms ForcedCosts.triangle_loose
#print axioms ForcedCosts.dropBase_ok
#print axioms ForcedCosts.tri_all
#print axioms ForcedCosts.only_pair
#print axioms ForcedCosts.at21_symm'
#print axioms ForcedCosts.tri_of
#print axioms ForcedCosts.orth_move
#print axioms ForcedCosts.col_move
#print axioms ForcedCosts.unique_pair
#print axioms ForcedCosts.two_free_ten
#print axioms ForcedCosts.small_free_ten
#print axioms ForcedCosts.ten_perp'
#print axioms ForcedCosts.ten_perp
#print axioms ForcedCosts.two_of_forbid
#print axioms ForcedCosts.mem_nbIn
#print axioms ForcedCosts.zero_degree
#print axioms ForcedCosts.single_base
#print axioms ForcedCosts.right_retained
#print axioms ForcedCosts.contacts_23
#print axioms ForcedCosts.two_common
#print axioms ForcedCosts.excess_le
#print axioms ForcedCosts.contacts_crossed
#print axioms ForcedCosts.expand_base
#print axioms ForcedCosts.three_terms
#print axioms ForcedCosts.one_pole
#print axioms ForcedCosts.Ten.pole_base
#print axioms ForcedCosts.Ten.pole_forbids
#print axioms ForcedCosts.Ten.pole_pairs
#print axioms ForcedCosts.Ten.blocker_far
#print axioms ForcedCosts.Ten.mate_active
#print axioms ForcedCosts.Ten.mate_pair
#print axioms ForcedCosts.Ten.lacks
#print axioms ForcedCosts.Ten.exceptional_of
#print axioms ForcedCosts.Ten.pole_contacts
#print axioms ForcedCosts.Ten.eligible
#print axioms ForcedCosts.Ten.one_single
#print axioms ForcedCosts.ten_one_variant
#print axioms ForcedCosts.tenRays_variant
#print axioms ForcedCosts.inputs_037
#print axioms ForcedCosts.nine_perp_mate
#print axioms ForcedCosts.ten_bases_one
#print axioms ForcedCosts.trees
#print axioms ForcedCosts.no_two_mutual
#print axioms ForcedCosts.one_mutual_end
#print axioms ForcedCosts.three_share
#print axioms ForcedCosts.no_large_tree
#print axioms ForcedCosts.predecessors_loose
#print axioms ForcedCosts.two_targets_in_one
#print axioms ForcedCosts.loose_arrows
#print axioms ForcedCosts.pair_21
#print axioms ForcedCosts.trees_bi
#print axioms ForcedCosts.twelve_29
#print axioms ForcedCosts.Examples.rays20
#print axioms ForcedCosts.Examples.eleven_facts
#print axioms ForcedCosts.Examples.eleven_base
#print axioms ForcedCosts.Examples.eleven_forbid
#print axioms ForcedCosts.Examples.eleven_needed
#print axioms ForcedCosts.Examples.unique_holds
#print axioms ForcedCosts.Examples.eleven21_facts
#print axioms ForcedCosts.Examples.degree_three
#print axioms ForcedCosts.Examples.not_zeroBases
#print axioms ForcedCosts.Examples.two_mutual_41
#print axioms ForcedCosts.Examples.path_not_star
#print axioms ForcedCosts.Examples.star_holds
end

section
#print axioms OddFive.five
#print axioms OddFive.Five.s_le
#print axioms OddFive.Path.angle
#print axioms OddFive.overlap_le_marks
#print axioms OddFive.swept_of_conflict
#print axioms OddFive.row_five
#print axioms OddFive.row_four
#print axioms OddFive.no_two_sweeps
#print axioms OddFive.no_three_blocks
#print axioms OddFive.plane
#print axioms OddFive.select_five
#print axioms OddFive.odd_cycle
#print axioms OddFive.odd_cycle_colouring
#print axioms OddFive.independent_slots
#print axioms OddFive.no_odd_cycle
#print axioms OddFive.forces_iff_slots_three
#print axioms OddFive.nine_six
#print axioms OddFive.Examples.met
#print axioms OddFive.Examples.size_needed
end

section
#print axioms TwoFullTriples.cell_iff
#print axioms TwoFullTriples.obstructs_iff
#print axioms TwoFullTriples.obstructs_iff_cover
#print axioms TwoFullTriples.essential_iff
#print axioms TwoFullTriples.terminal_private
#print axioms TwoFullTriples.arrow_private
#print axioms TwoFullTriples.mask_ssubset
#print axioms TwoFullTriples.exists_search_order
#print axioms TwoFullTriples.height_le
#print axioms TwoFullTriples.Setup.numbers
#print axioms TwoFullTriples.Setup.covered
#print axioms TwoFullTriples.exists_candidate
#print axioms TwoFullTriples.not_forces_of
#print axioms TwoFullTriples.three_full_of
#print axioms TwoFullTriples.eight_pairs_of
#print axioms TwoFullTriples.two_full_triples_of
#print axioms TwoFullTriples.candidate_exists
#print axioms TwoFullTriples.no_numbers
#print axioms TwoFullTriples.short_contact_needed
#print axioms TwoFullTriples.height_sharp
#print axioms TwoFullTriples.no_obstruction_below_two
#print axioms TwoFullTriples.not_forces_disjoint
#print axioms TwoFullTriples.Setup.few
#print axioms TwoFullTriples.lowPairs_seven
#print axioms TwoFullTriples.searchEmpty_iff
#print axioms TwoFullTriples.lowPairs_one
#print axioms TwoFullTriples.not_forces
#print axioms TwoFullTriples.three_full
#print axioms TwoFullTriples.eight_pairs
#print axioms TwoFullTriples.two_full_triples
end

section
open TenDetermine
#print axioms recover
#print axioms recover_nineteen
#print axioms ten_of_twentynine
#print axioms eleven_of_thirty
#print axioms any_nineteen
#print axioms refuted_eight
#print axioms recover_of_searches
#print axioms coordinates_nineteen
#print axioms known
#print axioms cosines_nineteen
#print axioms exists_case
#print axioms not_pairs
#print axioms exists_inOrder
#print axioms cosinesFit
#print axioms Case.independent
#print axioms Case.two_outside
#print axioms Case.contact
#print axioms Case.shared
#print axioms Case.one_terminal
#print axioms Case.some_joined
#print axioms Case.two_terminals
#print axioms Case.edge_L
#print axioms Case.supergraph
#print axioms Case.demand
#print axioms signs_early
#print axioms signs_part
#print axioms Controls.ck_critical
#print axioms Controls.ck_reached
#print axioms Controls.peres_critical
#print axioms Controls.peres_reached
#print axioms Controls.peres_left_out
#print axioms Controls.peres_ten
#print axioms CaseExample.case_exists
#print axioms CaseExample.case_refuted
end

section
open ProjectedSigns
#print axioms walk_identity
#print axioms walk_sign
#print axioms walk_ne
#print axioms blockers
#print axioms blocker_ne
#print axioms blocker_rank
#print axioms row_both_signs
#print axioms same_side
#print axioms triangle
#print axioms quarter_opposite
#print axioms quarter_same
#print axioms four_directions
#print axioms three_neighbours
#print axioms three_coefficients
#print axioms neighbours_ne
#print axioms initial_active
#print axioms initial_horizontal
#print axioms full_positive
#print axioms IsPair.positive
#print axioms IsPair.short
#print axioms contact_opposite
#print axioms short_positive
#print axioms partner_unique
#print axioms perturbation
#print axioms plane_quarter
#print axioms plane_triangle
#print axioms plane_four
#print axioms order_signs
#print axioms order_signs_tie
#print axioms check_sound
#print axioms system_not_refuted
#print axioms five_order
#print axioms five_order_ray
#print axioms not_four
#print axioms untouched_count
#print axioms eleven_bases_four
#print axioms Examples.none_real
#print axioms Examples.ck_not_refuted
#print axioms Examples.different_needed
#print axioms Examples.active_needed
#print axioms Examples.ties_occur
#print axioms General.walk
#print axioms General.three
#print axioms General.four
#print axioms Systems.ck_every_pole
#print axioms Systems.peres_every_pole
end

section
open TouchingIslands
#print axioms single_failure
#print axioms islands_eq
#print axioms island_closure
#print axioms no_circles
#print axioms ties_facts
#print axioms formula_one
#print axioms count_exact
#print axioms at_border
#print axioms exchange
#print axioms touching
#print axioms no_normal
#print axioms at_most_two
#print axioms tangent_test
#print axioms one_direction
#print axioms at_most_three
#print axioms exactly_three
#print axioms three_ray_test
#print axioms caps_meet_two
#print axioms repeated_bases
#print axioms Examples.ck_system
#print axioms Examples.ck_touch
#print axioms Examples.weak_test_false
end

section
open RingsOfTransfers
#print axioms ring_of_walk
#print axioms steps
#print axioms ring_of_islands
#print axioms thirteen_rays
#print axioms turning_cost
#print axioms touch_iff
#print axioms touch_test_ring
#print axioms circuit
#print axioms rho_unique
#print axioms more_than_25
#print axioms Examples.pentagon_sharp
#print axioms Examples.two_steps
end

section
#print axioms FourPairs.at_most_three
#print axioms FourPairs.at_most_four
#print axioms FourPairs.no_arrangement
#print axioms FourPairs.four_partitions
#print axioms FourPairs.NG.sound
#print axioms FourPairs.Nine.numbers
#print axioms FourPairs.two_horizontals
#print axioms FourPairs.pairs_le
#print axioms FourPairs.neighbour_le
#print axioms FourPairs.Examples.nine_needed
#print axioms FourPairs.Examples.three_reached
#print axioms FourPairs.Examples.forces_needed
#print axioms FourPairs.Examples.row_needed
#print axioms FourPairs.Examples.checker_refuses
end

section
#print axioms ThreeWings.not_three_wings
#print axioms ThreeWings.not_three_wings'
#print axioms ThreeWings.no_star
#print axioms ThreeWings.Star.form
#print axioms ThreeWings.Rules.numbers
#print axioms ThreeWings.spread
#print axioms ThreeWings.axes_steps
#print axioms ThreeWings.axes_bound
#print axioms ThreeWings.five_twice
#print axioms ThreeWings.sources
#print axioms ThreeWings.one_source
#print axioms ThreeWings.private_active
#print axioms ThreeWings.ordinary_active
#print axioms ThreeWings.signed_diff
#print axioms ThreeWings.few_sources
#print axioms ThreeWings.all_wings
#print axioms ThreeWings.Control.rules_met
#print axioms ThreeWings.Control.colouring_needed
#print axioms ThreeWings.geometry_met
end

section
open NineTransfer
#print axioms reach_card
#print axioms mem_reach_inter
#print axioms reach_union
#print axioms pair_general
#print axioms pair_plane
#print axioms one_general
#print axioms slot_general
#print axioms union_size
#print axioms pair_bound
#print axioms pair_bound_plane
#print axioms one_bound
#print axioms slot_bound
#print axioms Split.triangle
#print axioms Split.square
#print axioms Split.form
#print axioms thin
#print axioms exists_split
#print axioms slots_count
#print axioms two_inactive
#print axioms two_le_contexts
#print axioms cover_ge
#print axioms twofold_le_five
#print axioms exists_form_five
#print axioms exists_form_four
#print axioms at_most_three
#print axioms rays_ge
#print axioms equality_profile
#print axioms contexts_le_four
#print axioms thirteen_twentynine
#print axioms thirteen_thirty
#print axioms fourteen
#print axioms five_or_more
#print axioms without_searches
#print axioms profile_mates
#print axioms split_four_rules_met
#print axioms split_four_numbers_needed
#print axioms ck_plane_sharp
#print axioms ck_slot_sharp
#print axioms ck_mates_fail
end

section
open StarsApart
#print axioms exactly_one
#print axioms fails_iff
#print axioms equation
#print axioms StarsApart.failure
#print axioms select_of_no_order
#print axioms select_of_perp
#print axioms select_in_plane
#print axioms prescribe_leaf
#print axioms failure_hits
#print axioms within_half
#print axioms bisector_half
#print axioms rayAngle_eq_min
#print axioms Axes.cos
#print axioms Axes.bisect
#print axioms select_one
#print axioms further_base
#print axioms extend
#print axioms realised
#print axioms all_bases_iff
#print axioms sharp
#print axioms one_leaf
#print axioms same_star
#print axioms one_contact
#print axioms degree_le_two
#print axioms no_cycle
#print axioms Situation.no_common
#print axioms Situation.test
#print axioms situation_of_count
#print axioms triangle_test
#print axioms Examples.met
#print axioms Examples.every_order
#print axioms Examples.both_centres
end

section
open PathsGenerate
#print axioms criterion
#print axioms criterion_maximal
#print axioms paths_inside
#print axioms branch
#print axioms fewer_starts
#print axioms necessary
#print axioms cycles_criterion
#print axioms counts
#print axioms criterion_rays
#print axioms generated_determines
#print axioms order_test
#print axioms ConwayKochen.one_contact
#print axioms ConwayKochen.every_choice
#print axioms ConwayKochen.all_two_labels
#print axioms Moving.not_every_choice
#print axioms Moving.every_choice
#print axioms Examples.ck_cycles
#print axioms Examples.colourable
#print axioms Examples.labels_cyclic
end

section
open DirectContacts
#print axioms estimate
#print axioms direct_ring
#print axioms earlier
#print axioms fewer_contacts
#print axioms forest
#print axioms contacts_ncard
#print axioms supporting_bases
#print axioms ks_supporting_bases
#print axioms six_inside
#print axioms Table.table1
#print axioms Table.table2
#print axioms Table.table_all
#print axioms Examples.Six.setting
#print axioms Examples.Six.six_example
#print axioms Examples.Seven.setting
#print axioms Examples.Seven.seven_example
#print axioms Examples.octants_needed
#print axioms Examples.ck_meets
#print axioms Examples.sum_sharp
end

section
#print axioms EveryDirection.rule
#print axioms EveryDirection.sameCost
#print axioms EveryDirection.generalRule
#print axioms EveryDirection.matrixForm
#print axioms EveryDirection.bestDirection
#print axioms EveryDirection.islandArea
#print axioms EveryDirection.throughout
#print axioms EveryDirection.noCap_of_uncolourable
#print axioms EveryDirection.table
#print axioms EveryDirection.twelveBasis
#print axioms EveryDirection.oneAndZero
#print axioms EveryDirection.freeZeros
#print axioms EveryDirection.radius
#print axioms EveryDirection.clusters
#print axioms EveryDirection.K14_text
#print axioms EveryDirection.everyDirectionAvoiding
#print axioms EveryDirection.everyDirectionWorks
#print axioms EveryDirection.everyDirectionUncolourable
#print axioms EveryDirection.planeOff
#print axioms EveryDirection.Examples.ck_noCap
#print axioms EveryDirection.Examples.ck_card
#print axioms EveryDirection.Examples.ck_works
#print axioms EveryDirection.Examples.noCap_needed
end

section
#print axioms NineCover.pt_none
#print axioms NineCover.pt_some
#print axioms NineCover.mem_flat
#print axioms NineCover.mem_bases'
#print axioms NineCover.mem_up
#print axioms NineCover.some_mem
#print axioms NineCover.none_mem
#print axioms NineCover.base_up
#print axioms NineCover.Blocks.not_line
#print axioms NineCover.Blocks.with_pole
#print axioms NineCover.Blocks.up_base
#print axioms NineCover.Blocks.up_card
#print axioms NineCover.Blocks.forces
#print axioms NineCover.Blocks.one_flat
#print axioms NineCover.Blocks.sq
#print axioms NineCover.Blocks.sqY
#print axioms NineCover.Blocks.group
#print axioms NineCover.pairs_up
#print axioms NineCover.pairs_card
#print axioms NineCover.adj_in
#print axioms NineCover.mates_adj
#print axioms NineCover.in_of_two
#print axioms NineCover.one_contact
#print axioms NineCover.supply_extra
#print axioms NineCover.supply_mates
#print axioms NineCover.count
#print axioms NineCover.contacts_le_budget
#print axioms NineCover.not_flat
#print axioms NineCover.flat_some
#print axioms NineCover.act_some
#print axioms NineCover.ret_adj
#print axioms NineCover.ret_retained
#print axioms NineCover.Blocks.blocked
#print axioms NineCover.Blocks.realises
#print axioms NineCover.Blocks.forbids
#print axioms NineCover.Blocks.blocker_mem
#print axioms NineCover.Blocks.blocker_pos
#print axioms NineCover.Blocks.low_exceptional
#print axioms NineCover.Blocks.kept_le_budget
#print axioms NineCover.Blocks.arrow_lower
#print axioms NineCover.Blocks.form
#print axioms NineCover.Blocks.pairs_sum
#print axioms NineCover.Blocks.flat_le_pairs
#print axioms NineCover.sumTo_eq
#print axioms NineCover.ten_contexts
#print axioms NineCover.table17
#print axioms NineCover.triS_card
#print axioms NineCover.tri_card
#print axioms NineCover.mem_tri
#print axioms NineCover.mem_cut
#print axioms NineCover.Blocks.active
#print axioms NineCover.Blocks.ghz
#print axioms NineCover.Blocks.triple_ctx
#print axioms NineCover.Blocks.least
#print axioms NineCover.Blocks.bases_sub
#print axioms NineCover.Blocks.ctx_card
#print axioms NineCover.Blocks.full_add
#print axioms NineCover.Blocks.flat_two
#print axioms NineCover.Blocks.eighteen
#print axioms NineCover.Blocks.act_card
#print axioms NineCover.cut_bases
#print axioms NineCover.adj_rename
#print axioms NineCover.mem_rename
#print axioms NineCover.bases_rename
#print axioms NineCover.flat_rename
#print axioms NineCover.pairs_rename
#print axioms NineCover.Blocks.rename
#print axioms NineCover.Blocks.one_in
#print axioms NineCover.Blocks.two_flat
#print axioms NineCover.Blocks.pairs_six
#print axioms NineCover.Blocks.form21
#print axioms NineCover.Blocks.pairs_five
#print axioms NineCover.Blocks.core
#print axioms NineCover.Blocks.not_two
#print axioms NineCover.external_nine
#print axioms NineCover.external_nine_of_nineBases
#print axioms NineCover.plane_zero
#print axioms NineCover.one_horizontal
#print axioms NineCover.external_list
#print axioms NineCover.never_list
#print axioms NineCover.ten_forced_one
#print axioms NineCover.two_arrows
#print axioms NineCover.no_two_loose_arrows
#print axioms NineCover.no_loose_and_one_shared
#print axioms NineCover.not_cover_missing
#print axioms NineCover.missing_card
#print axioms NineCover.missing_22
#print axioms NineCover.mates_count
#print axioms NineCover.cover_missing
#print axioms NineCover.base_same
#print axioms NineCover.shared_le_touched
#print axioms NineCover.multiplicity
#print axioms NineCover.thirteen
#print axioms NineCover.fourteen
#print axioms NineCover.fifteen
#print axioms NineCover.transfer
#print axioms NineCover.Examples.ten_sharp
#print axioms NineCover.Examples.twenty_adj
#print axioms NineCover.Examples.setT_card
#print axioms NineCover.Examples.setT_inj
#print axioms NineCover.Examples.triples11_card
#print axioms NineCover.Examples.at_all
#print axioms NineCover.Examples.all_at
#print axioms NineCover.Examples.covers
#print axioms NineCover.Examples.twenty_triples
#print axioms NineCover.Examples.nine_needed
end

section
open ManyInOneCap
#print axioms ManyInOneCap.table
#print axioms ManyInOneCap.thirtyFour
#print axioms ManyInOneCap.averages
#print axioms ManyInOneCap.floor
#print axioms ManyInOneCap.floorValues
#print axioms ManyInOneCap.varUpper
#print axioms ManyInOneCap.varLower
#print axioms ManyInOneCap.mean_sq
#print axioms ManyInOneCap.rows
#print axioms ManyInOneCap.cap_mean
#print axioms ManyInOneCap.prescribe
#print axioms ManyInOneCap.twelveTwoZeros
#print axioms ManyInOneCap.elevenOne
#print axioms ManyInOneCap.fourTwoZeros
#print axioms ManyInOneCap.sixOneZero
#print axioms ManyInOneCap.moreBases
#print axioms ManyInOneCap.twelveUncolourable
#print axioms ManyInOneCap.missOrSelect
#print axioms ManyInOneCap.elevenUncolourable
#print axioms ManyInOneCap.missed_elsewhere
#print axioms ManyInOneCap.all_twelve
#print axioms ManyInOneCap.gain
#print axioms ManyInOneCap.Examples.first_row_best
#print axioms ManyInOneCap.Examples.copies_twelve
#print axioms ManyInOneCap.Examples.three_zeros
#print axioms ManyInOneCap.Examples.tie
#print axioms ManyInOneCap.Examples.kernel_refuses
#print axioms ManyInOneCap.Examples.minorant_refuses
end

section
open AlmostAllContacts
#print axioms noFamily_seven
#print axioms chk_sound
#print axioms compOK_sound
#print axioms seven_table
#print axioms nine_ge
#print axioms Examples.family_met
#print axioms Examples.bad_not_trivial
#print axioms Examples.equal_bases
#print axioms Examples.wrong_certificate
#print axioms Examples.wrong_tree
#print axioms Examples.shown8_symm
#print axioms Examples.shown8_rules
#print axioms free_nine
#print axioms free_ten
#print axioms density
#print axioms eightTheorem_of
#print axioms nineTheorem_of
#print axioms nineTenTheorem_of
end

section
open SeparatedIslands SeparatedIslands.Examples
#print axioms cap_distance
#print axioms two_components
#print axioms blockers
#print axioms distance
#print axioms numbers
#print axioms two_ends
#print axioms arc_of_blockers
#print axioms path_exists
#print axioms turns
#print axioms turns_shortest
#print axioms unique_shortest
#print axioms graph_test
#print axioms below_fifteen
#print axioms arc_length
#print axioms arc_length_four
#print axioms diameter
#print axioms quarter
#print axioms several_failures
#print axioms one_lens
#print axioms distance_sharp
#print axioms ck_instance
#print axioms arc_sharp
#print axioms closed_gap_false
#print axioms sector_false
#print axioms radius_false
#print axioms five_false
end

section
#print axioms OneFailure.compulsory
#print axioms OneFailure.four_interiors
#print axioms OneFailure.exact_product
#print axioms OneFailure.Middle.unique
#print axioms OneFailure.two_inside
#print axioms OneFailure.four_selected
#print axioms OneFailure.reached_iff
#print axioms OneFailure.blocker_of_base
#print axioms OneFailure.start_set
#print axioms OneFailure.obstacle
#print axioms OneFailure.recover
#print axioms OneFailure.alone_or_obstacle
#print axioms OneFailure.alone
#print axioms OneFailure.alone_iff
#print axioms OneFailure.trees
#print axioms OneFailure.recover_short
#print axioms OneFailure.recover_components
#print axioms OneFailure.recover_components_iff
#print axioms OneFailure.recover_failures
#print axioms OneFailure.ConwayKochen.alone
#print axioms OneFailure.ConwayKochen.number
#print axioms OneFailure.ConwayKochen.sizes
#print axioms OneFailure.ConwayKochen.three_single
#print axioms OneFailure.Obstacle36.obstacle_occurs
#print axioms OneFailure.Examples.uncolourable_needed
#print axioms OneFailure.Examples.ck_theorem
end

section
#print axioms IslandField.known_of_middle
#print axioms IslandField.exists_signed
#print axioms IslandField.exists_interior
#print axioms IslandField.known_of_double
#print axioms IslandField.known
#print axioms IslandField.field_eq
#print axioms IslandField.disc_eq
#print axioms IslandField.disc_geometric
#print axioms IslandField.disc_nonneg
#print axioms IslandField.disc_zero_iff
#print axioms IslandField.field_disc
#print axioms IslandField.degree
#print axioms IslandField.disc_square_of_alone
#print axioms IslandField.field_eq_of_disc_zero
#print axioms IslandField.through_thirty
#print axioms IslandField.positive_of_near
#print axioms IslandField.island_selection
#print axioms IslandField.ConwayKochen.field
#print axioms IslandField.ConwayKochen.disc_zero
#print axioms IslandField.Sharp.degree_two_attained
#print axioms IslandField.Sharp.closed
#print axioms IslandField.Sharp.disc_not_zero
#print axioms IslandField.Examples.positivity_needed
#print axioms IslandField.determined_by_U
#print axioms IslandField.two_completions
end

section
#print axioms SixPairs.at_most_five
#print axioms SixPairs.at_most_five_external
#print axioms SixPairs.both_zero
#print axioms SixPairs.six_pairs
#print axioms SixPairs.group_bound
#print axioms SixPairs.balance
#print axioms SixPairs.contacts_lt
#print axioms SixPairs.one_exceptional
#print axioms SixPairs.three_labels
#print axioms SixPairs.pairs_le
#print axioms SixPairs.neighbours_le
#print axioms SixPairs.mate_le
#print axioms SixPairs.Examples.nine_needed
#print axioms SixPairs.Examples.five_reached
#print axioms SixPairs.Examples.forces_needed
#print axioms SixPairs.Examples.both_zero_met
end

section
#print axioms SixUntouched.everyPlane
#print axioms SixUntouched.loadBound
#print axioms SixUntouched.pairBound
#print axioms SixUntouched.pair_apart
#print axioms SixUntouched.one_fourfold
#print axioms SixUntouched.others_three
#print axioms SixUntouched.six_critical
#print axioms SixUntouched.not_five
#print axioms SixUntouched.external
#print axioms SixUntouched.absent_order
#print axioms SixUntouched.five_absent
#print axioms SixUntouched.near_mates
#print axioms SixUntouched.few_horizontals
#print axioms SixUntouched.label_unique
#print axioms SixUntouched.untouched_axis
#print axioms SixUntouched.interior_count
#print axioms SixUntouched.sides_le
#print axioms SixUntouched.seven_sides
#print axioms SixUntouched.label_occurs
#print axioms SixUntouched.essential_seven
#print axioms SixUntouched.private_frame
#print axioms SixUntouched.tight_pair
#print axioms SixUntouched.same_group
#print axioms SixUntouched.turn_unique
#print axioms SixUntouched.chain_rays
#print axioms SixUntouched.exists_good
#print axioms SixUntouched.places
#print axioms SixUntouched.dots
#print axioms SixUntouched.chain
#print axioms SixUntouched.degree_pair
#print axioms SixUntouched.extra_of
#print axioms SixUntouched.three_le
#print axioms SixUntouched.Cuttable.zero_kept
#print axioms SixUntouched.Cuttable.cost
#print axioms SixUntouched.Examples.ck_four
#print axioms SixUntouched.Examples.everyPlane_not_31
#print axioms SixUntouched.Examples.loadBound_not_31
#print axioms SixUntouched.Examples.sides_not_31
#print axioms SixUntouched.Examples.ck_absent
end

section
#print axioms IslandAreas.loadFacts
#print axioms IslandAreas.loadMax
#print axioms IslandAreas.sharper
#print axioms IslandAreas.table
#print axioms IslandAreas.islandTable
#print axioms IslandAreas.thirtyRays
#print axioms IslandAreas.thirtyKS
#print axioms IslandAreas.textExamples
#print axioms IslandAreas.apart
#print axioms IslandAreas.moreRays
#print axioms IslandAreas.firstMoment
#print axioms IslandAreas.secondMoment
#print axioms IslandAreas.twoFailures
#print axioms IslandAreas.firstMomentNegative
#print axioms IslandAreas.area_of
#print axioms IslandAreas.chord_of
#print axioms IslandAreas.level_of
#print axioms IslandAreas.same_eq
#print axioms IslandAreas.moment
#print axioms IslandAreas.Examples.peres13
#print axioms IslandAreas.Examples.peres14
#print axioms IslandAreas.Examples.peres15
#print axioms IslandAreas.Examples.peres16
#print axioms IslandAreas.Examples.ck17
#print axioms IslandAreas.Examples.copies12
#print axioms IslandAreas.Examples.bad_fails
end

section
#print axioms SwitchOffCap.pentagon_rule
#print axioms SwitchOffCap.diagonals_positive
#print axioms SwitchOffCap.pentagon_island
#print axioms SwitchOffCap.pentagon_island_four
#print axioms SwitchOffCap.five_bases
#print axioms SwitchOffCap.InCap.coherent
#print axioms SwitchOffCap.part_bound
#print axioms SwitchOffCap.exists_component
#print axioms SwitchOffCap.component
#print axioms SwitchOffCap.lower_bound
#print axioms SwitchOffCap.thirteen
#print axioms SwitchOffCap.thirteen_coherent
#print axioms SwitchOffCap.kochen_specker_cut
#print axioms SwitchOffCap.exactly_one
#print axioms SwitchOffCap.two_normals
#print axioms SwitchOffCap.second_edge
#print axioms SwitchOffCap.eight_bases
#print axioms SwitchOffCap.lists9
#print axioms SwitchOffCap.no_conf
#print axioms SwitchOffCap.cost_cap
#print axioms SwitchOffCap.cost
#print axioms SwitchOffCap.words3
#print axioms SwitchOffCap.words4
#print axioms SwitchOffCap.count3
#print axioms SwitchOffCap.count4
#print axioms SwitchOffCap.count5
#print axioms SwitchOffCap.count6
#print axioms SwitchOffCap.count7
#print axioms SwitchOffCap.without_coherence
#print axioms SwitchOffCap.wide_cap
#print axioms SwitchOffCap.four_just_outside
#print axioms SwitchOffCap.three_occur
#print axioms SwitchOffCap.not_five
#print axioms SwitchOffCap.ring6
#print axioms SwitchOffCap.ring7
#print axioms SwitchOffCap.ring8
#print axioms SwitchOffCap.ring9
#print axioms SwitchOffCap.ring10
#print axioms SwitchOffCap.ring11
#print axioms SwitchOffCap.ring13
#print axioms SwitchOffCap.regular_ring
end

section
#print axioms ThreeCuts.at_least_three
#print axioms ThreeCuts.at_least_three_local
#print axioms ThreeCuts.at_least_three_searches
#print axioms ThreeCuts.exists_form
#print axioms ThreeCuts.exists_form_local
#print axioms ThreeCuts.CutSearch.toLocal
#print axioms ThreeCuts.EveryPlane.low
#print axioms ThreeCuts.avoid_cuts
#print axioms ThreeCuts.six_avoid
#print axioms ThreeCuts.exactly_three
#print axioms ThreeCuts.all_nine
#print axioms ThreeCuts.fourteen_or_more
#print axioms ThreeCuts.count_general
#print axioms ThreeCuts.two_horizontal
#print axioms ThreeCuts.load_cuts
#print axioms ThreeCuts.Few.exists_high
#print axioms ThreeCuts.Few.order_cases
#print axioms ThreeCuts.Few.once
#print axioms ThreeCuts.Few.le_three
#print axioms ThreeCuts.Few.load_one
#print axioms ThreeCuts.Few.cut_sum
#print axioms ThreeCuts.exists_frame
#print axioms ThreeCuts.exists_fr
#print axioms ThreeCuts.Fr.seven
#print axioms ThreeCuts.Fr.touch
#print axioms ThreeCuts.Fr.counts
#print axioms ThreeCuts.Fr.h_seven
#print axioms ThreeCuts.Fr.h_nbr
#print axioms ThreeCuts.Fr.case0
#print axioms ThreeCuts.Fr.case1
#print axioms ThreeCuts.Fr.case2
#print axioms ThreeCuts.Fr.case3
#print axioms ThreeCuts.Fr.cases
#print axioms ThreeCuts.Fr.form
#print axioms ThreeCuts.Fr.free_six
#print axioms ThreeCuts.Fr.localRules
#print axioms ThreeCuts.load_low
#print axioms ThreeCuts.pair_bound
#print axioms ThreeCuts.cut_sum_general
#print axioms ThreeCuts.tight_cut
#print axioms ThreeCuts.cut_unique
#print axioms ThreeCuts.no_target
#print axioms ThreeCuts.blocker
#print axioms ThreeCuts.three_nbrs
#print axioms ThreeCuts.Control.met_0
#print axioms ThreeCuts.Control.met_1
#print axioms ThreeCuts.Control.met_2
#print axioms ThreeCuts.Control.met_3
#print axioms ThreeCuts.Control.colouring_needed
#print axioms ThreeCuts.Control.theorem_needs_no_colouring
#print axioms ThreeCuts.geometry_met
end

section
#print axioms ThreeCentres.bounds
#print axioms ThreeCentres.six_bases
#print axioms ThreeCentres.seven_bases
#print axioms ThreeCentres.fifteen_rays
#print axioms ThreeCentres.two_each
#print axioms ThreeCentres.zero_of_single
#print axioms ThreeCentres.all_ones
#print axioms ThreeCentres.Example.exists_root
#print axioms ThreeCentres.Example.ray_text
#print axioms ThreeCentres.Example.picture
#print axioms ThreeCentres.Example.sharp
end

section
#print axioms ThreeZeros.two_zero
#print axioms ThreeZeros.zero_of_thirteen
#print axioms ThreeZeros.lower_bounds
#print axioms ThreeZeros.one_between
#print axioms ThreeZeros.five_structure
#print axioms ThreeZeros.one_one
#print axioms ThreeZeros.others_automatic
#print axioms ThreeZeros.zero_of_four
#print axioms ThreeZeros.Example.picture14
#print axioms ThreeZeros.Example.sharp14
#print axioms ThreeZeros.Example.need14
#print axioms ThreeZeros.Example.differs
#print axioms ThreeZeros.Example.x15_text
#print axioms ThreeZeros.Example.picture15
#print axioms ThreeZeros.Example.sharp15
#print axioms ThreeZeros.Example.need15
#print axioms ThreeZeros.Example.right_angles
end

section
#print axioms AngularCost.exactly_one_mark
#print axioms AngularCost.angular_cost
#print axioms AngularCost.angular_cost_heights
#print axioms AngularCost.common_radius
#print axioms AngularCost.example_rings
#print axioms AngularCost.equality_iff
#print axioms AngularCost.radius_attained_iff
#print axioms AngularCost.any_marks
#print axioms AngularCost.any_marks_nonneg
#print axioms AngularCost.some_marks
#print axioms AngularCost.every_base_needed
#print axioms AngularCost.Examples.six_bases
#print axioms AngularCost.Examples.fourteen_bases
#print axioms AngularCost.Examples.six_further
#print axioms AngularCost.Examples.marks_needed
#print axioms AngularCost.Examples.marks_needed_ck
#print axioms AngularCost.Examples.constant_sharp
end

section
open AlternatingPaths
#print axioms selected_independent
#print axioms base_with_zero_hit
#print axioms interior_misses_one
#print axioms chain
#print axioms chain_general
#print axioms forced_in_component
#print axioms walk_odd
#print axioms no_chord
#print axioms three_edges
#print axioms products
#print axioms products_three
#print axioms IsQuad.ratios
#print axioms IsQuad.direct
#print axioms IsQuad.short
#print axioms two_direct
#print axioms three_direct
#print axioms one_long
#print axioms not_all_short
#print axioms bounds
#print axioms lengths
#print axioms six_paths
#print axioms six_alternating_paths
#print axioms any_number
#print axioms possible_angles
#print axioms forced_short
#print axioms forced_two
#print axioms forced_three
#print axioms ck_hypotheses
#print axioms ck_table
#print axioms ck_distances
#print axioms eighteen_attained
#print axioms colourable_no_path
#print axioms frame_required
end

section
#print axioms PrescribedCuts.assignment
#print axioms PrescribedCuts.prices
#print axioms PrescribedCuts.marks_le
#print axioms PrescribedCuts.marks_same_slot
#print axioms PrescribedCuts.penalties
#print axioms PrescribedCuts.old_weights
#print axioms PrescribedCuts.equality_choices
#print axioms PrescribedCuts.equality_misses
#print axioms PrescribedCuts.switch_cycles
#print axioms PrescribedCuts.cover
#print axioms PrescribedCuts.old_stuck
#print axioms PrescribedCuts.old_cover
#print axioms PrescribedCuts.weights_antichain
#print axioms PrescribedCuts.weights_cycles
#print axioms PrescribedCuts.cover_of_bound
#print axioms PrescribedCuts.single_cycle
#print axioms PrescribedCuts.single_cycle_rays
#print axioms PrescribedCuts.one_ring
#print axioms PrescribedCuts.deleted_tests
#print axioms PrescribedCuts.deleted_pair
#print axioms PrescribedCuts.two_deleted
#print axioms PrescribedCuts.two_deleted_one
#print axioms PrescribedCuts.deleted_ring
#print axioms PrescribedCuts.deleted_cycle
#print axioms PrescribedCuts.net_at
#print axioms PrescribedCuts.run_of_rise
#print axioms PrescribedCuts.forces_of_discharged
#print axioms PrescribedCuts.two_direct
#print axioms PrescribedCuts.direct_indirect
#print axioms PrescribedCuts.four_failures_of
#print axioms PrescribedCuts.four_failures_hor
#print axioms PrescribedCuts.four_failures_free
#print axioms PrescribedCuts.FourFailures.locate
#print axioms PrescribedCuts.locate_zeros
#print axioms PrescribedCuts.locate_one
#print axioms PrescribedCuts.repeated_ray
#print axioms PrescribedCuts.beside_sum
#print axioms PrescribedCuts.untouched_count
#print axioms PrescribedCuts.meeting_count
#print axioms PrescribedCuts.pair_le
#print axioms PrescribedCuts.equal_pair
#print axioms PrescribedCuts.equal_pair_forced
#print axioms PrescribedCuts.equal_pair_sources
#print axioms PrescribedCuts.extra_pair
#print axioms PrescribedCuts.no_border
#print axioms PrescribedCuts.octants
#print axioms PrescribedCuts.octant_forced
#print axioms PrescribedCuts.Examples.pair_met
#print axioms PrescribedCuts.Examples.free_met
#print axioms PrescribedCuts.Examples.deleted_met
#print axioms PrescribedCuts.Examples.short_list
#print axioms PrescribedCuts.Examples.one_on_axis
#print axioms PrescribedCuts.Examples.no_hypothesis
end

section
#print axioms UnreachedComponent.forces_of_available
#print axioms UnreachedComponent.outer_of
#print axioms UnreachedComponent.exists_std
#print axioms UnreachedComponent.shut_mate
#print axioms UnreachedComponent.shut_one
#print axioms UnreachedComponent.canBeOne_of
#print axioms UnreachedComponent.blk_ne
#print axioms UnreachedComponent.side_bases
#print axioms UnreachedComponent.tests
#print axioms UnreachedComponent.tests_general
#print axioms UnreachedComponent.exhaust
#print axioms UnreachedComponent.dt_co
#print axioms UnreachedComponent.Hand.twelve
#print axioms UnreachedComponent.Hand.eleven
#print axioms UnreachedComponent.Hand.ten
#print axioms UnreachedComponent.Signs.path
#print axioms UnreachedComponent.Signs.sound
#print axioms UnreachedComponent.no41
#print axioms UnreachedComponent.no40
#print axioms UnreachedComponent.no51
#print axioms UnreachedComponent.no63
#print axioms UnreachedComponent.component_sizes
#print axioms UnreachedComponent.sizes
#print axioms UnreachedComponent.recovers_all
#print axioms UnreachedComponent.below_ten
#print axioms UnreachedComponent.without_signs
#print axioms UnreachedComponent.small_any_order
#print axioms UnreachedComponent.small_generates
#print axioms UnreachedComponent.nine_any_order
#print axioms UnreachedComponent.twelve_any_order
#print axioms UnreachedComponent.Examples.case_three
#print axioms UnreachedComponent.Examples.ck_generates
#print axioms UnreachedComponent.Examples.pentagon_passes
#print axioms UnreachedComponent.Examples.ten_passes
#print axioms UnreachedComponent.Examples.axis_test_needed
end

section
#print axioms OutsideTwoPlanes.weight_sum
#print axioms OutsideTwoPlanes.weight_unique
#print axioms OutsideTwoPlanes.plane_of_three
#print axioms OutsideTwoPlanes.no_three
#print axioms OutsideTwoPlanes.singletons_at
#print axioms OutsideTwoPlanes.card_singletons
#print axioms OutsideTwoPlanes.matching
#print axioms OutsideTwoPlanes.types
#print axioms OutsideTwoPlanes.exists_blocks
#print axioms OutsideTwoPlanes.count
#print axioms OutsideTwoPlanes.two_present
#print axioms OutsideTwoPlanes.two
#print axioms OutsideTwoPlanes.one
#print axioms OutsideTwoPlanes.one_uncovered
#print axioms OutsideTwoPlanes.final
#print axioms OutsideTwoPlanes.nonorthogonal
#print axioms OutsideTwoPlanes.orthogonal
#print axioms OutsideTwoPlanes.outside
#print axioms OutsideTwoPlanes.eleven
#print axioms OutsideTwoPlanes.eleven_planes
#print axioms OutsideTwoPlanes.eight
#print axioms OutsideTwoPlanes.both_present
#print axioms OutsideTwoPlanes.present_covered
#print axioms OutsideTwoPlanes.ten_covered
#print axioms OutsideTwoPlanes.same_direction
#print axioms OutsideTwoPlanes.elevenAbsent_of
#print axioms OutsideTwoPlanes.elevenOne_of
#print axioms OutsideTwoPlanes.twelve_absent
#print axioms OutsideTwoPlanes.twelve_one
#print axioms OutsideTwoPlanes.Examples.met
#print axioms OutsideTwoPlanes.Examples.two_sharp
#print axioms OutsideTwoPlanes.Examples.uncolourable_needed
end

section
open ArcCharges
#print axioms IsFrame.mem_arc_iff
#print axioms arc_length
#print axioms prices
#print axioms counting
#print axioms counting_text
#print axioms bits_split
#print axioms bit_test
#print axioms gap_after
#print axioms sign_test
#print axioms balance
#print axioms idle
#print axioms counting_le
#print axioms counting_lt
#print axioms peres_load
#print axioms peres_bound
#print axioms peres_idle
#print axioms peres_cuts
#print axioms ck_load
#print axioms ck_bound
#print axioms cubic_load
#print axioms cubic_bound
#print axioms ck_exact
#print axioms cubic_exact
#print axioms peres_exact
#print axioms table
#print axioms totals
#print axioms rows_nodup
#print axioms at_least
#print axioms word_price
#print axioms half_lt
#print axioms allB_price
#print axioms words_five
#print axioms fan_price
#print axioms fan_price_lt
#print axioms no_realization
#print axioms no_realization_loops
#print axioms g29_no_realization
#print axioms h29_no_realization
#print axioms Examples.A5_sharp
#print axioms Examples.A7_sharp
#print axioms Examples.B5_sharp
#print axioms Examples.H5_sharp
#print axioms Examples.three_ring
#print axioms Examples.needs_spread
#print axioms Examples.overlap_counts
end

section
#print axioms ThirteenThreefold.shared_extra_eq
#print axioms ThirteenThreefold.horizontals_general
#print axioms ThirteenThreefold.Four.mk'
#print axioms ThirteenThreefold.Four.load_a
#print axioms ThirteenThreefold.Four.horizontals
#print axioms ThirteenThreefold.Four.shared
#print axioms ThirteenThreefold.Four.order_ge
#print axioms ThirteenThreefold.Four.load_one
#print axioms ThirteenThreefold.Four.nbr_le
#print axioms ThirteenThreefold.Four.le_three
#print axioms ThirteenThreefold.exists_fr
#print axioms ThirteenThreefold.Fr.seven
#print axioms ThirteenThreefold.Fr.touch
#print axioms ThirteenThreefold.Fr.axis1
#print axioms ThirteenThreefold.Fr.side2_iff
#print axioms ThirteenThreefold.Fr.side0_iff
#print axioms ThirteenThreefold.Fr.counts
#print axioms ThirteenThreefold.Fr.h_base
#print axioms ThirteenThreefold.Fr.h_seven
#print axioms ThirteenThreefold.Fr.h_nbr
#print axioms ThirteenThreefold.Fr.together_b
#print axioms ThirteenThreefold.Fr.one_side1
#print axioms ThirteenThreefold.Fr.caseD
#print axioms ThirteenThreefold.Fr.caseC
#print axioms ThirteenThreefold.Fr.exists_h
#print axioms ThirteenThreefold.Fr.cases
#print axioms ThirteenThreefold.Fr.in_cut
#print axioms ThirteenThreefold.exists_fb
#print axioms ThirteenThreefold.essential
#print axioms ThirteenThreefold.Fb.axial_card
#print axioms ThirteenThreefold.Fb.side_y
#print axioms ThirteenThreefold.Fb.side_private
#print axioms ThirteenThreefold.Fb.seven
#print axioms ThirteenThreefold.Four.sum_le
#print axioms ThirteenThreefold.Four.counts
#print axioms ThirteenThreefold.Four.exists_flat
#print axioms ThirteenThreefold.outside_general
#print axioms ThirteenThreefold.equality_general
#print axioms ThirteenThreefold.active_extra_general
#print axioms ThirteenThreefold.J_le
#print axioms ThirteenThreefold.M_le
#print axioms ThirteenThreefold.pairs_count
#print axioms ThirteenThreefold.excess_general
#print axioms ThirteenThreefold.gaps_of_two
#print axioms ThirteenThreefold.Four.five_le
#print axioms ThirteenThreefold.Four.one_low
#print axioms ThirteenThreefold.Four.localTests
#print axioms ThirteenThreefold.Four.rules
#print axioms ThirteenThreefold.exists_form
#print axioms ThirteenThreefold.at_most_four
#print axioms ThirteenThreefold.at_most_three_of
#print axioms ThirteenThreefold.at_most_three
#print axioms ThirteenThreefold.at_most_three_local
#print axioms ThirteenThreefold.StarSearch.toLocal
#print axioms ThirteenThreefold.at_most_three_cuts
#print axioms ThirteenThreefold.caseC_order
#print axioms ThirteenThreefold.at_most_three_searches
#print axioms ThirteenThreefold.Control.shape
#print axioms ThirteenThreefold.Control.chk3
#print axioms ThirteenThreefold.Control.chk4
#print axioms ThirteenThreefold.Control.chk5
#print axioms ThirteenThreefold.Control.chk6
#print axioms ThirteenThreefold.Control.chk7
#print axioms ThirteenThreefold.Control.met_C
#print axioms ThirteenThreefold.Control.met_D
#print axioms ThirteenThreefold.Control.met_E
#print axioms ThirteenThreefold.Control.met_F
#print axioms ThirteenThreefold.Control.met_G
#print axioms ThirteenThreefold.Control.shape_occurs
#print axioms ThirteenThreefold.Control.needs_no_colouring
#print axioms ThirteenThreefold.ck_four
#print axioms ThirteenThreefold.peres_four
#print axioms ThirteenThreefold.rules_need_order
#print axioms ThirteenThreefold.geometry_met
end

section
#print axioms SharedInteriors.contact_qq
#print axioms SharedInteriors.contact_qs
#print axioms SharedInteriors.contact_tt
#print axioms SharedInteriors.contact_table
#print axioms SharedInteriors.direct_products
#print axioms SharedInteriors.long_of_products
#print axioms SharedInteriors.shared_long
#print axioms SharedInteriors.contact_not_direct
#print axioms SharedInteriors.forced_inequalities
#print axioms SharedInteriors.forced_coordinate
#print axioms SharedInteriors.share_unique
#print axioms SharedInteriors.triangle_common
#print axioms SharedInteriors.no_ring
#print axioms SharedInteriors.share_long
#print axioms SharedInteriors.sum_counts
#print axioms SharedInteriors.three_direct_pair
#print axioms SharedInteriors.three_share
#print axioms SharedInteriors.star_sum
#print axioms SharedInteriors.path_k
#print axioms SharedInteriors.path_l
#print axioms SharedInteriors.centre
#print axioms SharedInteriors.chain_cases
#print axioms SharedInteriors.connected_cases
#print axioms SharedInteriors.connected_sum
#print axioms SharedInteriors.text_counts
#print axioms SharedInteriors.intersection_forest
#print axioms SharedInteriors.shared_interiors
#print axioms SharedInteriors.three_iff
#print axioms SharedInteriors.five_always
#print axioms SharedInteriors.extra_pair_hypotheses
#print axioms SharedInteriors.extra_pair_shared
#print axioms SharedInteriors.three_family
#print axioms SharedInteriors.three_attained
#print axioms SharedInteriors.star_family
#print axioms SharedInteriors.star_attained
#print axioms SharedInteriors.far_family
#print axioms SharedInteriors.far_attained
#print axioms SharedInteriors.near_family
#print axioms SharedInteriors.near_attained
#print axioms SharedInteriors.bare_family
#print axioms SharedInteriors.shared_eleven
#print axioms SharedInteriors.without_shared_rays
#print axioms SharedInteriors.end_points_exception
end

section
#print axioms TwoCycles.three_choice
#print axioms TwoCycles.two_edge_disjoint_cycles
#print axioms TwoCycles.two_cycles_avoiding
#print axioms TwoCycles.cycle_avoiding_two
#print axioms TwoCycles.two_rings
#print axioms TwoCycles.ring_avoiding_incidence
#print axioms TwoCycles.three_rings
#print axioms TwoCycles.two_rings_avoiding
#print axioms TwoCycles.three_extra_pairs
#print axioms TwoCycles.balanced_of_forest
#print axioms TwoCycles.exists_slots
#print axioms TwoCycles.exists_reduced
#print axioms TwoCycles.not_balanced_iff
#print axioms TwoCycles.not_balanced_graph_iff
#print axioms TwoCycles.movesAll_shift
#print axioms TwoCycles.choice
#print axioms TwoCycles.q_choice
#print axioms TwoCycles.packs_contexts
#print axioms TwoCycles.cycles_contexts
#print axioms TwoCycles.three_extra
#print axioms TwoCycles.Partition.partition
#print axioms TwoCycles.poleOrientation
#print axioms TwoCycles.exists_pole
#print axioms TwoCycles.cut_rule
#print axioms TwoCycles.shift_is_cut_rule
#print axioms TwoCycles.two_rings_of_pole
#print axioms TwoCycles.exists_pole_axes
#print axioms TwoCycles.Examples.exists_system
#print axioms TwoCycles.Examples.two_loops
#print axioms TwoCycles.Examples.needs_violation
#print axioms TwoCycles.Examples.two_values
#print axioms TwoCycles.Examples.one_base
#print axioms TwoCycles.Examples.two_squares
end

section
#print axioms CubicCurve.pair_rule
#print axioms CubicCurve.potential_add_le
#print axioms CubicCurve.partner_of_eq
#print axioms CubicCurve.Coherent.closest
#print axioms CubicCurve.ZeroFrame.existsUnique_selected
#print axioms CubicCurve.onCurve_iff
#print axioms CubicCurve.inside_iff
#print axioms CubicCurve.Inside.not_onCurve
#print axioms CubicCurve.Boundary.partner
#print axioms CubicCurve.selected_smul
#print axioms CubicCurve.no_two_perpendicular
#print axioms CubicCurve.one_in_every_zero_frame
#print axioms CubicCurve.exists_model
#print axioms CubicCurve.IsModel.special_iff
#print axioms CubicCurve.proportional
#print axioms CubicCurve.IsHarmonic.exists_frame
#print axioms CubicCurve.weights_of_petersen
#print axioms CubicCurve.cubic_selection
#print axioms CubicCurve.not_ks
#print axioms CubicCurve.special_exactly_ten
#print axioms CubicCurve.Examples.hypotheses_met
#print axioms CubicCurve.Examples.boundary_needed
#print axioms CubicCurve.Examples.zero_needed
end

section
#print axioms TwoExceptions.only_two_exceptions
#print axioms TwoExceptions.only_two_exceptions'
#print axioms TwoExceptions.island_recovers
#print axioms TwoExceptions.shared_ray_suffices
#print axioms TwoExceptions.degree_suffices
#print axioms TwoExceptions.just_F_below
#print axioms TwoExceptions.thirteen_fourteen
#print axioms TwoExceptions.positive_of_island
#print axioms TwoExceptions.config
#print axioms TwoExceptions.selectable
#print axioms TwoExceptions.signs_fit
#print axioms TwoExceptions.SignsFit.mono
#print axioms TwoExceptions.two_matchings
#print axioms TwoExceptions.Sides.two_labels
#print axioms TwoExceptions.Sides.third_label
#print axioms TwoExceptions.Sides.active
#print axioms TwoExceptions.Sides.row
#print axioms TwoExceptions.Sides.distance
#print axioms TwoExceptions.Sides.blocked_iff
#print axioms TwoExceptions.Sides.count_pairs
#print axioms TwoExceptions.Sides.count_bases
#print axioms TwoExceptions.Sides.count_loose
#print axioms TwoExceptions.Sides.bounds
#print axioms TwoExceptions.search_short
#print axioms TwoExceptions.reduction
#print axioms TwoExceptions.private_any_order
#print axioms TwoExceptions.shared_any_order
#print axioms TwoExceptions.Peres.alone
#print axioms TwoExceptions.Peres.number
#print axioms TwoExceptions.Graph28.unsigned
#print axioms TwoExceptions.Graph28.selectable
#print axioms TwoExceptions.Graph28.signs_needed
#print axioms TwoExceptions.Examples.is_island
#print axioms TwoExceptions.Examples.island36
#print axioms TwoExceptions.Examples.config36
#print axioms TwoExceptions.Examples.not_selectable36
#print axioms TwoExceptions.Examples.conway_kochen
#print axioms TwoExceptions.Examples.three_labels
end

section
open FrameCubics
#print axioms finrank_harmonicCubics
#print axioms completed_frames
#print axioms seven_local
#print axioms four_neighbours
#print axioms repeated_basis
#print axioms inner_eq_det
#print axioms inner_eq_det_of_pos
#print axioms gram_posSemidef
#print axioms independent_iff_det
#print axioms FullRank.exists_det
#print axioms triangle_selection
#print axioms zonal_selection
#print axioms zeroFramesColourable_iff
#print axioms listed_bases
#print axioms forced_one
#print axioms third_omitted
#print axioms bases_missing
#print axioms zonal_three
#print axioms ks_completed
#print axioms ks_listed
#print axioms Examples.ck_fullRank
#print axioms Examples.zero_cubic
#print axioms Examples.one_basis
#print axioms Examples.zonal_example
end

section
open FlatTwelve
#print axioms form_of
#print axioms load_star
#print axioms active_star
#print axioms no_extra_neighbour
#print axioms no_threefold
#print axioms flat
#print axioms flat'
#print axioms flat_general
#print axioms Rules.numbers
#print axioms Rules.support_eq
#print axioms Control.rules_met₂
#print axioms Control.rules_met₃
#print axioms Control.colouring_needed
end

section
open SavingsProof
#print axioms main_table
#print axioms first_inequality
#print axioms second_inequality_zero
#print axioms second_inequality
#print axioms rays_29
#print axioms rays_30
#print axioms rays_30_six
#print axioms high_main
#print axioms SavingsProof.second_any
#print axioms rays_29_any
#print axioms rays_30_any
#print axioms Examples.at_45
#print axioms Examples.entry_false
#print axioms Examples.check_can_fail
end

section
open CubicSelections
#print axioms exists_special
#print axioms exists_edge
#print axioms classification
#print axioms diag_selection
#print axioms star_selection
#print axioms star_three
#print axioms four_three
#print axioms diagonal_three
#print axioms three_coherent_selections
#print axioms three_selections
#print axioms zero_frames_colourable
#print axioms seven_listed_bases
#print axioms ks_seven_listed
#print axioms forced_one_full
#print axioms coherent_omitting
#print axioms third_of_weight
#print axioms bases_missing_full
#print axioms Examples.star_example
#print axioms Examples.harmonic_needed
end

section
open OrdinaryInteriors
#print axioms reduce
#print axioms form_of
#print axioms Rules.numbers
#print axioms one
#print axioms three
#print axioms three_29
#print axioms one_remains
#print axioms three_remain
#print axioms twenty_excluded
#print axioms two_trees_excluded
#print axioms branch_sizes
#print axioms one_of_33
#print axioms one_of_33_critical
#print axioms fall0
#print axioms fall1
#print axioms fall2
#print axioms remaining_stay
#print axioms all_lines
#print axioms Control.rules_met₂
#print axioms Control.rules_met₀
#print axioms Control.rules_met₁
#print axioms Control.colouring_needed
end

section
#print axioms VirtualContact.any_ten
#print axioms VirtualContact.all_ten
#print axioms VirtualContact.forcedPair_27
#print axioms VirtualContact.noCubicBase_30
#print axioms VirtualContact.connected_31
#print axioms VirtualContact.list_27
#print axioms VirtualContact.all_28
#print axioms VirtualContact.far_four
#print axioms VirtualContact.Pair.reduce
#print axioms VirtualContact.total27
#print axioms VirtualContact.terminal_turn
#print axioms VirtualContact.core_term
#print axioms VirtualContact.core_all
#print axioms VirtualContact.forced_mass
#print axioms VirtualContact.forced_mass_w
#print axioms VirtualContact.Examples.ten_exist
#print axioms VirtualContact.Examples.needs_forced
#print axioms VirtualContact.Examples.not_both
#print axioms VirtualContact.Examples.needs_two
end

section
#print axioms LowOverlap.atMost28
#print axioms LowOverlap.atMost28_of
#print axioms LowOverlap.tenBases
#print axioms LowOverlap.forcedPair
#print axioms LowOverlap.twelveConnected
#print axioms LowOverlap.total
#print axioms LowOverlap.term_one
#print axioms LowOverlap.term_two
#print axioms LowOverlap.Examples.ten_exist
#print axioms LowOverlap.Examples.needs_forced
#print axioms LowOverlap.Examples.one_forced_free
#print axioms LowOverlap.Examples.private_tight
end

section
#print axioms SignField.Four.pairs
#print axioms SignField.Four.two_labels
#print axioms SignField.Four.one_label
#print axioms SignField.TwoRoots.degree
#print axioms SignField.OneRoot.two
#print axioms SignField.OneRoot.degree
#print axioms SignField.adjoinTwo_roots
#print axioms SignField.twoRoots_iff
#print axioms SignField.tri_sq_mem
#print axioms SignField.two_roots
#print axioms SignField.degree
#print axioms SignField.one_root_of_zero
#print axioms SignField.zero_of_seven
#print axioms SignField.one_root_of_seven
#print axioms SignField.zero_of_plane
#print axioms SignField.one_root_of_plane
#print axioms SignField.degree_four
#print axioms SignField.signField_le_cosField
#print axioms SignField.selection_of_indep
#print axioms SignField.z_pos
#print axioms SignField.z_lt
#print axioms SignField.z_eq
#print axioms SignField.z_four
#print axioms SignField.z_eq'
#print axioms SignField.inner_vec
#print axioms SignField.six_norm
#print axioms SignField.six_cos
#print axioms SignField.six_selection
#print axioms SignField.six_rational
#print axioms SignField.six_tri₁
#print axioms SignField.six_tri₂
#print axioms SignField.no_root
#print axioms SignField.six_degree
#print axioms SignField.Middle.zero
#print axioms SignField.Selection.spans_or_plane
#print axioms SignField.Selection.known_sign
#print axioms SignField.Middle.spans
#print axioms SignField.two_spans
#print axioms SignField.kappa
#print axioms SignField.no_power
#print axioms SignField.not_both_bad
#print axioms SignField.sum_perm
#print axioms SignField.g_co
#print axioms SignField.co_zero
#print axioms SignField.co_blocker
#print axioms SignField.plane_squares
#print axioms SignField.six_zero
#print axioms SignField.zero_label
#print axioms SignField.adjoinTwo_le
#print axioms SignField.left_mem
#print axioms SignField.right_mem
#print axioms SignField.oneRoot_of_degree
#print axioms SignField.oneRoot_between
#print axioms SignField.field_eq_sign
#print axioms SignField.squares_root
#print axioms SignField.axis_kray
#print axioms SignField.root_of_axis
#print axioms SignField.middle_of_base
#print axioms SignField.mult_eq
#print axioms SignField.base_of_mem
#print axioms SignField.clique_of_base
#print axioms SignField.met_or
#print axioms SignField.two_bases
#print axioms SignField.other_base
#print axioms SignField.exists_base
#print axioms SignField.two_blockers
#print axioms SignField.reached_all
#print axioms SignField.exists_middle
#print axioms SignField.oneFailure_of_private
#print axioms SignField.expand
#print axioms SignField.orthonormal_of
#print axioms SignField.zero_or_zero
#print axioms SignField.three_planes
#print axioms SignField.others
#print axioms SignField.common
#print axioms SignField.pos_left
#print axioms SignField.Pos.oblique
#print axioms SignField.pos_of
#print axioms SignField.side_pos
#print axioms SignField.hit
#print axioms SignField.Side.same
#print axioms SignField.Flip.orthonormal
#print axioms SignField.Flip.zero
#print axioms SignField.Flip.side
#print axioms SignField.exists_flip
#print axioms SignField.exists_flip_out
#print axioms SignField.dot
#print axioms SignField.coord_ne
#print axioms SignField.base_hit
#print axioms SignField.octant_misses
#print axioms SignField.onAxis_of
#print axioms SignField.OnAxis.ne
#print axioms SignField.OnAxis.sum
#print axioms SignField.OnAxis.adj
#print axioms SignField.side_or_axis
#print axioms SignField.no_planes_single
#print axioms SignField.no_planes_deletion
#print axioms SignField.sign_eq_of
#print axioms SignField.sign_eq_single
#print axioms SignField.sign_eq_deletion
#print axioms SignField.slots
#print axioms SignField.third
#print axioms SignField.rows_mul
#print axioms SignField.rows_orth
#print axioms SignField.det_ne
#print axioms SignField.det_shift
#print axioms SignField.Touch.shift
#print axioms SignField.eq_or_neg
#print axioms SignField.Touch.table
#print axioms SignField.sign_sq
#print axioms SignField.Touch.ne
#print axioms SignField.contact_law
#print axioms SignField.row_law
#print axioms SignField.walk_law
#print axioms SignField.closed_walk_law
#print axioms SignField.path_identity
#print axioms SignField.normal_ne
#print axioms SignField.path_ne
#print axioms SignField.four_signs
#print axioms SignField.Touch.ends
#print axioms SignField.reached_of_two_blockers
#print axioms SignField.field_of_alone
#print axioms SignField.exact_test
#print axioms SignField.one_missed_base
#print axioms SignField.field_eq_of_single
#print axioms SignField.field_eq_disc
#print axioms SignField.no_private_ray
#print axioms SignField.deletion_colouring
#print axioms SignField.one_missed_base_31
#print axioms SignField.OneRoot.eq_of_odd
#print axioms SignField.OneRoot.root
#print axioms SignField.odd_degree
#print axioms SignField.relfinrank_bot
#print axioms SignField.rigid_field
#print axioms SignField.rational_selection
#print axioms SignField.rational_rigid
#print axioms SignField.Examples.exists_deletion
#print axioms SignField.Examples.ck_hypotheses
#print axioms SignField.Examples.ck_one_root
#print axioms SignField.Examples.start36_one_root
#print axioms SignField.Examples.colourable_no_zero
#print axioms SignField.Examples.orth_f
#print axioms SignField.Examples.orth_g
#print axioms SignField.Examples.orth_g₁
#print axioms SignField.Examples.apart_of
#print axioms SignField.Examples.touching
#print axioms SignField.Examples.apart_needed
end

section
#print axioms SignedWinners.noCubicBase
#print axioms SignedWinners.noCubicBase_le
#print axioms SignedWinners.fourOutgoing
#print axioms SignedWinners.deleted_impossible
#print axioms SignedWinners.deleted_impossible_of
#print axioms SignedWinners.threeForced
#print axioms SignedWinners.atMostTwo
#print axioms SignedWinners.counts
#print axioms SignedWinners.paths
#print axioms SignedWinners.signedContact
#print axioms SignedWinners.signRule
#print axioms SignedWinners.threeWinners
#print axioms SignedWinners.count
#print axioms SignedWinners.three_ok
#print axioms SignedWinners.sign_needed
#print axioms SignedWinners.third_sharp
end

section
#print axioms ForcedTwentyEight.atLeast29
#print axioms ForcedTwentyEight.forcedPair_28
#print axioms ForcedTwentyEight.noCubicBase_31
#print axioms ForcedTwentyEight.connected_32
#print axioms ForcedTwentyEight.forcedPair_all
#print axioms ForcedTwentyEight.tenBases
#print axioms ForcedTwentyEight.twelveConnected
#print axioms ForcedTwentyEight.no_pair
#print axioms ForcedTwentyEight.no_three
#print axioms ForcedTwentyEight.no_common
#print axioms ForcedTwentyEight.no_separate
#print axioms ForcedTwentyEight.budget_missing
#print axioms ForcedTwentyEight.total
#print axioms ForcedTwentyEight.charge_shared
#print axioms ForcedTwentyEight.terminal_shared
#print axioms ForcedTwentyEight.free
#print axioms ForcedTwentyEight.three_contacts
#print axioms ForcedTwentyEight.right_angle
#print axioms ForcedTwentyEight.no_perp
#print axioms ForcedTwentyEight.Two.no_cover
#print axioms ForcedTwentyEight.Two.orth_of_two
#print axioms ForcedTwentyEight.Two.three_extra
#print axioms ForcedTwentyEight.Two.cross
#print axioms ForcedTwentyEight.Examples.needs_forced
#print axioms ForcedTwentyEight.Examples.not_both
#print axioms ForcedTwentyEight.Examples.contact_y
#print axioms ForcedTwentyEight.Examples.missing_y
end

section
#print axioms DyadicAngles.exists_overTwo
#print axioms DyadicAngles.three_pivots
#print axioms DyadicAngles.four_pivots
#print axioms DyadicAngles.every_frame
#print axioms DyadicAngles.component_four
#print axioms DyadicAngles.component_two
#print axioms DyadicAngles.rational_pivots
#print axioms DyadicAngles.ring_condition_four
#print axioms DyadicAngles.ring_condition_two
#print axioms DyadicAngles.no_map_four
#print axioms DyadicAngles.no_map_two
#print axioms DyadicAngles.half_mem_four
#print axioms DyadicAngles.half_mem_two
#print axioms DyadicAngles.many_pivots
#print axioms DyadicAngles.exceptional_mono
#print axioms DyadicAngles.no_sphere
#print axioms DyadicAngles.sphere_iff
#print axioms DyadicAngles.avoid_sharp
#print axioms DyadicAngles.ring_iff_four
#print axioms DyadicAngles.ring_iff_two
#print axioms DyadicAngles.small_residues
#print axioms DyadicAngles.rational_half
#print axioms DyadicAngles.F4.avoids
#print axioms DyadicAngles.no_dominating
#print axioms DyadicAngles.bound_two
#print axioms DyadicAngles.Examples.star_one
#print axioms DyadicAngles.Examples.axes_none
#print axioms DyadicAngles.Examples.ck_seventeen
#print axioms DyadicAngles.Examples.ck_half
#print axioms DyadicAngles.Examples.f4_not_two
end

section
#print axioms FourBlockers.five_outgoing
#print axioms FourBlockers.five_outgoing_of
#print axioms FourBlockers.four_blockers_impossible
#print axioms FourBlockers.low_pair
#print axioms FourBlockers.high_overlap
#print axioms FourBlockers.joint_bound
#print axioms FourBlockers.small_loss
#print axioms FourBlockers.last_sector
#print axioms FourBlockers.count_kappa
#print axioms FourBlockers.canon
#print axioms FourBlockers.finals
#print axioms FourBlockers.finalSpecial
#print axioms FourBlockers.Four.missing_cross
#print axioms FourBlockers.exists_four
#print axioms FourBlockers.four_of_outgoing
#print axioms FourBlockers.bases12_exists
#print axioms FourBlockers.contacts_needed
#print axioms FourBlockers.third_contact_needed
#print axioms FourBlockers.eight_needed
end

section
#print axioms EightPattern.eightUnique
#print axioms EightPattern.eightUnique_of_tree
#print axioms EightPattern.nineTenTheorem
#print axioms EightPattern.contactBound_nine_30
#print axioms EightPattern.excluded_of
#print axioms EightPattern.chk_sound
#print axioms EightPattern.shown_isShown
#print axioms EightPattern.changed_closed
#print axioms EightPattern.strict_closed
#print axioms EightPattern.part_zero
end

section
open ThreeContacts
#print axioms loose_base
#print axioms loose_base_card
#print axioms eight
#print axioms eight_complex
#print axioms sharp_base
#print axioms sharp_loose
#print axioms sharp_gram
#print axioms gram_exists
#print axioms shared_ray
#print axioms repeated
#print axioms three_contacts
#print axioms no_motion
#print axioms base_cut
#print axioms field_degree
#print axioms infinite_placements
#print axioms infinite_rotations
end

section
#print axioms OddTransversal.graph_generates
#print axioms OddTransversal.graph_generates'
#print axioms OddTransversal.odd_cycles_iff
#print axioms OddTransversal.step_unique
#print axioms OddTransversal.generation
#print axioms OddTransversal.generation_helped
#print axioms OddTransversal.generation_two
#print axioms OddTransversal.generation_colours
#print axioms OddTransversal.four_colouring
#print axioms OddTransversal.two_caps
#print axioms OddTransversal.twelve
#print axioms OddTransversal.perpendicular_pair
#print axioms OddTransversal.pair_of_meets
#print axioms OddTransversal.generating_one_root
#print axioms OddTransversal.meets_of_oddCycles
#print axioms OddTransversal.main_theorem
#print axioms OddTransversal.main_theorem_helped
#print axioms OddTransversal.three_tests
#print axioms OddTransversal.odd_cycles_tests
#print axioms OddTransversal.triangleFree_colours
#print axioms OddTransversal.two_colours
#print axioms OddTransversal.exists_maxPair
#print axioms OddTransversal.complete_multipartite
#print axioms OddTransversal.parts_le
#print axioms OddTransversal.two_or_three
#print axioms OddTransversal.bases
#print axioms OddTransversal.base_identity
#print axioms OddTransversal.cauchy_schwarz
#print axioms OddTransversal.quotient_free
#print axioms OddTransversal.sum_identity
#print axioms OddTransversal.projection
#print axioms OddTransversal.rays_ring
#print axioms OddTransversal.Examples.met
#print axioms OddTransversal.Examples.needs_uncolourable
#print axioms OddTransversal.Examples.needs_critical
#print axioms OddTransversal.Examples.over_tri
#print axioms OddTransversal.Examples.five_inner
#print axioms OddTransversal.Examples.root_needed
#print axioms OddTransversal.Examples.tests_met
#print axioms OddTransversal.Examples.poles_met
end

section
#print axioms Specialize.substitution
#print axioms Specialize.IsPlacement.orth
#print axioms Specialize.IsPlacement.uncolourable
#print axioms Specialize.IsPlacement.bounds
#print axioms Specialize.image_system
#print axioms Specialize.smallest_faithful
#print axioms Specialize.most_faithful
#print axioms Specialize.rational_faithful
#print axioms Specialize.real_of_rank
#print axioms Specialize.place_integral
#print axioms Specialize.real_place
#print axioms Specialize.algebraic_injective
#print axioms Specialize.algebraic_embedding
#print axioms Specialize.Examples.ck_all
#print axioms Specialize.Examples.not_without
#print axioms Specialize.Examples.formal_vector
#print axioms Specialize.exists_pole
#print axioms Specialize.exists_maxPole
#print axioms Specialize.two_le_pole
#print axioms Specialize.pole_two
#print axioms Specialize.pole_three
#print axioms Specialize.pole_unramified
#print axioms Specialize.pole_ramified
#print axioms Specialize.pattern_two
#print axioms Specialize.pattern_three
#print axioms Specialize.selection
#print axioms Specialize.standard_two
#print axioms Specialize.rational_full
#print axioms Specialize.rational_two
#print axioms Specialize.Examples.ck_two
#print axioms Specialize.Examples.axes_none
#print axioms Specialize.parts_two
#print axioms Specialize.parts_three
end

section
open ForcedOne24
#print axioms third_horizontal
#print axioms three_labels
#print axioms seventeen
#print axioms five_contexts
#print axioms exists_crossed
#print axioms perpendicular_zeros
#print axioms two_bases
#print axioms Crossed.counts
#print axioms Selection.colouring
#print axioms covered_or
#print axioms exists_wing_cover
#print axioms high_contacts
#print axioms full_wing
#print axioms forcedOneNeeds_iff
#print axioms oneNeeds_24_of
#print axioms forcedOneNeeds_24_of
#print axioms Searches.forcedOneNeeds_24
#print axioms Searches.perpendicular_zeros
#print axioms zero_possible
#print axioms two_vertex_cut
#print axioms four_edge_cut
#print axioms Examples.not_forcedOneNeeds_26
#print axioms Examples.least_number
#print axioms Examples.perpendicular_exists
#print axioms Examples.orth_needed
#print axioms Examples.wing_cover_25
#print axioms Examples.cuts_system
#print axioms Examples.clifton_side
end

section
open FourPairContexts
#print axioms table
#print axioms repeated_count
#print axioms one_ordinary_general
#print axioms cut_two
#print axioms ActiveProblem.cut_full
#print axioms no_triple
#print axioms exists_form
#print axioms at_most_two_extra
#print axioms at_most_two_extra'
#print axioms rules_met
#print axioms numbers_needed
end

section
open FourOrdinary
#print axioms mates_twice
#print axioms active_count
#print axioms Case.setting
#print axioms Case.four
#print axioms Case.load_eq
#print axioms Case.two_le
#print axioms Case.le_three_private
#print axioms exists_form
#print axioms no_case
#print axioms no_mate_thirty
#print axioms no_single_mate
#print axioms ordinary_mates
#print axioms ordinary_mates'
#print axioms rules_met
#print axioms numbers_needed
end

section
open OneOffPlanes
#print axioms component_field
#print axioms component_degree
#print axioms component_degree_self
#print axioms one_exception
#print axioms two_escape
#print axioms two_escape_subinterval
#print axioms two_without_stationary_neighbour
#print axioms Motion.frame
#print axioms two_escape_frame
#print axioms component_all
#print axioms component_one
#print axioms two_escape_of
#print axioms escapes_iff_span
#print axioms Examples.smallest_exists
#print axioms Examples.motion_needs_smallest
#print axioms Examples.field_needs_smallest
end

section
#print axioms AnyDeletion.twelve
#print axioms AnyDeletion.outside_normals
#print axioms AnyDeletion.no_plane
#print axioms AnyDeletion.through_thirty
#print axioms AnyDeletion.through_thirtyone
#print axioms AnyDeletion.leavesTwenty_of_searches
#print axioms AnyDeletion.signs_one_root
#print axioms AnyDeletion.signs_of_single
#print axioms AnyDeletion.signs_degree
#print axioms AnyDeletion.instance_exists
#print axioms AnyDeletion.degree_four_without_deletion
end

section
open OppositeSlots
#print axioms OppositeSlots.identity
#print axioms OppositeSlots.positive
#print axioms OppositeSlots.smallForcesSmall
#print axioms OppositeSlots.oneOpposite
#print axioms OppositeSlots.oneExtra
#print axioms OppositeSlots.oneExtraPartial
#print axioms OppositeSlots.extraIsClifton
#print axioms OppositeSlots.cliftonIsExtra
#print axioms OppositeSlots.block
#print axioms OppositeSlots.path
#print axioms OppositeSlots.frames
#print axioms OppositeSlots.d_two
#print axioms OppositeSlots.exists_slots
#print axioms OppositeSlots.slots_unique
#print axioms OppositeSlots.short_absent
#print axioms OppositeSlots.Examples.one_occurs
#print axioms OppositeSlots.Examples.third_attained
#print axioms OppositeSlots.Examples.none_occurs
#print axioms OppositeSlots.Examples.different_needed
#print axioms OppositeSlots.Examples.short_occurs
end

section
open TwentyFiveExtra
#print axioms section_four
#print axioms five_unit
#print axioms paired_marks
#print axioms second_with_rings
#print axioms second_inequality
#print axioms unconditional
#print axioms twenty_nine
#print axioms thirty_six
#print axioms twenty_five_or_row
#print axioms twenty_five
#print axioms Examples.ring_met
#print axioms Examples.closing_needed
#print axioms Examples.five_needed
#print axioms Examples.check_can_fail
end

section
open FourAngles
#print axioms exists_mu
#print axioms family
#print axioms sum_squares
#print axioms no_cap_thirty
#print axioms four_angles
#print axioms sharp
#print axioms sharp_angle
#print axioms single_base_test
#print axioms cap_of_triples
#print axioms no_fit
#print axioms forced_triple
#print axioms forced_cap
#print axioms exceptional_pair
#print axioms exceptional_cap
#print axioms no_coincidence
#print axioms clean_of_partition
#print axioms dual_operator
#print axioms dual_nonpos
#print axioms exists_second
#print axioms second_unique
#print axioms quartic_decides
#print axioms placement_alternative
#print axioms isolated_degree
#print axioms isolated_two
#print axioms dense_placements
#print axioms one_square_root
#print axioms Examples.smallest_exists
#print axioms Examples.thirty_sharp
#print axioms Examples.needs_xy
#print axioms Examples.cap_needs_room
#print axioms Examples.clean_exists
end

section
open RaySign
#print axioms signForm_ne
#print axioms signForm_smul
#print axioms orient_spec
#print axioms orient_unique
#print axioms orient_smul
#print axioms orient_continuousOn
#print axioms no_reversal
#print axioms motion_no_reversal
#print axioms smallest_no_reversal
#print axioms no_rational_family
#print axioms realise
#print axioms limit_signForm
#print axioms no_odd
#print axioms parity_hom
#print axioms parity
#print axioms parity_basis
#print axioms one_more_ray
#print axioms one_more_ray_free
#print axioms no_poly
#print axioms finitely_many_positions
#print axioms no_rational_component
#print axioms two_wings
#print axioms wing_algebraic
#print axioms three_wings_one
#print axioms three_wings
#print axioms no_three_wings
#print axioms no_two_wings
#print axioms nine_known
#print axioms nine_algebraic
#print axioms nine_stationary
#print axioms Examples.smallest_exists
#print axioms Examples.reversal_with_two_neighbours
#print axioms Examples.needs_smallest
#print axioms Examples.one_wing_moves
#print axioms Examples.wings_exist
end

section
open LinkedWings
#print axioms LinkedWings.three_groups_degree
#print axioms LinkedWings.three_groups_root
#print axioms LinkedWings.one_basis_degree
#print axioms LinkedWings.one_basis_root
#print axioms LinkedWings.two_bases_degree
#print axioms LinkedWings.two_bases_root
#print axioms LinkedWings.Mate.mark
#print axioms LinkedWings.planes_differ
#print axioms LinkedWings.normals_not_orth
#print axioms LinkedWings.no_pentagon
#print axioms LinkedWings.no_hexagon
#print axioms LinkedWings.one_basis_core
#print axioms LinkedWings.two_bases_core
#print axioms LinkedWings.Examples.three_groups_occur
#print axioms LinkedWings.Examples.one_basis_occurs
#print axioms LinkedWings.Examples.two_bases_occur
#print axioms LinkedWings.Examples.three_groups_needs_distinct
#print axioms LinkedWings.Examples.one_basis_needs_another
#print axioms LinkedWings.Examples.outgoing_projection
#print axioms LinkedWings.Examples.incoming_not_projection
end

section
#print axioms MateConic.same_base_degree
#print axioms MateConic.same_base_root
#print axioms MateConic.other_base_degree
#print axioms MateConic.other_base_root
#print axioms MateConic.same_base_core
#print axioms MateConic.conic_poly
#print axioms MateConic.conics_differ
#print axioms MateConic.base_conic
#print axioms MateConic.mateNormal_eq
#print axioms MateConic.Examples.same_base_occurs
#print axioms MateConic.Examples.other_base_occurs
#print axioms MateConic.Examples.same_base_needs_unknown
end

section
#print axioms ElevenRays.determined
#print axioms ElevenRays.determined_iff
#print axioms ElevenRays.second_class
#print axioms ElevenRays.two_classes
#print axioms ElevenRays.frame_unique
#print axioms ElevenRays.rotation
#print axioms ElevenRays.ten
#print axioms ElevenRays.ten_not_enough
#print axioms ElevenRays.dodec_text
#print axioms ElevenRays.ten_fields
#print axioms ElevenRays.ten_planes
#print axioms ElevenRays.ten_plane
#print axioms ElevenRays.field_determined
#print axioms ElevenRays.field_exception
#print axioms ElevenRays.coordinates_determined
#print axioms ElevenRays.coordinates_exception
#print axioms ElevenRays.coordinates_iff
#print axioms ElevenRays.descent
#print axioms ElevenRays.twist
#print axioms ElevenRays.not_covered
#print axioms ElevenRays.long_cycle
#print axioms ElevenRays.long_cycle_field
#print axioms ElevenRays.omit_fourteen
#print axioms ElevenRays.omit_fourteen_coordinates
#print axioms ElevenRays.cosField_restrict
#print axioms ElevenRays.Examples.exception_met
#print axioms ElevenRays.Examples.different_needed
#print axioms ElevenRays.Examples.lists
#print axioms ElevenRays.Examples.omit_met
end

section
open EightOutsiders
#print axioms EightOutsiders.main
#print axioms EightOutsiders.consequence
#print axioms EightOutsiders.forRays
#print axioms EightOutsiders.Examples.sharp
#print axioms EightOutsiders.Examples.four_cycle_needed
#print axioms EightOutsiders.Examples.one_neighbour_needed
#print axioms EightOutsiders.no_triangle
#print axioms EightOutsiders.one_triangle
#print axioms EightOutsiders.disjoint_triangles
#print axioms EightOutsiders.joined_triangles
end

section
open ForcedProjections
#print axioms Four.clean
#print axioms Four.key
#print axioms blocks_iff
#print axioms equality_two
#print axioms coplanar_third
#print axioms four_ex_iff
#print axioms third_sharp
#print axioms partition_third
#print axioms family_no_fit
#print axioms cap_of_no_fit
#print axioms projection_no_fit
#print axioms projection_cap
#print axioms projection_triple
#print axioms projection_inequality
#print axioms completion_cap
#print axioms phase
#print axioms phase_base
#print axioms phase_numbers
#print axioms phase_small
#print axioms Four.three_ne
#print axioms pairing
#print axioms arc_order
#print axioms angular_order
#print axioms best_pairing
#print axioms x_positive
#print axioms bases_disjoint
#print axioms one_edge
#print axioms no_other_contact
#print axioms second_two
#print axioms strict_family
#print axioms strict_avoid
#print axioms Examples.equality_ex
#print axioms Examples.strict_ex
#print axioms Examples.fails_ex
#print axioms Examples.needs_coplanar
end

section
open TwoBaseMatrix
#print axioms parametrization
#print axioms cone_iff
#print axioms form_H
#print axioms least_eigenvalue
#print axioms common_least
#print axioms min_eq_max
#print axioms definite_of_cone
#print axioms rational_definite
#print axioms gen_iff
#print axioms matrix_test
#print axioms suffices_for_all
#print axioms test_vectors
#print axioms scalar_suffices
#print axioms ray_iff
#print axioms inner_ray
#print axioms only_freedom
#print axioms minors_iff
#print axioms definite_test
#print axioms rational_test
#print axioms entries_mem
#print axioms field_certificate
#print axioms Examples.scalar_stronger
#print axioms Examples.impossible_ex
#print axioms Examples.orientation_needed
#print axioms Examples.coplanar_case
end

section
#print axioms SmallDegreeZeros.quadratic_theorem
#print axioms SmallDegreeZeros.quadratic_isolated_theorem
#print axioms SmallDegreeZeros.general_theorem
#print axioms SmallDegreeZeros.approx
#print axioms SmallDegreeZeros.isolated
#print axioms SmallDegreeZeros.eliminate
#print axioms SmallDegreeZeros.singular_isolated
#print axioms SmallDegreeZeros.flexible_zero_can_be_transcendental
end

section
#print axioms AbsoluteDegree.chart_theorem
#print axioms AbsoluteDegree.variables_theorem
#print axioms AbsoluteDegree.degree_theorem
#print axioms AbsoluteDegree.degree_37
#print axioms AbsoluteDegree.cosine_theorem
#print axioms AbsoluteDegree.isolated_theorem
#print axioms AbsoluteDegree.placements
#print axioms AbsoluteDegree.exists_good
#print axioms AbsoluteDegree.hypotheses_met
#print axioms AbsoluteDegree.small_field
#print axioms AbsoluteDegree.not_always
end

section
open NoMatchingPartition
#print axioms TriangleRules.IsSmallestKS.rayCritical
#print axioms RayCritical.in_base
#print axioms RayCritical.third
#print axioms contacts_of_sizes
#print axioms ContactPartition.pq
#print axioms ContactPartition.forced_contacts
#print axioms ContactPartition.exceptional
#print axioms exceptional_needs_31
#print axioms partition_of_matching
#print axioms no_partition_through_30
#print axioms smallest_no_partition
#print axioms partition_at_31
#print axioms repeated_contacts
#print axioms repeated_needs_30
#print axioms repeated_closed_by_one
#print axioms Examples.critical_exists
#print axioms Examples.two_contacts
#print axioms Examples.three_contacts
end

section
open QuarticMaximum
#print axioms maximum_step_onTurns
#print axioms maximum_step
#print axioms maximiser_im4
#print axioms maximiser_nonneg
#print axioms exists_maximiser
#print axioms exists_axis
#print axioms re4_turn
#print axioms pencil
#print axioms invisible
#print axioms r4_isQuartic
#print axioms mono_isQuartic
#print axioms step_fails_without_maximum
#print axioms standard_not_maximiser
end

section
#print axioms FiveBowties.five_bowties
#print axioms FiveBowties.five_forced
#print axioms FiveBowties.four_bowties
#print axioms FiveBowties.three_bowties
#print axioms FiveBowties.all_centres
#print axioms FiveBowties.not_four_fixed
#print axioms FiveBowties.three_fixed
#print axioms FiveBowties.all_two
#print axioms FiveBowties.eleven_bases
#print axioms FiveBowties.not_once
#print axioms FiveBowties.choose_two
#print axioms FiveBowties.no_five_rays
#print axioms FiveBowties.no_five
#print axioms FiveBowties.example_five
#print axioms FiveBowties.control_apart
end

section
#print axioms RepeatedSupports.contact_test
#print axioms RepeatedSupports.obtuse
#print axioms RepeatedSupports.acute
#print axioms RepeatedSupports.test_free
#print axioms RepeatedSupports.formula
#print axioms RepeatedSupports.equality_one
#print axioms RepeatedSupports.equality_two_pairs
#print axioms RepeatedSupports.both_repeat
#print axioms RepeatedSupports.coplanar_supports
#print axioms RepeatedSupports.cand_impossible
#print axioms RepeatedSupports.no_contacts_in_yuOh
#print axioms RepeatedSupports.contact_outside_yuOh
#print axioms RepeatedSupports.Field.placement_alternative
#print axioms RepeatedSupports.Field.isolated_degree
#print axioms RepeatedSupports.Field.isolated_two
#print axioms RepeatedSupports.Field.equality_over
#print axioms RepeatedSupports.Field.one_square_root
#print axioms RepeatedSupports.five_points
#print axioms RepeatedSupports.conic_degree
#print axioms RepeatedSupports.not_proportional
#print axioms RepeatedSupports.caseA_labels
#print axioms RepeatedSupports.caseA_count
#print axioms RepeatedSupports.caseA_degree
#print axioms RepeatedSupports.quart_ne
#print axioms RepeatedSupports.caseB_count
#print axioms RepeatedSupports.caseB_degree
#print axioms RepeatedSupports.Examples.one_colouring_needed
#print axioms RepeatedSupports.Examples.negative_case
#print axioms RepeatedSupports.Examples.positive_case
#print axioms RepeatedSupports.Examples.table
#print axioms RepeatedSupports.Examples.caseA_exists
#print axioms RepeatedSupports.Examples.caseB_exists
#print axioms RepeatedSupports.Examples.labels_different
#print axioms RepeatedSupports.Examples.nonsingular_needed
end

section
#print axioms EveryDeletion.generates
#print axioms EveryDeletion.spans_of_all
#print axioms EveryDeletion.spans
#print axioms EveryDeletion.mates_blocked
#print axioms EveryDeletion.blocked_of_base
#print axioms EveryDeletion.Blocked.distinct
#print axioms EveryDeletion.Blocked.equation
#print axioms EveryDeletion.two_roots
#print axioms EveryDeletion.same_of_v
#print axioms EveryDeletion.one_completion
#print axioms EveryDeletion.two_completions
#print axioms EveryDeletion.Coordinates.field_eq
#print axioms EveryDeletion.field_eq_disc
#print axioms EveryDeletion.exists_coordinates
#print axioms EveryDeletion.exists_conjugation
#print axioms EveryDeletion.completion_of_embedding
#print axioms EveryDeletion.exactly_two
#print axioms EveryDeletion.proportional
#print axioms EveryDeletion.second_placement
#print axioms EveryDeletion.first_case
#print axioms EveryDeletion.second_case
#print axioms EveryDeletion.one_root
#print axioms EveryDeletion.nonsquare
#print axioms EveryDeletion.two_forms
#print axioms EveryDeletion.two_neighbours
#print axioms EveryDeletion.every_deletion_31
#print axioms EveryDeletion.quadratic_31
#print axioms EveryDeletion.odd_degree_31
#print axioms EveryDeletion.rigid_31
#print axioms EveryDeletion.rational_31
#print axioms EveryDeletion.second_placement_31
#print axioms EveryDeletion.smallest_rigid
#print axioms EveryDeletion.instance_exists
#print axioms EveryDeletion.two_completions_occur
#print axioms EveryDeletion.oblique_needed
end

section
open TwoConflicts
#print axioms lemma_A
#print axioms lemma_a_graph
#print axioms switch_theorem
#print axioms private_repair_theorem
#print axioms repair_theorem
#print axioms private_space_theorem
#print axioms space_theorem
#print axioms Examples.three_conflicts_fail
#print axioms Examples.no_switch_for_three
#print axioms Examples.hypotheses_met
#print axioms Examples.control_colourable
end

section
open UnavoidablePairs
#print axioms UnavoidablePairs.unavoidable_pairs
#print axioms UnavoidablePairs.unselected_support
#print axioms UnavoidablePairs.supports
#print axioms UnavoidablePairs.peeling
#print axioms UnavoidablePairs.fields
#print axioms UnavoidablePairs.nine_outsiders
#print axioms UnavoidablePairs.nine_family
#print axioms UnavoidablePairs.nine_fields
#print axioms UnavoidablePairs.Examples.six_met
#print axioms UnavoidablePairs.Examples.nine_met
#print axioms UnavoidablePairs.Examples.omission_needed
#print axioms UnavoidablePairs.Examples.two_needed
end

section
#print axioms RamseyTest.exists_derivation
#print axioms RamseyTest.speed_copy
#print axioms RamseyTest.no_copy
#print axioms RamseyTest.uniform_colouring
#print axioms RamseyTest.not_ramsey
#print axioms RamseyTest.colours_le
#print axioms RamseyTest.exists_weights
#print axioms RamseyTest.fit_iff
#print axioms RamseyTest.Frame.rotation
#print axioms RamseyTest.off_of_second
#print axioms RamseyTest.whole_of_second
#print axioms RamseyTest.whole_of_bisectors
#print axioms RamseyTest.rank_le_four
#print axioms RamseyTest.exists_choice
#print axioms RamseyTest.no_fit_Y
#print axioms RamseyTest.no_fit_Z
#print axioms RamseyTest.witness
#print axioms RamseyTest.derivation_of_transcendental
#print axioms RamseyTest.witness_Y
#print axioms RamseyTest.test_Y
#print axioms RamseyTest.pointsY_eq
#print axioms RamseyTest.witness_Z
#print axioms RamseyTest.test_Z
#print axioms RamseyTest.covered_of_smallest
#print axioms RamseyTest.test_smallest
#print axioms RamseyTest.tensor_of_algebraic
#print axioms RamseyTest.ramsey_of_algebraic
#print axioms RamseyTest.ramsey_subset
#print axioms RamseyTest.algebraic_iff
#print axioms RamseyTest.covered_exists
#print axioms RamseyTest.covered_by_lemma
#print axioms RamseyTest.not_ramsey_line
#print axioms RamseyTest.algebraic_not_covered
#print axioms RamseyTest.pair_ramsey
#print axioms RamseyTest.pair_not_covered
end

section
open Hinges
#print axioms velocity_theorem
#print axioms base_theorem
#print axioms line_theorem
#print axioms hinge_theorem
#print axioms block_theorem
#print axioms two_hinges_theorem
#print axioms no_triangle_theorem
#print axioms half_theorem
#print axioms half_count_theorem
#print axioms span_theorem
#print axioms span_theorem'
#print axioms four_theorem
#print axioms velocity_span_theorem
#print axioms reconstruction_step_theorem
end

section
open QuarticPencil QuarticPencil.Examples
#print axioms special_of_three
#print axioms special_of_three_bases
#print axioms sumsToZero_of_four
#print axioms fullRank_of_centre
#print axioms ck_fullRank
#print axioms sumsToZero_of_five
#print axioms fullRank_of_five
#print axioms at_most_four
#print axioms ck_fullRank_five
#print axioms four_possible
#print axioms one_basis
#print axioms two_not_enough
end

section
open TwelveUnknown
#print axioms TwelveUnknown.completion_theorem
#print axioms TwelveUnknown.nearby_theorem
#print axioms TwelveUnknown.motion_theorem
#print axioms TwelveUnknown.one_pair_theorem
#print axioms TwelveUnknown.angle_theorem
#print axioms TwelveUnknown.angles
#print axioms TwelveUnknown.marked_base
#print axioms TwelveUnknown.two_wings
#print axioms TwelveUnknown.next_axis
#print axioms TwelveUnknown.ten
#print axioms TwelveUnknown.nine
#print axioms TwelveUnknown.generated_degree
#print axioms TwelveUnknown.Examples.table_values
#print axioms TwelveUnknown.Examples.six_passes
#print axioms TwelveUnknown.Examples.loose_pair_exists
#print axioms TwelveUnknown.Examples.outgoing_projection
#print axioms TwelveUnknown.Examples.incoming_not_projection
end

section
#print axioms TwoGrams.fullRank_iff
#print axioms TwoGrams.exists_twist
#print axioms TwoGrams.Twist.unique
#print axioms TwoGrams.Twist.same
#print axioms TwoGrams.Twist.axis
#print axioms TwoGrams.Twist.edge
#print axioms TwoGrams.Family.signs
#print axioms TwoGrams.one_rotation
#print axioms TwoGrams.far
#print axioms TwoGrams.far_rays
#print axioms TwoGrams.far_signs
#print axioms TwoGrams.far_iff
#print axioms TwoGrams.not_fullRank_of_congruent
#print axioms TwoGrams.exists_signs
#print axioms TwoGrams.angular_edge
#print axioms TwoGrams.no_relation
#print axioms TwoGrams.motions
#print axioms TwoGrams.no_speed
#print axioms TwoGrams.ten_columns
#print axioms TwoGrams.exists_minor
#print axioms TwoGrams.det_eq
#print axioms TwoGrams.order_ten
#print axioms TwoGrams.axis_edge
#print axioms TwoGrams.three_edges
#print axioms TwoGrams.isolated
#print axioms TwoGrams.second_base
#print axioms TwoGrams.near
#print axioms TwoGrams.near_31
#print axioms TwoGrams.rank_six
#print axioms TwoGrams.start_six
#print axioms TwoGrams.second_zero
#print axioms TwoGrams.ten_completed
#print axioms TwoGrams.order_completed
#print axioms TwoGrams.order_bisectors
#print axioms TwoGrams.far_zero
#print axioms TwoGrams.family_of_covered
#print axioms TwoGrams.family_exists
#print axioms TwoGrams.ring_family
#print axioms TwoGrams.ring_placement
#print axioms TwoGrams.ring_not_same
#print axioms TwoGrams.ring_ranks
#print axioms TwoGrams.cut_fails
end

section
open IntegralTurns
#print axioms chain_height
#print axioms System.two_turns
#print axioms System.forest
#print axioms System.same_tree
#print axioms extend_place
#print axioms integral_iff_cos
#print axioms ring_five
#print axioms ring_two_turns
#print axioms cycle_two_turns
#print axioms exists_kept
#print axioms kept_forest
#print axioms formula_one
#print axioms inequality_two
#print axioms independent_turns
#print axioms positive_iff
#print axioms ks_two_pivots
#print axioms ks_three_trees
#print axioms ks_count
#print axioms turn_irrational
#print axioms ks_count_irrational
#print axioms rational_turns_forest
#print axioms twelve_29
#print axioms needed_of_twelve
#print axioms twelve_30
#print axioms twelve_equality
#print axioms Examples.ck_table
#print axioms Examples.peres_table
#print axioms Examples.one_base
#print axioms Examples.ck_ring
#print axioms Examples.all_integral
#print axioms Examples.twelve_controls
end

section
open FiveClasses
#print axioms five_normClasses
#print axioms five_of_cover
#print axioms not_1236
#print axioms five_turnClasses
#print axioms five_other_classes
#print axioms four_irrationalTurnClasses
#print axioms angles_independent
#print axioms le_turnRank
#print axioms four_le_turnRank
#print axioms Model.ordinary
#print axioms Par.last_rule
#print axioms Examples.ck_turnClasses
#print axioms Examples.ck_normClasses
#print axioms Examples.ck_irrationalTurnClasses
#print axioms Examples.ck_turnRank
#print axioms Examples.axes_one
end

section
open EightHinges
#print axioms eight_for_derivations
#print axioms eight_for_fields
#print axioms eight_from_searches
#print axioms two_hinge_block
#print axioms clifton_calculation
#print axioms incidence
#print axioms only_prism
#print axioms three_contacts
#print axioms derivation_theorem
#print axioms field_span
#print axioms field_reconstruction
#print axioms field_trdeg
#print axioms Examples.cube_family
#print axioms Examples.prism_family
#print axioms Examples.moving_exists
#print axioms Examples.moving_few
end

section
#print axioms ThirtyContacts.contact_nonzero
#print axioms ThirtyContacts.row_negative
#print axioms ThirtyContacts.cofactor_sign
#print axioms ThirtyContacts.path_product
#print axioms ThirtyContacts.four_dots
#print axioms ThirtyContacts.signs_of_real
#print axioms ThirtyContacts.no_rays
#print axioms ThirtyContacts.SignEquations.mono
#print axioms ThirtyContacts.refuted
#print axioms ThirtyContacts.Nine.one
#print axioms ThirtyContacts.count
#print axioms ThirtyContacts.twice_meeting
#print axioms ThirtyContacts.sum_excess
#print axioms ThirtyContacts.meeting_ge
#print axioms ThirtyContacts.three_repeats_le
#print axioms ThirtyContacts.no_three_repeats
#print axioms ThirtyContacts.no_external
#print axioms ThirtyContacts.normal_form
#print axioms ThirtyContacts.no_first
#print axioms ThirtyContacts.no_second
#print axioms ThirtyContacts.nine_of_rays
#print axioms ThirtyContacts.contacts_disjoint
#print axioms ThirtyContacts.atMostThirty
#print axioms ThirtyContacts.Examples.five_ok
#print axioms ThirtyContacts.Examples.five_no_signs
#print axioms ThirtyContacts.Examples.five_no_rays
#print axioms ThirtyContacts.Examples.pair_rays
#print axioms ThirtyContacts.Examples.pair_signs
#print axioms ThirtyContacts.Examples.clean
#print axioms ThirtyContacts.Examples.nine_separate
#print axioms ThirtyContacts.Examples.nine_count
end

section
open FourTrees
#print axioms steers
#print axioms count_groups
#print axioms meets
#print axioms Tight.away
#print axioms Tight.delta_zero
#print axioms Tight.leaf
#print axioms Tight.inner
#print axioms Tight.trimmed_euler
#print axioms Tight.count
#print axioms frames_add_free
#print axioms frames_le_seven
#print axioms frames_le_six
#print axioms tight
#print axioms four_trees
#print axioms four_trees_29
#print axioms four_trees_30_critical
#print axioms four_trees_30
#print axioms fewer_bases
#print axioms count_of_four
#print axioms turns_29
#print axioms turns_30
#print axioms irrational_turns
#print axioms from_searches
#print axioms Examples.exists_overFive
#print axioms Examples.text_step_fails
#print axioms Examples.tight_example
#print axioms Examples.seven_not_enough
end

section
open TenAway
#print axioms flat_thirty
#print axioms six_ordinary
#print axioms mul_add_ten
#print axioms rule_of_ten
#print axioms thirty
#print axioms twenty_seven_listed
#print axioms numExtra_eq
#print axioms twenty_seven
#print axioms twentySeven
#print axioms earlier_of
#print axioms rule_of_ten'
#print axioms twentySeven'
#print axioms four_trees_30
#print axioms single_ray
#print IntegralTurns.TwentySeven
end

section
open TightFrame
#print axioms signed_sum
#print axioms sum_weight
#print axioms sum_nonpos_of_weight
#print axioms directed_sum
#print axioms triple_products
#print axioms orient
#print axioms IsPlacement.conf
#print axioms cyc_false
#print axioms spl_false
#print axioms not_isPlacement
#print axioms Examples.nearMiss_g6
#print axioms Examples.nearMiss_edges
#print axioms Examples.nearMiss_not_embeddable
#print axioms Examples.axes
end

section
#print axioms SevenAndThree.repair
#print axioms SevenAndThree.fail_cases
#print axioms SevenAndThree.Pattern.unique
#print axioms SevenAndThree.one_contact
#print axioms SevenAndThree.price
#print axioms SevenAndThree.triples_ok
#print axioms SevenAndThree.cover_le
#print axioms SevenAndThree.ev_zero
#print axioms SevenAndThree.edge_dot
#print axioms SevenAndThree.pal_edge
#print axioms SevenAndThree.pal_hit
#print axioms SevenAndThree.pal_diff
#print axioms SevenAndThree.shapes_two
#print axioms SevenAndThree.shapes_one
#print axioms SevenAndThree.shapes_own
#print axioms SevenAndThree.shapes_alone
#print axioms SevenAndThree.shapes_new
#print axioms SevenAndThree.shapes_single
#print axioms SevenAndThree.hint1_ok
#print axioms SevenAndThree.hint2_ok
#print axioms SevenAndThree.noSquare
#print axioms SevenAndThree.Config.exists_shape
#print axioms SevenAndThree.config_of
#print axioms SevenAndThree.Config.fail_le
#print axioms SevenAndThree.four_of_shown
#print axioms SevenAndThree.pole_of_shown
#print axioms SevenAndThree.fourColourings
#print axioms SevenAndThree.fourWithPole
#print axioms SevenAndThree.fourteenBases
#print axioms SevenAndThree.Examples.exists_seven
#print axioms SevenAndThree.Examples.five_fail
end

section
#print axioms PathSigns.parity_system
#print axioms PathSigns.parity_sound
#print axioms PathSigns.signs_sound
#print axioms PathSigns.sizes_sound
#print axioms PathSigns.check_sound
#print axioms PathSigns.notEmbeddable_iff
#print axioms PathSigns.parityAll_sound
#print axioms PathSigns.checkAll_sound
#print axioms PathSigns.path_identity
#print axioms PathSigns.UnitRays.signSystem
#print axioms PathSigns.UnitRays.edgeTest
#print axioms PathSigns.UnitRays.sizeSystem
#print axioms PathSigns.reorient_injective
#print axioms PathSigns.normal_unique
#print axioms PathSigns.card_solutions
#print axioms PathSigns.zero_of_rank
#print axioms PathSigns.multiple_of_lift
#print axioms PathSigns.lift_zero
#print axioms PathSigns.lift_mixed
#print axioms PathSigns.full_rank
#print axioms PathSigns.lifted_kernel
#print axioms PathSigns.before_trans
#print axioms PathSigns.rigid
#print axioms PathSigns.card_edge_stabiliser
#print axioms PathSigns.card_automorphisms
#print axioms PathSigns.card_normal
#print axioms PathSigns.automorphism_bounds
#print axioms PathSigns.accepted
#print axioms PathSigns.refused_edge
#print axioms PathSigns.sample25_0_no
#print axioms PathSigns.sample26_x0_no
#print axioms PathSigns.sample27_x0_no
#print axioms PathSigns.sample28_0_no
#print axioms PathSigns.sample28_x0_no
end

section
open TwentySevenExtra
#print axioms paths_spared
#print axioms charge_spared
#print axioms two_mates
#print axioms second_hub
#print axioms tree_table
#print axioms tree_out
#print axioms tree_excluded
#print axioms internal_pairs
#print axioms crossing_conditions
#print axioms blocked_base
#print axioms core_of
#print axioms pentagon_excluded
#print axioms two_cases
#print axioms twenty_seven
#print axioms twenty_seven_or_ring
#print axioms record_counts
#print axioms saving_needed
#print axioms old_price_too_large
#print axioms core_example
#print TwentySevenExtra.Calculations
#print TwentySevenExtra.Crossing
#print TwentySevenExtra.AngleRecords
end

section
#print axioms EvenBases.rotationExample
#print axioms EvenBases.axis
#print axioms EvenBases.shift
#print axioms EvenBases.gap
#print axioms EvenBases.Unit.card_star
#print axioms EvenBases.Unit.tight
#print axioms EvenBases.Unit.split
#print axioms EvenBases.le_card
#print axioms EvenBases.eq_card
#print axioms EvenBases.eight_mul
#print axioms EvenBases.sixteen_mul
#print axioms EvenBases.rowsThrough31
#print axioms EvenBases.twiceThrough29
#print axioms EvenBases.Placed.step
#print axioms EvenBases.d_pos
#print axioms EvenBases.Placed.pairs_ne
#print axioms EvenBases.turns
#print axioms EvenBases.noFurther
#print axioms EvenBases.EvenFamily.add
#print axioms EvenBases.outside
#print axioms EvenBases.even_support
#print axioms EvenBases.deficiency
#print axioms EvenBases.unique29
#print axioms EvenBases.not_ks
#print axioms EvenBases.corollary29
#print axioms EvenBases.shape31
#print axioms EvenBases.two_twenties
#print axioms EvenBases.unique31
#print axioms EvenBases.through31
#print axioms EvenBases.Examples.exists_family
#print axioms EvenBases.Examples.relation
#print axioms EvenBases.Examples.coloured
#print axioms EvenBases.Dodecahedron.ev_zero
#print axioms EvenBases.Dodecahedron.exists_twenty
end

section
open RepairPaths
#print axioms repair_fails_iff
#print axioms exists_step
#print axioms IsStep.missed
#print axioms Path.equation
#print axioms Path.equation_one
#print axioms Path.ends_ne
#print axioms Path.Shortest.option_once
#print axioms Path.Shortest.base_once
#print axioms Path.Shortest.len_le
#print axioms cap_positive
#print axioms oneMissed_of_cap
#print axioms OneMissed.exists_shortest
#print axioms OneMissed.sum_le_sides
#print axioms OneMissed.sides_add_three
#print axioms OneMissed.three_more
#print axioms OneMissed.equality
#print axioms OneMissed.extra_pairs
#print axioms OneMissed.link_pentagon
#print axioms OneMissed.nine
#print axioms OneMissed.away_add_shared
#print axioms OneMissed.twelve
#print axioms OneMissed.twelve_two
#print axioms Path.returning_two
#print axioms Path.returning_angle
#print axioms Path.returning_cap
#print axioms Path.returning_third
#print axioms not_all_three
#print axioms Examples.peres
#print axioms Examples.peres_sharp
#print axioms Examples.missed_needed
end

section
open ExcludedRows
#print axioms line_two
#print axioms only_rest
#print axioms rows_excluded
#print axioms twenty_five_or_rest
#print axioms twenty_five
#print axioms Examples.exception_needed
#print axioms Examples.square_can_fail
end

section
#print axioms ListedSigns.found_refutes
#print axioms ListedSigns.highFamily
#print axioms ListedSigns.noFourfold
#print axioms ListedSigns.always_twice
#print axioms ListedSigns.part_parity
#print axioms ListedSigns.part_check
#print axioms ListedSigns.example_family
#print axioms ListedSigns.not_complete_nil
end

section
open SelectionCode
#print axioms code_and_colourings
#print axioms uncolourable_cover
#print axioms rk_site_le
#print axioms three_iff
#print axioms read_injective
#print axioms dimension
#print axioms dim_code_independent
#print axioms cut_rank
#print axioms uncolourable_types
#print axioms common_attainable
#print axioms rk_comps
#print axioms dim_comps
#print axioms independent_of_girth
#print axioms connected_of_girth
#print axioms short_relation
#print axioms five_labels
#print axioms low_rank
#print axioms omit_two_private
#print axioms extra_at_private
#print axioms indispensable
#print axioms delta_lt
#print axioms site_redundant
#print axioms delta_eq
#print axioms support_gt
#print axioms card_gt
#print axioms delta_cycles
#print axioms twelve_tests
#print axioms twelve_lines
#print axioms Facts.sites_ge_cycle
#print axioms few_rays
#print axioms rank_four
#print axioms four_bits
#print axioms Equal.no_first
#print axioms Equal.no_second
#print axioms Equal.unique_placement
#print axioms Equal.two_over_sqrt_five
#print axioms Equal.equal_pairs
#print axioms Examples.ck_control
#print axioms Examples.three_needs_site
#print axioms Examples.mates_dependent
#print axioms Examples.seventeen_exist
#print axioms Examples.both_values
end

section
open LoopSeries
#print axioms exact_formula
#print axioms siteFactor_values
#print axioms rayFactor_values
#print axioms Z_eq_zero_iff
#print axioms Z_pos_of_without
#print axioms thirds_admissible
#print axioms proj_admissible
#print axioms exists_generic
#print axioms colouring_iff
#print axioms uncolourable_iff
#print axioms signed_sum_zero_iff
#print axioms Z_thirds
#print axioms connectedThrough_iff
#print axioms sum_comp
#print axioms separate
#print axioms negative_loop
#print axioms odd_even_sites
#print axioms odd_sites_two
#print axioms critical_loop
#print axioms coefficient_eq
#print axioms coefficient_ratio
#print axioms pair_coefficient
#print axioms local_identity
#print axioms read_any
#print axioms private_loop
#print axioms private_loop_angles
#print axioms private_loop_four
#print axioms private_loop_mate_of
#print axioms private_loop_mate_two
#print axioms private_loop_mate_three
#print axioms odd_ring_general
#print axioms odd_ring
#print axioms odd_ring_sharp
#print axioms Examples.peres_critical
#print axioms Examples.peres_loop
#print axioms Examples.peres_private
#print axioms Examples.even_ring
#print axioms Examples.one_basis
end

section
#print axioms HigherCounts.table
#print axioms HigherCounts.rows_total
#print axioms HigherCounts.left_over
#print axioms HigherCounts.averaged
#print axioms HigherCounts.priced
#print axioms HigherCounts.priced_special
#print axioms HigherCounts.two_holds
#print axioms HigherCounts.critical
#print axioms HigherCounts.two_extra
#print axioms HigherCounts.redundant
#print axioms HigherCounts.cases52
#print axioms HigherCounts.line33
#print axioms HigherCounts.line41
#print axioms HigherCounts.line44
#print axioms HigherCounts.line45
#print axioms HigherCounts.line51
#print axioms HigherCounts.line52
#print axioms HigherCounts.line53
#print axioms HigherCounts.sevenPatterns
#print axioms HigherCounts.need_section3
#print axioms HigherCounts.highRows
#print axioms HigherCounts.row_zero_two
#print axioms HigherCounts.row_zero_one
#print axioms HigherCounts.row_ten
end

section
#print axioms TwoPartitions.spread
#print axioms TwoPartitions.only_two
#print axioms TwoPartitions.rank_eq
#print axioms TwoPartitions.exact_of
#print axioms TwoPartitions.axis
#print axioms TwoPartitions.shift
#print axioms TwoPartitions.orbit_ne
#print axioms TwoPartitions.rays
#print axioms TwoPartitions.dual_connected
#print axioms TwoPartitions.exact_shift
#print axioms TwoPartitions.cosines
#print axioms TwoPartitions.gap_of
#print axioms TwoPartitions.good_of
#print axioms TwoPartitions.good_usual
#print axioms TwoPartitions.good_four
#print axioms TwoPartitions.good_eighteen
#print axioms TwoPartitions.table
#print axioms TwoPartitions.allSizes
#print axioms TwoPartitions.iv_spec
#print axioms TwoPartitions.exact_place
#print axioms TwoPartitions.checkedI
#print axioms TwoPartitions.checkedII
#print axioms TwoPartitions.checkedIII
#print axioms TwoPartitions.placements
#print axioms TwoPartitions.Placed.step
#print axioms TwoPartitions.one
#print axioms TwoPartitions.two
#print axioms TwoPartitions.four
#print axioms TwoPartitions.fifth
#print axioms TwoPartitions.normal
#print axioms TwoPartitions.excluded
#print axioms TwoPartitions.lastExcluded
#print axioms TwoPartitions.choices_all
#print axioms TwoPartitions.zeroOne_eq
#print axioms TwoPartitions.colours_card
#print axioms TwoPartitions.counts
#print axioms TwoPartitions.different
#print axioms TwoPartitions.size_ten
#print axioms TwoPartitions.exact_every
#print axioms TwoPartitions.fromNine
#print axioms TwoPartitions.lines_ok
#print axioms TwoPartitions.threePatterns
#print axioms TwoPartitions.Examples.no_shifts_ten
#print axioms TwoPartitions.Examples.size_nine
#print axioms TwoPartitions.Examples.size_2027
#print axioms TwoPartitions.Examples.one_only
end

section
#print axioms Dodecahedral.theArrangement
#print axioms Dodecahedral.dot_zero
#print axioms Dodecahedral.counts
#print axioms Dodecahedral.zeroOne_eq
#print axioms Dodecahedral.colours_card
#print axioms Dodecahedral.ranks
#print axioms Dodecahedral.dependence
#print axioms Dodecahedral.six_numbers
#print axioms Dodecahedral.six_equal
#print axioms Dodecahedral.all_equal
#print axioms Dodecahedral.planar
#print axioms Dodecahedral.Un.corner
#print axioms Dodecahedral.Un.pentagon
#print axioms Dodecahedral.Un.between
#print axioms Dodecahedral.Un.forced
#print axioms Dodecahedral.opposite
#print axioms Dodecahedral.congruent
#print axioms Dodecahedral.inv_scale
#print axioms Dodecahedral.rotation
#print axioms Dodecahedral.unique
#print axioms Dodecahedral.placement_antipode
#print axioms Dodecahedral.twoClasses
#print axioms Dodecahedral.no_extra
#print axioms Dodecahedral.angle
#print axioms Dodecahedral.other_root
#print axioms Dodecahedral.not_zero
end

section
open FiveLabels
#print axioms pattern
#print axioms table
#print axioms wcd_index
#print axioms bd_index
#print axioms acc_index
#print axioms connected
#print axioms Ang.add
#print axioms Ang.unique
#print axioms dependent
#print axioms irrational_at_one
#print axioms rank_one
#print axioms exists_wholeCoordinates
#print axioms turnRank_eq_sum
#print axioms Par8.no_six
#print axioms five_of_four
#print axioms fifth_label
#print axioms four_angles
#print axioms not_four
#print axioms small_labels
#print axioms Examples.ck_critical
#print axioms Examples.ck_pattern
#print axioms Examples.ck_four_angles
#print axioms Examples.ck_coordinates
#print axioms Examples.a29
#print axioms Examples.critical_needed
end

section
#print axioms ModularRank.densityInequality
#print axioms ModularRank.densityTwo
#print axioms ModularRank.fiveLess
#print axioms ModularRank.twoChoices
#print axioms ModularRank.signedStructure
#print axioms ModularRank.ternaryRank
#print axioms ModularRank.sparseIdentities
#print axioms ModularRank.primeBound
#print axioms ModularRank.primeDependence
#print axioms ModularRank.row_bound
#print axioms ModularRank.exists_normal_ray
#print axioms ModularRank.Crossed.false
#print axioms ModularRank.descent
#print axioms ModularRank.four_odd
#print axioms ModularRank.Lifts.seven_table
#print axioms ModularRank.Lifts.avg_three
#print axioms ModularRank.Examples.family_met
#print axioms ModularRank.Examples.dependent
#print axioms ModularRank.Examples.one_base
#print axioms ModularRank.Examples.diagonals
#print axioms ModularRank.Examples.two_possible
#print axioms ModularRank.Examples.seven_attained
end

section
open NineTriples
#print axioms NineTriples.no_choice
#print axioms bases_eq
#print axioms graph_adj
#print axioms graph_edges
#print axioms triangles
#print axioms covered
#print axioms never_one
#print axioms base_needed
#print axioms edge_needed
#print axioms others_free
#print axioms Case.exact
#print axioms goodR
#print axioms goodS
#print axioms rootR
#print axioms rootS
#print axioms roots
#print axioms cos_XD
#print axioms eliminate
#print axioms exists_std
#print axioms at_most_two
#print axioms two_placements
#print axioms nine_bases
#print axioms base_kinds
#print axioms nine_least
#print axioms three_full_least
#print axioms third_bound
#print axioms Pattern.bounds
#print axioms Pattern.m0_ne_f0
#print axioms Pattern.m1_ne_g0
#print axioms Pattern.m1_ne_barB
#print axioms Pattern.m0_ne_barB
#print axioms Pattern.HA_ne_HC
#print axioms pattern_exists
#print axioms pattern_exists'
#print axioms third_sharp
#print axioms third_needs
end

section
open SelectedAfterDeletion
#print axioms exact_repetitions
#print axioms swap
#print axioms swap_iff
#print axioms never_one
#print axioms both_forced
#print axioms degree_three
#print axioms priced_A
#print axioms priced_B
#print axioms twice
#print axioms average
#print axioms base_price
#print axioms total
#print axioms active_count
#print axioms private_slots
#print axioms inside
#print axioms few_bases
#print axioms no_numbers
#print axioms nine_avoid
#print axioms more_than
#print axioms deletions
#print axioms deletions_31
#print axioms every_ray_can_be_one
#print axioms Examples.ck_control
#print axioms Examples.sixty_one
end

section
#print axioms IntegralRank.factorCount
#print axioms IntegralRank.rank_le
#print axioms IntegralRank.units
#print axioms IntegralRank.rightInverse
#print axioms IntegralRank.twice
#print axioms IntegralRank.no_more
#print axioms IntegralRank.dodecahedralFactor
#print axioms IntegralRank.even_shape
#print axioms IntegralRank.binaryRank
#print axioms IntegralRank.realRelations
#print axioms IntegralRank.equalAbs
#print axioms IntegralRank.three
#print axioms IntegralRank.sides
#print axioms IntegralRank.componentBound
#print axioms IntegralRank.lower
#print axioms IntegralRank.all_mates
#print axioms IntegralRank.profile
#print axioms IntegralRank.oddRank
#print axioms IntegralRank.oneFactor
#print axioms IntegralRank.integerValues
#print axioms IntegralRank.dodeca_no_inverse
#print axioms IntegralRank.four_triples
#print axioms IntegralRank.copy_of_place
end

section
#print axioms ElevenOffTwo.ten_beside
#print axioms ElevenOffTwo.no_sel
#print axioms ElevenOffTwo.sixteen
#print axioms ElevenOffTwo.leaf_count
#print axioms ElevenOffTwo.three_blocks_of
#print axioms ElevenOffTwo.enlarge
#print axioms ElevenOffTwo.restore
#print axioms ElevenOffTwo.Big.toSmall
#print axioms ElevenOffTwo.Big.side
#print axioms ElevenOffTwo.Big.side'
#print axioms ElevenOffTwo.Big.blocks
#print axioms ElevenOffTwo.nineCase_of
#print axioms ElevenOffTwo.tenCase_of
#print axioms ElevenOffTwo.put_back
#print axioms ElevenOffTwo.centre_old
#print axioms ElevenOffTwo.old_of
#print axioms ElevenOffTwo.reduce
#print axioms ElevenOffTwo.ten
#print axioms ElevenOffTwo.eleven_of
#print axioms ElevenOffTwo.eleven_any
#print axioms ElevenOffTwo.eleven_any'
#print axioms ElevenOffTwo.degree_count
#print axioms ElevenOffTwo.degrees_ten
#print axioms ElevenOffTwo.degrees_eleven
#print axioms ElevenOffTwo.two_nines
#print axioms ElevenOffTwo.beside_eleven
#print axioms ElevenOffTwo.Examples.facts_of
#print axioms ElevenOffTwo.Examples.met
#print axioms ElevenOffTwo.Examples.uncolourable_needed
end

section
#print axioms FivePrices.price_of_task
#print axioms FivePrices.price_eleven
#print axioms FivePrices.price_twenty
#print axioms FivePrices.price_twenty_one
#print axioms FivePrices.price_special_zero
#print axioms FivePrices.price_special_twenty
#print axioms FivePrices.five
#print axioms FivePrices.sharp41
#print axioms FivePrices.sharp52
#print axioms FivePrices.line41
#print axioms FivePrices.line52
#print axioms FivePrices.sevenPatterns
#print axioms FivePrices.sharp_eleven
#print axioms FivePrices.sharp_special_twenty
#print axioms FivePrices.need_deductions
end

section
#print axioms SphericalMixtures.one_le_mean
#print axioms SphericalMixtures.conflicts_eq_one
#print axioms SphericalMixtures.mean_eq_one
#print axioms SphericalMixtures.average_mul
#print axioms SphericalMixtures.usable_near
#print axioms SphericalMixtures.usable_affine
#print axioms SphericalMixtures.exists_pole
#print axioms SphericalMixtures.coupling_list
#print axioms SphericalMixtures.coupling
#print axioms SphericalMixtures.rules_of_mixture
#print axioms SphericalMixtures.plane_bound
#print axioms SphericalMixtures.terminals
#print axioms SphericalMixtures.pair_third
#print axioms SphericalMixtures.pentagon_bound
#print axioms SphericalMixtures.Data.tree_sound
#print axioms SphericalMixtures.Data.mixture_of_holds
#print axioms SphericalMixtures.Data.mixture
#print axioms SphericalMixtures.datas_ok
#print axioms SphericalMixtures.datas_listed
#print axioms SphericalMixtures.datas_small
#print axioms SphericalMixtures.hull
#print axioms SphericalMixtures.exactHull
#print axioms SphericalMixtures.guaranteed_seven
#print axioms SphericalMixtures.guaranteed_nine
#print axioms SphericalMixtures.guaranteed_ten
#print axioms SphericalMixtures.guaranteed_sixteen
#print axioms SphericalMixtures.eight_rays
#print axioms SphericalMixtures.eight_covered
#print axioms SphericalMixtures.eight_sum
#print axioms SphericalMixtures.eight_sharp
#print axioms SphericalMixtures.ten_rays
#print axioms SphericalMixtures.ten_covered
#print axioms SphericalMixtures.ten_sum
#print axioms SphericalMixtures.ten_sharp
#print axioms SphericalMixtures.eleven_rays
#print axioms SphericalMixtures.eleven_covered
#print axioms SphericalMixtures.implication
#print axioms SphericalMixtures.eleven_selects
#print axioms SphericalMixtures.eleven_sharp
#print axioms SphericalMixtures.finrank_sym0
#print axioms SphericalMixtures.finrank_sym0_ge
#print axioms SphericalMixtures.finrank_variations
#print axioms SphericalMixtures.defect_zero
#print axioms SphericalMixtures.defectZero
#print axioms SphericalMixtures.three_numbers
#print axioms SphericalMixtures.six_times
#print axioms SphericalMixtures.one_side
#print axioms SphericalMixtures.nineCrossings
#print axioms SphericalMixtures.largest_seven
#print axioms SphericalMixtures.largest_nine
#print axioms SphericalMixtures.largest_ten
#print axioms SphericalMixtures.largest_sixteen
#print axioms SphericalMixtures.table
#print axioms SphericalMixtures.needs_seven
#print axioms SphericalMixtures.needs_eleven
#print axioms SphericalMixtures.needs_nine
#print axioms SphericalMixtures.pieceTable
#print axioms SphericalMixtures.oppositeTen
#print axioms SphericalMixtures.Examples.eleven_defect
#print axioms SphericalMixtures.Examples.uncolourable_needed
#print axioms SphericalMixtures.Examples.pentagon_needed
end

section
#print axioms ParityBlocks.boundary_erase
#print axioms ParityBlocks.parity
#print axioms ParityBlocks.swap
#print axioms ParityBlocks.minimal_pair
#print axioms ParityBlocks.count_rays
#print axioms ParityBlocks.count_bases
#print axioms ParityBlocks.pair_rows
#print axioms ParityBlocks.quad_rows
#print axioms ParityBlocks.exchange
#print axioms ParityBlocks.separated
#print axioms ParityBlocks.step
#print axioms ParityBlocks.normal
#print axioms ParityBlocks.model_iff
#print axioms ParityBlocks.follow
#print axioms ParityBlocks.curve_of
#print axioms ParityBlocks.to_model
#print axioms ParityBlocks.prismPlacements
#print axioms ParityBlocks.colourings_eq
#print axioms ParityBlocks.placed_iff
#print axioms ParityBlocks.prismColourings
#print axioms ParityBlocks.special_unique
#print axioms ParityBlocks.overlap_eq
#print axioms ParityBlocks.congruent18
#print axioms ParityBlocks.overlap18
#print axioms ParityBlocks.eighteen
#print axioms ParityBlocks.agree
#print axioms ParityBlocks.twentyFive
#print axioms ParityBlocks.basis_signs
#print axioms ParityBlocks.hard_refuted
#print axioms ParityBlocks.no_pair16
#print axioms ParityBlocks.no_pair19
#print axioms ParityBlocks.no_pair22
#print axioms ParityBlocks.no_pair23
#print axioms ParityBlocks.no_pair24
#print axioms ParityBlocks.no_prism14
#print axioms ParityBlocks.no_prism15
#print axioms ParityBlocks.no_prism17
#print axioms ParityBlocks.lengths
#print axioms ParityBlocks.noPair24
#print axioms ParityBlocks.independent24
#print axioms ParityBlocks.at17
#print axioms ParityBlocks.ten_exceptional
#print axioms ParityBlocks.eleven_exceptional
#print axioms ParityBlocks.fourAt17
#print axioms ParityBlocks.threeAt18
#print axioms ParityBlocks.Examples.frame_near
#print axioms ParityBlocks.Examples.family_list
#print axioms ParityBlocks.Examples.family_ten
#print axioms ParityBlocks.Examples.family_first
#print axioms ParityBlocks.Examples.not_complete
#print axioms ParityBlocks.Examples.sharp25
#print axioms ParityBlocks.Examples.generic
#print axioms ParityBlocks.Examples.sharp17
#print axioms ParityBlocks.Examples.sharp18
#print axioms ParityBlocks.Examples.geometric_example
end

section
open StrongLinks
#print axioms restore
#print axioms clash_five
#print axioms extend_five
#print axioms some_colour
#print axioms two_fail
#print axioms placed
#print axioms rigid
#print axioms fifty
#print axioms three_triples
#print axioms unused_slot
#print axioms atMostFive
#print axioms three_right_angles
#print axioms half_projection
#print axioms not_both_half
#print axioms fourMore
#print axioms fiveMore
#print axioms ranges25
#print axioms ranges26
#print axioms twoMarks
#print axioms twoWithPole
#print axioms nineListed
#print axioms bothValues
#print axioms eightBases
#print axioms nineBases
#print axioms Examples.exists_pattern
#print axioms Examples.exists_26
end

section
#print axioms BalancedCuts.four_marks
#print axioms BalancedCuts.four_marks_exception
#print axioms BalancedCuts.marks_covered
#print axioms BalancedCuts.diagonals_apart
#print axioms BalancedCuts.thrice_cover
#print axioms BalancedCuts.array_of
#print axioms BalancedCuts.nine_pairs
#print axioms BalancedCuts.ten_across
#print axioms BalancedCuts.ten_across_ks
#print axioms BalancedCuts.glue
#print axioms BalancedCuts.two_copies
#print axioms BalancedCuts.one_base
#print axioms BalancedCuts.two_bases
#print axioms BalancedCuts.three_bases
#print axioms BalancedCuts.crossings_card
#print axioms BalancedCuts.exists_setup
#print axioms BalancedCuts.table
#print axioms BalancedCuts.seven_across
#print axioms BalancedCuts.Examples.cut_exists
#print axioms BalancedCuts.Examples.exception
#print axioms BalancedCuts.Examples.equal_seventeen
end

section
#print axioms WiderMargin.score
#print axioms WiderMargin.strip
#print axioms WiderMargin.le_28
#print axioms WiderMargin.le_26
#print axioms WiderMargin.le_25
#print axioms WiderMargin.le_24
#print axioms WiderMargin.at_26
#print axioms WiderMargin.of_two_low
#print axioms WiderMargin.select
#print axioms WiderMargin.rows
#print axioms WiderMargin.free_rows
#print axioms WiderMargin.seven_low
#print axioms WiderMargin.free_six
#print axioms WiderMargin.two_low
#print axioms WiderMargin.wide_margin
#print axioms WiderMargin.sin_wide
#print axioms WiderMargin.wide_cap
#print axioms WiderMargin.wide_angle
#print axioms WiderMargin.wide_example
#print axioms WiderMargin.twelve
#print axioms WiderMargin.contexts_wide
#print axioms WiderMargin.nine_wide
#print axioms WiderMargin.table60_ok
#print axioms WiderMargin.Examples.one_free
#print axioms WiderMargin.Examples.only_one
#print axioms WiderMargin.Examples.twenty_six_pairs
#print axioms WiderMargin.Examples.two119_sharp
#print axioms WiderMargin.Examples.sixty463_sharp
#print axioms WiderMargin.Examples.four464_ends
#print axioms WiderMargin.Examples.table60_sharp
#print axioms WiderMargin.Examples.wrong_edge
#print axioms WiderMargin.Examples.not_quarter
end

section
open NoSmallCompletion
#print axioms cs_col
#print axioms Conf.no_triangle
#print axioms Conf.one_triangle
#print axioms Conf.Bow.two_triangles
#print axioms Conf.small
#print axioms table
#print axioms conf
#print axioms colourable
#print axioms not_ks
#print axioms stable
#print axioms applies
#print axioms X_zero
#print axioms seventy_eight
end

section
#print axioms ThreePoles.pattern
#print axioms ThreePoles.sees_all
#print axioms ThreePoles.disjoint_blockers
#print axioms ThreePoles.classes_of_colouring
#print axioms ThreePoles.frame_pattern
#print axioms ThreePoles.frame_uncolourable
#print axioms ThreePoles.frame_flat
#print axioms ThreePoles.twelve_bases
#print axioms ThreePoles.twelve_bases_graph
#print axioms ThreePoles.Examples.ck_frame
#print axioms ThreePoles.Examples.ck_frame'
#print axioms ThreePoles.Examples.ck_pattern
#print axioms ThreePoles.Examples.one_base
end

section
#print axioms CompleteSeven.sup_le
#print axioms CompleteSeven.anchor_two
#print axioms CompleteSeven.isolated
#print axioms CompleteSeven.three_threes
#print axioms CompleteSeven.fixed_two
#print axioms CompleteSeven.fixed_mixed
#print axioms CompleteSeven.two_anchors
#print axioms CompleteSeven.degree_bound
#print axioms CompleteSeven.degree_three
#print axioms CompleteSeven.card_newBases
#print axioms CompleteSeven.Test.known
#print axioms CompleteSeven.Test.colouring
#print axioms CompleteSeven.step_ahead
#print axioms CompleteSeven.degree_of
#print axioms CompleteSeven.marked
#print axioms CompleteSeven.noCompleteSeven
#print axioms CompleteSeven.atMostTwenty
#print axioms CompleteSeven.Examples.seven_alone
#print axioms CompleteSeven.Examples.degree_sharp
#print axioms CompleteSeven.Examples.degree_needs
#print axioms CompleteSeven.Examples.dropping
end

section
#print axioms CoveredGraphs.complete
#print axioms CoveredGraphs.listA
#print axioms CoveredGraphs.Fast.soundA
#print axioms CoveredGraphs.Fast.soundB
#print axioms CoveredGraphs.Order1.complete
#print axioms CoveredGraphs.Order2.complete
#print axioms CoveredGraphs.Order3.complete
#print axioms CoveredGraphs.Order4.complete
#print axioms CoveredGraphs.Order5.complete
#print axioms CoveredGraphs.Order6.complete
#print axioms CoveredGraphs.Order7.complete
#print axioms CoveredGraphs.Order8.complete
#print axioms CoveredGraphs.Order9.complete
#print axioms CoveredGraphs.Order10.complete
#print axioms CoveredGraphs.Order11.complete
#print axioms CoveredGraphs.Order12.complete
#print axioms CoveredGraphs.Order13.complete
#print axioms CoveredGraphs.Order14.complete
#print axioms CoveredGraphs.listComplete
#print axioms CoveredGraphs.exactHull
#print axioms CoveredGraphs.largest_seven
#print axioms CoveredGraphs.largest_nine
#print axioms CoveredGraphs.largest_ten
#print axioms CoveredGraphs.needs_seven
#print axioms CoveredGraphs.needs_ten
#print axioms CoveredGraphs.oppositeTen
#print axioms CoveredGraphs.tables
#print axioms CoveredGraphs.Examples.sizes
#print axioms CoveredGraphs.Examples.gap_fails
#print axioms CoveredGraphs.Examples.empty_fails
#print axioms CoveredGraphs.Examples.squareFree_12
#print axioms CoveredGraphs.Examples.covered_12
#print axioms CoveredGraphs.Examples.none_four
end

section
open ExtremeEights
#print axioms averaging
#print axioms simple_bound
#print axioms mem_links_univ
#print axioms card_meet
#print axioms Test.extend
#print axioms reduce
#print axioms by_search
#print axioms slot_equation
#print axioms slot_roots
#print axioms product_signs
#print axioms product_test
#print axioms same_target
#print axioms apart_targets
#print axioms old_two
#print axioms some_selection
#print axioms four_more8
#print axioms graph_colour
#print axioms averages_of
#print axioms contacts_links
#print axioms counted
#print axioms fourAfterEight
#print axioms ranges34
#print axioms noEight
#print axioms touching26
#print axioms nineThirty
#print axioms averages
#print axioms all_bounds
#print axioms Examples.exists_31
#print axioms Examples.wt_self
end

section
#print axioms RigidFifteen.exists_root
#print axioms RigidFifteen.tau_unique
#print axioms RigidFifteen.irreducible
#print axioms RigidFifteen.rays15
#print axioms RigidFifteen.orth15
#print axioms RigidFifteen.placement
#print axioms RigidFifteen.fifteen_critical
#print axioms RigidFifteen.fifteen_ks
#print axioms RigidFifteen.bases_exact
#print axioms RigidFifteen.loose_exact
#print axioms RigidFifteen.critical_iff
#print axioms RigidFifteen.field15
#print axioms RigidFifteen.degree15
#print axioms RigidFifteen.cos_one_five
#print axioms RigidFifteen.field_placement
#print axioms RigidFifteen.third_ray
#print axioms RigidFifteen.four_new
#print axioms RigidFifteen.four_enough
#print axioms RigidFifteen.rays13
#print axioms RigidFifteen.orth13
#print axioms RigidFifteen.thirteen_critical
#print axioms RigidFifteen.thirteen_ks
#print axioms RigidFifteen.placement13
#print axioms RigidFifteen.classify
#print axioms RigidFifteen.exactly_two
#print axioms RigidFifteen.sizes
#print axioms RigidFifteen.two_minimal
#print axioms RigidFifteen.two_failures
#print axioms RigidFifteen.not_in_eighteen
#print axioms RigidFifteen.srch_sound
#print axioms RigidFifteen.coincide
#print axioms RigidFifteen.sysB
#print axioms RigidFifteen.sysY
#print axioms RigidFifteen.cosB
#print axioms RigidFifteen.cosY
#print axioms RigidFifteen.searchBB
#print axioms RigidFifteen.searchBY
#print axioms RigidFifteen.no_two_fifteens
#print axioms RigidFifteen.no_yu_oh_fifteen
#print axioms RigidFifteen.yu_oh_fifteen_apart
#print axioms RigidFifteen.fifteens_apart
#print axioms RigidFifteen.minimal_left
#print axioms RigidFifteen.failures_left
#print axioms RigidFifteen.Examples.premises
#print axioms RigidFifteen.Examples.t_bounds
#print axioms RigidFifteen.Examples.covered_nineteen
end

section
open ThreeColours
#print axioms threeColours16
#print axioms main073
#print axioms main073_16
#print axioms main073_17
#print axioms main073b
#print axioms main073c_rows
#print axioms main073c
#print axioms main073c_weights
#print axioms coverage_needed
#print axioms sixteen_sharp
#print axioms lists_needed
#print axioms survivors_small
#print axioms row72_only_equations
#print axioms exception_real
#print axioms special_not_three_eighths
end

section
#print axioms OneCopy.two_bodies
#print axioms OneCopy.covered_iff
#print axioms OneCopy.two_old_C
#print axioms OneCopy.C_two
#print axioms OneCopy.C_apart
#print axioms OneCopy.two_neighbours
#print axioms OneCopy.three_matched
#print axioms OneCopy.first_of_coincidence
#print axioms OneCopy.second_of_none
#print axioms OneCopy.descriptions
#print axioms OneCopy.final_exists
#print axioms OneCopy.matrixR_apply
#print axioms OneCopy.final_numbers
#print axioms OneCopy.budget
#print axioms OneCopy.no_spare
#print axioms OneCopy.units
#print axioms OneCopy.spare
#print axioms OneCopy.one_position
#print axioms OneCopy.not_disjoint
#print axioms OneCopy.omit_one
#print axioms OneCopy.omit_two
#print axioms OneCopy.outsiders
#print axioms OneCopy.all_generated
#print axioms OneCopy.dense
#print axioms OneCopy.one_copy
#print axioms OneCopy.family
#print axioms OneCopy.covered_family
#print axioms OneCopy.final_different
#print axioms OneCopy.final_first
#print axioms OneCopy.final_budget
#print axioms OneCopy.fact_one_needs_bodies
#print axioms OneCopy.weights_sharp
#print axioms OneCopy.unit_count
#print axioms OneCopy.image_formula
#print axioms OneCopy.fromPair
#print axioms OneCopy.representatives
#print axioms OneCopy.listed
#print axioms OneCopy.signs
#print axioms OneCopy.alike_rel
#print axioms OneCopy.mat_matrixR
#print axioms OneCopy.left_eq
#print axioms OneCopy.left_step
#print axioms OneCopy.not_pruned
#print axioms OneCopy.of_tests
#print axioms OneCopy.edge_unique
#print axioms OneCopy.reach_mixed
#print axioms OneCopy.PureBase.supported
#print axioms OneCopy.PureBase.fourth_mixed
#print axioms OneCopy.PureBase.reach
#print axioms OneCopy.visited
#print axioms OneCopy.component_search
#print axioms OneCopy.final_listed
#print axioms OneCopy.alike_control
end

section
#print axioms SharpContacts.card_without
#print axioms SharpContacts.sum_without
#print axioms SharpContacts.average
#print axioms SharpContacts.matching
#print axioms SharpContacts.disjoint_pairs
#print axioms SharpContacts.mixed_off
#print axioms SharpContacts.mixed_le
#print axioms SharpContacts.anchor_le
#print axioms SharpContacts.marked_of
#print axioms SharpContacts.mixed_small
#print axioms SharpContacts.Partial.dropped
#print axioms SharpContacts.Partial.test
#print axioms SharpContacts.good_all
#print axioms SharpContacts.size_le
#print axioms SharpContacts.graph_colour
#print axioms SharpContacts.no_graph
#print axioms SharpContacts.eight
#print axioms SharpContacts.nine
#print axioms SharpContacts.step
#print axioms SharpContacts.ten
#print axioms SharpContacts.eleven_twelve
#print axioms SharpContacts.upper
#print axioms SharpContacts.Examples.attained
#print axioms SharpContacts.Examples.sharpPairs
#print axioms SharpContacts.Examples.sharpPairs'
#print axioms SharpContacts.Examples.exists_shared
#print axioms SharpContacts.Examples.anchor_needs
end

section
open CoincidentFailures
#print axioms CoincidentFailures.one_normal
#print axioms CoincidentFailures.Frame.normal
#print axioms CoincidentFailures.two_poles
#print axioms CoincidentFailures.three_same
#print axioms CoincidentFailures.twelve_profile
#print axioms CoincidentFailures.two_systems
#print axioms CoincidentFailures.nine_sides44
#print axioms CoincidentFailures.colouring_needed
end

section
open NineContacts
#print axioms NineContacts.sharpNine
#print axioms NineContacts.maxNine
#print axioms NineContacts.order_four
#print axioms NineContacts.atThirtyOne
#print axioms NineContacts.nineGraphs
#print axioms NineContacts.all_bounds
#print axioms NineContacts.Examples.attained
#print axioms NineContacts.Examples.exact_values
#print axioms NineContacts.Examples.three_missing
end

section
#print axioms SingleBit.Minimal.even_empty
#print axioms SingleBit.Minimal.indep
#print axioms SingleBit.Minimal.connected
#print axioms SingleBit.card_add_five'
#print axioms SingleBit.table
#print axioms SingleBit.rows
#print axioms SingleBit.shape
#print axioms SingleBit.chain_sound
#print axioms SingleBit.no25
#print axioms SingleBit.no26
#print axioms SingleBit.three_mem
#print axioms SingleBit.counts
#print axioms SingleBit.profiles
#print axioms SingleBit.only19
#print axioms SingleBit.noSingle28
#print axioms SingleBit.noUnitVector28
#print axioms SingleBit.oneBit28
#print axioms SingleBit.odd28
#print axioms SingleBit.eighteenLeft
#print axioms SingleBit.extensionLemma
#print axioms SingleBit.deleteOne30
#print axioms SingleBit.oneBit30
#print axioms SingleBit.Examples.lone25
#print axioms SingleBit.Examples.lone26
#print axioms SingleBit.Examples.not_empty25
#print axioms SingleBit.Examples.not_empty26
#print axioms SingleBit.Examples.needs_rays
#print axioms SingleBit.Examples.nineteen29
#print axioms SingleBit.Examples.one_basis
end

section
#print axioms FourTests.one_frame
#print axioms FourTests.exposed_face
#print axioms FourTests.log_maximiser
#print axioms FourTests.convex_test
#print axioms FourTests.failure_averages
#print axioms FourTests.failure_frames
#print axioms FourTests.four_from_45
#print axioms FourTests.four_suffice
#print axioms FourTests.four_at_45_iff
#print axioms FourTests.ten_suffice
#print axioms FourTests.certificate_four
#print axioms FourTests.certificate_ten
#print axioms FourTests.unoriented_rays
#print axioms FourTests.same_label
#print axioms FourTests.scalar_test
#print axioms FourTests.four_needed
#print axioms FourTests.below_fails
#print axioms FourTests.good_frame_iff
#print axioms FourTests.axes_log
#print axioms FourTests.axes_unoriented
#print axioms FourTests.average_needs_45
#print axioms FourTests.three_fail
#print axioms FourTests.one_label_not_unique
#print axioms FourTests.left_handed
end

section
#print axioms AveragedFrames.eq_smul_lp
#print axioms AveragedFrames.mean_turns
#print axioms AveragedFrames.zonal
#print axioms AveragedFrames.reproducing
#print axioms AveragedFrames.multiplier
#print axioms AveragedFrames.complete
#print axioms AveragedFrames.parts
#print axioms AveragedFrames.kap_eq
#print axioms AveragedFrames.F_ge
#print axioms AveragedFrames.frame_id
#print axioms AveragedFrames.MX_var
#print axioms AveragedFrames.pair_ge
#print axioms AveragedFrames.pair_ge_two
#print axioms AveragedFrames.excess_pairs
#print axioms AveragedFrames.excess_base
#print axioms AveragedFrames.two_rays
#print axioms AveragedFrames.pair_bound
#print axioms AveragedFrames.frame_bound
#print axioms AveragedFrames.frame_table
#print axioms AveragedFrames.frame_of_good_poles
#print axioms AveragedFrames.twelve_bases
#print axioms AveragedFrames.twelve_bases_graph
#print axioms AveragedFrames.needs_missed
#print axioms AveragedFrames.table_two
#print axioms AveragedFrames.table_six
#print axioms AveragedFrames.triangle_ok
end

section
#print axioms OrdinaryMatching.ordinaryMatching
#print axioms OrdinaryMatching.highPair
#print axioms OrdinaryMatching.rules
#print axioms OrdinaryMatching.linkRules
#print axioms OrdinaryMatching.flat12
#print axioms OrdinaryMatching.load_kk
#print axioms OrdinaryMatching.at_most_four
#print axioms OrdinaryMatching.two_extra
#print axioms OrdinaryMatching.at_least_three
#print axioms OrdinaryMatching.small_of
#print axioms OrdinaryMatching.exists_frame
#print axioms OrdinaryMatching.Frame.load_first
#print axioms OrdinaryMatching.Frame.load_second
#print axioms OrdinaryMatching.Frame.rest
#print axioms OrdinaryMatching.Frame.free_bound
#print axioms OrdinaryMatching.Frame.unpaired
#print axioms OrdinaryMatching.Frame.bare_plane
#print axioms OrdinaryMatching.Frame.ordinary_split
#print axioms OrdinaryMatching.Frame.paired_once
#print axioms OrdinaryMatching.Frame.mates_sides
#print axioms OrdinaryMatching.Frame.sides_apart
#print axioms OrdinaryMatching.Frame.none_repeated
#print axioms OrdinaryMatching.one_plane
#print axioms OrdinaryMatching.three_pairs
#print axioms OrdinaryMatching.private_end
#print axioms OrdinaryMatching.ordinary_row
#print axioms OrdinaryMatching.extra_general
#print axioms OrdinaryMatching.extra_total
#print axioms OrdinaryMatching.Control.rules_met
#print axioms OrdinaryMatching.Control.colouring_needed
#print axioms OrdinaryMatching.Control.long_end
#print axioms OrdinaryMatching.Control.small_load
end

section
#print axioms SharedRaySix.at_most_four
#print axioms SharedRaySix.classification
#print axioms SharedRaySix.realised
#print axioms SharedRaySix.rigidity
#print axioms SharedRaySix.no_seventh
#print axioms SharedRaySix.at_most_three
#print axioms SharedRaySix.seven_bases
#print axioms SharedRaySix.first_no_triple
#print axioms SharedRaySix.first_no_triple'
#print axioms SharedRaySix.triple_needed
#print axioms SharedRaySix.attained
end

section
#print axioms LineFifty.lineFifty
#print axioms LineFifty.proved_sound
#print axioms LineFifty.priced
#print axioms LineFifty.ends_holds
#print axioms LineFifty.two_holds
#print axioms LineFifty.refute
#print axioms LineFifty.check50
#print axioms LineFifty.good
#print axioms LineFifty.acyclic
#print axioms LineFifty.table
#print axioms LineFifty.margins
#print axioms LineFifty.without_matching
#print axioms LineFifty.other_numbers
end

section
#print axioms UsefulAngles.charge_le
#print axioms UsefulAngles.private_le
#print axioms UsefulAngles.ordinary_le
#print axioms UsefulAngles.base_sum
#print axioms UsefulAngles.count
#print axioms UsefulAngles.total_le
#print axioms UsefulAngles.inequality
#print axioms UsefulAngles.nearSets
#print axioms UsefulAngles.exists_frame
#print axioms UsefulAngles.fourInterior
#print axioms UsefulAngles.twelveBases
#print axioms UsefulAngles.sixPaths
#print axioms UsefulAngles.types
#print axioms UsefulAngles.line_data
#print axioms UsefulAngles.columns_eq
#print axioms UsefulAngles.back
#print axioms UsefulAngles.line_numbers
#print axioms UsefulAngles.table_says
#print axioms UsefulAngles.useful_of
#print axioms UsefulAngles.tableTheorem
#print axioms UsefulAngles.sevenLines
#print axioms UsefulAngles.line33
#print axioms UsefulAngles.line41
#print axioms UsefulAngles.Examples.sharp
#print axioms UsefulAngles.Examples.axes
#print axioms UsefulAngles.Examples.not_all_types
end

section
open FlexibleEighteen
#print axioms graph_critical
#print axioms not_colorable18
#print axioms check0
#print axioms placements
#print axioms shapes_differ
#print axioms moves18
#print axioms degree_two
#print axioms irreducible_of_slope
#print axioms every_degree_near
#print axioms every_degree
#print axioms transcendental_point
#print axioms smallest
end

section
#print axioms SmallestTwoFailures.main_families
#print axioms SmallestTwoFailures.main_ninety
#print axioms SmallestTwoFailures.main_least
#print axioms SmallestTwoFailures.main_thirty_one
#print axioms SmallestTwoFailures.main_no_two_copies
#print axioms SmallestTwoFailures.main_remains
#print axioms SmallestTwoFailures.main_remains_covered
#print axioms SmallestTwoFailures.copy_minimal
#print axioms SmallestTwoFailures.attained
#print axioms SmallestTwoFailures.not_covered
#print axioms SmallestTwoFailures.sharp
end

section
#print axioms DisjointObstructions.main_terminals
#print axioms DisjointObstructions.main_crossings
#print axioms DisjointObstructions.main_table
#print axioms DisjointObstructions.main_assignment
#print axioms DisjointObstructions.main_formal_rule
#print axioms DisjointObstructions.two_copies
#print axioms DisjointObstructions.main
#print axioms DisjointObstructions.none_critical
#print axioms DisjointObstructions.none_uncolourable
#print axioms DisjointObstructions.critical_all
#print axioms DisjointObstructions.uncolourable_all
#print axioms DisjointObstructions.assigned
#print axioms DisjointObstructions.sharp
#print axioms DisjointObstructions.not_covered
#print axioms DisjointObstructions.values
end

section
#print axioms TwoDeletions.three_le_weight
#print axioms TwoDeletions.three_le_minWeight
#print axioms TwoDeletions.meets
#print axioms TwoDeletions.covers
#print axioms TwoDeletions.ends_apart
#print axioms TwoDeletions.bipartite
#print axioms TwoDeletions.triangle_two
#print axioms TwoDeletions.triangle_meet
#print axioms TwoDeletions.no_common
#print axioms TwoDeletions.one_deletion
#print axioms TwoDeletions.run_sound
#print axioms TwoDeletions.ks_sound
#print axioms TwoDeletions.row
#print axioms TwoDeletions.critical_obstruction
#print axioms TwoDeletions.table
#print axioms TwoDeletions.line798_two
#print axioms TwoDeletions.line798_meet
#print axioms TwoDeletions.line798_no_common
#print axioms TwoDeletions.line12061_meet
#print axioms TwoDeletions.two_ways
#print axioms TwoDeletions.L3365.disjoint_pair
#print axioms TwoDeletions.L14734.disjoint_pair
#print axioms TwoDeletions.L19899.disjoint_pair
end

section
#print axioms Tetrahedra.two_patterns
#print axioms Tetrahedra.size_five_reduces
#print axioms Tetrahedra.all_placements
#print axioms Tetrahedra.conditions_exclusive
#print axioms Tetrahedra.one_extra
#print axioms Tetrahedra.separator_consequence
#print axioms Tetrahedra.colourings_five
#print axioms Tetrahedra.colourings_six
#print axioms Tetrahedra.whole_examples
#print axioms Tetrahedra.Examples.five_occurs
#print axioms Tetrahedra.Examples.six_occurs
#print axioms Tetrahedra.Examples.needs_separated
#print axioms Tetrahedra.Examples.each_extra_occurs
end

section
#print axioms EqualPairs.eightExist
#print axioms EqualPairs.eightRigid
#print axioms EqualPairs.root_one
#print axioms EqualPairs.sixteen
#print axioms EqualPairs.oneShape
#print axioms EqualPairs.distinct
#print axioms EqualPairs.sixMore
#print axioms EqualPairs.covers28
#print axioms EqualPairs.three_up
#print axioms EqualPairs.twoColumns
#print axioms EqualPairs.twoBits
#print axioms EqualPairs.kernelSeparates
#print axioms EqualPairs.triples
#print axioms EqualPairs.threeIsProper
#print axioms EqualPairs.threeOneOne
#print axioms EqualPairs.reduction
#print axioms EqualPairs.fewerConditions
#print axioms EqualPairs.affineHull
#print axioms EqualPairs.parity
#print axioms EqualPairs.fiveSharp
#print axioms EqualPairs.fiveSuffice
#print axioms EqualPairs.oddThrough18
#print axioms EqualPairs.placed_self
#print axioms EqualPairs.terminals_deleted
#print axioms EqualPairs.terminals_equal
#print axioms EqualPairs.two_roots
#print axioms EqualPairs.free_cover
#print axioms EqualPairs.not_two
end

section
#print axioms TwoFailures.two_different
#print axioms TwoFailures.two_different'
#print axioms TwoFailures.some_frame
#print axioms TwoFailures.not_all_same
#print axioms TwoFailures.exists_frame
#print axioms TwoFailures.rules
#print axioms TwoFailures.turn
#print axioms TwoFailures.sorted_frame
#print axioms TwoFailures.Rules.home
#print axioms TwoFailures.Rules.apart
#print axioms TwoFailures.Rules.eleven
#print axioms TwoFailures.Rules.sevens
#print axioms TwoFailures.Rules.untouched_card
#print axioms TwoFailures.Rules.sides_through
#print axioms TwoFailures.Rules.sides_apart
#print axioms TwoFailures.Rules.side_word
#print axioms TwoFailures.Rules.triple_word
#print axioms TwoFailures.Rules.three_normals
#print axioms TwoFailures.Rules.normal_bound
#print axioms TwoFailures.Control.rules_met
#print axioms TwoFailures.Control.colouring_needed
#print axioms TwoFailures.Control.counts_needed
end

section
#print axioms TwoOmitted.family_of_rays
#print axioms TwoOmitted.Main.failures
#print axioms TwoOmitted.Main.criterion
#print axioms TwoOmitted.Main.six_rows
#print axioms TwoOmitted.Main.table
#print axioms TwoOmitted.Main.support
#print axioms TwoOmitted.Main.sum_three
#print axioms TwoOmitted.Main.early_ge
#print axioms TwoOmitted.Main.pair_count
#print axioms TwoOmitted.Main.both_three
#print axioms TwoOmitted.Main.exchange
#print axioms TwoOmitted.Main.exchange_flat
#print axioms TwoOmitted.Main.each_wing
#print axioms TwoOmitted.Main.discard_keeps
#print axioms TwoOmitted.Main.route
#print axioms TwoOmitted.Main.two_routes
#print axioms TwoOmitted.survives_iff
#print axioms TwoOmitted.all_rows_occur
#print axioms TwoOmitted.hypotheses_apart
#print axioms TwoOmitted.hypotheses_common
#print axioms TwoOmitted.criterion_needs_bound
end

section
#print axioms SignedOrders.same_order
#print axioms SignedOrders.exp_sum
#print axioms SignedOrders.octant_rule
#print axioms SignedOrders.rule_one
#print axioms SignedOrders.rule_two
#print axioms SignedOrders.rule_three
#print axioms SignedOrders.rule_four
#print axioms SignedOrders.rule_five
#print axioms SignedOrders.normal_rule
#print axioms SignedOrders.side_rule
#print axioms SignedOrders.checker_sound
#print axioms SignedOrders.Examples.solvable
#print axioms SignedOrders.Examples.never
#print axioms SignedOrders.Examples.wrong_side
#print axioms SignedOrders.Refusals.no0
#print axioms SignedOrders.Refusals.no1
#print axioms SignedOrders.Refusals.no2
#print axioms SignedOrders.Refusals.no3
#print axioms SignedOrders.Refusals.no4
#print axioms SignedOrders.Refusals.no5
#print axioms SignedOrders.Refusals.no6
#print axioms SignedOrders.Refusals.no7
#print axioms SignedOrders.Refusals.no8
#print axioms SignedOrders.Refusals.no9
#print axioms SignedOrders.Refusals.no10
#print axioms SignedOrders.Refusals.no11
end

section
#print axioms CrossedStars.Crossed.name_injective
#print axioms CrossedStars.Crossed.old_card
#print axioms CrossedStars.exists_frame
#print axioms CrossedStars.Frame.touch_iff
#print axioms CrossedStars.K_leaf
#print axioms CrossedStars.four_blocks
#print axioms CrossedStars.K_le
#print axioms CrossedStars.sixteen
#print axioms CrossedStars.fifteen
#print axioms CrossedStars.centres45
#print axioms CrossedStars.best
#print axioms CrossedStars.cap_eq
#print axioms CrossedStars.count
#print axioms CrossedStars.nine_of_twelve
#print axioms CrossedStars.nine_sub
#print axioms CrossedStars.good_all
#print axioms CrossedStars.forced
#print axioms CrossedStars.through30
#print axioms CrossedStars.ck_crossed
#print axioms CrossedStars.ck_K
#print axioms CrossedStars.ck_nine
#print axioms CrossedStars.y15_crossed
#print axioms CrossedStars.y15_K
end

section
#print axioms CaseTrees.tb_meet
#print axioms CaseTrees.step_good
#print axioms CaseTrees.cover_good
#print axioms CaseTrees.check_good
#print axioms CaseTrees.checks_good
#print axioms CaseTrees.all_ex
#print axioms CaseTrees.Frame.colouring
#print axioms CaseTrees.tablesA
#print axioms CaseTrees.tablesB
#print axioms CaseTrees.Pattern.frame
#print axioms CaseTrees.EightA.all
#print axioms CaseTrees.EightB.all
#print axioms CaseTrees.eight_colourable
#print axioms CaseTrees.no_extreme_eight
#print axioms CaseTrees.at_most_25
#print axioms CaseTrees.Examples.met
#print axioms CaseTrees.Examples.refused
#print axioms CaseTrees.Examples.triangle_not
#print axioms CaseTrees.Examples.not_closed
end

section
#print axioms RootedFrames.sel_free
#print axioms RootedFrames.sel_hits
#print axioms RootedFrames.may_symm
#print axioms RootedFrames.three_of
#print axioms RootedFrames.repair
#print axioms RootedFrames.closed_free
#print axioms RootedFrames.closed_hits
#print axioms RootedFrames.unlisted
#print axioms RootedFrames.off_cases
#print axioms RootedFrames.triple_or_side
#print axioms RootedFrames.fourth
#print axioms RootedFrames.triple_word
#print axioms RootedFrames.side_cases
#print axioms RootedFrames.side_word
#print axioms RootedFrames.axis_cases
#print axioms RootedFrames.on_axis
#print axioms RootedFrames.count
#print axioms RootedFrames.four_triples
#print axioms RootedFrames.oneSign_hits
#print axioms RootedFrames.two_triples
#print axioms RootedFrames.three_triples
#print axioms RootedFrames.avoid_iff
#print axioms RootedFrames.isAxis_iff
#print axioms RootedFrames.isPlane_iff
#print axioms RootedFrames.isInner_iff
#print axioms RootedFrames.trio_forall
#print axioms RootedFrames.trio_exists
#print axioms RootedFrames.mem_basesOf
#print axioms RootedFrames.sideB_iff
#print axioms RootedFrames.commonB_iff
#print axioms RootedFrames.passes_iff
#print axioms RootedFrames.octant_of
#print axioms RootedFrames.in_sel
#print axioms RootedFrames.omits_sel
#print axioms RootedFrames.strongest
#print axioms RootedFrames.may_of_orth
#print axioms RootedFrames.axis_orth
#print axioms RootedFrames.label_axis
#print axioms RootedFrames.label_plane
#print axioms RootedFrames.label_inner
#print axioms RootedFrames.adj_may
#print axioms RootedFrames.base_types
#print axioms RootedFrames.not_coloured
#print axioms RootedFrames.repair_test
#print axioms RootedFrames.repair_fails
#print axioms RootedFrames.frame_unlisted
#print axioms RootedFrames.share
#print axioms RootedFrames.frame_of_base
#print axioms RootedFrames.form_of
#print axioms RootedFrames.exists_form
#print axioms RootedFrames.different
#print axioms RootedFrames.exists_passes
#print axioms RootedFrames.discard
#print axioms RootedFrames.ks_form
#print axioms RootedFrames.turn_pos
#print axioms RootedFrames.turn_self
#print axioms RootedFrames.turn_sg
#print axioms RootedFrames.turn_sg'
#print axioms RootedFrames.shift_frame
#print axioms RootedFrames.exists_form_at
#print axioms RootedFrames.search
#print axioms RootedFrames.perm_others
#print axioms RootedFrames.perm_octant
#print axioms RootedFrames.permute_frame
#print axioms RootedFrames.act_frame
#print axioms RootedFrames.IsSymm.iff
#print axioms RootedFrames.clique_map
#print axioms RootedFrames.Exact.comp
#print axioms RootedFrames.coloured_comp
#print axioms RootedFrames.start_form
#print axioms RootedFrames.forms_suffice
#print axioms RootedFrames.bad_only_repair
#print axioms RootedFrames.bad_discarded
#print axioms RootedFrames.good_passes
#print axioms RootedFrames.bad_coloured
#print axioms RootedFrames.sw_sw
#print axioms RootedFrames.swap33_symm
#print axioms RootedFrames.swapped_passes
#print axioms RootedFrames.peres
#print axioms RootedFrames.inner4
#print axioms RootedFrames.adj4
#print axioms RootedFrames.e4_orthonormal
#print axioms RootedFrames.at4
#print axioms RootedFrames.place4
#print axioms RootedFrames.four_turned
end

section
#print axioms TwelveOff29.seventeen
#print axioms TwelveOff29.exists_numbers
#print axioms TwelveOff29.exists_middle
#print axioms TwelveOff29.three_le
#print axioms TwelveOff29.neighbours_span
#print axioms TwelveOff29.neighbours_span_top
#print axioms TwelveOff29.matching_rows
#print axioms TwelveOff29.no_perfect
#print axioms TwelveOff29.repair_of_placed
#print axioms TwelveOff29.fifteen_of_placed
#print axioms TwelveOff29.rules_at
#print axioms TwelveOff29.rules_of
#print axioms TwelveOff29.star_rules
#print axioms TwelveOff29.star_count
#print axioms TwelveOff29.no_star
#print axioms TwelveOff29.degree_two
#print axioms TwelveOff29.pattern
#print axioms TwelveOff29.nine_off
#print axioms TwelveOff29.no_even_paths
#print axioms TwelveOff29.no_ring
#print axioms TwelveOff29.middle_form
#print axioms TwelveOff29.no_twelve
#print axioms TwelveOff29.at_least_13
#print axioms TwelveOff29.at_least_13_deep
#print axioms TwelveOff29.labels_of
#print axioms TwelveOff29.further_of
#print axioms TwelveOff29.line_falls
#print axioms TwelveOff29.line45
#print axioms TwelveOff29.at_least_13_forms
#print axioms TwelveOff29.path4_middle
#print axioms TwelveOff29.line_codes
end

section
#print axioms AcyclicContacts.main_acyclic
#print axioms AcyclicContacts.main_hitting
#print axioms AcyclicContacts.main_capacities
#print axioms AcyclicContacts.main_sharp
#print axioms AcyclicContacts.main_weighted
#print axioms AcyclicContacts.attained
#print axioms AcyclicContacts.not_four
#print axioms AcyclicContacts.rectangle
#print axioms AcyclicContacts.ring_of_contacts
end

section
#print axioms ThreeNeighbours.not_planar_of
#print axioms ThreeNeighbours.span_top
#print axioms ThreeNeighbours.three_le
#print axioms ThreeNeighbours.two_origins
#print axioms ThreeNeighbours.identity
#print axioms ThreeNeighbours.term_nonneg
#print axioms ThreeNeighbours.part_le
#print axioms ThreeNeighbours.pair_bound
#print axioms ThreeNeighbours.pair_numbers
#print axioms ThreeNeighbours.pair_five
#print axioms ThreeNeighbours.one_side_high
#print axioms ThreeNeighbours.matching_independent
#print axioms ThreeNeighbours.matching_k
#print axioms ThreeNeighbours.matching_m
#print axioms ThreeNeighbours.perfect
#print axioms ThreeNeighbours.two_on_a_base
#print axioms ThreeNeighbours.not_apart
#print axioms ThreeNeighbours.third_private
#print axioms ThreeNeighbours.third_bound
#print axioms ThreeNeighbours.third_automatic
#print axioms ThreeNeighbours.loads_three
#print axioms ThreeNeighbours.smallRules
#print axioms ThreeNeighbours.noOrdinaryExtra
#print axioms ThreeNeighbours.matching_free
#print axioms ThreeNeighbours.matching_iff
#print axioms ThreeNeighbours.Setting.enough
#print axioms ThreeNeighbours.Setting.shortage
#print axioms ThreeNeighbours.Setting.row_one
#print axioms ThreeNeighbours.Setting.row_two
#print axioms ThreeNeighbours.Setting.row_origin
#print axioms ThreeNeighbours.covered_setting
#print axioms ThreeNeighbours.covered_three
#print axioms ThreeNeighbours.system_pair
#print axioms ThreeNeighbours.Control.peres_met
#print axioms ThreeNeighbours.Control.bound_needed
#print axioms ThreeNeighbours.Control.independence_needed
#print axioms ThreeNeighbours.Control.uncolourable_needed
#print axioms ThreeNeighbours.Control.small_met
#print axioms ThreeNeighbours.Control.small_colouring_needed
end

section
#print axioms CommonVertex.shared_ray
#print axioms CommonVertex.keystone
#print axioms CommonVertex.section1
#print axioms CommonVertex.extends_
#print axioms CommonVertex.square_rules
#print axioms CommonVertex.roots
#print axioms CommonVertex.section3
#print axioms CommonVertex.twenty
#print axioms CommonVertex.main_shared
#print axioms CommonVertex.main_twenty_one
#print axioms CommonVertex.exterior
#print axioms CommonVertex.least_list
#print axioms CommonVertex.small_twenty_one
#print axioms CommonVertex.root_graph
#print axioms CommonVertex.sharp
#print axioms CommonVertex.extension
#print axioms CommonVertex.one_needed
#print axioms CommonVertex.keystone_ks
end

section
#print axioms EveryRay.forty_five
#print axioms EveryRay.same_arm
#print axioms EveryRay.one_partner
#print axioms EveryRay.IsRays.self
#print axioms EveryRay.IsRays.sq_lt
#print axioms EveryRay.IsRays.abs_lt
#print axioms EveryRay.IsRays.frame
#print axioms EveryRay.IsRays.one_perp
#print axioms EveryRay.IsRays.reach_compat
#print axioms EveryRay.IsRays.reach_of_close
#print axioms EveryRay.mem_nb
#print axioms EveryRay.mem_basesAt
#print axioms EveryRay.mem_extra
#print axioms EveryRay.base_mem
#print axioms EveryRay.base_eq
#print axioms EveryRay.base_adj
#print axioms EveryRay.IsRays.base_unique
#print axioms EveryRay.IsRays.third_mem
#print axioms EveryRay.IsRays.plane
#print axioms EveryRay.Good.choice
#print axioms EveryRay.Good.arm_card
#print axioms EveryRay.arms_card
#print axioms EveryRay.mem_cap
#print axioms EveryRay.mem_reached
#print axioms EveryRay.IsRays.good_cap
#print axioms EveryRay.IsRays.good_reached
#print axioms EveryRay.IsRays.select_remote
#print axioms EveryRay.IsRays.select_wider
#print axioms EveryRay.swap_card
#print axioms EveryRay.base_erase
#print axioms EveryRay.IsRays.nb_split
#print axioms EveryRay.IsRays.sum_nb
#print axioms EveryRay.IsRays.degree
#print axioms EveryRay.close_comm
#print axioms EveryRay.sum_close
#print axioms EveryRay.IsRays.arm_sum
#print axioms EveryRay.no_four
#print axioms EveryRay.IsRays.three_apart
#print axioms EveryRay.delete_ends
#print axioms EveryRay.IsRays.close_count
#print axioms EveryRay.IsRays.surplus_eq
#print axioms EveryRay.Covered.nonempty
#print axioms EveryRay.IsRays.surplus_nonneg
#print axioms EveryRay.IsRays.surplus_exceptional
#print axioms EveryRay.IsRays.count_all
#print axioms EveryRay.IsRays.surplus_sum
#print axioms EveryRay.IsRays.count
#print axioms EveryRay.IsRays.thirty
#print axioms EveryRay.IsRays.thirty_equality
#print axioms EveryRay.IsRays.remaining
#print axioms EveryRay.weight_eq
#print axioms EveryRay.weight_lt
#print axioms EveryRay.IsRays.weighted_cap
#print axioms EveryRay.IsRays.weighted_reach
#print axioms EveryRay.IsRays.ks_test
#print axioms EveryRay.loss_deriv
#print axioms EveryRay.slope_anti
#print axioms EveryRay.tangent
#print axioms EveryRay.arcsin_ge
#print axioms EveryRay.arcsin_le
#print axioms EveryRay.arg_sq
#print axioms EveryRay.arg_nonneg
#print axioms EveryRay.num3
#print axioms EveryRay.num2
#print axioms EveryRay.num4
#print axioms EveryRay.full2
#print axioms EveryRay.full3
#print axioms EveryRay.full4
#print axioms EveryRay.constant
#print axioms EveryRay.extra_gap
#print axioms EveryRay.slack
#print axioms EveryRay.gaps_sum
#print axioms EveryRay.gaps_length
#print axioms EveryRay.gaps_nonneg
#print axioms EveryRay.gaps_mem
#print axioms EveryRay.chain
#print axioms EveryRay.IsRays.exceptional_gap
#print axioms EveryRay.six_inner
#print axioms EveryRay.six_adj
#print axioms EveryRay.six_rays
#print axioms EveryRay.extra_iff
#print axioms EveryRay.of_closePairs
#print axioms EveryRay.of_ties
#print axioms EveryRay.six_extra
#print axioms EveryRay.six_base
#print axioms EveryRay.six_close
#print axioms EveryRay.six_exceptional
#print axioms EveryRay.six_short
#print axioms EveryRay.three_ok
end

section
#print axioms SharedRays.mem_missed
#print axioms SharedRays.base_orth
#print axioms SharedRays.Sel.one
#print axioms SharedRays.count
#print axioms SharedRays.Sel.insert
#print axioms SharedRays.System.miss
#print axioms SharedRays.blockers_differ
#print axioms SharedRays.exists_available
#print axioms SharedRays.missed_insert
#print axioms SharedRays.seven
#print axioms SharedRays.weight_eq
#print axioms SharedRays.shared_bound
#print axioms SharedRays.mem_rays
#print axioms SharedRays.total
#print axioms SharedRays.cover_bound
#print axioms SharedRays.stars_and_bases
#print axioms SharedRays.witness
#print axioms SharedRays.tight_iff
#print axioms SharedRays.Tight.insert
#print axioms SharedRays.Tight.dominates
#print axioms SharedRays.Tight.extra
#print axioms SharedRays.Tight.exchange
#print axioms SharedRays.Tight.exchange_one
#print axioms SharedRays.forced_steps
#print axioms SharedRays.reaches_blocked
#print axioms SharedRays.thirteen_three
#print axioms SharedRays.thirteen_two
#print axioms SharedRays.fourteen
#print axioms SharedRays.fifteen
#print axioms SharedRays.ex_inner
#print axioms SharedRays.ex_rays
#print axioms SharedRays.ex_base
#print axioms SharedRays.ex_mult
#print axioms SharedRays.six_needed
#print axioms SharedRays.uncol_needed
end

section
#print axioms TwoColumns.main_columns
#print axioms TwoColumns.main_bits
#print axioms TwoColumns.main_labels
#print axioms TwoColumns.main_three
#print axioms TwoColumns.pairList
#print axioms TwoColumns.three_cases
#print axioms TwoColumns.left
#print axioms TwoColumns.main_four
#print axioms TwoColumns.main_free
#print axioms TwoColumns.main_rank
#print axioms TwoColumns.kinds
#print axioms TwoColumns.tied
#print axioms TwoColumns.no_plane
#print axioms TwoColumns.odd_col
#print axioms TwoColumns.tame_five
#print axioms TwoColumns.rigid_five
#print axioms TwoColumns.four_marks
#print axioms TwoColumns.rigid_exists
#print axioms TwoColumns.prism_exists
#print axioms TwoColumns.colour_needed
#print axioms TwoColumns.six_missing
end

section
#print axioms StarFilling.self_pos
#print axioms StarFilling.cs_eq
#print axioms StarFilling.cs_lt
#print axioms StarFilling.Same.zero
#print axioms StarFilling.Same.rays
#print axioms StarFilling.Same.noRight
#print axioms StarFilling.Same.base
#print axioms StarFilling.Same.system
#print axioms StarFilling.Same.R
#print axioms StarFilling.same_of_frame
#print axioms StarFilling.R.symm
#print axioms StarFilling.R.unique
#print axioms StarFilling.R.smaller
#print axioms StarFilling.frame_of
#print axioms StarFilling.parseval
#print axioms StarFilling.R_of_blocked
#print axioms StarFilling.one_perp
#print axioms StarFilling.base_split
#print axioms StarFilling.third_mem
#print axioms StarFilling.one_change
#print axioms StarFilling.insert_axis
#print axioms StarFilling.plane_inner
#print axioms StarFilling.sector_hits
#print axioms StarFilling.fill
#print axioms StarFilling.fill_coord
#print axioms StarFilling.Octant.swap
#print axioms StarFilling.Axes.swap
#print axioms StarFilling.Axes.inner
#print axioms StarFilling.octant_free
#print axioms StarFilling.octant_side
#print axioms StarFilling.octant_opposite
#print axioms StarFilling.octant_interior
#print axioms StarFilling.blocker_sign
#print axioms StarFilling.normal
#print axioms StarFilling.eta
#print axioms StarFilling.first_filling
#print axioms StarFilling.isym
#print axioms StarFilling.isym'
#print axioms StarFilling.single_witness
#print axioms StarFilling.close_up
#print axioms StarFilling.Quad.swapBC
#print axioms StarFilling.Quad.swapAB
#print axioms StarFilling.Quad.swapCD
#print axioms StarFilling.second_coordinate
#print axioms StarFilling.three_fill_first
#print axioms StarFilling.three_fill
#print axioms StarFilling.name_witnesses
#print axioms StarFilling.three_single
#print axioms StarFilling.double_first
#print axioms StarFilling.double_second
#print axioms StarFilling.double_block
#print axioms StarFilling.exists_miss
#print axioms StarFilling.blocks_one
#print axioms StarFilling.all_blocked
#print axioms StarFilling.no_single_miss
#print axioms StarFilling.base_ext
#print axioms StarFilling.no_double_miss
#print axioms StarFilling.four_miss_two
#print axioms StarFilling.three_miss_three
#print axioms StarFilling.centres_and_bases
#print axioms StarFilling.multiplicities
#print axioms StarFilling.one_octant
#print axioms StarFilling.no_interior
#print axioms StarFilling.Examples.met
#print axioms StarFilling.Examples.eleven
#print axioms StarFilling.Examples.uncol_needed
end

section
#print axioms ForcedConway.main_formula
#print axioms ForcedConway.main_lists
#print axioms ForcedConway.good_all
#print axioms ForcedConway.no_graph
#print axioms ForcedConway.placed
#print axioms ForcedConway.nine_forced
#print axioms ForcedConway.ten_forced
#print axioms ForcedConway.main_forced
#print axioms ForcedConway.main_table
#print axioms ForcedConway.ck_lists
#print axioms ForcedConway.attained
#print axioms ForcedConway.nineteen_met
#print axioms ForcedConway.colouring_needed
end

section
#print axioms MissThree.fill_gen
#print axioms MissThree.top_of
#print axioms MissThree.fill_pair
#print axioms MissThree.same_filling
#print axioms MissThree.frame_coords
#print axioms MissThree.Ctx.swap
#print axioms MissThree.Ctx.swapAB
#print axioms MissThree.Ctx.swapBC
#print axioms MissThree.Ctx.swapCD
#print axioms MissThree.Bl.swapAB
#print axioms MissThree.Bl.swapBC
#print axioms MissThree.Bl.ab
#print axioms MissThree.Bl.ac
#print axioms MissThree.Bl.bc
#print axioms MissThree.Bl.r
#print axioms MissThree.Ctx.one
#print axioms MissThree.finish_one
#print axioms MissThree.finish_two
#print axioms MissThree.free3
#print axioms MissThree.ray_eq
#print axioms MissThree.axis_form
#print axioms MissThree.case_one
#print axioms MissThree.case_two
#print axioms MissThree.negative_numbers
#print axioms MissThree.case_three_le
#print axioms MissThree.case_three
#print axioms MissThree.two_common
#print axioms MissThree.second_of
#print axioms MissThree.first_of
#print axioms MissThree.three_core
#print axioms MissThree.three_exceptional
#print axioms MissThree.octant_match
#print axioms MissThree.slopes_two
#print axioms MissThree.two_exceptional
#print axioms MissThree.octant_second
#print axioms MissThree.exists_interior
#print axioms MissThree.three_axes
#print axioms MissThree.mkBl
#print axioms MissThree.Ctx.pair
#print axioms MissThree.witness
#print axioms MissThree.plain_core
#print axioms MissThree.three_common
#print axioms MissThree.two_common_all
#print axioms MissThree.blocked_pair
#print axioms MissThree.four_miss_three
#print axioms MissThree.root_form
#print axioms MissThree.no_three_blocked
#print axioms MissThree.two_blocked
#print axioms MissThree.three_miss_four
#print axioms MissThree.equality_three
#print axioms MissThree.centres
#print axioms MissThree.sums
#print axioms MissThree.shared_bound
#print axioms MissThree.Examples.peres
#print axioms MissThree.Examples.uncol_needed
#print axioms MissThree.Examples.slopes_met
end

section
#print axioms FivePath.path_excluded
#print axioms FivePath.line33_excluded
#print axioms FivePath.form_of_line
#print axioms FivePath.rules_of
#print axioms FivePath.repair
#print axioms FivePath.arranged_of_shape
#print axioms FivePath.free_unpaired
#print axioms FivePath.Rules.free_group
#print axioms FivePath.starts_card
#print axioms FivePath.comps_spec
#print axioms FivePath.representative
#print axioms FivePath.unique
#print axioms FivePath.start_of_rules
#print axioms FivePath.Control.rules_met
#print axioms FivePath.Control.colouring_needed
#print axioms FivePath.Control.shape_met
end

section
#print axioms NineOff.mul_eq
#print axioms NineOff.sq
#print axioms NineOff.degree_ge
#print axioms NineOff.count_set
#print axioms NineOff.count_base
#print axioms NineOff.count_extra
#print axioms NineOff.count_one
#print axioms NineOff.frame_of_pair
#print axioms NineOff.eight_base
#print axioms NineOff.eight_extra
#print axioms NineOff.degree_extra
#print axioms NineOff.extra_or_base
#print axioms NineOff.ten
#print axioms NineOff.full
#print axioms NineOff.high_small
#print axioms NineOff.one_le
#print axioms NineOff.one_extra
#print axioms NineOff.Extra.symm
#print axioms NineOff.extra_sum
#print axioms NineOff.extra_order
#print axioms NineOff.extra_fifteen
#print axioms NineOff.private_degree
#print axioms NineOff.base_fifteen
#print axioms NineOff.nine
#print axioms NineOff.squares
#print axioms NineOff.perpendicular
#print axioms NineOff.nine_pair
#print axioms NineOff.neighbours_two
#print axioms NineOff.fourteen
#print axioms NineOff.fifteen
#print axioms NineOff.extra_nine
#print axioms NineOff.nine_extra
#print axioms NineOff.private_neighbours
#print axioms NineOff.spread
#print axioms NineOff.system
#print axioms NineOff.mult_eq
#print axioms NineOff.sum_mul
#print axioms NineOff.thirteen
#print axioms NineOff.three_of
#print axioms NineOff.linked
#print axioms NineOff.left_disjoint
#print axioms NineOff.shared_mates
#print axioms NineOff.at_most_two
#print axioms NineOff.profiles
#print axioms NineOff.Examples.order_needed
#print axioms NineOff.Examples.avoid_list
end

section
#print axioms EightyAngles.eighty_theorem
#print axioms EightyAngles.identity_two_theorem
#print axioms EightyAngles.degrees_theorem
#print axioms EightyAngles.common_unique
#print axioms EightyAngles.delta_le
#print axioms EightyAngles.bound_lt
#print axioms EightyAngles.cubic
#print axioms EightyAngles.project
#print axioms EightyAngles.sign
#print axioms EightyAngles.phi_sq
#print axioms EightyAngles.phi_sum
#print axioms EightyAngles.phi_pair
#print axioms EightyAngles.five
#print axioms EightyAngles.count_false
#print axioms EightyAngles.axes_ok
#print axioms EightyAngles.at_most_79
end

section
#print axioms MissedAngles.frame_of
#print axioms MissedAngles.perm
#print axioms MissedAngles.product_bound
#print axioms MissedAngles.one_base
#print axioms MissedAngles.third_axis
#print axioms MissedAngles.single
#print axioms MissedAngles.contacts
#print axioms MissedAngles.swapF
#print axioms MissedAngles.swapG
#print axioms MissedAngles.not_different
#print axioms MissedAngles.repeated
#print axioms MissedAngles.two_bases
#print axioms MissedAngles.two_witnesses
#print axioms MissedAngles.four_witnesses
#print axioms MissedAngles.s5
#print axioms MissedAngles.s5_bounds
#print axioms MissedAngles.bound3_bounds
#print axioms MissedAngles.orient
#print axioms MissedAngles.cost_sign
#print axioms MissedAngles.two_relations
#print axioms MissedAngles.five_pos
#print axioms MissedAngles.five
#print axioms MissedAngles.excess_squares
#print axioms MissedAngles.four_ordered
#print axioms MissedAngles.four
#print axioms MissedAngles.bridge_raw
#print axioms MissedAngles.bridge_linear
#print axioms MissedAngles.weights_one
#print axioms MissedAngles.weights_two
#print axioms MissedAngles.bridge_sum
#print axioms MissedAngles.Avail.neg
#print axioms MissedAngles.avail_pm
#print axioms MissedAngles.pm_ne
#print axioms MissedAngles.extends_of
#print axioms MissedAngles.third_index
#print axioms MissedAngles.two_each
#print axioms MissedAngles.height_le
#print axioms MissedAngles.cost_forced
#print axioms MissedAngles.no_five
#print axioms MissedAngles.used_twice
#print axioms MissedAngles.forced_step
#print axioms MissedAngles.three_bases
#print axioms MissedAngles.overlap_eq
#print axioms MissedAngles.units
#print axioms MissedAngles.not_extends
#print axioms MissedAngles.list_of
#print axioms MissedAngles.missed_nonempty
#print axioms MissedAngles.one_missed
#print axioms MissedAngles.two_missed
#print axioms MissedAngles.three_missed
#print axioms MissedAngles.close_misses_four
#print axioms MissedAngles.forty_five
#print axioms MissedAngles.missed_drop
#print axioms MissedAngles.covers
#print axioms MissedAngles.cub_degree
#print axioms MissedAngles.cub_monic
#print axioms MissedAngles.cub_aeval
#print axioms MissedAngles.cub_irreducible
#print axioms MissedAngles.low_root
#print axioms MissedAngles.lift_hom
#print axioms MissedAngles.field_obstruction
#print axioms MissedAngles.Examples.half_sharp
#print axioms MissedAngles.Examples.mu_sharp
#print axioms MissedAngles.Examples.third_sharp
#print axioms MissedAngles.Examples.order
#print axioms MissedAngles.Examples.stuck
#print axioms MissedAngles.Examples.equiangular
end

section
#print axioms RepeatedNine.main_reductions
#print axioms RepeatedNine.main_sources
#print axioms RepeatedNine.one_slot
#print axioms RepeatedNine.same_slot
#print axioms RepeatedNine.same_target_iff
#print axioms RepeatedNine.all_angles
#print axioms RepeatedNine.reconstruct
#print axioms RepeatedNine.seed_frame
#print axioms RepeatedNine.Placed.perp_iff
#print axioms RepeatedNine.Placed.cos
#print axioms RepeatedNine.weak_sign
#print axioms RepeatedNine.root_between
#print axioms RepeatedNine.value_quadratic
#print axioms RepeatedNine.third_triangle
#print axioms RepeatedNine.exceptional_frame
#print axioms RepeatedNine.exceptional_rigid
#print axioms RepeatedNine.exceptional_exists
#print axioms RepeatedNine.good
#print axioms RepeatedNine.order_all
#print axioms RepeatedNine.nine_of
#print axioms RepeatedNine.main_classified
#print axioms RepeatedNine.main_gaps
#print axioms RepeatedNine.main_disjoint
#print axioms RepeatedNine.main_occur
#print axioms RepeatedNine.main_rigid
#print axioms RepeatedNine.main_moves
#print axioms RepeatedNine.nine_met
#print axioms RepeatedNine.searches_met
#print axioms RepeatedNine.tables
#print axioms RepeatedNine.loose_rays
end

section
#print axioms ThreeBases.exists_t0
#print axioms ThreeBases.K_max
#print axioms ThreeBases.D_bounds
#print axioms ThreeBases.avail_cap
#print axioms ThreeBases.extends_cap
#print axioms ThreeBases.formula_one
#print axioms ThreeBases.formula_two
#print axioms ThreeBases.step
#print axioms ThreeBases.three_bases_choice
#print axioms ThreeBases.cap_extends
#print axioms ThreeBases.cap_misses_four
#print axioms ThreeBases.base_of
#print axioms ThreeBases.height3
#print axioms ThreeBases.configuration
#print axioms ThreeBases.sharp
#print axioms ThreeBases.closed_cap_fails
end

section
#print axioms TwoUses.branch_scalar
#print axioms TwoUses.branch_vector
#print axioms TwoUses.branch
#print axioms TwoUses.ineq_one
#print axioms TwoUses.variant
#print axioms TwoUses.ineq_four
#print axioms TwoUses.bounds
#print axioms TwoUses.par
#print axioms TwoUses.gap_bounds
#print axioms TwoUses.gap_left
#print axioms TwoUses.gap_right
#print axioms TwoUses.exists_l
#print axioms TwoUses.data
#print axioms TwoUses.value
#print axioms TwoUses.lower
#print axioms TwoUses.base_cr
#print axioms TwoUses.attained
#print axioms TwoUses.D_unique
#print axioms TwoUses.D_digits
end

section
#print axioms FourBases.form_scalar
#print axioms FourBases.form_vector
#print axioms FourBases.chain
#print axioms FourBases.far
#print axioms FourBases.both
#print axioms FourBases.weights_a
#print axioms FourBases.weights_b
#print axioms FourBases.HH_two_one
#print axioms FourBases.rows
#print axioms FourBases.on3
#print axioms FourBases.no_block3'
#print axioms FourBases.margin_four'
#print axioms FourBases.strict_of_margin
#print axioms FourBases.choice_of_margins
#print axioms FourBases.four_bases_choice
#print axioms FourBases.cap_extends
#print axioms FourBases.cap_misses_five
#print axioms FourBases.blocked_choice
#print axioms FourBases.sharp
#print axioms FourBases.closed_cap_fails
end

section
#print axioms FourteenContacts.fourteen_or_sixteen
#print axioms FourteenContacts.every_figure_ok
#print axioms FourteenContacts.product_obstruction_ok
#print axioms FourteenContacts.not_fifteen
#print axioms FourteenContacts.normal
#print axioms FourteenContacts.figure_of
#print axioms FourteenContacts.second_loose
#print axioms FourteenContacts.count
#print axioms FourteenContacts.table
#print axioms FourteenContacts.example_fourteen
#print axioms FourteenContacts.seventeen
end

section
#print axioms StarsAndBases.sy
#print axioms StarsAndBases.Contexts.heights
#print axioms StarsAndBases.Contexts.other
#print axioms StarsAndBases.exists_pref
#print axioms StarsAndBases.extend
#print axioms StarsAndBases.Forced.single
#print axioms StarsAndBases.Forced.unwind
#print axioms StarsAndBases.extend_of
#print axioms StarsAndBases.partner
#print axioms StarsAndBases.Low.symm
#print axioms StarsAndBases.Rel.symm
#print axioms StarsAndBases.Rel.pp
#print axioms StarsAndBases.Rel.s2
#print axioms StarsAndBases.Rel.sum
#print axioms StarsAndBases.Rel.q
#print axioms StarsAndBases.Rel.J
#print axioms StarsAndBases.low_X
#print axioms StarsAndBases.Rel.fa
#print axioms StarsAndBases.Rel.aa'
#print axioms StarsAndBases.Rel.rd
#print axioms StarsAndBases.sqrt2_bounds
#print axioms StarsAndBases.Rel.fa'
#print axioms StarsAndBases.Rel.ba'
#print axioms StarsAndBases.low_mean
#print axioms StarsAndBases.Rel.ab
#print axioms StarsAndBases.Rel.a'b'
#print axioms StarsAndBases.Forb.symm
#print axioms StarsAndBases.Forb.uv
#print axioms StarsAndBases.Forb.w
#print axioms StarsAndBases.Forb.u2
#print axioms StarsAndBases.Forb.h9
#print axioms StarsAndBases.opposite
#print axioms StarsAndBases.Forb.near
#print axioms StarsAndBases.Forb.cauchy
#print axioms StarsAndBases.plane_inner
#print axioms StarsAndBases.Setup.rel
#print axioms StarsAndBases.Setup.table
#print axioms StarsAndBases.lo_sum
#print axioms StarsAndBases.low_self
#print axioms StarsAndBases.Setup.low
#print axioms StarsAndBases.three_contacts
#print axioms StarsAndBases.conv_gt
#print axioms StarsAndBases.no_three
#print axioms StarsAndBases.Setup.gen0
#print axioms StarsAndBases.Setup.no_three
#print axioms StarsAndBases.bad_of
#print axioms StarsAndBases.one_bad
#print axioms StarsAndBases.Setup.norms
#print axioms StarsAndBases.Setup.Xgen
#print axioms StarsAndBases.cs
#print axioms StarsAndBases.Setup.with_X
#print axioms StarsAndBases.Setup.proj_pos
#print axioms StarsAndBases.Setup.no_two
#print axioms StarsAndBases.Setup.slot
#print axioms StarsAndBases.forced_shape
#print axioms StarsAndBases.self_conflict
#print axioms StarsAndBases.extend_pairs
#print axioms StarsAndBases.leaves
#print axioms StarsAndBases.contexts_of
#print axioms StarsAndBases.selectable_of
#print axioms StarsAndBases.prescribed
#print axioms StarsAndBases.high_slot
#print axioms StarsAndBases.two_further
#print axioms StarsAndBases.two_stars_two_bases
#print axioms StarsAndBases.three_outside
end

section
#print axioms HorizontalCentres.q_le_one
#print axioms HorizontalCentres.turn
#print axioms HorizontalCentres.q_mono
#print axioms HorizontalCentres.q_seven
#print axioms HorizontalCentres.dir_inner
#print axioms HorizontalCentres.dir_norm
#print axioms HorizontalCentres.dir_neg
#print axioms HorizontalCentres.exists_turn
#print axioms HorizontalCentres.Inv.step
#print axioms HorizontalCentres.Inv.no_conflict
#print axioms HorizontalCentres.no_conflict
#print axioms HorizontalCentres.six_centres
#print axioms HorizontalCentres.seven_needed
#print axioms HorizontalCentres.exists_s
#print axioms HorizontalCentres.lam_prod
#print axioms HorizontalCentres.ctx_on
#print axioms HorizontalCentres.W_pos
#print axioms HorizontalCentres.closes
#print axioms HorizontalCentres.not_selectable
#print axioms HorizontalCentres.seven_enough
end

section
#print axioms FiveFurther.τ_sq
#print axioms FiveFurther.val_mul
#print axioms FiveFurther.val_add
#print axioms FiveFurther.val_zero
#print axioms FiveFurther.toE_inner
#print axioms FiveFurther.toE_ne
#print axioms FiveFurther.ray_zero
#print axioms FiveFurther.ray_norm
#print axioms FiveFurther.T_ne
#print axioms FiveFurther.X_norm
#print axioms FiveFurther.all_on
#print axioms FiveFurther.Good.selectable
#print axioms FiveFurther.forced
#print axioms FiveFurther.sel_good
#print axioms FiveFurther.good_of
#print axioms FiveFurther.up_old
#print axioms FiveFurther.old_all
#print axioms FiveFurther.good_old
#print axioms FiveFurther.four_forced
#print axioms FiveFurther.heights
#print axioms FiveFurther.five_force
#print axioms FiveFurther.none_horizontal
#print axioms FiveFurther.each_needed
#print axioms FiveFurther.S_ne
#print axioms FiveFurther.closing
#print axioms FiveFurther.counts
#print axioms FiveFurther.colouring
#print axioms FiveFurther.frame_of
#print axioms FiveFurther.of_frame
#print axioms FiveFurther.frame_inner
#print axioms FiveFurther.Blocks.disc_sq
#print axioms FiveFurther.Blocks.root
#print axioms FiveFurther.unit_same
#print axioms FiveFurther.Blocks.same
#print axioms FiveFurther.exists_base
#print axioms FiveFurther.split
#print axioms FiveFurther.two_bases
#print axioms FiveFurther.g_eq
#print axioms FiveFurther.g_ne
#print axioms FiveFurther.disc_eq
#print axioms FiveFurther.table
#print axioms FiveFurther.toE_cross
#print axioms FiveFurther.cr_perp
#print axioms FiveFurther.once
#print axioms FiveFurther.Blocks.turn
#print axioms FiveFurther.contacts
#print axioms FiveFurther.ray_zero'
#print axioms FiveFurther.closing_contacts
#print axioms FiveFurther.Same.zero
#print axioms FiveFurther.Same.symm
#print axioms FiveFurther.Same.trans
#print axioms FiveFurther.I.mono
#print axioms FiveFurther.hundred_and_four
#print axioms FiveFurther.free
#print axioms FiveFurther.tab_free
#print axioms FiveFurther.free_slot
#print axioms FiveFurther.omit_good
#print axioms FiveFurther.omit_common
#print axioms FiveFurther.all_needed
#print axioms FiveFurther.table_rows
#print axioms FiveFurther.slopes
#print axioms FiveFurther.leaf
#print axioms FiveFurther.Par.zero
#print axioms FiveFurther.slot
#print axioms FiveFurther.slots
#print axioms FiveFurther.rigid
end

section
#print axioms FiveShared.reduction
#print axioms FiveShared.threeListed
#print axioms FiveShared.fourListed
#print axioms FiveShared.atMostFour
#print axioms FiveShared.separator
#print axioms FiveShared.expansion
#print axioms FiveShared.twoGroups
#print axioms FiveShared.real_indep
#print axioms FiveShared.exists_form
#print axioms FiveShared.two_multiple
#print axioms FiveShared.twice_le
#print axioms FiveShared.freeListed
#print axioms FiveShared.freeMarks
#print axioms FiveShared.freeSeparator
#print axioms FiveShared.size_needed
#print axioms FiveShared.base_type
#print axioms FiveShared.form_example
end

section
#print axioms SeventeenPairs.cos_le_exp
#print axioms SeventeenPairs.q_le_exp
#print axioms SeventeenPairs.q_lt_one
#print axioms SeventeenPairs.Track.newN
#print axioms SeventeenPairs.new0
#print axioms SeventeenPairs.cnt_succ_new
#print axioms SeventeenPairs.cnt_succ_old
#print axioms SeventeenPairs.Track.loss
#print axioms SeventeenPairs.cnt_pos
#print axioms SeventeenPairs.Track.anti
#print axioms SeventeenPairs.Track.loss_exp
#print axioms SeventeenPairs.mem_rec
#print axioms SeventeenPairs.Track.cnt_all
#print axioms SeventeenPairs.Track.cnt_up
#print axioms SeventeenPairs.cnt_between
#print axioms SeventeenPairs.Track.height
#print axioms SeventeenPairs.cos_up
#print axioms SeventeenPairs.q_up
#print axioms SeventeenPairs.cap_bound
#print axioms SeventeenPairs.cap_sum
#print axioms SeventeenPairs.prod_sq
#print axioms SeventeenPairs.exp_low
#print axioms SeventeenPairs.exp_join
#print axioms SeventeenPairs.exp_sq
#print axioms SeventeenPairs.cap_mono
#print axioms SeventeenPairs.i3
#print axioms SeventeenPairs.Three.rec_t
#print axioms SeventeenPairs.Three.idx
#print axioms SeventeenPairs.Three.inj
#print axioms SeventeenPairs.Three.shared
#print axioms SeventeenPairs.Three.inter_le_one
#print axioms SeventeenPairs.Three.three_sets
#print axioms SeventeenPairs.Three.parts
#print axioms SeventeenPairs.Three.mem_eqs
#print axioms SeventeenPairs.Three.inter_all
#print axioms SeventeenPairs.Three.inter_last
#print axioms SeventeenPairs.Three.cap_i
#print axioms SeventeenPairs.Three.low
#print axioms SeventeenPairs.Three.gap_bounds
#print axioms SeventeenPairs.Three.not_two
#print axioms SeventeenPairs.Three.no_eqs
#print axioms SeventeenPairs.Three.seventeen
#print axioms SeventeenPairs.X_dir
#print axioms SeventeenPairs.dd
#print axioms SeventeenPairs.ray_inner
#print axioms SeventeenPairs.on_line
#print axioms SeventeenPairs.leaf_rel
#print axioms SeventeenPairs.dir_odd
#print axioms SeventeenPairs.Leaf.partner
#print axioms SeventeenPairs.Chain.extend
#print axioms SeventeenPairs.Chain.anti
#print axioms SeventeenPairs.Chain.reverse
#print axioms SeventeenPairs.Chain.track
#print axioms SeventeenPairs.near_odd
#print axioms SeventeenPairs.track_of
#print axioms SeventeenPairs.cyclic
#print axioms SeventeenPairs.conflicts
#print axioms SeventeenPairs.seventeen_pairs
end

section
#print axioms LeafMeasure.Side.symm
#print axioms LeafMeasure.inner_axis
#print axioms LeafMeasure.Side.axis
#print axioms LeafMeasure.Side.sum
#print axioms LeafMeasure.Side.other
#print axioms LeafMeasure.sqc_sum
#print axioms LeafMeasure.sqc_pos
#print axioms LeafMeasure.two_lt
#print axioms LeafMeasure.bessel
#print axioms LeafMeasure.along
#print axioms LeafMeasure.first_high
#print axioms LeafMeasure.ends
#print axioms LeafMeasure.same_label
#print axioms LeafMeasure.consecutive
#print axioms LeafMeasure.self_mem
#print axioms LeafMeasure.not_mem
#print axioms LeafMeasure.step_mem
#print axioms LeafMeasure.compl
#print axioms LeafMeasure.disjoint_branches
#print axioms LeafMeasure.exists_branch
#print axioms LeafMeasure.tree_sum
#print axioms LeafMeasure.branch_sum
#print axioms LeafMeasure.Sides.inj
#print axioms LeafMeasure.mass_pos
#print axioms LeafMeasure.one_label
#print axioms LeafMeasure.share_side
#print axioms LeafMeasure.one_end
#print axioms LeafMeasure.missing
#print axioms LeafMeasure.leaf_sum
#print axioms LeafMeasure.coords
#print axioms LeafMeasure.edge_one
#print axioms LeafMeasure.leaf_count
#print axioms LeafMeasure.mass_total
#print axioms LeafMeasure.marginal
#print axioms LeafMeasure.exists_arrows
#print axioms LeafMeasure.one_arrow
#print axioms LeafMeasure.arrows_in
#print axioms LeafMeasure.arrow_sum
#print axioms LeafMeasure.root
#print axioms LeafMeasure.away
#print axioms LeafMeasure.root_between
#print axioms LeafMeasure.one_direction
#print axioms LeafMeasure.three_le_pay
#print axioms LeafMeasure.ck_three
end

section
#print axioms Widening.slopes_pos
#print axioms Widening.plane_eq
#print axioms Widening.plane_ip
#print axioms Widening.wide_iff
#print axioms Widening.Arc.comm
#print axioms Widening.Wide.comm
#print axioms Widening.same_side
#print axioms Widening.in_slopes
#print axioms Widening.two_planes
#print axioms Widening.half_ne
#print axioms Widening.half_meets
#print axioms Widening.widening
#print axioms Widening.ends_suffice
end

section
#print axioms ExceptionalBases.twoExceptional
#print axioms ExceptionalBases.supportedCentre
#print axioms ExceptionalBases.noCentre
#print axioms ExceptionalBases.full_listed
#print axioms ExceptionalBases.forced_case
#print axioms ExceptionalBases.star_listed
#print axioms ExceptionalBases.four_contacts
#print axioms ExceptionalBases.three_contacts
#print axioms ExceptionalBases.contact_apart
#print axioms ExceptionalBases.slots_square
#print axioms ExceptionalBases.slots_control
#print axioms ExceptionalBases.centre_cross
#print axioms ExceptionalBases.base_cross
#print axioms ExceptionalBases.IsCK.whole
#print axioms ExceptionalBases.kochen_family
end

section
#print axioms Extension.Bases.leaf
#print axioms Extension.proj_leaf
#print axioms Extension.pr_ne
#print axioms Extension.avail_leaf
#print axioms Extension.exact
#print axioms Extension.obstruct
#print axioms Extension.coplanar_fill
#print axioms Extension.pr_map
#print axioms Extension.coplanar
#print axioms Extension.height
#print axioms Extension.restore
#print axioms Extension.formula
#print axioms Extension.along_le
#print axioms Extension.long_words
#print axioms Extension.pr_idem
#print axioms Extension.two_words
#print axioms Extension.reduce
#print axioms Extension.two_centres
#print axioms Extension.short_test
end

section
#print axioms ThreeProjections.link
#print axioms ThreeProjections.sign_chain
#print axioms ThreeProjections.mixed_turn
#print axioms ThreeProjections.five
#print axioms ThreeProjections.span_top
#print axioms ThreeProjections.expand
#print axioms ThreeProjections.Tri.nums
#print axioms ThreeProjections.Tri.cof
#print axioms ThreeProjections.Tri.neg
#print axioms ThreeProjections.adj
#print axioms ThreeProjections.perp_proj
#print axioms ThreeProjections.Tri.good
#print axioms ThreeProjections.Tri.goods
#print axioms ThreeProjections.Tri.opp
#print axioms ThreeProjections.Tri.signs
#print axioms ThreeProjections.turn_form
#print axioms ThreeProjections.Tri.four
#print axioms ThreeProjections.Tri.five
#print axioms ThreeProjections.mid
#print axioms ThreeProjections.Tri.repeat_
#print axioms ThreeProjections.Tri.back
#print axioms ThreeProjections.fourth
#print axioms ThreeProjections.all_words
#print axioms ThreeProjections.arc_nz
#print axioms ThreeProjections.arc_of
#print axioms ThreeProjections.Arc.smul
#print axioms ThreeProjections.fill_of_arcs
#print axioms ThreeProjections.Tri.fill
#print axioms ThreeProjections.three_stars
#print axioms ThreeProjections.sharp
#print axioms ThreeProjections.four_centres
end

section
#print axioms FiveTools.isy
#print axioms FiveTools.lift
#print axioms FiveTools.two_stars
#print axioms FiveTools.sectors
#print axioms FiveTools.Five.perm
#print axioms FiveTools.patterns
#print axioms FiveTools.Five.witness
#print axioms FiveTools.ren_ok
#print axioms FiveTools.pairs_ok
#print axioms FiveTools.list_complete
#print axioms FiveTools.types
#print axioms FiveTools.five_from_types
#print axioms FiveTools.Five.same
#print axioms FiveTools.Five.off
#print axioms FiveTools.Five.refute
#print axioms FiveTools.single_two
#print axioms FiveTools.double_two
#print axioms FiveTools.Five.sign
#print axioms FiveTools.Five.drop_two
end

section
#print axioms FirstTypes.ip3
#print axioms FirstTypes.fill_bounds
#print axioms FirstTypes.drop_bounds
#print axioms FirstTypes.pj_adj
#print axioms FirstTypes.third_star
#print axioms FirstTypes.drop_three
#print axioms FirstTypes.Cone.smul
#print axioms FirstTypes.Cone.add
#print axioms FirstTypes.Cone.perp
#print axioms FirstTypes.Cone.pos
#print axioms FirstTypes.sm
#print axioms FirstTypes.axes
#print axioms FirstTypes.One.swap
#print axioms FirstTypes.One.ab
#print axioms FirstTypes.One.ce
#print axioms FirstTypes.bc_two
#print axioms FirstTypes.One.both_pos
#print axioms FirstTypes.smv
#print axioms FirstTypes.pj3
#print axioms FirstTypes.mem1
#print axioms FirstTypes.mem2
#print axioms FirstTypes.interval
#print axioms FirstTypes.One.both_neg
#print axioms FirstTypes.One.neg_small
#print axioms FirstTypes.One.equal
#print axioms FirstTypes.One.three
#print axioms FirstTypes.One.two
#print axioms FirstTypes.One.four
#print axioms FirstTypes.One.mixed
#print axioms FirstTypes.One.false
#print axioms FirstTypes.type_one
#print axioms FirstTypes.Zero.swap
#print axioms FirstTypes.Zero.ne
#print axioms FirstTypes.Zero.ab
#print axioms FirstTypes.Zero.cd
#print axioms FirstTypes.base_facts
#print axioms FirstTypes.Zero.between
#print axioms FirstTypes.Zero.right
#print axioms FirstTypes.betw
#print axioms FirstTypes.Zero.outer
#print axioms FirstTypes.Zero.two
#print axioms FirstTypes.Zero.left_of
#print axioms FirstTypes.Zero.left
#print axioms FirstTypes.far
#print axioms FirstTypes.rescale
#print axioms FirstTypes.Zero.three
#print axioms FirstTypes.type_zero
end

section
#print axioms PairTypes.Num.eq1
#print axioms PairTypes.Num.k1
#print axioms PairTypes.Num.ht
#print axioms PairTypes.Num.pst
#print axioms PairTypes.Num.h1
#print axioms PairTypes.Num.am
#print axioms PairTypes.Num.p3
#print axioms PairTypes.Num.h4
#print axioms PairTypes.Num.a4
#print axioms PairTypes.Num.swap
#print axioms PairTypes.rescale
#print axioms PairTypes.coordinates
#print axioms PairTypes.v3
#print axioms PairTypes.add3
#print axioms PairTypes.memA
#print axioms PairTypes.memB
#print axioms PairTypes.mean
#print axioms PairTypes.corners
#print axioms PairTypes.drop_ABD
#print axioms PairTypes.exchange
#print axioms PairTypes.Fifth.swap
#print axioms PairTypes.Fifth.bd
#print axioms PairTypes.Fifth.bc
#print axioms PairTypes.Fifth.sect
#print axioms PairTypes.outBA
#print axioms PairTypes.Fifth.pos
#print axioms PairTypes.bound4
#print axioms PairTypes.Fifth.neg
#print axioms PairTypes.Fifth.false
#print axioms PairTypes.type_five
end

section
#print axioms PointsBack.nz
#print axioms PointsBack.Two.bc
#print axioms PointsBack.Two.V0
#print axioms PointsBack.scale
#print axioms PointsBack.Two.ab
#print axioms PointsBack.Two.cd
#print axioms PointsBack.Two.bd
#print axioms PointsBack.far_test
#print axioms PointsBack.below
#print axioms PointsBack.Two.acd
#print axioms PointsBack.Two.five
#print axioms PointsBack.Sq.nu
#print axioms PointsBack.Sq.ab
#print axioms PointsBack.Sq.cd0
#print axioms PointsBack.Sq.acd
#print axioms PointsBack.Sq.big
#print axioms PointsBack.Sq.small
#print axioms PointsBack.Sq.nine
#print axioms PointsBack.Sq.wide
#print axioms PointsBack.ok_of
#print axioms PointsBack.Sq.narrow
#print axioms PointsBack.Two.false
#print axioms PointsBack.type_two
end

section
#print axioms SecondInterior.Thr.bc
#print axioms SecondInterior.mkBd
#print axioms SecondInterior.Thr.ab
#print axioms SecondInterior.Thr.bd
#print axioms SecondInterior.Thr.ce
#print axioms SecondInterior.near_test
#print axioms SecondInterior.Thr.swapped
#print axioms SecondInterior.ok1
#print axioms SecondInterior.Thr.ace_pos
#print axioms SecondInterior.lin
#print axioms SecondInterior.Thr.ace_mid
#print axioms SecondInterior.Thr.ace_near
#print axioms SecondInterior.Sq.nu
#print axioms SecondInterior.Sq.small
#print axioms SecondInterior.tee
#print axioms SecondInterior.Sq.ce_pos
#print axioms SecondInterior.Sq.one
#print axioms SecondInterior.Sq.two
#print axioms SecondInterior.Sq.three
#print axioms SecondInterior.Sq.five
#print axioms SecondInterior.Sq.eight
#print axioms SecondInterior.Sq.ten
#print axioms SecondInterior.after_five
#print axioms SecondInterior.scalar
#print axioms SecondInterior.Sq.nine
#print axioms SecondInterior.slope_D
#print axioms SecondInterior.okc
#print axioms SecondInterior.Sq.seven
#print axioms SecondInterior.Thr.false
#print axioms SecondInterior.type_three
end

section
#print axioms NineTrees.extends_all
#print axioms NineTrees.colourable_19
#print axioms NineTrees.colourable_47
#print axioms NineTrees.normals_of_19
#print axioms NineTrees.normals_of_47
#print axioms NineTrees.nine_colourable
#print axioms NineTrees.nine_thirty
#print axioms NineTrees.nine_thirty_31
#print axioms NineTrees.nine_thirty_29
#print axioms NineTrees.averages_31
#print axioms NineTrees.exists_19
#print axioms NineTrees.exists_47
#print axioms NineTrees.table_refused
end

section
#print axioms SameInteriors.q_lt
#print axioms SameInteriors.h_lt
#print axioms SameInteriors.r_le
#print axioms SameInteriors.cauchy
#print axioms SameInteriors.lastone
#print axioms SameInteriors.pws_lt
#print axioms SameInteriors.Sev.of
#print axioms SameInteriors.Sev.de
#print axioms SameInteriors.Sev.both
#print axioms SameInteriors.Sev.bc
#print axioms SameInteriors.Sev.num
#print axioms SameInteriors.Sev.ne
#print axioms SameInteriors.Sev.bd
#print axioms SameInteriors.Sev.neg
#print axioms SameInteriors.Sev.far
#print axioms SameInteriors.Sev.opposite
#print axioms SameInteriors.Sev.like
#print axioms SameInteriors.Sev.ce
#print axioms SameInteriors.memSB
#print axioms SameInteriors.memSC
#print axioms SameInteriors.acute
#print axioms SameInteriors.sectors
#print axioms SameInteriors.Sev.same
#print axioms SameInteriors.Sev.false
#print axioms SameInteriors.type_seven
end

section
#print axioms ChainOfThree.Bch.toC
#print axioms ChainOfThree.Bch.num
#print axioms ChainOfThree.Bch.bd
#print axioms ChainOfThree.Cch.cd
#print axioms ChainOfThree.Cch.ce
#print axioms ChainOfThree.Bch.neg_h
#print axioms ChainOfThree.Bch.small
#print axioms ChainOfThree.Bch.cd
#print axioms ChainOfThree.Bch.large
#print axioms ChainOfThree.Bch.wide
#print axioms ChainOfThree.Bch.neg_neg
#print axioms ChainOfThree.Bch.three
#print axioms ChainOfThree.Bch.left
#print axioms ChainOfThree.Bch.middle
#print axioms ChainOfThree.Bch.remaining
#print axioms ChainOfThree.type_six_partial
#print axioms ChainOfThree.memKB
#print axioms ChainOfThree.memKD
#print axioms ChainOfThree.acute'
#print axioms ChainOfThree.Bch.bde
#print axioms ChainOfThree.Bch.equal
#print axioms ChainOfThree.Bch.narrow
#print axioms ChainOfThree.Bch.positive
#print axioms ChainOfThree.type_six_negative
#print axioms ChainOfThree.memKA
#print axioms ChainOfThree.memKC
#print axioms ChainOfThree.Cch.acd
#print axioms ChainOfThree.ends
#print axioms ChainOfThree.back
#print axioms ChainOfThree.sl
#print axioms ChainOfThree.delta
#print axioms ChainOfThree.upper
#print axioms ChainOfThree.Bch.negative
#print axioms ChainOfThree.type_six
end

section
#print axioms EvenPatterns.tree_sound
#print axioms EvenPatterns.checkAll_sound
#print axioms EvenPatterns.twiceFamily
#print axioms EvenPatterns.copy
#print axioms EvenPatterns.onePattern
#print axioms EvenPatterns.fourAtThirty
#print axioms EvenPatterns.twenties
#print axioms EvenPatterns.fivePatterns
#print axioms EvenPatterns.equalAbs
#print axioms EvenPatterns.realRelations
#print axioms EvenPatterns.binaryRank
#print axioms EvenPatterns.sixCandidates
#print axioms EvenPatterns.threePatterns
#print axioms EvenPatterns.example_family
#print axioms EvenPatterns.not_lists_nil
#print axioms EvenPatterns.never_all
#print axioms EvenPatterns.rejects
end

section
#print axioms SmallThreeColours.refuted_sound
#print axioms SmallThreeColours.states
#print axioms SmallThreeColours.colorable
#print axioms SmallThreeColours.survivors
#print axioms SmallThreeColours.Order14.survivors
#print axioms SmallThreeColours.Order15.survivors
#print axioms SmallThreeColours.Order16.survivors
#print axioms SmallThreeColours.search14
#print axioms SmallThreeColours.search16
#print axioms SmallThreeColours.threeColours16
#print axioms SmallThreeColours.nineCrossings16
#print axioms SmallThreeColours.tables
#print axioms SmallThreeColours.Examples.twelve_refuted
#print axioms SmallThreeColours.Examples.edge_needed
#print axioms SmallThreeColours.Examples.empty_certificate
#print axioms SmallThreeColours.Examples.list_needed
#print axioms SmallThreeColours.Examples.start_needed
#print axioms SmallThreeColours.Examples.sixteen_sharp
end

section
#print axioms SeventyTwo.Arr.miss_unique
#print axioms SeventyTwo.Arr.mem_cen
#print axioms SeventyTwo.Arr.cen_od
#print axioms SeventyTwo.Arr.wing
#print axioms SeventyTwo.Arr.cov_three
#print axioms SeventyTwo.Arr.cov_unique
#print axioms SeventyTwo.Arr.cov_le
#print axioms SeventyTwo.Arr.cov_sum
#print axioms SeventyTwo.Arr.three_cen
#print axioms SeventyTwo.Arr.five
#print axioms SeventyTwo.Arr.cen_le
#print axioms SeventyTwo.Arr.sum_sec
#print axioms SeventyTwo.Arr.sum_fv
#print axioms SeventyTwo.Arr.sum_cv
#print axioms SeventyTwo.Arr.positions
#print axioms SeventyTwo.Arr.pent_bound
#print axioms SeventyTwo.Arr.arrangement
#print axioms SeventyTwo.mem_faces
#print axioms SeventyTwo.mem_verts
#print axioms SeventyTwo.Good.ne
#print axioms SeventyTwo.side_point
#print axioms SeventyTwo.side_of_point
#print axioms SeventyTwo.X_self_cross
#print axioms SeventyTwo.ends_two
#print axioms SeventyTwo.sides_two
#print axioms SeventyTwo.face_side
#print axioms SeventyTwo.turn_ne
#print axioms SeventyTwo.along_four
#print axioms SeventyTwo.vert_unique
#print axioms SeventyTwo.vert_order
#print axioms SeventyTwo.mem_FS
#print axioms SeventyTwo.cut_add
#print axioms SeventyTwo.FS_euler
#print axioms SeventyTwo.co_X
#print axioms SeventyTwo.mem_nb
#print axioms SeventyTwo.zer_co
#print axioms SeventyTwo.card_zer_co
#print axioms SeventyTwo.good
#print axioms SeventyTwo.ray_vert
#print axioms SeventyTwo.ray_inj
#print axioms SeventyTwo.heavy
#print axioms SeventyTwo.pairs_count
#print axioms SeventyTwo.six
#print axioms SeventyTwo.sum_deg
#print axioms SeventyTwo.weightedBound
#print axioms SeventyTwo.paths
#print axioms SeventyTwo.cauchy
#print axioms SeventyTwo.drop
#print axioms SeventyTwo.bound_pos
#print axioms SeventyTwo.bound
#print axioms SeventyTwo.bound104
#print axioms SeventyTwo.table
#print axioms SeventyTwo.cube_rays
#print axioms SeventyTwo.cube_angles
#print axioms SeventyTwo.cube_deg
#print axioms SeventyTwo.cube_weighted
#print axioms SeventyTwo.parallel_needed
end

section
#print axioms UnequalIntervals.third_star_two
#print axioms UnequalIntervals.drop_three_two
#print axioms UnequalIntervals.ends
#print axioms UnequalIntervals.eta
#print axioms UnequalIntervals.pj3
#print axioms UnequalIntervals.pjs
#print axioms UnequalIntervals.pjr
#print axioms UnequalIntervals.unequal_frame
#print axioms UnequalIntervals.unequal
end

section
#print axioms ReturnTypes.front
#print axioms ReturnTypes.nz
#print axioms ReturnTypes.slope
#print axioms ReturnTypes.Ret.ne
#print axioms ReturnTypes.Ret.ab
#print axioms ReturnTypes.Ret.be
#print axioms ReturnTypes.Ret.ad
#print axioms ReturnTypes.Ret.cd
#print axioms ReturnTypes.ad3
#print axioms ReturnTypes.inF
#print axioms ReturnTypes.Ret.bed
#print axioms ReturnTypes.frac
#print axioms ReturnTypes.frac'
#print axioms ReturnTypes.max_mul
#print axioms ReturnTypes.mul_max
#print axioms ReturnTypes.Ret.sectors
#print axioms ReturnTypes.low
#print axioms ReturnTypes.Ret.pos
#print axioms ReturnTypes.Ret.neg
#print axioms ReturnTypes.s2
#print axioms ReturnTypes.Ret.one
#print axioms ReturnTypes.at_le
#print axioms ReturnTypes.Ret.two
#print axioms ReturnTypes.key_s
#print axioms ReturnTypes.Ret.three
#print axioms ReturnTypes.max_lt'
#print axioms ReturnTypes.lt_max'
#print axioms ReturnTypes.Ret.hj
#print axioms ReturnTypes.Ret.high
#print axioms ReturnTypes.Ret.uu
#print axioms ReturnTypes.Ret.ad1
#print axioms ReturnTypes.Ret.ad2
#print axioms ReturnTypes.Ret.cd1
#print axioms ReturnTypes.Ret.cd2
#print axioms ReturnTypes.Ret.be1
#print axioms ReturnTypes.Ret.positive
#print axioms ReturnTypes.three_abs
#print axioms ReturnTypes.Ret.negative
#print axioms ReturnTypes.Ret.mirror
#print axioms ReturnTypes.type_eight
end

section
#print axioms HoleLimits.mx_ge
#print axioms HoleLimits.mx_eq
#print axioms HoleLimits.lo_eq
#print axioms HoleLimits.nn_eq
#print axioms HoleLimits.ellpq_nonneg
#print axioms HoleLimits.alg
#print axioms HoleLimits.arc_sorted
#print axioms HoleLimits.ex_mx
#print axioms HoleLimits.mx_perm
#print axioms HoleLimits.nn_perm
#print axioms HoleLimits.sort3
#print axioms HoleLimits.arc
#print axioms HoleLimits.rep_mem
#print axioms HoleLimits.rep0_mem
#print axioms HoleLimits.coe_rep
#print axioms HoleLimits.coe_rep0
#print axioms HoleLimits.eq_of_coe
#print axioms HoleLimits.exists_gaps
#print axioms HoleLimits.first
#print axioms HoleLimits.arc_volume
#print axioms HoleLimits.sum_steps
#print axioms HoleLimits.sum_arc
#print axioms HoleLimits.mx_smul
#print axioms HoleLimits.nn_smul
#print axioms HoleLimits.lo_smul
#print axioms HoleLimits.ell_smul
#print axioms HoleLimits.ell_abs
#print axioms HoleLimits.ell_ab
#print axioms HoleLimits.beats_smul
#print axioms HoleLimits.meas_mx
#print axioms HoleLimits.meas_lo
#print axioms HoleLimits.meas_nn
#print axioms HoleLimits.meas_ell
#print axioms HoleLimits.meas_beats
#print axioms HoleLimits.ell_bounds
#print axioms HoleLimits.ell_nonneg
#print axioms HoleLimits.Axis.expand
#print axioms HoleLimits.Axis.perp
#print axioms HoleLimits.Axis.facts
#print axioms HoleLimits.arc_angles
#print axioms HoleLimits.rot_iso
#print axioms HoleLimits.inner_rot
#print axioms HoleLimits.inner_rot_axis
#print axioms HoleLimits.meas_ErB
#print axioms HoleLimits.turn_le
#print axioms HoleLimits.ball_finite
#print axioms HoleLimits.meas_ab1
#print axioms HoleLimits.meas_ab2
#print axioms HoleLimits.coo_ax
#print axioms HoleLimits.ell_ab_ax
#print axioms HoleLimits.gen_ab
#print axioms HoleLimits.meas_gen
#print axioms HoleLimits.plane_null
#print axioms HoleLimits.ae_gen
#print axioms HoleLimits.law
#print axioms HoleLimits.ae_gen_frame
#print axioms HoleLimits.int_min
#print axioms HoleLimits.Q_eq
#print axioms HoleLimits.mean_min
#print axioms HoleLimits.erase_le
#print axioms HoleLimits.LossTable.line
#print axioms HoleLimits.LossTable.jensen
#print axioms HoleLimits.ex_axis
#print axioms HoleLimits.ex_angle
#print axioms HoleLimits.pt_pi
#print axioms HoleLimits.cost_le
#print axioms HoleLimits.meas_Er
#print axioms HoleLimits.proper
#print axioms HoleLimits.mean_le
#print axioms HoleLimits.of_mean
#print axioms HoleLimits.part1
#print axioms HoleLimits.table29
#print axioms HoleLimits.mean_29
#print axioms HoleLimits.through28
#print axioms HoleLimits.part3
#print axioms HoleLimits.angles_drop
#print axioms HoleLimits.part2
#print axioms HoleLimits.HolesSuffice.comp
#print axioms HoleLimits.proper_subsets
#print axioms HoleLimits.weight_three
#print axioms HoleLimits.ks
#print axioms HoleLimits.ks_flat
#print axioms HoleLimits.restore
#print axioms HoleLimits.table_consistent
#print axioms HoleLimits.axes
#print axioms HoleLimits.no_hole_needed
#print axioms HoleLimits.one_conflict_needed
end

section
#print axioms LooseFull.rank_order
#print axioms LooseFull.prof_coe
#print axioms LooseFull.prof_mem
#print axioms LooseFull.prof_count
#print axioms LooseFull.exists_max
#print axioms LooseFull.three_loose
#print axioms LooseFull.five_or_ten
#print axioms LooseFull.two_full
#print axioms LooseFull.full_edge
#print axioms LooseFull.one_normal
#print axioms LooseFull.base_adj
#print axioms LooseFull.base_card
#print axioms LooseFull.mem_of_two
#print axioms LooseFull.base_eq
#print axioms LooseFull.mul_eq
#print axioms LooseFull.other
#print axioms LooseFull.degree_eq
#print axioms LooseFull.sum_mul
#print axioms LooseFull.bg_triangle
#print axioms LooseFull.bg_square
#print axioms LooseFull.Flat.thin
#print axioms LooseFull.Flat.ten
#print axioms LooseFull.Flat.degree
#print axioms LooseFull.Flat.le_three
#print axioms LooseFull.Flat.card_bas
#print axioms LooseFull.Flat.sum_degree
#print axioms LooseFull.Flat.full_iff
#print axioms LooseFull.Flat.loose_iff
#print axioms LooseFull.Flat.numLoose
#print axioms LooseFull.Flat.critical
#print axioms LooseFull.private_extra
#print axioms LooseFull.one_pair
#print axioms LooseFull.avoid_of
#print axioms LooseFull.sides_ge
#print axioms LooseFull.sum_kk
#print axioms LooseFull.final_bound
#print axioms LooseFull.five_sides
#print axioms LooseFull.atMostTwoLoose
#print axioms LooseFull.cycle_shape
#print axioms LooseFull.bg_of_not_disjoint
#print axioms LooseFull.noFullMeetsTwo
#print axioms LooseFull.fullDisjoint
#print axioms LooseFull.maximum_is_not_enough
#print axioms LooseFull.degree_any
#print axioms LooseFull.cycles_occur
#print axioms LooseFull.three_needed
end

section
#print axioms NineOffAny.critical
#print axioms NineOffAny.frame_inner
#print axioms NineOffAny.axis_ne
#print axioms NineOffAny.axes_apart
#print axioms NineOffAny.fin_three
#print axioms NineOffAny.extra_of_absent
#print axioms NineOffAny.critical_frame
#print axioms NineOffAny.avoid_sub
#print axioms NineOffAny.frameBound
#print axioms NineOffAny.pairBound
#print axioms NineOffAny.threefold
#print axioms NineOffAny.absent_needed
end

section
#print axioms SamePairTwice.Pa.basic
#print axioms SamePairTwice.Pa.swap
#print axioms SamePairTwice.Pa.be
#print axioms SamePairTwice.Pa.bd
#print axioms SamePairTwice.Pa.cd
#print axioms SamePairTwice.inF'
#print axioms SamePairTwice.Pa.bae
#print axioms SamePairTwice.Pa.cd_opp
#print axioms SamePairTwice.pq_le
#print axioms SamePairTwice.Pa.op
#print axioms SamePairTwice.Op.lam
#print axioms SamePairTwice.Pa.ebc
#print axioms SamePairTwice.flip
#print axioms SamePairTwice.mono
#print axioms SamePairTwice.mono'
#print axioms SamePairTwice.Op.bounds
#print axioms SamePairTwice.Pa.dae
#print axioms SamePairTwice.Pa.minus
#print axioms SamePairTwice.Pa.plus
#print axioms SamePairTwice.Pa.mixed
#print axioms SamePairTwice.Pa.false
#print axioms SamePairTwice.type_fifteen
end

section
#print axioms ExternalSeven.even_of_pairs
#print axioms ExternalSeven.parity
#print axioms ExternalSeven.bas
#print axioms ExternalSeven.axes_group
#print axioms ExternalSeven.group_le_two
#print axioms ExternalSeven.counts
#print axioms ExternalSeven.four_lone
#print axioms ExternalSeven.mem_hors
#print axioms ExternalSeven.Six.card_sds
#print axioms ExternalSeven.Six.act_or
#print axioms ExternalSeven.Six.one_hor
#print axioms ExternalSeven.Six.one_side
#print axioms ExternalSeven.Six.card_opts
#print axioms ExternalSeven.anc_act
#print axioms ExternalSeven.Six.rays
#print axioms ExternalSeven.Six.total
#print axioms ExternalSeven.mate_eq
#print axioms ExternalSeven.mate_mates
#print axioms ExternalSeven.mate_mate
#print axioms ExternalSeven.Six.pairs
#print axioms ExternalSeven.Six.around_le
#print axioms ExternalSeven.Six.fibres
#print axioms ExternalSeven.Six.two
#print axioms ExternalSeven.Six.le_around
#print axioms ExternalSeven.gg_le
#print axioms ExternalSeven.gg_act
#print axioms ExternalSeven.Six.le_two
#print axioms ExternalSeven.Six.pay
#print axioms ExternalSeven.Six.ledger
#print axioms ExternalSeven.repeated
#print axioms ExternalSeven.allDifferent
#print axioms ExternalSeven.no_partial
#print axioms ExternalSeven.rest_ks
#print axioms ExternalSeven.noThin
#print axioms ExternalSeven.thin_le
#print axioms ExternalSeven.sixteen_more
#print axioms ExternalSeven.atFifteen
#print axioms ExternalSeven.sevenUntouched
#print axioms ExternalSeven.allBases_eq
#print axioms ExternalSeven.sum_degree_le
#print axioms ExternalSeven.Six.two_of
#print axioms ExternalSeven.Six.doubles_le
#print axioms ExternalSeven.not_bare
#print axioms ExternalSeven.Six.side_or
#print axioms ExternalSeven.mem_near
#print axioms ExternalSeven.near_sum
#print axioms ExternalSeven.near_card_le
#print axioms ExternalSeven.Six.not_lone
#print axioms ExternalSeven.Six.sum_mate
#print axioms ExternalSeven.mem_paired
#print axioms ExternalSeven.mem_lonely
#print axioms ExternalSeven.Six.thin_of
#print axioms ExternalSeven.tight
#print axioms ExternalSeven.tightFifteen
#print axioms ExternalSeven.cnt_four
#print axioms ExternalSeven.opposite_pairs_odd
end

section
#print axioms ExternalFifteen.polar
#print axioms ExternalFifteen.cmp_lt
#print axioms ExternalFifteen.cmp_gt
#print axioms ExternalFifteen.read
#print axioms ExternalFifteen.path_rule
#print axioms ExternalFifteen.up_inner
#print axioms ExternalFifteen.up_orth
#print axioms ExternalFifteen.orth_of_up
#print axioms ExternalFifteen.up_pos
#print axioms ExternalFifteen.up_a
#print axioms ExternalFifteen.plane_ne
#print axioms ExternalFifteen.area_ne
#print axioms ExternalFifteen.path_sign
#print axioms ExternalFifteen.lab_hor
#print axioms ExternalFifteen.lab_act
#print axioms ExternalFifteen.lab_alone
#print axioms ExternalFifteen.mate_of_orth
#print axioms ExternalFifteen.lab_eq_hor
#print axioms ExternalFifteen.mates_of_lab
#print axioms ExternalFifteen.lab_hh
#print axioms ExternalFifteen.lab_ha
#print axioms ExternalFifteen.lab_aa
#print axioms ExternalFifteen.lab_group
#print axioms ExternalFifteen.rank_lt
#print axioms ExternalFifteen.rank_eq
#print axioms ExternalFifteen.eq_of_rank
#print axioms ExternalFifteen.angle_lab
#print axioms ExternalFifteen.exists_rank
#print axioms ExternalFifteen.axes_first
#print axioms ExternalFifteen.angle_nonneg
#print axioms ExternalFifteen.state_moved
#print axioms ExternalFifteen.state_ok
#print axioms ExternalFifteen.crossing
#print axioms ExternalFifteen.planar_dot
#print axioms ExternalFifteen.reading
#print axioms ExternalFifteen.alone_lone
#print axioms ExternalFifteen.two_not_lone
#print axioms ExternalFifteen.rays_eq
#print axioms ExternalFifteen.opt_iff
#print axioms ExternalFifteen.ledger_eq
#print axioms ExternalFifteen.near_gg
#print axioms ExternalFifteen.one_le_near
#print axioms ExternalFifteen.near_shape
#print axioms ExternalFifteen.got_le
#print axioms ExternalFifteen.lonely_normal
#print axioms ExternalFifteen.pair_ones
#print axioms ExternalFifteen.Pair.symm
#print axioms ExternalFifteen.table
#print axioms ExternalFifteen.labels_P
#print axioms ExternalFifteen.count
#print axioms ExternalFifteen.not_hor
#print axioms ExternalFifteen.apart_one
#print axioms ExternalFifteen.apart_two
#print axioms ExternalFifteen.apart_three
#print axioms ExternalFifteen.three_labels
#print axioms ExternalFifteen.two_mul_le
#print axioms ExternalFifteen.at_most_four
#print axioms ExternalFifteen.reduction
#print axioms ExternalFifteen.fifteenBases
#print axioms ExternalFifteen.path_example
#print axioms ExternalFifteen.order_matters
end

section
#print axioms IndividualDescents.not_flat_self
#print axioms IndividualDescents.height_pos
#print axioms IndividualDescents.foot
#print axioms IndividualDescents.base_orth
#print axioms IndividualDescents.Family.v_notMem
#print axioms IndividualDescents.Family.good
#print axioms IndividualDescents.Family.flat_uniq
#print axioms IndividualDescents.mem_untouched
#print axioms IndividualDescents.mem_sides
#print axioms IndividualDescents.mem_anchors
#print axioms IndividualDescents.anchor_active
#print axioms IndividualDescents.height_lt
#print axioms IndividualDescents.Family.trio
#print axioms IndividualDescents.Family.exists_side
#print axioms IndividualDescents.quarter
#print axioms IndividualDescents.dir_or
#print axioms IndividualDescents.aligned_half
#print axioms IndividualDescents.aligned_of_dir
#print axioms IndividualDescents.ovl_zero
#print axioms IndividualDescents.Flanks.ovt
#print axioms IndividualDescents.Flanks.ov
#print axioms IndividualDescents.Flanks.isTable
#print axioms IndividualDescents.Flanks.row
#print axioms IndividualDescents.Flanks.isSided
#print axioms IndividualDescents.A1_flat
#print axioms IndividualDescents.w0_le
#print axioms IndividualDescents.A0_sub
#print axioms IndividualDescents.null_arcs
#print axioms IndividualDescents.null_gap
#print axioms IndividualDescents.Mends.trio
#print axioms IndividualDescents.Mends.side
#print axioms IndividualDescents.Mends.notMem
#print axioms IndividualDescents.Mends.colour
#print axioms IndividualDescents.cover
#print axioms IndividualDescents.null_union
#print axioms IndividualDescents.null_biUnion
#print axioms IndividualDescents.null_if
#print axioms IndividualDescents.miss_meas
#print axioms IndividualDescents.row_bound
#print axioms IndividualDescents.drop_nonneg
#print axioms IndividualDescents.le_drop
#print axioms IndividualDescents.drop_le
#print axioms IndividualDescents.height_le
#print axioms IndividualDescents.add_drop_le
#print axioms IndividualDescents.bad_row
#print axioms IndividualDescents.Flanks.side_cost
#print axioms IndividualDescents.Flanks.bad_cost
#print axioms IndividualDescents.delta_nonneg
#print axioms IndividualDescents.delta_zero
#print axioms IndividualDescents.bad_pair
#print axioms IndividualDescents.cost_zero
#print axioms IndividualDescents.sum_bound
#print axioms IndividualDescents.mem_descending
#print axioms IndividualDescents.exists_mends
#print axioms IndividualDescents.repairBound
#print axioms IndividualDescents.sumBound
#print axioms IndividualDescents.cost_le
#print axioms IndividualDescents.cost_le'
#print axioms IndividualDescents.sixResult
#print axioms IndividualDescents.sevenResult
#print axioms IndividualDescents.totalResult
#print axioms IndividualDescents.strong_degree
#print axioms IndividualDescents.degreeResult
#print axioms IndividualDescents.aligned_iff
#print axioms IndividualDescents.dir_ne
#print axioms IndividualDescents.example_side
#print axioms IndividualDescents.exampleResult
#print axioms IndividualDescents.mem_lift
#print axioms IndividualDescents.external
#print axioms IndividualDescents.untouched_lift
#print axioms IndividualDescents.ratios
#print axioms IndividualDescents.weak_table
#print axioms IndividualDescents.sides_only
end

section
#print axioms SecondReturn.Nin.ut
#print axioms SecondReturn.Nin.ab
#print axioms SecondReturn.Nin.be
#print axioms SecondReturn.Nin.ad
#print axioms SecondReturn.Nin.ce
#print axioms SecondReturn.inF'
#print axioms SecondReturn.Nin.bed
#print axioms SecondReturn.Nin.bec
#print axioms SecondReturn.Nin.bac
#print axioms SecondReturn.far_numbers
#print axioms SecondReturn.far_products
#print axioms SecondReturn.Nin.bce
#print axioms SecondReturn.nodup_three
#print axioms SecondReturn.words_two
#print axioms SecondReturn.three_blockers
#print axioms SecondReturn.Nin.abc
#print axioms SecondReturn.basics
#print axioms SecondReturn.f_le_g
#print axioms SecondReturn.Nin.near_pos
#print axioms SecondReturn.Nin.near_neg
#print axioms SecondReturn.Nin.far_neg
#print axioms SecondReturn.Nin.be_pos
#print axioms SecondReturn.large_square
#print axioms SecondReturn.Nin.bed_far
#print axioms SecondReturn.Nin.ce_pos
#print axioms SecondReturn.Nin.far_pos
#print axioms SecondReturn.Nin.cross
#print axioms SecondReturn.Nin.mirror
#print axioms SecondReturn.Nin.left
#print axioms SecondReturn.Nin.right
#print axioms SecondReturn.Nin.false
#print axioms SecondReturn.type_nine
end

section
#print axioms SeventyFive.Inv.even
#print axioms SeventyFive.Inv.card_le
#print axioms SeventyFive.Inv.card_eq
#print axioms SeventyFive.changes
#print axioms SeventyFive.linear_sign
#print axioms SeventyFive.same_pos
#print axioms SeventyFive.opp_neg
#print axioms SeventyFive.sep
#print axioms SeventyFive.mem_darts
#print axioms SeventyFive.oth_spec
#print axioms SeventyFive.sig_inv
#print axioms SeventyFive.tau_inv
#print axioms SeventyFive.connected
#print axioms SeventyFive.card_darts
#print axioms SeventyFive.cn_flip
#print axioms SeventyFive.oe_sig
#print axioms SeventyFive.end_of
#print axioms SeventyFive.tri_side
#print axioms SeventyFive.mem_darts_of
#print axioms SeventyFive.exists_dart
#print axioms SeventyFive.yy_change
#print axioms SeventyFive.rq_ends
#print axioms SeventyFive.heavy_vertex
#print axioms SeventyFive.Opp.symm
#print axioms SeventyFive.Opp.uniq
#print axioms SeventyFive.exists_opp
#print axioms SeventyFive.In.start
#print axioms SeventyFive.In.step
#print axioms SeventyFive.In.not_tri
#print axioms SeventyFive.Mk.out
#print axioms SeventyFive.mark_one
#print axioms SeventyFive.mark_two
#print axioms SeventyFive.mark_three
#print axioms SeventyFive.mk_both
#print axioms SeventyFive.sum_side
#print axioms SeventyFive.sum_point
#print axioms SeventyFive.exists_pays
#print axioms SeventyFive.four_quads
#print axioms SeventyFive.corners
#print axioms SeventyFive.N_if
#print axioms SeventyFive.yy_iff
#print axioms SeventyFive.rq_end
#print axioms SeventyFive.oo_edge
#print axioms SeventyFive.four_sectors
#print axioms SeventyFive.darts_od
#print axioms SeventyFive.ordinary_vertex
#print axioms SeventyFive.exchange
#print axioms SeventyFive.sum_swap
#print axioms SeventyFive.payments
#print axioms SeventyFive.strips_bound
#print axioms SeventyFive.others
#print axioms SeventyFive.arrangement
#print axioms SeventyFive.six
#print axioms SeventyFive.wt_nonneg
#print axioms SeventyFive.weightedBound
#print axioms SeventyFive.bound_pos
#print axioms SeventyFive.bound
#print axioms SeventyFive.table
#print axioms SeventyFive.cube_weighted
#print axioms SeventyFive.parallel_needed
end

section
#print axioms IndependentHoles.Cf.symm
#print axioms IndependentHoles.pick_of
#print axioms IndependentHoles.star
#print axioms IndependentHoles.eight
#print axioms IndependentHoles.pick_or_bridge
#print axioms IndependentHoles.mem_Cs
#print axioms IndependentHoles.mem_ba
#print axioms IndependentHoles.ba_disj
#print axioms IndependentHoles.ind3_of_pick
#print axioms IndependentHoles.ind3_or_bridge
#print axioms IndependentHoles.Bridge.symm
#print axioms IndependentHoles.Bridge.ne
#print axioms IndependentHoles.Bridge.all
#print axioms IndependentHoles.few_labels
#print axioms IndependentHoles.relabel
#print axioms IndependentHoles.half0
#print axioms IndependentHoles.half1
#print axioms IndependentHoles.half
#print axioms IndependentHoles.same_index
#print axioms IndependentHoles.normal_first
#print axioms IndependentHoles.not_both
#print axioms IndependentHoles.top_iff
#print axioms IndependentHoles.Top.uniq
#print axioms IndependentHoles.dot
#print axioms IndependentHoles.no_mono
#print axioms IndependentHoles.one_small
#print axioms IndependentHoles.bridge_labels
#print axioms IndependentHoles.tau_rho
#print axioms IndependentHoles.tau_le
#print axioms IndependentHoles.sum_tau
#print axioms IndependentHoles.two_r_le
#print axioms IndependentHoles.sum_rho
#print axioms IndependentHoles.brs_le
#print axioms IndependentHoles.column
#print axioms IndependentHoles.column0
#print axioms IndependentHoles.brs_bound
#print axioms IndependentHoles.meas_ab
#print axioms IndependentHoles.meas_top
#print axioms IndependentHoles.meas_same
#print axioms IndependentHoles.meas_gp
#print axioms IndependentHoles.sum_ind
#print axioms IndependentHoles.pick_frame
#print axioms IndependentHoles.ae_fine
#print axioms IndependentHoles.lb_top
#print axioms IndependentHoles.same_iff
#print axioms IndependentHoles.Same.symm
#print axioms IndependentHoles.uniq
#print axioms IndependentHoles.nice
#print axioms IndependentHoles.threeHoles
#print axioms IndependentHoles.ev_iff
#print axioms IndependentHoles.out_adj
#print axioms IndependentHoles.cs_eq
#print axioms IndependentHoles.sum_ev
#print axioms IndependentHoles.meas_fl
#print axioms IndependentHoles.fl_le
#print axioms IndependentHoles.flagged
#print axioms IndependentHoles.through77
#print axioms IndependentHoles.angles_30
#print axioms IndependentHoles.through30
#print axioms IndependentHoles.bv_le
#print axioms IndependentHoles.bridges_31
#print axioms IndependentHoles.through31
#print axioms IndependentHoles.fourLabels
#print axioms IndependentHoles.holes_of_hit
#print axioms IndependentHoles.ends
#print axioms IndependentHoles.matching
#print axioms IndependentHoles.many_matchings
#print axioms IndependentHoles.keep
#print axioms IndependentHoles.forced_equal
#print axioms IndependentHoles.three_31
#print axioms IndependentHoles.exception
#print axioms IndependentHoles.numbers
end

section
#print axioms GapIntegrals.ofIso_apply
#print axioms GapIntegrals.iso_apply
#print axioms GapIntegrals.det_iso
#print axioms GapIntegrals.mv_mul
#print axioms GapIntegrals.meas_mv
#print axioms GapIntegrals.meas_mv_left
#print axioms GapIntegrals.meas_mv_right
#print axioms GapIntegrals.on_mv
#print axioms GapIntegrals.ex_mv
#print axioms GapIntegrals.nu_right
#print axioms GapIntegrals.haar_eq
#print axioms GapIntegrals.tu_on
#print axioms GapIntegrals.mv_tu
#print axioms GapIntegrals.meas_tu
#print axioms GapIntegrals.spin
#print axioms GapIntegrals.third_axis
#print axioms GapIntegrals.near_add
#print axioms GapIntegrals.meas_near
#print axioms GapIntegrals.window
#print axioms GapIntegrals.L_nonneg
#print axioms GapIntegrals.overlap
#print axioms GapIntegrals.two_arcs
#print axioms GapIntegrals.one_arc
#print axioms GapIntegrals.near_of
#print axioms GapIntegrals.M_bounds
#print axioms GapIntegrals.near_M
#print axioms GapIntegrals.near_U
#print axioms GapIntegrals.centres
#print axioms GapIntegrals.ax_null
#print axioms GapIntegrals.polar
#print axioms GapIntegrals.near_shift
#print axioms GapIntegrals.ab_unit
#print axioms GapIntegrals.tu_two
#print axioms GapIntegrals.top_near
#print axioms GapIntegrals.gp_near
#print axioms GapIntegrals.centres'
#print axioms GapIntegrals.null_add
#print axioms GapIntegrals.gamma_bounds
#print axioms GapIntegrals.spin_both
#print axioms GapIntegrals.spin_one
#print axioms GapIntegrals.third
#print axioms GapIntegrals.spin_flag
#print axioms GapIntegrals.meas_cy
#print axioms GapIntegrals.slice
#print axioms GapIntegrals.shift
#print axioms GapIntegrals.reflect
#print axioms GapIntegrals.split
#print axioms GapIntegrals.fold
#print axioms GapIntegrals.sphere
#print axioms GapIntegrals.meas_A
#print axioms GapIntegrals.meas_M
#print axioms GapIntegrals.meas_U
#print axioms GapIntegrals.meas_L
#print axioms GapIntegrals.meas_H
#print axioms GapIntegrals.L_le
#print axioms GapIntegrals.H_nonneg
#print axioms GapIntegrals.H_le
#print axioms GapIntegrals.A_bounds
#print axioms GapIntegrals.meas_ha
#print axioms GapIntegrals.meas_hb
#print axioms GapIntegrals.to_real
#print axioms GapIntegrals.meas_F1
#print axioms GapIntegrals.meas_F3
#print axioms GapIntegrals.meas_F5
#print axioms GapIntegrals.root_pos
#print axioms GapIntegrals.half_range
#print axioms GapIntegrals.sin_gt
#print axioms GapIntegrals.sin_le
#print axioms GapIntegrals.int_F1
#print axioms GapIntegrals.int_F3
#print axioms GapIntegrals.int_F5
#print axioms GapIntegrals.meas_both
#print axioms GapIntegrals.top_neg
#print axioms GapIntegrals.gp_neg
#print axioms GapIntegrals.index_free
#print axioms GapIntegrals.triple
#print axioms GapIntegrals.bessel
#print axioms GapIntegrals.meas_cr
#print axioms GapIntegrals.add_cr
#print axioms GapIntegrals.both_le
#print axioms GapIntegrals.flag_le
#print axioms GapIntegrals.mean_cr
#print axioms GapIntegrals.ex_third
#print axioms GapIntegrals.top_unit
#print axioms GapIntegrals.P_range
#print axioms GapIntegrals.edge_bound
#print axioms GapIntegrals.edgeChance
#print axioms GapIntegrals.flag_bound
#print axioms GapIntegrals.flagChance
#print axioms GapIntegrals.through30
#print axioms GapIntegrals.through77
#print axioms GapIntegrals.through31
end

section
#print axioms BothInteriors.Ten.ut
#print axioms BothInteriors.Ten.mt
#print axioms BothInteriors.Ten.zg
#print axioms BothInteriors.Ten.mirror
#print axioms BothInteriors.Ten.swap
#print axioms BothInteriors.Ten.ab
#print axioms BothInteriors.Ten.be
#print axioms BothInteriors.Ten.ad
#print axioms BothInteriors.Ten.cd
#print axioms BothInteriors.square_root
#print axioms BothInteriors.Ten.cd_four
#print axioms BothInteriors.Ten.ce_four
#print axioms BothInteriors.Ten.both_neg
#print axioms BothInteriors.first_comparison
#print axioms BothInteriors.Ten.opposite_facts
#print axioms BothInteriors.Ten.ad_pos
#print axioms BothInteriors.Ten.ad_neg
#print axioms BothInteriors.Ten.obtuse
#print axioms BothInteriors.compare
#print axioms BothInteriors.compare_ratio
#print axioms BothInteriors.cauchy
#print axioms BothInteriors.Ten.cd_middle
#print axioms BothInteriors.Ten.cd_high
#print axioms BothInteriors.Ten.cd_low
#print axioms BothInteriors.Ten.dae
#print axioms BothInteriors.four
#print axioms BothInteriors.Ten.ad_short
#print axioms BothInteriors.Ten.middle
#print axioms BothInteriors.Ten.high
#print axioms BothInteriors.Ten.one_obtuse
#print axioms BothInteriors.no_crossing
#print axioms BothInteriors.no_crossed
#print axioms BothInteriors.Ten.adc
#print axioms BothInteriors.Ten.ade
#print axioms BothInteriors.flat_ce
#print axioms BothInteriors.flat_cd
#print axioms BothInteriors.Ten.turn
#print axioms BothInteriors.Ten.ad_three
#print axioms BothInteriors.Ten.ad_opposite
#print axioms BothInteriors.Ten.ad_negative
#print axioms BothInteriors.Ten.early
#print axioms BothInteriors.Ten.mixed
#print axioms BothInteriors.Ten.acute
#print axioms BothInteriors.Ten.false
#print axioms BothInteriors.type_ten
end

section
#print axioms BridgeIntegral.sg_sq
#print axioms BridgeIntegral.sg_abs
#print axioms BridgeIntegral.side_sum
#print axioms BridgeIntegral.side_nonneg
#print axioms BridgeIntegral.arc
#print axioms BridgeIntegral.Fst.scale
#print axioms BridgeIntegral.sgn_cases
#print axioms BridgeIntegral.sqm
#print axioms BridgeIntegral.sqn
#print axioms BridgeIntegral.abs_eq_of
#print axioms BridgeIntegral.sg_eqv
#print axioms BridgeIntegral.ex_sg
#print axioms BridgeIntegral.ex_sign
#print axioms BridgeIntegral.core
#print axioms BridgeIntegral.side_le
#print axioms BridgeIntegral.R_inv
#print axioms BridgeIntegral.small
#print axioms BridgeIntegral.local_sign
#print axioms BridgeIntegral.local_count
#print axioms BridgeIntegral.meas_Om
#print axioms BridgeIntegral.nu_on
#print axioms BridgeIntegral.nu_inv
#print axioms BridgeIntegral.co_inv
#print axioms BridgeIntegral.tangent
#print axioms BridgeIntegral.top_fst
#print axioms BridgeIntegral.meas_Br
#print axioms BridgeIntegral.top_perm
#print axioms BridgeIntegral.br_perm
#print axioms BridgeIntegral.br_om
#print axioms BridgeIntegral.fst_congr
#print axioms BridgeIntegral.ev_sign
#print axioms BridgeIntegral.om_sign
#print axioms BridgeIntegral.span2
#print axioms BridgeIntegral.reduce
#print axioms BridgeIntegral.window'
#print axioms BridgeIntegral.tan_sub
#print axioms BridgeIntegral.affine
#print axioms BridgeIntegral.slope
#print axioms BridgeIntegral.plane
#print axioms BridgeIntegral.meas_R
#print axioms BridgeIntegral.meas_lo
#print axioms BridgeIntegral.meas_up
#print axioms BridgeIntegral.meas_cnt
#print axioms BridgeIntegral.meas_Dom
#print axioms BridgeIntegral.cnt_bounds
#print axioms BridgeIntegral.R_sq
#print axioms BridgeIntegral.R_pos
#print axioms BridgeIntegral.meas_Ph
#print axioms BridgeIntegral.meas_FF
#print axioms BridgeIntegral.unit_co
#print axioms BridgeIntegral.cross
#print axioms BridgeIntegral.spin_sum
#print axioms BridgeIntegral.meas_W3
#print axioms BridgeIntegral.dens
#print axioms BridgeIntegral.mean_FF
#print axioms BridgeIntegral.i0_bounds
#print axioms BridgeIntegral.meas_i0
#print axioms BridgeIntegral.box_meas
#print axioms BridgeIntegral.to_real3
#print axioms BridgeIntegral.w_sub
#print axioms BridgeIntegral.enlarge
#print axioms BridgeIntegral.to_text
#print axioms BridgeIntegral.bridge_bound
#print axioms BridgeIntegral.bridgeChance
#print axioms BridgeIntegral.through31
end

section
#print axioms SameBlocker.Sb.basic
#print axioms SameBlocker.Sb.swap
#print axioms SameBlocker.Sb.bd
#print axioms SameBlocker.Sb.ad
#print axioms SameBlocker.Sb.uv
#print axioms SameBlocker.Sb.ad_nonneg
#print axioms SameBlocker.Sb.plus_low
#print axioms SameBlocker.Sb.minus_pos
#print axioms SameBlocker.Sb.minus_neg
#print axioms SameBlocker.Sb.minus
#print axioms SameBlocker.Sb.ce
#print axioms SameBlocker.certificate
#print axioms SameBlocker.Sb.opposite_mid
#print axioms SameBlocker.Sb.bcd
#print axioms SameBlocker.Sb.dae
#print axioms SameBlocker.Sb.opposite_low
#print axioms SameBlocker.Sb.false
#print axioms SameBlocker.type_sixteen
end

section
#print axioms OneTrigger.exists_perp
#print axioms OneTrigger.lift
#print axioms OneTrigger.null_balls
#print axioms OneTrigger.null_neg
#print axioms OneTrigger.twice
#print axioms OneTrigger.refl_arc
#print axioms OneTrigger.norm_half
#print axioms OneTrigger.refl_half
#print axioms OneTrigger.refl_mp
#print axioms OneTrigger.half_left
#print axioms OneTrigger.mem_An
#print axioms OneTrigger.exists_flank
#print axioms OneTrigger.cover1
#print axioms OneTrigger.A0_meas
#print axioms OneTrigger.half_cost
#print axioms OneTrigger.dropA_nonneg
#print axioms OneTrigger.dropA_le
#print axioms OneTrigger.le_dropA
#print axioms OneTrigger.good_row
#print axioms OneTrigger.row_bound1
#print axioms OneTrigger.oneBound
#print axioms OneTrigger.twoResult
#print axioms OneTrigger.triggerResult
#print axioms OneTrigger.pos_self
#print axioms OneTrigger.deltaA_le
end

section
#print axioms PathsAndCycle.no_three
#print axioms PathsAndCycle.Chain.le
#print axioms PathsAndCycle.exists_chain
#print axioms PathsAndCycle.Chain.adj
#print axioms PathsAndCycle.path_or_cycle
#print axioms PathsAndCycle.degree_iso
#print axioms PathsAndCycle.sum_path
#print axioms PathsAndCycle.sum_cycle
#print axioms PathsAndCycle.only
#print axioms PathsAndCycle.inj
#print axioms PathsAndCycle.full_mem
#print axioms PathsAndCycle.rest_degree
#print axioms PathsAndCycle.full_le
#print axioms PathsAndCycle.part_degree
#print axioms PathsAndCycle.sum_parts
#print axioms PathsAndCycle.parts
#print axioms PathsAndCycle.shape
#print axioms PathsAndCycle.max_111
#print axioms PathsAndCycle.flat_apart
#print axioms PathsAndCycle.fullHasPendant
#print axioms PathsAndCycle.threePathsOneCycle
#print axioms PathsAndCycle.loose_count
#print axioms PathsAndCycle.nine_shape
#print axioms PathsAndCycle.two_cycles
end

section
#print axioms DenseStarts.one_poly
#print axioms DenseStarts.Comp.three
#print axioms DenseStarts.Comp.few
#print axioms DenseStarts.Comp.seven
#print axioms DenseStarts.Comp.last
#print axioms DenseStarts.hand1
#print axioms DenseStarts.hand2
#print axioms DenseStarts.hand3
#print axioms DenseStarts.hand4
#print axioms DenseStarts.dense1
#print axioms DenseStarts.dense2
#print axioms DenseStarts.dense3
#print axioms DenseStarts.dense4
#print axioms DenseStarts.pairs_symm
#print axioms DenseStarts.pairs_union_left
#print axioms DenseStarts.pairs_union_right
#print axioms DenseStarts.pairs_union
#print axioms DenseStarts.common_le
#print axioms DenseStarts.mem_touch
#print axioms DenseStarts.pairs_touch
#print axioms DenseStarts.comp_numbers
#print axioms DenseStarts.dg_split
#print axioms DenseStarts.dg_mono
#print axioms DenseStarts.dg_pos
#print axioms DenseStarts.dg_le_one
#print axioms DenseStarts.two_mem
#print axioms DenseStarts.far_bd
#print axioms DenseStarts.mem_far
#print axioms DenseStarts.mem_bd
#print axioms DenseStarts.not_both
#print axioms DenseStarts.cut
#print axioms DenseStarts.total
#print axioms DenseStarts.closed_le
#print axioms DenseStarts.mem_co
#print axioms DenseStarts.co_eq
#print axioms DenseStarts.comp_sub
#print axioms DenseStarts.comp_of
#print axioms DenseStarts.comp_nonempty
#print axioms DenseStarts.comp_eq
#print axioms DenseStarts.comp_nb
#print axioms DenseStarts.comp_disj
#print axioms DenseStarts.sum_comps
#print axioms DenseStarts.comp_fill
#print axioms DenseStarts.sub_cl
#print axioms DenseStarts.self_cl
#print axioms DenseStarts.cl_sub
#print axioms DenseStarts.touch_fill
#print axioms DenseStarts.no_far
#print axioms DenseStarts.touched
#print axioms DenseStarts.block
#print axioms DenseStarts.hits_card
#print axioms DenseStarts.hits_bd
#print axioms DenseStarts.hits_new
#print axioms DenseStarts.hits_le
#print axioms DenseStarts.comp_dg
#print axioms DenseStarts.pairs_bd
#print axioms DenseStarts.pairs_far
#print axioms DenseStarts.bd_card
#print axioms DenseStarts.sizes
#print axioms DenseStarts.all_pairs
#print axioms DenseStarts.few_far
#print axioms DenseStarts.delete
#print axioms DenseStarts.sum_bound
#print axioms DenseStarts.some_far
#print axioms DenseStarts.Rays.square
#print axioms DenseStarts.sub_rays
#print axioms DenseStarts.sub_deg
#print axioms DenseStarts.sub_angles
#print axioms DenseStarts.wt_ge
#print axioms DenseStarts.formula
#print axioms DenseStarts.hand_bound
#print axioms DenseStarts.dense_bound
#print axioms DenseStarts.dense
#print axioms DenseStarts.start
#print axioms DenseStarts.row
#print axioms DenseStarts.handRows
#print axioms DenseStarts.denseRows
#print axioms DenseStarts.critical_of
#print axioms DenseStarts.rich_of
#print axioms DenseStarts.rays_of
#print axioms DenseStarts.three_of
#print axioms DenseStarts.interior_iff
#print axioms DenseStarts.dense_ks
#print axioms DenseStarts.fills_of
#print axioms DenseStarts.cl_insert_cl
#print axioms DenseStarts.last_interior
#print axioms DenseStarts.anyEndBase
#print axioms DenseStarts.path_exists
#print axioms DenseStarts.twoMoreRays
#print axioms DenseStarts.more
#print axioms DenseStarts.fills_more
#print axioms DenseStarts.last_any
#print axioms DenseStarts.base_cl
#print axioms DenseStarts.threeMoreRays
#print axioms DenseStarts.twoFromEvery
#print axioms DenseStarts.base_alone
#print axioms DenseStarts.thresholds
end

section
#print axioms RepeatedInterior.ne_of_sq
#print axioms RepeatedInterior.Re.mirror
#print axioms RepeatedInterior.Re.ad
#print axioms RepeatedInterior.Re.bd
#print axioms RepeatedInterior.Re.ce
#print axioms RepeatedInterior.Re.cd
#print axioms RepeatedInterior.Re.dae
#print axioms RepeatedInterior.Re.cda
#print axioms RepeatedInterior.Re.dac
#print axioms RepeatedInterior.facts
#print axioms RepeatedInterior.Re.ce_pos
#print axioms RepeatedInterior.Re.neg
#print axioms RepeatedInterior.Re.pos
#print axioms RepeatedInterior.Re.middle
#print axioms RepeatedInterior.bound
#print axioms RepeatedInterior.Re.low
#print axioms RepeatedInterior.type_thirteen
end

section
#print axioms ExternalFourteen.group_iff
#print axioms ExternalFourteen.group_of_mem
#print axioms ExternalFourteen.sum_groups
#print axioms ExternalFourteen.one_label
#print axioms ExternalFourteen.two_labels
#print axioms ExternalFourteen.cost_one
#print axioms ExternalFourteen.cost_two
#print axioms ExternalFourteen.row_sums
#print axioms ExternalFourteen.shape_card
#print axioms ExternalFourteen.shape_weight
#print axioms ExternalFourteen.shape_extra
#print axioms ExternalFourteen.shape_option
#print axioms ExternalFourteen.shape_zero
#print axioms ExternalFourteen.shape_sc
#print axioms ExternalFourteen.typeU_shape
#print axioms ExternalFourteen.exists_row
#print axioms ExternalFourteen.alone_at
#print axioms ExternalFourteen.got_eq
#print axioms ExternalFourteen.extras_sum
#print axioms ExternalFourteen.cost_count
#print axioms ExternalFourteen.options_sum
#print axioms ExternalFourteen.ancs_card
#print axioms ExternalFourteen.order_count
#print axioms ExternalFourteen.sides_sum
#print axioms ExternalFourteen.one_le_rr
#print axioms ExternalFourteen.two_le_rr
#print axioms ExternalFourteen.at_most_four
#print axioms ExternalFourteen.three_labels
#print axioms ExternalFourteen.row_nonempty
#print axioms ExternalFourteen.row_u
#print axioms ExternalFourteen.tabled
#print axioms ExternalFourteen.start_anchor
#print axioms ExternalFourteen.start_two
#print axioms ExternalFourteen.start_even
#print axioms ExternalFourteen.miss_unique
#print axioms ExternalFourteen.others_miss
#print axioms ExternalFourteen.exists_sweep
#print axioms ExternalFourteen.state_zero
#print axioms ExternalFourteen.state_rev
#print axioms ExternalFourteen.rev_eq
#print axioms ExternalFourteen.cmp_rev
#print axioms ExternalFourteen.cmp_pos
#print axioms ExternalFourteen.cmp_neg
#print axioms ExternalFourteen.cmp_zero
#print axioms ExternalFourteen.cmp_swap
#print axioms ExternalFourteen.signs_rev
#print axioms ExternalFourteen.reverse
#print axioms ExternalFourteen.exists_even
#print axioms ExternalFourteen.exists_start
#print axioms ExternalFourteen.reduction
#print axioms ExternalFourteen.not_six29
#print axioms ExternalFourteen.not_six30
#print axioms ExternalFourteen.throughTwentyNine
#print axioms ExternalFourteen.fourteenBases
#print axioms ExternalFourteen.one_horizontal
#print axioms ExternalFourteen.planeMeets
#print axioms ExternalFourteen.normalPresent
#print axioms ExternalFourteen.cost_formula
#print axioms ExternalFourteen.excess_formula
#print axioms ExternalFourteen.rows_differ
#print axioms ExternalFourteen.order_control
#print axioms ExternalFourteen.flip_control
#print axioms ExternalFourteen.flip_first
end

section
#print axioms ConicBlockers.Rel.symm
#print axioms ConicBlockers.Tri.symm
#print axioms ConicBlockers.Co.swap01
#print axioms ConicBlockers.Co.swap12
#print axioms ConicBlockers.Co.mirror
#print axioms ConicBlockers.Co.exch
#print axioms ConicBlockers.Co.drop
#print axioms ConicBlockers.Co.three
#print axioms ConicBlockers.gap_const
#print axioms ConicBlockers.gap_linear
#print axioms ConicBlockers.Rg.facts
#print axioms ConicBlockers.Rg.F
#print axioms ConicBlockers.Rg.H
#print axioms ConicBlockers.Rg.I
#print axioms ConicBlockers.Rg.J
#print axioms ConicBlockers.Co.low
#print axioms ConicBlockers.Co.low'
#print axioms ConicBlockers.core
#print axioms ConicBlockers.Co.reduce
#print axioms ConicBlockers.Co.rest
#print axioms ConicBlockers.Co.top
#print axioms ConicBlockers.Co.same_sign
#print axioms ConicBlockers.Co.all_pos
#print axioms ConicBlockers.Co.one_neg
#print axioms ConicBlockers.Co.false
#print axioms ConicBlockers.plane
#print axioms ConicBlockers.type_eighteen
end

section
#print axioms ActivatedGaps.exists_dir_pole'
#print axioms ActivatedGaps.exists_dirs'
#print axioms ActivatedGaps.near_meas
#print axioms ActivatedGaps.pt_half
#print axioms ActivatedGaps.trio_opp
#print axioms ActivatedGaps.near_iff
#print axioms ActivatedGaps.cgap_meas
#print axioms ActivatedGaps.cgap_coords
#print axioms ActivatedGaps.cgap_le
#print axioms ActivatedGaps.free_sum
#print axioms ActivatedGaps.free_clip
#print axioms ActivatedGaps.free_blocked'
#print axioms ActivatedGaps.osymm
#print axioms ActivatedGaps.mem_sds
#print axioms ActivatedGaps.mem_wings
#print axioms ActivatedGaps.mem_counted
#print axioms ActivatedGaps.Fam.good
#print axioms ActivatedGaps.flat_mate
#print axioms ActivatedGaps.two_flats
#print axioms ActivatedGaps.v_mem_of_two
#print axioms ActivatedGaps.flat_uniq
#print axioms ActivatedGaps.Fam.exists_side
#print axioms ActivatedGaps.mtrio
#print axioms ActivatedGaps.mside
#print axioms ActivatedGaps.side_eq
#print axioms ActivatedGaps.mnotMem
#print axioms ActivatedGaps.mcolour
#print axioms ActivatedGaps.minj
#print axioms ActivatedGaps.small_forest
#print axioms ActivatedGaps.close_or
#print axioms ActivatedGaps.exists_active
#print axioms ActivatedGaps.anchor_ne
#print axioms ActivatedGaps.near_of
#print axioms ActivatedGaps.cover
#print axioms ActivatedGaps.cmiss_sub
#print axioms ActivatedGaps.row_bound
#print axioms ActivatedGaps.bad_label
#print axioms ActivatedGaps.le_top
#print axioms ActivatedGaps.two_intervals
#print axioms ActivatedGaps.both_row
#print axioms ActivatedGaps.Rows.pair_cost
#print axioms ActivatedGaps.Rows.cmiss_cost
#print axioms ActivatedGaps.Rows.cost_nonneg
#print axioms ActivatedGaps.Rows.slope_nonneg
#print axioms ActivatedGaps.Rows.label_cost
#print axioms ActivatedGaps.Rows.bad_cost
#print axioms ActivatedGaps.Rows.joint_cost
#print axioms ActivatedGaps.Rows.untouched_cost
#print axioms ActivatedGaps.Rows.sum_bound
#print axioms ActivatedGaps.exists_mends
#print axioms ActivatedGaps.counted_sub
#print axioms ActivatedGaps.mainBound
#print axioms ActivatedGaps.charge_le
#print axioms ActivatedGaps.countBound
#print axioms ActivatedGaps.no_wings
#print axioms ActivatedGaps.not_crowded
#print axioms ActivatedGaps.labelBound
#print axioms ActivatedGaps.count_numbers
#print axioms ActivatedGaps.strongs_le
#print axioms ActivatedGaps.sixResult
#print axioms ActivatedGaps.sixCases
#print axioms ActivatedGaps.strong_degree
#print axioms ActivatedGaps.degreeResult
#print axioms ActivatedGaps.fiveResult
#print axioms ActivatedGaps.sevenResult
#print axioms ActivatedGaps.counted_eq
#print axioms ActivatedGaps.plainResult
#print axioms ActivatedGaps.external
#print axioms ActivatedGaps.external_wings
#print axioms ActivatedGaps.sixExternal
#print axioms ActivatedGaps.ratios
#print axioms ActivatedGaps.hexagon
#print axioms ActivatedGaps.joint_example
#print axioms ActivatedGaps.at_four
end

section
#print axioms RestoredHoles.coo_smul
#print axioms RestoredHoles.coo_cont
#print axioms RestoredHoles.mx_cont
#print axioms RestoredHoles.meas_Evt
#print axioms RestoredHoles.Evt_map
#print axioms RestoredHoles.Evt_neg
#print axioms RestoredHoles.ax_orth
#print axioms RestoredHoles.chance_eq
#print axioms RestoredHoles.Conf.symm
#print axioms RestoredHoles.holes
#print axioms RestoredHoles.mean_restored
#print axioms RestoredHoles.res_of_Evt
#print axioms RestoredHoles.sign_excl
#print axioms RestoredHoles.Seq.mono
#print axioms RestoredHoles.Seq.mono'
#print axioms RestoredHoles.Seq.image
#print axioms RestoredHoles.Seq.inj
#print axioms RestoredHoles.Seq.inj'
#print axioms RestoredHoles.Seq.sum_nb
#print axioms RestoredHoles.Seq.erase
#print axioms RestoredHoles.pt_inner
#print axioms RestoredHoles.exists_seq
#print axioms RestoredHoles.sgb_not
#print axioms RestoredHoles.sgb_sq
#print axioms RestoredHoles.sgb_ne
#print axioms RestoredHoles.pt_add
#print axioms RestoredHoles.Seq.side_lt
#print axioms RestoredHoles.Seq.gap_pos
#print axioms RestoredHoles.Seq.far
#print axioms RestoredHoles.Seq.others
#print axioms RestoredHoles.axis_pt
#print axioms RestoredHoles.pair
#print axioms RestoredHoles.half_jensen
#print axioms RestoredHoles.half_le
#print axioms RestoredHoles.half_big
#print axioms RestoredHoles.half_four
#print axioms RestoredHoles.upper
#print axioms RestoredHoles.two_small
#print axioms RestoredHoles.three_small2
#print axioms RestoredHoles.three_small
#print axioms RestoredHoles.endTable_ge
#print axioms RestoredHoles.half_three
#print axioms RestoredHoles.ray
#print axioms RestoredHoles.earn_pair
#print axioms RestoredHoles.earn_exc
#print axioms RestoredHoles.arith
#print axioms RestoredHoles.count
#print axioms RestoredHoles.num_table
#print axioms RestoredHoles.num_le
#print axioms RestoredHoles.allowance
#print axioms RestoredHoles.ofReal_bound
#print axioms RestoredHoles.sixtyNine
#print axioms RestoredHoles.obstruction
#print axioms RestoredHoles.ks_thirty
#print axioms RestoredHoles.slots
#print axioms RestoredHoles.tight
#print axioms RestoredHoles.allowance_values
#print axioms RestoredHoles.opposite
end

section
#print axioms CycleOfBlockers.ne_of_sq
#print axioms CycleOfBlockers.Cy.mirror
#print axioms CycleOfBlockers.Cy.ad
#print axioms CycleOfBlockers.Cy.bd
#print axioms CycleOfBlockers.Cy.ce
#print axioms CycleOfBlockers.Cy.abc
#print axioms CycleOfBlockers.dac
#print axioms CycleOfBlockers.qlt
#print axioms CycleOfBlockers.qq
#print axioms CycleOfBlockers.nums
#print axioms CycleOfBlockers.Cy.inner
#print axioms CycleOfBlockers.Cy.low
#print axioms CycleOfBlockers.cost
#print axioms CycleOfBlockers.axisC
#print axioms CycleOfBlockers.Cy.adPos
#print axioms CycleOfBlockers.Cy.inner'
#print axioms CycleOfBlockers.Cy.back
#print axioms CycleOfBlockers.Cy.front
#print axioms CycleOfBlockers.Mid.facts
#print axioms CycleOfBlockers.Cy.abcMid
#print axioms CycleOfBlockers.Cy.abcNear
#print axioms CycleOfBlockers.Cy.adMid
#print axioms CycleOfBlockers.Cy.bdMid
#print axioms CycleOfBlockers.Mid.axis
#print axioms CycleOfBlockers.Cy.ceNeg
#print axioms CycleOfBlockers.Cy.ceFar
#print axioms CycleOfBlockers.Cy.far
#print axioms CycleOfBlockers.Cy.middle
#print axioms CycleOfBlockers.type_twelve
end

section
#print axioms EightOffFrame.rays
#print axioms EightOffFrame.seven_avoid
#print axioms EightOffFrame.nine
#print axioms EightOffFrame.axes_base
#print axioms EightOffFrame.axes_extra
#print axioms EightOffFrame.touched
#print axioms EightOffFrame.untouched_add
#print axioms EightOffFrame.mate_of_tight
#print axioms EightOffFrame.sides_of
#print axioms EightOffFrame.side_absent
#print axioms EightOffFrame.part_mem
#print axioms EightOffFrame.part_card
#print axioms EightOffFrame.part_one
#print axioms EightOffFrame.forced
#print axioms EightOffFrame.side_exists
#print axioms EightOffFrame.off_base
#print axioms EightOffFrame.off_pair
#print axioms EightOffFrame.at_most_three
#print axioms EightOffFrame.sum_three
#print axioms EightOffFrame.table_twelve
#print axioms EightOffFrame.table_thirteen
#print axioms EightOffFrame.table_fourteen
#print axioms EightOffFrame.eight_base
#print axioms EightOffFrame.eight_pair
#print axioms EightOffFrame.axis_adj
#print axioms EightOffFrame.eight_critical
#print axioms EightOffFrame.mem_avoid
#print axioms EightOffFrame.avoid_part_le
#print axioms EightOffFrame.eightOff
#print axioms EightOffFrame.squares
#print axioms EightOffFrame.pair_bound
#print axioms EightOffFrame.Examples.order_needed
#print axioms EightOffFrame.Examples.profiles
end

section
#print axioms LargePairs.act_symm
#print axioms LargePairs.mem_off
#print axioms LargePairs.off_symm
#print axioms LargePairs.not_both
#print axioms LargePairs.common
#print axioms LargePairs.count_off
#print axioms LargePairs.untouched_eq
#print axioms LargePairs.plane
#print axioms LargePairs.centre_in
#print axioms LargePairs.third_mate
#print axioms LargePairs.only_base
#print axioms LargePairs.alone
#print axioms LargePairs.contact_le
#print axioms LargePairs.touch_self
#print axioms LargePairs.contacts
#print axioms LargePairs.contacts'
#print axioms LargePairs.twice
#print axioms LargePairs.card_out
#print axioms LargePairs.left_ge
#print axioms LargePairs.nine_left
#print axioms LargePairs.share_le
#print axioms LargePairs.share_one
#print axioms LargePairs.share_get
#print axioms LargePairs.out_cases
#print axioms LargePairs.marks_le
#print axioms LargePairs.shared_le
#print axioms LargePairs.marked_of
#print axioms LargePairs.half_of
#print axioms LargePairs.marked_three
#print axioms LargePairs.centres
#print axioms LargePairs.Centres.symm
#print axioms LargePairs.only_two
#print axioms LargePairs.seven_critical
#print axioms LargePairs.seven_part
#print axioms LargePairs.part_filter_le
#print axioms LargePairs.seven_off
#print axioms LargePairs.right_angle
#print axioms LargePairs.twoRays
#print axioms LargePairs.anyTwo
#print axioms LargePairs.others_two
#print axioms LargePairs.Examples.profiles
#print axioms LargePairs.Examples.left
#print axioms LargePairs.Examples.peres
end

section
#print axioms ExtraPairThirty.rays_sum
#print axioms ExtraPairThirty.reserve
#print axioms ExtraPairThirty.one_plane
#print axioms ExtraPairThirty.sides_of
#print axioms ExtraPairThirty.Sides.symm
#print axioms ExtraPairThirty.twelveThirty
#print axioms ExtraPairThirty.critical_end
#print axioms ExtraPairThirty.part_lift
#print axioms ExtraPairThirty.part_full
#print axioms ExtraPairThirty.private_end
#print axioms ExtraPairThirty.matching_free
#print axioms ExtraPairThirty.no_perfect_matching
#print axioms ExtraPairThirty.Examples.counts
#print axioms ExtraPairThirty.Examples.records
end

section
#print axioms LowLines.form_image
#print axioms LowLines.interiors
#print axioms LowLines.restricted
#print axioms LowLines.needed_all
#print axioms LowLines.critical
#print axioms LowLines.covered_of
#print axioms LowLines.no_line
#print axioms LowLines.count21
#print axioms LowLines.count22
#print axioms LowLines.line21
#print axioms LowLines.line22
#print axioms LowLines.left31_length
#print axioms LowLines.bound26
#print axioms LowLines.patterns
#print axioms LowLines.twentySix
#print axioms LowLines.Examples.degrees
#print axioms LowLines.Examples.below
#print axioms LowLines.Examples.full_bases
end

section
#print axioms ThirteenBelowThirty.flat
#print axioms ThirteenBelowThirty.degrees
#print axioms ThirteenBelowThirty.no_star
#print axioms ThirteenBelowThirty.two_ordinary
#print axioms ThirteenBelowThirty.mates_le
#print axioms ThirteenBelowThirty.facts
#print axioms ThirteenBelowThirty.order_26
#print axioms ThirteenBelowThirty.frame_at
#print axioms ThirteenBelowThirty.end_degree
#print axioms ThirteenBelowThirty.no_critical
#print axioms ThirteenBelowThirty.part_le
#print axioms ThirteenBelowThirty.thirteenBases
#print axioms ThirteenBelowThirty.thirty
#print axioms ThirteenBelowThirty.Examples.sums
#print axioms ThirteenBelowThirty.Examples.root_three
end

section
#print axioms PathTwoInteriors.Pa.mirror
#print axioms PathTwoInteriors.Pa.ad
#print axioms PathTwoInteriors.Pa.be
#print axioms PathTwoInteriors.Pa.ce
#print axioms PathTwoInteriors.Pa.cd
#print axioms PathTwoInteriors.Pa.co
#print axioms PathTwoInteriors.Co.pos
#print axioms PathTwoInteriors.Co.id1
#print axioms PathTwoInteriors.Co.axis
#print axioms PathTwoInteriors.mxl
#print axioms PathTwoInteriors.mxr
#print axioms PathTwoInteriors.Pa.ad'
#print axioms PathTwoInteriors.Pa.be'
#print axioms PathTwoInteriors.Pa.ce'
#print axioms PathTwoInteriors.Pa.cd'
#print axioms PathTwoInteriors.rec1
#print axioms PathTwoInteriors.rpos
#print axioms PathTwoInteriors.rneg
#print axioms PathTwoInteriors.Co.gT
#print axioms PathTwoInteriors.Co.neg
#print axioms PathTwoInteriors.Pa.cdPos
#print axioms PathTwoInteriors.Pa.cePos
#print axioms PathTwoInteriors.Co.entries
#print axioms PathTwoInteriors.Co.adId
#print axioms PathTwoInteriors.Pa.adPosT
#print axioms PathTwoInteriors.Pa.negN
#print axioms PathTwoInteriors.Pa.negPos
#print axioms PathTwoInteriors.Co.neg2
#print axioms PathTwoInteriors.sqlt
#print axioms PathTwoInteriors.Pa.ceB
#print axioms PathTwoInteriors.Co.ord
#print axioms PathTwoInteriors.Pa.negNegPos
#print axioms PathTwoInteriors.Pa.negNegNeg
#print axioms PathTwoInteriors.Pa.negT
#print axioms PathTwoInteriors.Co.posT
#print axioms PathTwoInteriors.Pa.beZero
#print axioms PathTwoInteriors.Pa.posA
#print axioms PathTwoInteriors.Pa.posB
#print axioms PathTwoInteriors.Pa.posC
#print axioms PathTwoInteriors.tri
#print axioms PathTwoInteriors.triNeg
#print axioms PathTwoInteriors.Co.proj
#print axioms PathTwoInteriors.pjC
#print axioms PathTwoInteriors.ng
#print axioms PathTwoInteriors.Pa.bed
#print axioms PathTwoInteriors.mkIn
#print axioms PathTwoInteriors.Pa.ebd
#print axioms PathTwoInteriors.Pa.cda
#print axioms PathTwoInteriors.Pa.bcd
#print axioms PathTwoInteriors.Co.far
#print axioms PathTwoInteriors.Pa.posD
#print axioms PathTwoInteriors.Pa.posE
#print axioms PathTwoInteriors.Pa.posF
#print axioms PathTwoInteriors.Pa.posAll
#print axioms PathTwoInteriors.type_fourteen
end

section
#print axioms ForcedZeroBound.edges_all
#print axioms ForcedZeroBound.selPairs_all
#print axioms ForcedZeroBound.missed
#print axioms ForcedZeroBound.apart_all
#print axioms ForcedZeroBound.card_three
#print axioms ForcedZeroBound.hit
#print axioms ForcedZeroBound.nodup_pairs
#print axioms ForcedZeroBound.nodup_bases
#print axioms ForcedZeroBound.row_0
#print axioms ForcedZeroBound.row_1
#print axioms ForcedZeroBound.row_2
#print axioms ForcedZeroBound.row_3
#print axioms ForcedZeroBound.row_4
#print axioms ForcedZeroBound.row_5
#print axioms ForcedZeroBound.row_6
#print axioms ForcedZeroBound.row_7
#print axioms ForcedZeroBound.row_8
#print axioms ForcedZeroBound.row_9
#print axioms ForcedZeroBound.row_10
#print axioms ForcedZeroBound.row_11
#print axioms ForcedZeroBound.row_12
#print axioms ForcedZeroBound.row_13
#print axioms ForcedZeroBound.row_14
#print axioms ForcedZeroBound.row_15
#print axioms ForcedZeroBound.row_16
#print axioms ForcedZeroBound.row_17
#print axioms ForcedZeroBound.row_18
#print axioms ForcedZeroBound.root_bounds
#print axioms ForcedZeroBound.powers
#print axioms ForcedZeroBound.zero_0_2
#print axioms ForcedZeroBound.zero_0_8
#print axioms ForcedZeroBound.zero_2_8
#print axioms ForcedZeroBound.zero_1_9
#print axioms ForcedZeroBound.zero_1_10
#print axioms ForcedZeroBound.zero_9_10
#print axioms ForcedZeroBound.zero_3_11
#print axioms ForcedZeroBound.zero_3_12
#print axioms ForcedZeroBound.zero_11_12
#print axioms ForcedZeroBound.zero_8_13
#print axioms ForcedZeroBound.zero_8_14
#print axioms ForcedZeroBound.zero_13_14
#print axioms ForcedZeroBound.zero_9_13
#print axioms ForcedZeroBound.zero_9_15
#print axioms ForcedZeroBound.zero_13_15
#print axioms ForcedZeroBound.zero_14_16
#print axioms ForcedZeroBound.zero_14_17
#print axioms ForcedZeroBound.zero_16_17
#print axioms ForcedZeroBound.one_0_3
#print axioms ForcedZeroBound.two_0_3
#print axioms ForcedZeroBound.one_0_9
#print axioms ForcedZeroBound.two_0_9
#print axioms ForcedZeroBound.one_0_14
#print axioms ForcedZeroBound.two_0_14
#print axioms ForcedZeroBound.one_3_9
#print axioms ForcedZeroBound.two_3_9
#print axioms ForcedZeroBound.one_3_14
#print axioms ForcedZeroBound.two_3_14
#print axioms ForcedZeroBound.one_9_14
#print axioms ForcedZeroBound.two_9_14
#print axioms ForcedZeroBound.three_4_0
#print axioms ForcedZeroBound.three_4_3
#print axioms ForcedZeroBound.three_4_9
#print axioms ForcedZeroBound.three_4_14
#print axioms ForcedZeroBound.three_6_0
#print axioms ForcedZeroBound.three_6_3
#print axioms ForcedZeroBound.three_6_9
#print axioms ForcedZeroBound.three_6_14
#print axioms ForcedZeroBound.four
#print axioms ForcedZeroBound.apart_0_2
#print axioms ForcedZeroBound.apart_0_4
#print axioms ForcedZeroBound.apart_0_6
#print axioms ForcedZeroBound.apart_2_4
#print axioms ForcedZeroBound.apart_2_6
#print axioms ForcedZeroBound.apart_4_6
#print axioms ForcedZeroBound.dot
#print axioms ForcedZeroBound.eq_zero
#print axioms ForcedZeroBound.no_normal
#print axioms ForcedZeroBound.cross_zero
#print axioms ForcedZeroBound.ex_dot
#print axioms ForcedZeroBound.D_comm
#print axioms ForcedZeroBound.ex_det
#print axioms ForcedZeroBound.edges_zero
#print axioms ForcedZeroBound.pairs_one
#print axioms ForcedZeroBound.pairs_two
#print axioms ForcedZeroBound.bases_zero
#print axioms ForcedZeroBound.sel_one
#print axioms ForcedZeroBound.sel_two
#print axioms ForcedZeroBound.sel_three
#print axioms ForcedZeroBound.sel_four
#print axioms ForcedZeroBound.apart_091
#print axioms ForcedZeroBound.selection_091
#print axioms ForcedZeroBound.third_eq
#print axioms ForcedZeroBound.adj_of
#print axioms ForcedZeroBound.no_ks
#print axioms ForcedZeroBound.choice_ks
#print axioms ForcedZeroBound.basesIn_mono
#print axioms ForcedZeroBound.Setting.part
#print axioms ForcedZeroBound.core
#print axioms ForcedZeroBound.erase_eq
#print axioms ForcedZeroBound.mem_pairsOf
#print axioms ForcedZeroBound.of_pairsOf
#print axioms ForcedZeroBound.normal_erase
#print axioms ForcedZeroBound.setting
#print axioms ForcedZeroBound.active_ge
#print axioms ForcedZeroBound.degree_le
#print axioms ForcedZeroBound.not_selectable
#print axioms ForcedZeroBound.cover
#print axioms ForcedZeroBound.union_le
#print axioms ForcedZeroBound.forcedZero
#print axioms ForcedZeroBound.Examples.root_exists
#print axioms ForcedZeroBound.Examples.planes
end

section
#print axioms PentagonsFromDegrees.sum_I
#print axioms PentagonsFromDegrees.deg_I
#print axioms PentagonsFromDegrees.nb_sum
#print axioms PentagonsFromDegrees.parts
#print axioms PentagonsFromDegrees.inner_pt
#print axioms PentagonsFromDegrees.edges_I
#print axioms PentagonsFromDegrees.tri_I
#print axioms PentagonsFromDegrees.far_edges
#print axioms PentagonsFromDegrees.inner_eq
#print axioms PentagonsFromDegrees.same_eq
#print axioms PentagonsFromDegrees.far_card
#print axioms PentagonsFromDegrees.pairs_of
#print axioms PentagonsFromDegrees.pent_of
#print axioms PentagonsFromDegrees.across_card
#print axioms PentagonsFromDegrees.pentAt_eq
#print axioms PentagonsFromDegrees.pentAt_sum
#print axioms PentagonsFromDegrees.identity
#print axioms PentagonsFromDegrees.small_pair
#print axioms PentagonsFromDegrees.small_one
#print axioms PentagonsFromDegrees.charge_pair
#print axioms PentagonsFromDegrees.charge_one
#print axioms PentagonsFromDegrees.bound
#print axioms PentagonsFromDegrees.table_bound
#print axioms PentagonsFromDegrees.some_vertex
#print axioms PentagonsFromDegrees.Examples.order29
#print axioms PentagonsFromDegrees.Examples.order30
#print axioms PentagonsFromDegrees.Examples.rays
#print axioms PentagonsFromDegrees.Examples.charges
#print axioms PentagonsFromDegrees.Examples.minima
#print axioms PentagonsFromDegrees.Examples.cycle
end

section
#print axioms ThirdWitness.Cor.bc
#print axioms ThirdWitness.Cor.ab
#print axioms ThirdWitness.Cor.bd
#print axioms ThirdWitness.Fou.ce
#print axioms ThirdWitness.Sf.pos
#print axioms ThirdWitness.key1
#print axioms ThirdWitness.Sf.ce_neg
#print axioms ThirdWitness.Sf.neg_one
#print axioms ThirdWitness.Sf.neg_two
#print axioms ThirdWitness.Sf.neg_three
#print axioms ThirdWitness.Sf.neg_four
#print axioms ThirdWitness.Sf.neg_six
#print axioms ThirdWitness.pjE
#print axioms ThirdWitness.Sf.neg_seven
#print axioms ThirdWitness.Sf.neg_eight
#print axioms ThirdWitness.Sf.neg
#print axioms ThirdWitness.Fou.cd
#print axioms ThirdWitness.Sf.acd
#print axioms ThirdWitness.Sf.large_one
#print axioms ThirdWitness.Sf.large_two
#print axioms ThirdWitness.Sf.large_cd0
#print axioms ThirdWitness.Sf.large_cd
#print axioms ThirdWitness.Sf.large_bd
#print axioms ThirdWitness.Sf.large_three
#print axioms ThirdWitness.Sf.cae
#print axioms ThirdWitness.Sf.large_four
#print axioms ThirdWitness.Sf.large
#print axioms ThirdWitness.Sf.mid_ce
#print axioms ThirdWitness.Sf.cdb
#print axioms ThirdWitness.Sf.mid_low
#print axioms ThirdWitness.Sf.mid_bd
#print axioms ThirdWitness.Sf.mid_ab
#print axioms ThirdWitness.Sf.mid_cd
#print axioms ThirdWitness.Sf.mid_ce2
#print axioms ThirdWitness.Sf.rest
#print axioms ThirdWitness.type_four
end

section
#print axioms SixForOneMiss.no_type
#print axioms SixForOneMiss.five_miss_two
#print axioms SixForOneMiss.fewer
end

section
#print axioms RestorationChance.mx_two
#print axioms RestorationChance.forall_ne
#print axioms RestorationChance.beats_scale
#print axioms RestorationChance.beats_two
#print axioms RestorationChance.trig
#print axioms RestorationChance.evt_of_region
#print axioms RestorationChance.nz_map
#print axioms RestorationChance.px_map
#print axioms RestorationChance.py_map
#print axioms RestorationChance.meas_nz
#print axioms RestorationChance.meas_px
#print axioms RestorationChance.meas_py
#print axioms RestorationChance.co_iso
#print axioms RestorationChance.co_map
#print axioms RestorationChance.meas_co
#print axioms RestorationChance.ex_rot2
#print axioms RestorationChance.two_map
#print axioms RestorationChance.law2
#print axioms RestorationChance.lint3
#print axioms RestorationChance.meas_pt
#print axioms RestorationChance.lintE
#print axioms RestorationChance.lint_scale
#print axioms RestorationChance.outer
#print axioms RestorationChance.inner3
#print axioms RestorationChance.int_s
#print axioms RestorationChance.int_rt
#print axioms RestorationChance.region_iff
#print axioms RestorationChance.meas_region
#print axioms RestorationChance.meas_Cs
#print axioms RestorationChance.pt_in
#print axioms RestorationChance.pt_norm
#print axioms RestorationChance.nz_smul
#print axioms RestorationChance.RR_pos
#print axioms RestorationChance.WW_pos
#print axioms RestorationChance.vrel
#print axioms RestorationChance.first
#print axioms RestorationChance.second
#print axioms RestorationChance.nx
#print axioms RestorationChance.ny
#print axioms RestorationChance.oxy
#print axioms RestorationChance.px_eq
#print axioms RestorationChance.py_eq
#print axioms RestorationChance.in_Cs
#print axioms RestorationChance.ball1
#print axioms RestorationChance.ball2
#print axioms RestorationChance.meas_Ks
#print axioms RestorationChance.second_point
#print axioms RestorationChance.two_lower
#print axioms RestorationChance.sg_cases
#print axioms RestorationChance.sg_abs
#print axioms RestorationChance.sg_sq
#print axioms RestorationChance.coo_act
#print axioms RestorationChance.mx_le
#print axioms RestorationChance.abs_act
#print axioms RestorationChance.mx_act
#print axioms RestorationChance.nn_act
#print axioms RestorationChance.beats_act
#print axioms RestorationChance.evt_act
#print axioms RestorationChance.act_on
#print axioms RestorationChance.act_map
#print axioms RestorationChance.meas_act
#print axioms RestorationChance.ori_map
#print axioms RestorationChance.meas_ori
#print axioms RestorationChance.frame_facts
#print axioms RestorationChance.evt_of_Cs
#print axioms RestorationChance.meas_D
#print axioms RestorationChance.meas_Part
#print axioms RestorationChance.part_disj
#print axioms RestorationChance.flip_flip
#print axioms RestorationChance.ori_flip
#print axioms RestorationChance.sum_D
#print axioms RestorationChance.integral_le
#print axioms RestorationChance.chance
#print axioms RestorationChance.table
#print axioms RestorationChance.region_point
end

section
#print axioms BasisGraph.mem_star
#print axioms BasisGraph.triangle
#print axioms BasisGraph.four
#print axioms BasisGraph.clique_ray
#print axioms BasisGraph.star_clique
#print axioms BasisGraph.big_iff
#print axioms BasisGraph.star_inj
#print axioms BasisGraph.star_pos
#print axioms BasisGraph.shared_at
#print axioms BasisGraph.priv_eq
#print axioms BasisGraph.priv_card
#print axioms BasisGraph.fibre
#print axioms BasisGraph.map_back
#print axioms BasisGraph.big_iso
#print axioms BasisGraph.mult_iso
#print axioms BasisGraph.recover
#print axioms BasisGraph.big_image
#print axioms BasisGraph.star_injOn
#print axioms BasisGraph.c_eq
#print axioms BasisGraph.choice_uniq
#print axioms BasisGraph.used_family
#print axioms BasisGraph.fibre_count
#print axioms BasisGraph.count
#print axioms BasisGraph.dot3
#print axioms BasisGraph.cr0
#print axioms BasisGraph.cr1
#print axioms BasisGraph.cr2
#print axioms BasisGraph.self_pos
#print axioms BasisGraph.lagrange
#print axioms BasisGraph.cross_ne
#print axioms BasisGraph.cross_symm
#print axioms BasisGraph.ne_of_dot
#print axioms BasisGraph.ex_cross
#print axioms BasisGraph.Gen.ex
#print axioms BasisGraph.Gen.and
#print axioms BasisGraph.Gen.all
#print axioms BasisGraph.Gen.mono
#print axioms BasisGraph.eval_lin
#print axioms BasisGraph.gen_poly
#print axioms BasisGraph.gen_lin
#print axioms BasisGraph.free_ray
#print axioms BasisGraph.two_rays
#print axioms BasisGraph.mem_cov
#print axioms BasisGraph.Fine.symm
#print axioms BasisGraph.placed_of
#print axioms BasisGraph.loose_split
#print axioms BasisGraph.restore
#print axioms BasisGraph.peel_placed
#print axioms BasisGraph.peel_empty
#print axioms BasisGraph.refl_dot
#print axioms BasisGraph.refl_gen
#print axioms BasisGraph.union_placed
#print axioms BasisGraph.label_step
#print axioms BasisGraph.peel_label
#print axioms BasisGraph.step_c
#print axioms BasisGraph.degrees
#print axioms BasisGraph.min_degree
#print axioms BasisGraph.no_two
#print axioms BasisGraph.no_three
#print axioms BasisGraph.no_four
#print axioms BasisGraph.inl_next
#print axioms BasisGraph.inr_next
#print axioms BasisGraph.girth
#print axioms BasisGraph.core_color
#print axioms BasisGraph.priv_core
#print axioms BasisGraph.ring5_str
#print axioms BasisGraph.ring5_count
#print axioms BasisGraph.ring5_tight
end

section
#print axioms LastRange.core
#print axioms LastRange.first_row
#print axioms LastRange.Rng.lV
#print axioms LastRange.Rng.u_big
#print axioms LastRange.Rng.QN
#print axioms LastRange.Rng.quot
#print axioms LastRange.Rng.small
#print axioms LastRange.Rng.not_small
#print axioms LastRange.Rng.Xy
#print axioms LastRange.Rng.third
#print axioms LastRange.Pos.bdc
#print axioms LastRange.Pos.aec
#print axioms LastRange.Pos.bae
#print axioms LastRange.rng_of_rest
#print axioms LastRange.four_rest
#print axioms LastRange.type_four
#print axioms LastRange.five_miss_two
#print axioms LastRange.fewer
end

section
#print axioms MovingHole.Move.after
#print axioms MovingHole.Frame.plain
#print axioms MovingHole.sum_split
#print axioms MovingHole.holes_le
#print axioms MovingHole.claim
#print axioms MovingHole.ell_half
#print axioms MovingHole.Q_half
#print axioms MovingHole.meas_By
#print axioms MovingHole.by_le
#print axioms MovingHole.er_le
#print axioms MovingHole.Er_by
#print axioms MovingHole.er_pos
#print axioms MovingHole.ex_lab
#print axioms MovingHole.frame
#print axioms MovingHole.Flat.rays
#print axioms MovingHole.Flat.two_holes
#print axioms MovingHole.mean_six
#print axioms MovingHole.line
#print axioms MovingHole.deg_two
#print axioms MovingHole.plain
#print axioms MovingHole.dt_anti
#print axioms MovingHole.cut
#print axioms MovingHole.total
#print axioms MovingHole.tot_step
#print axioms MovingHole.tot_up
#print axioms MovingHole.top29
#print axioms MovingHole.top30
#print axioms MovingHole.tot_top
#print axioms MovingHole.tot_lt
#print axioms MovingHole.sl_le
#print axioms MovingHole.sl_five
#print axioms MovingHole.sl_low
#print axioms MovingHole.sl_flat
#print axioms MovingHole.sl_few
#print axioms MovingHole.Numbered.slots
#print axioms MovingHole.square
#print axioms MovingHole.few_le
#print axioms MovingHole.moving
#print axioms MovingHole.maxima
#print axioms MovingHole.sums
end

section
#print axioms SlidingBasis.Choice.twice
#print axioms SlidingBasis.Choice.one
#print axioms SlidingBasis.exists_choice
#print axioms SlidingBasis.Choice.move
#print axioms SlidingBasis.Move.adj
#print axioms SlidingBasis.Choice.exists_move
#print axioms SlidingBasis.Family.thin
#print axioms SlidingBasis.Family.le_two
#print axioms SlidingBasis.Family.critical
#print axioms SlidingBasis.Choice.blocked
#print axioms SlidingBasis.Choice.sum_blk
#print axioms SlidingBasis.not_two
#print axioms SlidingBasis.input
#print axioms SlidingBasis.oneBlocker
#print axioms SlidingBasis.three_interiors
#print axioms SlidingBasis.Family.degree
#print axioms SlidingBasis.pendant_mem
#print axioms SlidingBasis.ends
#print axioms SlidingBasis.atMostFive
#print axioms SlidingBasis.sliding
#print axioms SlidingBasis.common_eq
#print axioms SlidingBasis.common_two
#print axioms SlidingBasis.second
#print axioms SlidingBasis.step
#print axioms SlidingBasis.no_end
#print axioms SlidingBasis.Kept.step
#print axioms SlidingBasis.path
#print axioms SlidingBasis.cycle
#print axioms SlidingBasis.compatible
end

section
#print axioms InternalRays.mate
#print axioms InternalRays.two_sides
#print axioms InternalRays.sides_of
#print axioms InternalRays.Sides.symm
#print axioms InternalRays.internalApart
#print axioms InternalRays.matchingFree
#print axioms InternalRays.Table.number
#print axioms InternalRays.Table.table
end

section
#print axioms PendantPairs.max_011
#print axioms PendantPairs.twoPendants
#print axioms PendantPairs.Pair.mem
#print axioms PendantPairs.Pair.degree
#print axioms PendantPairs.code_of
#print axioms PendantPairs.shape2
#print axioms PendantPairs.shapes
#print axioms PendantPairs.atMostFive
#print axioms PendantPairs.Table.table
#print axioms PendantPairs.Table.four
end

section
#print axioms FiveIndependent.family
#print axioms FiveIndependent.sixHavePair
#print axioms FiveIndependent.meetAtMost
#print axioms FiveIndependent.two_contacts
#print axioms FiveIndependent.Table.table
#print axioms FiveIndependent.Table.odd
end

section
#print axioms OrdinaryExtra.le_two
#print axioms OrdinaryExtra.mates_le_sides
#print axioms OrdinaryExtra.setup
#print axioms OrdinaryExtra.Setup.symm
#print axioms OrdinaryExtra.Pairs.symm
#print axioms OrdinaryExtra.exists_pairs
#print axioms OrdinaryExtra.exists_code
#print axioms OrdinaryExtra.fewMates
#print axioms OrdinaryExtra.matchingFree
#print axioms OrdinaryExtra.privateOnly
#print axioms OrdinaryExtra.Table.table
end

section
#print axioms DoubleGroup.drop_three_two
#print axioms DoubleGroup.unequal_frame
#print axioms DoubleGroup.unequal
#print axioms DoubleGroup.drop_bounds
#print axioms DoubleGroup.tri
#print axioms DoubleGroup.triNeg
#print axioms DoubleGroup.rescale
#print axioms DoubleGroup.st_inner
#print axioms DoubleGroup.conf_of
#print axioms DoubleGroup.Conf.cd
#print axioms DoubleGroup.Conf.ex
#print axioms DoubleGroup.Conf.non
#print axioms DoubleGroup.Conf.wA
#print axioms DoubleGroup.Conf.wB
#print axioms DoubleGroup.coordinates
#print axioms DoubleGroup.bd
#print axioms DoubleGroup.bdm
#print axioms DoubleGroup.Conf.ts
#print axioms DoubleGroup.Conf.ts'
#print axioms DoubleGroup.Conf.at
#print axioms DoubleGroup.Conf.ad
#print axioms DoubleGroup.Conf.ab
#print axioms DoubleGroup.Conf.abn
#print axioms DoubleGroup.Conf.be
#print axioms DoubleGroup.Sg.smul
#print axioms DoubleGroup.sector
#print axioms DoubleGroup.four
#print axioms DoubleGroup.sg3
#print axioms DoubleGroup.swap4
#print axioms DoubleGroup.Conf.acd
#print axioms DoubleGroup.Conf.abe
#print axioms DoubleGroup.Conf.ae
#print axioms DoubleGroup.Conf.aec
#print axioms DoubleGroup.Conf.abd
#print axioms DoubleGroup.pick
#print axioms DoubleGroup.quo
#print axioms DoubleGroup.below
#print axioms DoubleGroup.Conf.two
#print axioms DoubleGroup.Conf.aC
#print axioms DoubleGroup.Conf.bD
#print axioms DoubleGroup.Conf.bcd
#print axioms DoubleGroup.Conf.low
#print axioms DoubleGroup.small
#print axioms DoubleGroup.Conf.first
#print axioms DoubleGroup.Conf.range1
#print axioms DoubleGroup.final5
#print axioms DoubleGroup.Conf.range5
#print axioms DoubleGroup.Conf.range6
#print axioms DoubleGroup.Conf.like
#print axioms DoubleGroup.Conf.exd
#print axioms DoubleGroup.Conf.far
#print axioms DoubleGroup.Conf.far'
#print axioms DoubleGroup.Conf.neg
#print axioms DoubleGroup.Conf.neg'
#print axioms DoubleGroup.Conf.posr
#print axioms DoubleGroup.Conf.abd1
#print axioms DoubleGroup.Conf.abd2
#print axioms DoubleGroup.Conf.mid
#print axioms DoubleGroup.Conf.hor
#print axioms DoubleGroup.Conf.high1
#print axioms DoubleGroup.Conf.high
#print axioms DoubleGroup.Conf.six1
#print axioms DoubleGroup.Conf.six2
#print axioms DoubleGroup.edge12
#print axioms DoubleGroup.Conf.edge
#print axioms DoubleGroup.Conf.low1
#print axioms DoubleGroup.Conf.opp
#print axioms DoubleGroup.double_blocker
#print axioms DoubleGroup.five_miss_two
#print axioms DoubleGroup.fewer
end

section
#print axioms OddCycleMoves.closed_part
#print axioms OddCycleMoves.odd_cycle
#print axioms OddCycleMoves.two_iff_colorable
#print axioms OddCycleMoves.two_sub
#print axioms OddCycleMoves.two_iff
#print axioms OddCycleMoves.mark_iff
#print axioms OddCycleMoves.common_iff
#print axioms OddCycleMoves.Common.symm
#print axioms OddCycleMoves.Common.mark
#print axioms OddCycleMoves.Only.off
#print axioms OddCycleMoves.free_iff
#print axioms OddCycleMoves.common_iff_free
#print axioms OddCycleMoves.both_iff
#print axioms OddCycleMoves.Off.parity
#print axioms OddCycleMoves.Mark.even
#print axioms OddCycleMoves.ring_of
#print axioms OddCycleMoves.Ring.arc
#print axioms OddCycleMoves.Ring.three_marks
#print axioms OddCycleMoves.Inner.walks
#print axioms OddCycleMoves.split
#print axioms OddCycleMoves.Seg.le
#print axioms OddCycleMoves.Seg.mem
#print axioms OddCycleMoves.Seg.two
#print axioms OddCycleMoves.Seg.acyclic
#print axioms OddCycleMoves.four_inner
#print axioms OddCycleMoves.nxt_spec
#print axioms OddCycleMoves.card_places
#print axioms OddCycleMoves.gaps_le
#print axioms OddCycleMoves.acyclic_of_index
#print axioms OddCycleMoves.degree_of_index
#print axioms OddCycleMoves.shape
#print axioms OddCycleMoves.shape_le
#print axioms OddCycleMoves.card_only
#print axioms OddCycleMoves.Sys.eq
#print axioms OddCycleMoves.sum_mul
#print axioms OddCycleMoves.Sys.failures
#print axioms OddCycleMoves.Sys.fails
#print axioms OddCycleMoves.Sys.three_le
#print axioms OddCycleMoves.Sys.class_inter
#print axioms OddCycleMoves.inter_insert'
#print axioms OddCycleMoves.notMem_cls
#print axioms OddCycleMoves.Sys.exact
#print axioms OddCycleMoves.flip
#print axioms OddCycleMoves.opposite_of
#print axioms OddCycleMoves.Sys.req_adj
#print axioms OddCycleMoves.Opposite.common
#print axioms OddCycleMoves.fin3
#print axioms OddCycleMoves.add3
#print axioms OddCycleMoves.cs3
#print axioms OddCycleMoves.lift_proper
#print axioms OddCycleMoves.lift_cls
#print axioms OddCycleMoves.lower
#print axioms OddCycleMoves.Mark.notMem
#print axioms OddCycleMoves.partner_iff
#print axioms OddCycleMoves.move_iff
#print axioms OddCycleMoves.Sys.pair
#print axioms OddCycleMoves.Exact.not_two
#print axioms OddCycleMoves.Exact.opposite
#print axioms OddCycleMoves.Exact.shared
#print axioms OddCycleMoves.Exact.good
#print axioms OddCycleMoves.shared_holes
#print axioms OddCycleMoves.case_two
#print axioms OddCycleMoves.Good.count
#print axioms OddCycleMoves.Good.girth
#print axioms OddCycleMoves.Good.outcome
#print axioms OddCycleMoves.main
#print axioms OddCycleMoves.thirteen
#print axioms OddCycleMoves.sys_of_rays
end

section
#print axioms CompletedPairs.mem_star
#print axioms CompletedPairs.Sys.eq
#print axioms CompletedPairs.Extra.symm
#print axioms CompletedPairs.added_pair
#print axioms CompletedPairs.added_card
#print axioms CompletedPairs.Sys.base_iff
#print axioms CompletedPairs.Sys.added_iff
#print axioms CompletedPairs.Sys.frame_adj
#print axioms CompletedPairs.Sys.adj_iff
#print axioms CompletedPairs.Sys.once
#print axioms CompletedPairs.Sys.triangle
#print axioms CompletedPairs.star_clique
#print axioms CompletedPairs.Sys.clique_ray
#print axioms CompletedPairs.Sys.big_iff
#print axioms CompletedPairs.Sys.star_inj
#print axioms CompletedPairs.Sys.cliques_at
#print axioms CompletedPairs.Sys.k_eq
#print axioms CompletedPairs.Sys.d_eq
#print axioms CompletedPairs.Critical.covered
#print axioms CompletedPairs.Critical.k_ge
#print axioms CompletedPairs.Critical.d_ge
#print axioms CompletedPairs.Sys.full_iff
#print axioms CompletedPairs.big_map
#print axioms CompletedPairs.ray_map
#print axioms CompletedPairs.recover
#print axioms CompletedPairs.covers_iff
#print axioms CompletedPairs.parts_le
#print axioms CompletedPairs.covers_of
#print axioms CompletedPairs.verts_disj
#print axioms CompletedPairs.oddIn_parts
#print axioms CompletedPairs.parts_oddIn
#print axioms CompletedPairs.matching_iff
#print axioms CompletedPairs.Sys.family_iff
#print axioms CompletedPairs.Sys.colouring_matching
#print axioms CompletedPairs.Sys.colourable_iff
#print axioms CompletedPairs.Sys.edge_bases
#print axioms CompletedPairs.Sys.two_next
#print axioms CompletedPairs.of_rays
end

section
#print axioms SixtyNineAngles.Computed.tables
#print axioms SixtyNineAngles.sixty_nine
#print axioms SixtyNineAngles.obstruction
#print axioms SixtyNineAngles.ks_thirty
end

section
#print axioms GeneratingClasses.signs_free
#print axioms GeneratingClasses.Generation.obstacle
#print axioms GeneratingClasses.three_of_available
#print axioms GeneratingClasses.through_nine
#print axioms GeneratingClasses.deg091
#print axioms GeneratingClasses.selectable_ten
#print axioms GeneratingClasses.unsigned
#print axioms GeneratingClasses.generates
#print axioms GeneratingClasses.not_reached
#print axioms GeneratingClasses.fails_iff
#print axioms GeneratingClasses.mem_bases
#print axioms GeneratingClasses.sys
#print axioms GeneratingClasses.mul_eq
#print axioms GeneratingClasses.one_failure
#print axioms GeneratingClasses.fails_at
#print axioms GeneratingClasses.two_labels
#print axioms GeneratingClasses.two_classes
#print axioms GeneratingClasses.nx
#print axioms GeneratingClasses.th
#print axioms GeneratingClasses.generates_shared
#print axioms GeneratingClasses.class_of_ten
end

section
#print axioms NineFromFourteen.sum3
#print axioms NineFromFourteen.le_four
#print axioms NineFromFourteen.base_seven
#print axioms NineFromFourteen.base_bound
#print axioms NineFromFourteen.extra_bound
#print axioms NineFromFourteen.axes_adj
#print axioms NineFromFourteen.nine
#print axioms NineFromFourteen.sum_bases
#print axioms NineFromFourteen.squares
#print axioms NineFromFourteen.threefold_pair
#print axioms NineFromFourteen.threefold_free
#print axioms NineFromFourteen.fourfold_base
#print axioms NineFromFourteen.fourfold_extra
#print axioms NineFromFourteen.fourfold_counts
#print axioms NineFromFourteen.touching_le
#print axioms NineFromFourteen.fourfold_sum
#print axioms NineFromFourteen.fourfold_rest
#print axioms NineFromFourteen.fourfold_threes
end

section
#print axioms InteriorBases.one_side
#print axioms InteriorBases.touch_card
#print axioms InteriorBases.inner_card
#print axioms InteriorBases.touch_sum
#print axioms InteriorBases.counts
#print axioms InteriorBases.three_interior
end

section
#print axioms EssentialActive.Problem.part
#print axioms EssentialActive.Problem.card
#print axioms EssentialActive.contexts_part
#print axioms EssentialActive.reduce
#print axioms EssentialActive.problem
#print axioms EssentialActive.contexts_le
#print axioms EssentialActive.context_of
#print axioms EssentialActive.bases_sub
#print axioms EssentialActive.covered
#print axioms EssentialActive.selects_of_choice
#print axioms EssentialActive.Selects.mono
#print axioms EssentialActive.essential
#print axioms EssentialActive.adjoin
#print axioms EssentialActive.extra_of_private
#print axioms EssentialActive.extra_of_one
#print axioms EssentialActive.extra_of_one_shared
#print axioms EssentialActive.active_card
#print axioms EssentialActive.away_card
#print axioms EssentialActive.no_private
end

section
#print axioms ThreePartnerPaths.rows
#print axioms ThreePartnerPaths.girth_of
#print axioms ThreePartnerPaths.count_of
#print axioms ThreePartnerPaths.choice
#print axioms ThreePartnerPaths.one_twice
#print axioms ThreePartnerPaths.paths_le_marks
#print axioms ThreePartnerPaths.exact
#print axioms ThreePartnerPaths.twice
#print axioms ThreePartnerPaths.edge_of
#print axioms ThreePartnerPaths.three_paths
end

section
#print axioms FifteenForests.part_sum
#print axioms FifteenForests.forests
#print axioms FifteenForests.fifteen_le
#print axioms FifteenForests.sixteen_or_base
#print axioms FifteenForests.base_off
#print axioms FifteenForests.third_interior
#print axioms FifteenForests.side_mate
#print axioms FifteenForests.sides_le
#print axioms FifteenForests.six_forests
end

section
#print axioms ThreeConnected.Sep.symm
#print axioms ThreeConnected.no_removed
#print axioms ThreeConnected.frame_card
#print axioms ThreeConnected.transfer
#print axioms ThreeConnected.another
#print axioms ThreeConnected.card_le_degree
#print axioms ThreeConnected.cut_frames
#print axioms ThreeConnected.two_apart
#print axioms ThreeConnected.simple_frames
#print axioms ThreeConnected.three_frames
#print axioms ThreeConnected.no_tri
#print axioms ThreeConnected.simple_bases
#print axioms ThreeConnected.simple_ray
#print axioms ThreeConnected.one_extra
#print axioms ThreeConnected.one_base
#print axioms ThreeConnected.anc_link
#print axioms ThreeConnected.cut_incidence
#print axioms ThreeConnected.three_incidence
#print axioms ThreeConnected.Given.one23
#print axioms ThreeConnected.table_31
#print axioms ThreeConnected.two_into
#print axioms ThreeConnected.two_large
#print axioms ThreeConnected.two_small
#print axioms ThreeConnected.reach_closed
#print axioms ThreeConnected.sides_of
#print axioms ThreeConnected.section3
#print axioms ThreeConnected.rule
#print axioms ThreeConnected.four_bases
#print axioms ThreeConnected.result_one
#print axioms ThreeConnected.result_two
end

section
#print axioms NoSharedExtra.two_bases
#print axioms NoSharedExtra.kk_eq
#print axioms NoSharedExtra.side_of_extra
#print axioms NoSharedExtra.two_extras
#print axioms NoSharedExtra.side_pos
#print axioms NoSharedExtra.le_two_mates
#print axioms NoSharedExtra.frame
#print axioms NoSharedExtra.exists_ranked
#print axioms NoSharedExtra.tests
#print axioms NoSharedExtra.noExtra
#print axioms NoSharedExtra.matchingFree
#print axioms NoSharedExtra.one_part
#print axioms NoSharedExtra.many_edges
#print axioms NoSharedExtra.matching_of
#print axioms NoSharedExtra.threeOdd
#print axioms NoSharedExtra.Table.table
end

section
#print axioms SevenChoices.unique
#print axioms SevenChoices.card_met
#print axioms SevenChoices.fiveTwo
#print axioms SevenChoices.clauses
#print axioms SevenChoices.exists_fiveTwo
#print axioms SevenChoices.onePair
#print axioms SevenChoices.dichotomy
#print axioms SevenChoices.Table.table
end

section
#print axioms InteriorChoice.thin
#print axioms InteriorChoice.adj_iff
#print axioms InteriorChoice.Family.covered
#print axioms InteriorChoice.Family.flat
#print axioms InteriorChoice.Choice.one
#print axioms InteriorChoice.Choice.five
#print axioms InteriorChoice.axes
#print axioms InteriorChoice.signs
#print axioms InteriorChoice.one_axis
#print axioms InteriorChoice.side_rule
#print axioms InteriorChoice.mate_rule
#print axioms InteriorChoice.eq_triple
#print axioms InteriorChoice.third
#print axioms InteriorChoice.old_rule
#print axioms InteriorChoice.not_axis
#print axioms InteriorChoice.counts
#print axioms InteriorChoice.kinds
#print axioms InteriorChoice.input
#print axioms InteriorChoice.hasInterior
#print axioms InteriorChoice.family_of_flat
#print axioms InteriorChoice.edgeRule
#print axioms InteriorChoice.pairRule
#print axioms InteriorChoice.Table.lists
end

section
#print axioms FieldRecovered.sum3
#print axioms FieldRecovered.dt3
#print axioms FieldRecovered.all3
#print axioms FieldRecovered.third3
#print axioms FieldRecovered.dt_comm
#print axioms FieldRecovered.Co.axis
#print axioms FieldRecovered.Co.axis_ne
#print axioms FieldRecovered.Co.dot_axis
#print axioms FieldRecovered.Co.adjF
#print axioms FieldRecovered.Co.zero_of
#print axioms FieldRecovered.Co.para
#print axioms FieldRecovered.Two.out
#print axioms FieldRecovered.Two.symm
#print axioms FieldRecovered.Two.side
#print axioms FieldRecovered.Two.zero
#print axioms FieldRecovered.Two.free
#print axioms FieldRecovered.Two.pair
#print axioms FieldRecovered.Two.flip
#print axioms FieldRecovered.dt_cyc
#print axioms FieldRecovered.Co.cyc
#print axioms FieldRecovered.Two.cyc
#print axioms FieldRecovered.inner_vec
#print axioms FieldRecovered.isKS
#print axioms FieldRecovered.frame_is_base
#print axioms FieldRecovered.one_interior
#print axioms FieldRecovered.Same.flip
#print axioms FieldRecovered.eta
#print axioms FieldRecovered.Kept.cross
#print axioms FieldRecovered.exists_nor
#print axioms FieldRecovered.Mv.swap
#print axioms FieldRecovered.Nor.mv
#print axioms FieldRecovered.kill
#print axioms FieldRecovered.para2
#print axioms FieldRecovered.Mv.ne
#print axioms FieldRecovered.exact
#print axioms FieldRecovered.not_moves
#print axioms FieldRecovered.exists_frame
#print axioms FieldRecovered.prop_of
#print axioms FieldRecovered.not_one
#print axioms FieldRecovered.exists_six
#print axioms FieldRecovered.Nor.moves
#print axioms FieldRecovered.some_same
#print axioms FieldRecovered.exceptional_of
#print axioms FieldRecovered.exists_good
#print axioms FieldRecovered.kept_case
#print axioms FieldRecovered.Turn.cyc
#print axioms FieldRecovered.Turn.symm
#print axioms FieldRecovered.kept_of_differ
#print axioms FieldRecovered.exists_turn
#print axioms FieldRecovered.diagonal
#print axioms FieldRecovered.sg_sq
#print axioms FieldRecovered.sg_not
#print axioms FieldRecovered.Ctr.leaf
#print axioms FieldRecovered.Ctr.perp
#print axioms FieldRecovered.Ctr.turn
#print axioms FieldRecovered.same_of
#print axioms FieldRecovered.exists_inv
#print axioms FieldRecovered.ends
#print axioms FieldRecovered.ladder_inj
#print axioms FieldRecovered.found
#print axioms FieldRecovered.Leaf.terms
#print axioms FieldRecovered.leaves_free
#print axioms FieldRecovered.Leaf.other
#print axioms FieldRecovered.no_turn
#print axioms FieldRecovered.dt_co
#print axioms FieldRecovered.cosSq_co
#print axioms FieldRecovered.sg_abs
#print axioms FieldRecovered.exists_axes
#print axioms FieldRecovered.co_of
#print axioms FieldRecovered.exists_second
#print axioms FieldRecovered.theorem107k
#print axioms FieldRecovered.eight_of_ne
#print axioms FieldRecovered.recovered_of_seven
#print axioms FieldRecovered.recovered_of_one
#print axioms FieldRecovered.recovered_of_three
#print axioms FieldRecovered.thirteen
end

section
#print axioms ThreeChains.Half.ext
#print axioms ThreeChains.common
#print axioms ThreeChains.partner
#print axioms ThreeChains.exists_full
#print axioms ThreeChains.exists_short
#print axioms ThreeChains.pow_lt
#print axioms ThreeChains.pow_le
#print axioms ThreeChains.rpos
#print axioms ThreeChains.odd1
#print axioms ThreeChains.even1
#print axioms ThreeChains.even1_le
#print axioms ThreeChains.odd1_neg
#print axioms ThreeChains.odd2
#print axioms ThreeChains.even2_le
#print axioms ThreeChains.even2_neg
#print axioms ThreeChains.odd2_gt
#print axioms ThreeChains.no_step
#print axioms ThreeChains.pr_eq
#print axioms ThreeChains.Sit.cyc
#print axioms ThreeChains.Sit.ne1
#print axioms ThreeChains.Sit.ne2
#print axioms ThreeChains.Sit.pne
#print axioms ThreeChains.Sit.pr1
#print axioms ThreeChains.Sit.slopeb
#print axioms ThreeChains.Sit.big
#print axioms ThreeChains.Sit.cen
#print axioms ThreeChains.Cen.leaf
#print axioms ThreeChains.Cen.perp
#print axioms ThreeChains.Cen.leaves
#print axioms ThreeChains.Cen.ratio
#print axioms ThreeChains.Cen.chain
#print axioms ThreeChains.den_eq
#print axioms ThreeChains.den_pos
#print axioms ThreeChains.bool_or
#print axioms ThreeChains.Sit.cenA
#print axioms ThreeChains.Sit.cenB
#print axioms ThreeChains.Sit.kinds
#print axioms ThreeChains.Sit.tr1
#print axioms ThreeChains.Sit.tr2
#print axioms ThreeChains.Sit.sq_ne
#print axioms ThreeChains.Sit.int_changes
#print axioms ThreeChains.ends_of
#print axioms ThreeChains.Sit.R0
#print axioms ThreeChains.Sit.same_or
#print axioms ThreeChains.endsA
#print axioms ThreeChains.endsB
#print axioms ThreeChains.endsC
#print axioms ThreeChains.Sit.form
#print axioms ThreeChains.two_steps
#print axioms ThreeChains.den_add
#print axioms ThreeChains.even_of_same
#print axioms ThreeChains.Cen.other
#print axioms ThreeChains.res_of
#print axioms ThreeChains.Sit.c12
#print axioms ThreeChains.Ends.one_iff
#print axioms ThreeChains.resA
#print axioms ThreeChains.resB
#print axioms ThreeChains.resC
#print axioms ThreeChains.three_chains
#print axioms ThreeChains.axes_of_frame
#print axioms ThreeChains.noDouble
#print axioms ThreeChains.count
#print axioms ThreeChains.many
#print axioms ThreeChains.exists_sit
#print axioms ThreeChains.theorem107l
#print axioms ThreeChains.recovered_29
#print axioms ThreeChains.recovered_26
#print axioms ThreeChains.order_30
#print axioms ThreeChains.order_31
end

section
#print axioms TwoInteriors.covered
#print axioms TwoInteriors.sum_mul
#print axioms TwoInteriors.sum_all
#print axioms TwoInteriors.ones_twos
#print axioms TwoInteriors.mate_rule
#print axioms TwoInteriors.old_rule
#print axioms TwoInteriors.counts
#print axioms TwoInteriors.inputZero
#print axioms TwoInteriors.oneCritical
#print axioms TwoInteriors.six_stay
#print axioms TwoInteriors.of_part
#print axioms TwoInteriors.oneInterior
#print axioms TwoInteriors.sgn
#print axioms TwoInteriors.isym
#print axioms TwoInteriors.miss
#print axioms TwoInteriors.frame_at
#print axioms TwoInteriors.positive_of
#print axioms TwoInteriors.Sit.le2
#print axioms TwoInteriors.Sit.int
#print axioms TwoInteriors.Sit.dis
#print axioms TwoInteriors.Sit.neF
#print axioms TwoInteriors.Sit.mate
#print axioms TwoInteriors.Sit.mate_base
#print axioms TwoInteriors.Sit.pairs
#print axioms TwoInteriors.Sit.apart
#print axioms TwoInteriors.Sit.side
#print axioms TwoInteriors.Sit.fresh_indep
#print axioms TwoInteriors.Sit.twice
#print axioms TwoInteriors.Sit.link
#print axioms TwoInteriors.Sit.signs
#print axioms TwoInteriors.Sit.octant
#print axioms TwoInteriors.Sit.sole
#print axioms TwoInteriors.Sit.few
#print axioms TwoInteriors.Sit.rows
#print axioms TwoInteriors.Sit.mates
#print axioms TwoInteriors.Sit.total
#print axioms TwoInteriors.Sit.fresh_le
#print axioms TwoInteriors.Sit.input
#print axioms TwoInteriors.even_of_met
#print axioms TwoInteriors.Sit.ordinary
#print axioms TwoInteriors.Sit.without
#print axioms TwoInteriors.twoInterior
#print axioms TwoInteriors.soleBlocker
end

section
#print axioms SharedPerpendiculars.one_nbr
#print axioms SharedPerpendiculars.mem_left
#print axioms SharedPerpendiculars.card_left
#print axioms SharedPerpendiculars.exists_matching
#print axioms SharedPerpendiculars.matching_le
#print axioms SharedPerpendiculars.Table.table
#print axioms SharedPerpendiculars.Table.fifteen
#print axioms SharedPerpendiculars.exists_ranked
#print axioms SharedPerpendiculars.noExtra
#print axioms SharedPerpendiculars.isLineGraph
#print axioms SharedPerpendiculars.edges_of
#print axioms SharedPerpendiculars.fulls_eq
#print axioms SharedPerpendiculars.count
#print axioms SharedPerpendiculars.atMostFive
#print axioms SharedPerpendiculars.unhit
end

section
#print axioms FourGapGraphs.ok6
#print axioms FourGapGraphs.ok8
#print axioms FourGapGraphs.okt
#print axioms FourGapGraphs.rows3
#print axioms FourGapGraphs.rows4
#print axioms FourGapGraphs.two_of
#print axioms FourGapGraphs.of_ok
#print axioms FourGapGraphs.num_bit
#print axioms FourGapGraphs.three
#print axioms FourGapGraphs.four
#print axioms FourGapGraphs.cyc_iff3
#print axioms FourGapGraphs.cyc_iff4
#print axioms FourGapGraphs.theta_iff
#print axioms FourGapGraphs.pairs_le
#print axioms FourGapGraphs.small
#print axioms FourGapGraphs.block
#print axioms FourGapGraphs.gap_spec
#print axioms FourGapGraphs.ne_places
#print axioms FourGapGraphs.sep
#print axioms FourGapGraphs.mark_nxt
#print axioms FourGapGraphs.ne_nxt
#print axioms FourGapGraphs.loc_mark
#print axioms FourGapGraphs.loc_ins
#print axioms FourGapGraphs.ins_not
#print axioms FourGapGraphs.apart
#print axioms FourGapGraphs.Same.symm
#print axioms FourGapGraphs.left_mem
#print axioms FourGapGraphs.right_mem
#print axioms FourGapGraphs.ins_mem
#print axioms FourGapGraphs.consecutive
#print axioms FourGapGraphs.bridge
#print axioms FourGapGraphs.another
#print axioms FourGapGraphs.blk_of_path
#print axioms FourGapGraphs.blk_two
#print axioms FourGapGraphs.sum_next
#print axioms FourGapGraphs.starting
#print axioms FourGapGraphs.far
#print axioms FourGapGraphs.no_share
#print axioms FourGapGraphs.no_selection
#print axioms FourGapGraphs.excess
#print axioms FourGapGraphs.of_failure
#print axioms FourGapGraphs.marks_four
#print axioms FourGapGraphs.exact
#print axioms FourGapGraphs.hole
#print axioms FourGapGraphs.twice
end

section
#print axioms MissingSignPaths.U_pos
#print axioms MissingSignPaths.U_rec
#print axioms MissingSignPaths.U_lin
#print axioms MissingSignPaths.U_dif
#print axioms MissingSignPaths.U_far
#print axioms MissingSignPaths.U_big
#print axioms MissingSignPaths.Alt.pos
#print axioms MissingSignPaths.Alt.abs
#print axioms MissingSignPaths.Alt.slot
#print axioms MissingSignPaths.Alt.sign
#print axioms MissingSignPaths.Alt.no_chord
#print axioms MissingSignPaths.fl_sq
#print axioms MissingSignPaths.fl_self
#print axioms MissingSignPaths.fl_ne
#print axioms MissingSignPaths.exists_pl
#print axioms MissingSignPaths.normal
#print axioms MissingSignPaths.Ty.factor
#print axioms MissingSignPaths.Ty.unique
#print axioms MissingSignPaths.Ty.clash
#print axioms MissingSignPaths.Ty.common
#print axioms MissingSignPaths.Pl.thin
#print axioms MissingSignPaths.Pl.side
#print axioms MissingSignPaths.Pl.adjF
#print axioms MissingSignPaths.Pl.int_ne
#print axioms MissingSignPaths.Pl.axis_ty
#print axioms MissingSignPaths.Pl.interior
#print axioms MissingSignPaths.Pl.plane_ty
#print axioms MissingSignPaths.Pl.no_missing
#print axioms MissingSignPaths.Pl.no_mixed
#print axioms MissingSignPaths.Pl.two_planes
#print axioms MissingSignPaths.Pl.side_ty
#print axioms MissingSignPaths.Pl.common
#print axioms MissingSignPaths.Lab.symm
#print axioms MissingSignPaths.Lab.adj
#print axioms MissingSignPaths.Pl.lab_unique
#print axioms MissingSignPaths.Pl.lab_ty
#print axioms MissingSignPaths.Pl.lab_two
#print axioms MissingSignPaths.Pl.two_nbrs
#print axioms MissingSignPaths.Pl.degree_le
#print axioms MissingSignPaths.Pl.reach_ty
#print axioms MissingSignPaths.Pl.side_alg
#print axioms MissingSignPaths.Pl.path_alt
#print axioms MissingSignPaths.Pl.exists_planes
#print axioms MissingSignPaths.Pl.adj_coord
#print axioms MissingSignPaths.Pl.induced
#print axioms MissingSignPaths.Pl.acyclic
#print axioms MissingSignPaths.Pl.paths
#print axioms MissingSignPaths.mem_bases
#print axioms MissingSignPaths.base_of_mem
#print axioms MissingSignPaths.Pl.injF
#print axioms MissingSignPaths.Pl.bases_eq
#print axioms MissingSignPaths.Pl.frame_mem
#print axioms MissingSignPaths.Pl.met
#print axioms MissingSignPaths.Pl.old_rule
#print axioms MissingSignPaths.Pl.mate_rule
#print axioms MissingSignPaths.Pl.side_rule
#print axioms MissingSignPaths.Pl.card_mates
#print axioms MissingSignPaths.Pl.card_sides
#print axioms MissingSignPaths.Pl.count
#print axioms MissingSignPaths.deg_of_critical
#print axioms MissingSignPaths.Pl.mate_unique
#print axioms MissingSignPaths.Pl.touch
#print axioms MissingSignPaths.ra_ne
#print axioms MissingSignPaths.Pl.slot
#print axioms MissingSignPaths.Pl.slot_eq
#print axioms MissingSignPaths.Pl.contact
#print axioms MissingSignPaths.Pl.contact_ty
#print axioms MissingSignPaths.Pl.plane_perp
#print axioms MissingSignPaths.Pl.contact_perp
#print axioms MissingSignPaths.Pl.touch_once
#print axioms MissingSignPaths.Pl.pair_once
#print axioms MissingSignPaths.sg_iff
#print axioms MissingSignPaths.Pl.sg_side'
#print axioms MissingSignPaths.Pl.sg_side
#print axioms MissingSignPaths.Pl.perp_sign
#print axioms MissingSignPaths.Pl.pair_choice
#print axioms MissingSignPaths.Pl.un_plane
#print axioms MissingSignPaths.Pl.un_typed
#print axioms MissingSignPaths.Pl.un_one
#print axioms MissingSignPaths.Pl.select
#print axioms MissingSignPaths.Old.ax
#print axioms MissingSignPaths.Pl.has_side
#print axioms MissingSignPaths.Pl.un_reach
#print axioms MissingSignPaths.Pl.label_typed
#print axioms MissingSignPaths.Pl.two_types
#print axioms MissingSignPaths.Pl.ty_unique
#print axioms MissingSignPaths.Pl.no_reach
#print axioms MissingSignPaths.reach_of_card
#print axioms MissingSignPaths.reach4
#print axioms MissingSignPaths.reach3
#print axioms MissingSignPaths.Pl.two_of_three
#print axioms MissingSignPaths.Pl.four_of_one
#print axioms MissingSignPaths.Pl.three
#print axioms MissingSignPaths.exists_two
#print axioms MissingSignPaths.covered
#print axioms MissingSignPaths.kept_of_seven
#print axioms MissingSignPaths.paths_of
#print axioms MissingSignPaths.two_bases_of_old
#print axioms MissingSignPaths.theorem107p
end

section
#print axioms FourSignPaths.planes_same
#print axioms FourSignPaths.opp
#print axioms FourSignPaths.kept_of_planes
#print axioms MissingSignPaths.U_back
#print axioms MissingSignPaths.U_rep
#print axioms MissingSignPaths.U_log
#print axioms MissingSignPaths.U_ratio
#print axioms MissingSignPaths.Alt.sgnX
#print axioms MissingSignPaths.Alt.sgnY
#print axioms MissingSignPaths.Alt.rep
#print axioms MissingSignPaths.Alt.low
#print axioms MissingSignPaths.Alt.out
#print axioms MissingSignPaths.Alt.out'
#print axioms MissingSignPaths.Pl.extend
#print axioms MissingSignPaths.Out.reach
#print axioms MissingSignPaths.Pl.out_indep
#print axioms MissingSignPaths.Pl.out_cover
#print axioms MissingSignPaths.Pl.out_slot
#print axioms MissingSignPaths.Pl.out_D
#print axioms MissingSignPaths.Pl.contact_same
#print axioms MissingSignPaths.Pl.normal_eq
#print axioms MissingSignPaths.Pl.recip
#print axioms MissingSignPaths.Pl.single
#print axioms MissingSignPaths.Pl.blocker_eq
#print axioms MissingSignPaths.Pl.arm
#print axioms MissingSignPaths.Pl.cover
#print axioms MissingSignPaths.Pl.rep
#print axioms MissingSignPaths.Pl.plane_diff
#print axioms MissingSignPaths.Pl.ax_plane
#print axioms MissingSignPaths.Pl.ax_int
#print axioms MissingSignPaths.Pl.center
#print axioms MissingSignPaths.Pl.arrows
#print axioms MissingSignPaths.Pl.const
#print axioms MissingSignPaths.Pl.low
#print axioms MissingSignPaths.Pl.no_each
#print axioms MissingSignPaths.Pl.alt_indep
#print axioms MissingSignPaths.Pl.no_two
#print axioms MissingSignPaths.Pl.un_has
#print axioms MissingSignPaths.Pl.four
#print axioms FourSignPaths.exists_pl_of_loss
#print axioms FourSignPaths.theorem107q
end

section
#print axioms MissingSignPaths.U_mid
#print axioms MissingSignPaths.U_opp
#print axioms MissingSignPaths.U_strict
#print axioms MissingSignPaths.Alt.mid
#print axioms MissingSignPaths.parse
#print axioms MissingSignPaths.Pl.leaves_eq
#print axioms MissingSignPaths.Pl.leaves_sign
#print axioms MissingSignPaths.Pl.leaves_small
#print axioms MissingSignPaths.Pl.un_other
#print axioms MissingSignPaths.Pl.un_blocker
#print axioms MissingSignPaths.Pl.un_comp
#print axioms MissingSignPaths.Pl.assemble
#print axioms MissingSignPaths.Pl.good_one
#print axioms MissingSignPaths.Pl.pair_sel
#print axioms MissingSignPaths.Pl.old_mate
#print axioms MissingSignPaths.Pl.old_choice
#print axioms MissingSignPaths.Pl.un_unique
#print axioms MissingSignPaths.Pl.no_22
#print axioms MissingSignPaths.Pl.no_211
#print axioms MissingSignPaths.Pl.common_normal
#print axioms MissingSignPaths.Pl.no_111
#print axioms MissingSignPaths.Pl.no_11
#print axioms FourPathTypes.reps
#print axioms FourPathTypes.typed_of_four
#print axioms FourPathTypes.lists_of_four
#print axioms FourPathTypes.theorem107s
end

section
#print axioms FieldThroughThirty.input_of_loss
#print axioms FieldThroughThirty.field_of_generating
#print axioms FieldThroughThirty.theorem107r
#print axioms FieldThroughThirty.field_of_two_blockers
end

section
#print axioms FewMarksPair.marks_comm
#print axioms FewMarksPair.Compatible.symm
#print axioms FewMarksPair.deg_sum
#print axioms FewMarksPair.edges_sum
#print axioms FewMarksPair.two_zero
#print axioms FewMarksPair.sum_p
#print axioms FewMarksPair.low_pairs
#print axioms FewMarksPair.card_le_one'
#print axioms FewMarksPair.card_le_two'
#print axioms FewMarksPair.card_le_three'
#print axioms FewMarksPair.dl_eq
#print axioms FewMarksPair.arith_two
#print axioms FewMarksPair.arith_low
#print axioms FewMarksPair.arith_low'
#print axioms FewMarksPair.section_two
#print axioms FewMarksPair.Exc.symm
#print axioms FewMarksPair.exc_row
#print axioms FewMarksPair.arith_big
#print axioms FewMarksPair.arith_u
#print axioms FewMarksPair.arith_three
#print axioms FewMarksPair.section_three
#print axioms FewMarksPair.base_of
#print axioms FewMarksPair.Family.close
#print axioms FewMarksPair.al_in
#print axioms FewMarksPair.Family.al_out
#print axioms FewMarksPair.kk_eq
#print axioms FewMarksPair.Family.nbr_sum
#print axioms FewMarksPair.Family.marks_add
#print axioms FewMarksPair.Family.marks_common
#print axioms FewMarksPair.Family.marks_free
#print axioms FewMarksPair.Family.ords_le
#print axioms FewMarksPair.Family.order_eq
#print axioms FewMarksPair.ords_eq
#print axioms FewMarksPair.Family.sum_one
#print axioms FewMarksPair.off_diag
#print axioms FewMarksPair.Family.sum_two
#print axioms FewMarksPair.Family.sum_three
#print axioms FewMarksPair.two_cost
#print axioms FewMarksPair.Family.identity'
#print axioms FewMarksPair.sumO
#print axioms FewMarksPair.sumO2
#print axioms FewMarksPair.card_ord
#print axioms FewMarksPair.deg_ord
#print axioms FewMarksPair.sumI
#print axioms FewMarksPair.cost_nonneg
#print axioms FewMarksPair.Family.range_of_cost
#print axioms FewMarksPair.Family.outside_le
#print axioms FewMarksPair.dSum_nonneg
#print axioms FewMarksPair.Family.sum_pp
#print axioms FewMarksPair.Family.nine
#print axioms FewMarksPair.Family.deg
#print axioms FewMarksPair.Family.six
#print axioms FewMarksPair.no_triangle
#print axioms FewMarksPair.compat
#print axioms FewMarksPair.identity
#print axioms FewMarksPair.heavy_sum
#print axioms FewMarksPair.inequality
#print axioms FewMarksPair.Family.not_one
#print axioms FewMarksPair.six_of_none
#print axioms FewMarksPair.theorem107u
#print axioms FewMarksPair.unique_of_rays
#print axioms FewMarksPair.missing
#print axioms FewMarksPair.missing_card
#print axioms FewMarksPair.otherRows
#print axioms FewMarksPair.looseRow
end

section
#print axioms FewMarksThirty.deg_two
#print axioms FewMarksThirty.deg_pos
#print axioms FewMarksThirty.deg_ge_two
#print axioms FewMarksThirty.Four.symm
#print axioms FewMarksThirty.core
#print axioms FewMarksThirty.shape
#print axioms FewMarksThirty.Covered.fulls0
#print axioms FewMarksThirty.Covered.looses0
#print axioms FewMarksThirty.Covered.extras0
#print axioms FewMarksThirty.Covered.nineOrd
#print axioms FewMarksThirty.Covered.deg_le
#print axioms FewMarksThirty.Covered.sum_deg
#print axioms FewMarksThirty.Covered.four
#print axioms FewMarksThirty.pairAtThirty
#print axioms FewMarksThirty.twelveMet
#print axioms FewMarksThirty.critical
#print axioms FewMarksThirty.no_ordinary
#print axioms FewMarksThirty.sumB
#print axioms FewMarksThirty.smallK
end

section
#print axioms FewMarksFlat.family
#print axioms FewMarksFlat.available
#print axioms FewMarksFlat.contact_sum
#print axioms FewMarksFlat.miss_extra
#print axioms FewMarksFlat.miss_mate
#print axioms FewMarksFlat.twice_le
#print axioms FewMarksFlat.kk_load
#print axioms FewMarksFlat.hmates_le
#print axioms FewMarksFlat.input
#print axioms FewMarksFlat.zeta_le
#print axioms FewMarksFlat.Nu.eq
#print axioms FewMarksFlat.theorem107v
#print axioms FewMarksFlat.available_flat
end

section
#print axioms FourMarksNine.expand
#print axioms FourMarksNine.inner_expand
#print axioms FourMarksNine.Marks.swap
#print axioms FourMarksNine.Marks.ex
#print axioms FourMarksNine.Marks.zero
#print axioms FourMarksNine.Marks.core
#print axioms FourMarksNine.Marks.two
#print axioms FourMarksNine.Marks.section_two
#print axioms FourMarksNine.gt_sq
#print axioms FourMarksNine.gt_lt
#print axioms FourMarksNine.inner_cyc
#print axioms FourMarksNine.coord_cyc
#print axioms FourMarksNine.eq_of_coords
#print axioms FourMarksNine.third
#print axioms FourMarksNine.circulant
#print axioms FourMarksNine.marks_of_stars
#print axioms FourMarksNine.Nine.three
#print axioms FourMarksNine.sum_times
#print axioms FourMarksNine.Nine.total
#print axioms FourMarksNine.Nine.once_card
#print axioms FourMarksNine.once_list
#print axioms FourMarksNine.card_self
#print axioms FourMarksNine.mark_mk
#print axioms FourMarksNine.mark_av
#print axioms FourMarksNine.mark_repair
#print axioms FourMarksNine.mark_sz
#print axioms FourMarksNine.Nine.cnt_sum
#print axioms FourMarksNine.mark_cnt
#print axioms FourMarksNine.uniq
#print axioms FourMarksNine.not_third
#print axioms FourMarksNine.has_once
#print axioms FourMarksNine.four_marks
#print axioms FourMarksNine.not_stars
#print axioms FourMarksNine.theorem107w
#print axioms FourMarksNine.not_pentagon
#print axioms FourMarksNine.nine_missed
#print axioms FourMarksNine.extend
#print axioms FourMarksNine.pad
#print axioms FourMarksNine.smallZeta
end

section
#print axioms NineInPaths.exists_normal
#print axioms NineInPaths.eight_direction
#print axioms NineInPaths.nm_erase
#print axioms NineInPaths.union_erase
#print axioms NineInPaths.repair_of_empty
#print axioms NineInPaths.many_of_fail
#print axioms NineInPaths.outside_of_fail
#print axioms NineInPaths.total_twice
#print axioms NineInPaths.rep_mark
#print axioms NineInPaths.reduce
#print axioms NineInPaths.rep_le
#print axioms NineInPaths.theorem090g
#print axioms NineInPaths.pair_lists
#print axioms NineInPaths.bases_of
#print axioms NineInPaths.zeta_four
#print axioms NineInPaths.hardPatterns
end

section
#print axioms FiveRepeats.inter_le
#print axioms FiveRepeats.two_centres
#print axioms FiveRepeats.theorem107x
#print axioms FiveRepeats.nineteen
#print axioms FiveRepeats.specifiedPair
end

section
#print axioms OptimalMiss.met_eq
#print axioms OptimalMiss.lowerBound
#print axioms OptimalMiss.vac_card
#print axioms OptimalMiss.best_of
#print axioms OptimalMiss.fullMet
#print axioms OptimalMiss.theorem097j
end

section
#print axioms GeneratingMinimum.no_ks
#print axioms GeneratingMinimum.Exc.injF
#print axioms GeneratingMinimum.Exc.mem
#print axioms GeneratingMinimum.mem_rg
#print axioms GeneratingMinimum.Exc.only
#print axioms GeneratingMinimum.Exc.disj
#print axioms GeneratingMinimum.Exc.cardF
#print axioms GeneratingMinimum.put_back
#print axioms GeneratingMinimum.rest_card
#print axioms GeneratingMinimum.adj_rest
#print axioms GeneratingMinimum.rest_rays
#print axioms GeneratingMinimum.lift
#print axioms GeneratingMinimum.with_zero
#print axioms GeneratingMinimum.alone091
#print axioms GeneratingMinimum.with_one
#print axioms GeneratingMinimum.noContact
#print axioms GeneratingMinimum.six_bases
#print axioms GeneratingMinimum.oneException
#print axioms GeneratingMinimum.misses
#print axioms GeneratingMinimum.exc_of
#print axioms GeneratingMinimum.shared_of
#print axioms GeneratingMinimum.best_mk
#print axioms GeneratingMinimum.theorem097k
end

section
#print axioms NoFourfoldRay.uniq
#print axioms NoFourfoldRay.side_of
#print axioms NoFourfoldRay.two_extras
#print axioms NoFourfoldRay.second_mate
#print axioms NoFourfoldRay.other_base
#print axioms NoFourfoldRay.side_counts
#print axioms NoFourfoldRay.theorem092h
#print axioms NoFourfoldRay.consequences
end

section
#print axioms RotatingSectors.den_pos
#print axioms RotatingSectors.exp2
#print axioms RotatingSectors.g_deriv
#print axioms RotatingSectors.g1_deriv
#print axioms RotatingSectors.g_cont
#print axioms RotatingSectors.g1_cont
#print axioms RotatingSectors.g2_cont
#print axioms RotatingSectors.g_pos
#print axioms RotatingSectors.g1_neg
#print axioms RotatingSectors.g2_nonneg
#print axioms RotatingSectors.g_zero
#print axioms RotatingSectors.g_anti
#print axioms RotatingSectors.g_neg
#print axioms RotatingSectors.cos_pos'
#print axioms RotatingSectors.logcos_deriv
#print axioms RotatingSectors.tangent
#print axioms RotatingSectors.tan_nonneg'
#print axioms RotatingSectors.two_sig_le
#print axioms RotatingSectors.sig_zero
#print axioms RotatingSectors.sig_ge
#print axioms RotatingSectors.sig_nonneg
#print axioms RotatingSectors.sig_deriv
#print axioms RotatingSectors.pp_deriv
#print axioms RotatingSectors.sig_mono
#print axioms RotatingSectors.kk_cont
#print axioms RotatingSectors.int_lin
#print axioms RotatingSectors.int_two
#print axioms RotatingSectors.int_kk
#print axioms RotatingSectors.contOn
#print axioms RotatingSectors.mm_cont
#print axioms RotatingSectors.mm_nonneg
#print axioms RotatingSectors.change
#print axioms RotatingSectors.jj_cont
#print axioms RotatingSectors.total
#print axioms RotatingSectors.good
#print axioms RotatingSectors.up_sum
#print axioms RotatingSectors.th_facts
#print axioms RotatingSectors.tay_le
#print axioms RotatingSectors.two_g
#print axioms RotatingSectors.jj_step
#print axioms RotatingSectors.jj_sum
#print axioms RotatingSectors.mass_le
#print axioms RotatingSectors.frac_nonneg
#print axioms RotatingSectors.frac_le_one
#print axioms RotatingSectors.kk_le
#print axioms RotatingSectors.far
#print axioms RotatingSectors.cos_dist
#print axioms RotatingSectors.average
#print axioms RotatingSectors.exists_normal
#print axioms RotatingSectors.frame
#print axioms RotatingSectors.fr_mem
#print axioms RotatingSectors.low_le
#print axioms RotatingSectors.low_cont
#print axioms RotatingSectors.apart
#print axioms RotatingSectors.low_int
#print axioms RotatingSectors.err_tendsto
#print axioms RotatingSectors.sig_large
#print axioms RotatingSectors.coords
#print axioms RotatingSectors.exists_coord
#print axioms RotatingSectors.proj_norm
#print axioms RotatingSectors.theorem107zk
#print axioms RotatingSectors.proj_base
#print axioms RotatingSectors.count_le
#print axioms RotatingSectors.test
#print axioms RotatingSectors.fourteen
#print axioms RotatingSectors.prescribed
#print axioms RotatingSectors.random
end

section
#print axioms ThreeRepeats.theorem107z
#print axioms ThreeRepeats.other
#print axioms ThreeRepeats.pendants
#print axioms ThreeRepeats.mem_nb
#print axioms ThreeRepeats.three
#print axioms ThreeRepeats.missed_mem
#print axioms ThreeRepeats.missed_comm
#print axioms ThreeRepeats.common_hit
#print axioms ThreeRepeats.mate_missed
#print axioms ThreeRepeats.numbers
#print axioms ThreeRepeats.zetaLe
#print axioms ThreeRepeats.rep_ord
#print axioms ThreeRepeats.near
#print axioms ThreeRepeats.pend_missed
#print axioms ThreeRepeats.cond_pairs
#print axioms ThreeRepeats.ord_mark
#print axioms ThreeRepeats.conditions
#print axioms ThreeRepeats.zetaFive
end

section
#print axioms DoubleMisses.parity
#print axioms DoubleMisses.split
#print axioms DoubleMisses.paths
#print axioms DoubleMisses.cover_of_hall
#print axioms DoubleMisses.mem_miss
#print axioms DoubleMisses.prices
#print axioms DoubleMisses.Pair.symm
#print axioms DoubleMisses.Pair.mem
#print axioms DoubleMisses.cover
#print axioms DoubleMisses.fifteen
#print axioms DoubleMisses.single
end

section
#print axioms OrdinaryPairsExtend.full_of_rep
#print axioms OrdinaryPairsExtend.exists_once
#print axioms OrdinaryPairsExtend.padded
#print axioms OrdinaryPairsExtend.fourRepeats
#print axioms OrdinaryPairsExtend.everyPair
#print axioms OrdinaryPairsExtend.everyPair'
end

section
#print axioms FifteenOff.J_nonneg
#print axioms FifteenOff.prune
#print axioms FifteenOff.ord_le
#print axioms FifteenOff.ord50
#print axioms FifteenOff.ord30
#print axioms FifteenOff.levels
#print axioms FifteenOff.first
#print axioms FifteenOff.third
#print axioms FifteenOff.second
#print axioms FifteenOff.with_u
#print axioms FifteenOff.slots
#print axioms FifteenOff.prescribed15
#print axioms FifteenOff.duality
#print axioms FifteenOff.distribution
#print axioms FifteenOff.Pair2.symm
#print axioms FifteenOff.Pair2.mem
#print axioms FifteenOff.prices2
#print axioms FifteenOff.sixteen
end

section
#print axioms MajorityOfCaps.reach_values
#print axioms MajorityOfCaps.cap_safe
#print axioms MajorityOfCaps.safe
#print axioms MajorityOfCaps.mem_cap_smul
#print axioms MajorityOfCaps.units
#print axioms MajorityOfCaps.one_one
#print axioms MajorityOfCaps.zero_zero
#print axioms MajorityOfCaps.one_zero
#print axioms MajorityOfCaps.two
#print axioms MajorityOfCaps.prescriptions
#print axioms MajorityOfCaps.reach_large
#print axioms MajorityOfCaps.traces
#print axioms MajorityOfCaps.maximal
end

section
#print axioms FourMarksRepair.repair_of_two
#print axioms FourMarksRepair.many_four
#print axioms FourMarksRepair.nineteen
#print axioms FourMarksRepair.fourMarks
#print axioms FourMarksRepair.extend'
end

section
#print axioms ProjectChoice.cr_zero
#print axioms ProjectChoice.onePlane
#print axioms ProjectChoice.missed_mem
#print axioms ProjectChoice.missed_nine
#print axioms ProjectChoice.good_of_repair
#print axioms ProjectChoice.eighteenAvailable
#print axioms ProjectChoice.fourTwice
end

section
#print axioms FourInteriors.theorem092i
end

section
#print axioms PairsAtThirty.nineOrdinary
#print axioms PairsAtThirty.family
#print axioms PairsAtThirty.criterion
end

section
#print axioms SqrtSixException.t_sq
#print axioms SqrtSixException.val_mu
#print axioms SqrtSixException.val_add
#print axioms SqrtSixException.val_sub
#print axioms SqrtSixException.t_irr
#print axioms SqrtSixException.val_zero
#print axioms SqrtSixException.inner_X
#print axioms SqrtSixException.dots
#print axioms SqrtSixException.minors
#print axioms SqrtSixException.nonzero
#print axioms SqrtSixException.rays
#print axioms SqrtSixException.adj
#print axioms SqrtSixException.nb_spec
#print axioms SqrtSixException.and_ne
#print axioms SqrtSixException.lb_spec
#print axioms SqrtSixException.lb_bit
#print axioms SqrtSixException.met_le
#print axioms SqrtSixException.best_le
#print axioms SqrtSixException.seven
#print axioms SqrtSixException.example18
end

section
#print axioms WeightedCircle.initial
#print axioms WeightedCircle.two_ends
#print axioms WeightedCircle.gg_near
#print axioms WeightedCircle.windows
#print axioms WeightedCircle.measurable_count
#print axioms WeightedCircle.measurable_clip
#print axioms WeightedCircle.clip_nonneg
#print axioms WeightedCircle.clip_le
#print axioms WeightedCircle.measurable_W
#print axioms WeightedCircle.int_clip
#print axioms WeightedCircle.W_nonneg
#print axioms WeightedCircle.W_le
#print axioms WeightedCircle.int_W
#print axioms WeightedCircle.W_periodic
#print axioms WeightedCircle.below
#print axioms WeightedCircle.ends_cont
#print axioms WeightedCircle.W_windows
#print axioms WeightedCircle.shift_sum
#print axioms WeightedCircle.ends_turn
#print axioms WeightedCircle.one_window
#print axioms WeightedCircle.int_turn
#print axioms WeightedCircle.beats_neg
#print axioms WeightedCircle.beats_le
#print axioms WeightedCircle.split_clip
#print axioms WeightedCircle.sh_clip
#print axioms WeightedCircle.order_inequality
#print axioms WeightedCircle.line_angle
#print axioms WeightedCircle.exists_list
#print axioms WeightedCircle.measurable_beats
#print axioms WeightedCircle.clip_any
#print axioms WeightedCircle.loss_few
#print axioms WeightedCircle.beats_eq
#print axioms WeightedCircle.exists_pole
#print axioms WeightedCircle.weighted_circle
#print axioms WeightedCircle.uncolourable_cost
#print axioms WeightedCircle.ft_concave
#print axioms WeightedCircle.loss_equal
#print axioms WeightedCircle.weighted_circle_equal
end

section
#print axioms LayersOfWeight.ft_pi
#print axioms LayersOfWeight.ft_zero
#print axioms LayersOfWeight.ft_le_half
#print axioms LayersOfWeight.ft_diff
#print axioms LayersOfWeight.tangent
#print axioms LayersOfWeight.support
#print axioms LayersOfWeight.pp_convex
#print axioms LayersOfWeight.pp_anti
#print axioms LayersOfWeight.pp_cap
#print axioms LayersOfWeight.root
#print axioms LayersOfWeight.pp_eq
#print axioms LayersOfWeight.pp_ge
#print axioms LayersOfWeight.pp_le
#print axioms LayersOfWeight.table
#print axioms LayersOfWeight.ord_edges
#print axioms LayersOfWeight.layers_total
#print axioms LayersOfWeight.layers_pairs
#print axioms LayersOfWeight.one_term
#print axioms LayersOfWeight.first
#print axioms LayersOfWeight.second
#print axioms LayersOfWeight.layer_bound
#print axioms LayersOfWeight.sixty_eight
#print axioms LayersOfWeight.sub_rays
#print axioms LayersOfWeight.edges_le
#print axioms LayersOfWeight.edges_pairs
#print axioms LayersOfWeight.six
#print axioms LayersOfWeight.weight27
#print axioms LayersOfWeight.sq_sum
#print axioms LayersOfWeight.conv
#print axioms LayersOfWeight.decr
#print axioms LayersOfWeight.chord
#print axioms LayersOfWeight.weight30
#print axioms LayersOfWeight.weight31
#print axioms LayersOfWeight.reduce
#print axioms LayersOfWeight.count_times
#print axioms LayersOfWeight.weight_hits
#print axioms LayersOfWeight.free_total
#print axioms LayersOfWeight.avoid
#print axioms LayersOfWeight.repair_ten
#print axioms LayersOfWeight.repair_eleven
#print axioms LayersOfWeight.mem_miss
#print axioms LayersOfWeight.extend
end

section
#print axioms EdgeAdditions.at_pi
#print axioms EdgeAdditions.at_nat
#print axioms EdgeAdditions.Ring.pos
#print axioms EdgeAdditions.Ring.shift
#print axioms EdgeAdditions.ring_of_list
#print axioms EdgeAdditions.Ring.unique
#print axioms EdgeAdditions.at_add
#print axioms EdgeAdditions.Ring.after
#print axioms EdgeAdditions.frame_neg
#print axioms EdgeAdditions.Ring.corner
#print axioms EdgeAdditions.in_of_corner
#print axioms EdgeAdditions.polar
#print axioms EdgeAdditions.tan_half_mul_sin
#print axioms EdgeAdditions.planar
#print axioms EdgeAdditions.strength_of
#print axioms EdgeAdditions.unit_cs
#print axioms EdgeAdditions.region_facts
#print axioms EdgeAdditions.normals
#print axioms EdgeAdditions.region_iff
#print axioms EdgeAdditions.measurable_region
#print axioms EdgeAdditions.measurable_tri
#print axioms EdgeAdditions.volume_tri
#print axioms EdgeAdditions.share
#print axioms EdgeAdditions.orth_of_corner
#print axioms EdgeAdditions.facts
#print axioms EdgeAdditions.compatible
#print axioms EdgeAdditions.determined
#print axioms EdgeAdditions.at_pole
#print axioms EdgeAdditions.winners_and_additions
#print axioms EdgeAdditions.slope_le
#print axioms EdgeAdditions.gg_anti
#print axioms EdgeAdditions.charge_nonneg
#print axioms EdgeAdditions.charge_anti
#print axioms EdgeAdditions.gg_drop
#print axioms EdgeAdditions.charge_sq
#print axioms EdgeAdditions.sin_lo
#print axioms EdgeAdditions.sin_hi
#print axioms EdgeAdditions.cos_hi
#print axioms EdgeAdditions.cos_lo'
#print axioms EdgeAdditions.tabCheck_true
#print axioms EdgeAdditions.tan_tab
#print axioms EdgeAdditions.bend_num
#print axioms EdgeAdditions.coef
#print axioms EdgeAdditions.q18
#print axioms EdgeAdditions.q30
#print axioms EdgeAdditions.q36
#print axioms EdgeAdditions.q45
#print axioms EdgeAdditions.cellCheck_true
#print axioms EdgeAdditions.cot_half
#print axioms EdgeAdditions.csc_half
#print axioms EdgeAdditions.cot_anti
#print axioms EdgeAdditions.csc_anti
#print axioms EdgeAdditions.ca_le
#print axioms EdgeAdditions.cb_le
#print axioms EdgeAdditions.local_bound
#print axioms EdgeAdditions.gap_mem
#print axioms EdgeAdditions.comparison_estimate
end

section
#print axioms OneDoubledRay.p4
#print axioms OneDoubledRay.p6
#print axioms OneDoubledRay.p5
#print axioms OneDoubledRay.p3
#print axioms OneDoubledRay.p7
#print axioms OneDoubledRay.p72
#print axioms OneDoubledRay.p92
#print axioms OneDoubledRay.p112
#print axioms OneDoubledRay.gain_four
#print axioms OneDoubledRay.gain_six
#print axioms OneDoubledRay.gain_conv
#print axioms OneDoubledRay.gain_left
#print axioms OneDoubledRay.gain_right
#print axioms OneDoubledRay.gain_three
#print axioms OneDoubledRay.gain_seven
#print axioms OneDoubledRay.gain_half7
#print axioms OneDoubledRay.gain_le_three
#print axioms OneDoubledRay.gain_le_half7
#print axioms OneDoubledRay.gain_ge_seven
#print axioms OneDoubledRay.gain_half
#print axioms OneDoubledRay.deficit
#print axioms OneDoubledRay.slope
#print axioms OneDoubledRay.gg_sq
#print axioms OneDoubledRay.ft_seven
#print axioms OneDoubledRay.short_gap
#print axioms OneDoubledRay.exists_split
#print axioms OneDoubledRay.half_ge
#print axioms OneDoubledRay.half_eq
#print axioms OneDoubledRay.line_mid
#print axioms OneDoubledRay.gain_part
#print axioms OneDoubledRay.Split.score
#print axioms OneDoubledRay.deg_nbrs
#print axioms OneDoubledRay.common
#print axioms OneDoubledRay.wt_total
#print axioms OneDoubledRay.deg_total
#print axioms OneDoubledRay.deg_eight
#print axioms OneDoubledRay.eighteen
#print axioms OneDoubledRay.four
#print axioms OneDoubledRay.sum_diff
#print axioms OneDoubledRay.sum_sides
#print axioms OneDoubledRay.ch_nonneg
#print axioms OneDoubledRay.charges
#print axioms OneDoubledRay.mixed
#print axioms OneDoubledRay.gain_five
#print axioms OneDoubledRay.gain_nat
#print axioms OneDoubledRay.len_deg
#print axioms OneDoubledRay.excess_ge
#print axioms OneDoubledRay.total
#print axioms OneDoubledRay.gaps_all
#print axioms OneDoubledRay.side_end
#print axioms OneDoubledRay.one_doubled
#print axioms OneDoubledRay.weight_avail
#print axioms OneDoubledRay.repair_29
#print axioms OneDoubledRay.avail_le
#print axioms OneDoubledRay.extend_from
#print axioms OneDoubledRay.extend_31
end

section
#print axioms ThreeMarks.ne_of_orth
#print axioms ThreeMarks.once
#print axioms ThreeMarks.across_le
#print axioms ThreeMarks.unit_line
#print axioms ThreeMarks.numbers
#print axioms ThreeMarks.plane_case
#print axioms ThreeMarks.disjoint_case
#print axioms ThreeMarks.three_marks
#print axioms ThreeMarks.extend_three
end

section
#print axioms WeightTwentyThree.every_sound
#print axioms WeightTwentyThree.ok16
#print axioms WeightTwentyThree.ok19
#print axioms WeightTwentyThree.Ok.six
#print axioms WeightTwentyThree.Ok.edge
#print axioms WeightTwentyThree.Ok.lt
#print axioms WeightTwentyThree.quad
#print axioms WeightTwentyThree.few
#print axioms WeightTwentyThree.twenty
#print axioms WeightTwentyThree.twenty_up
#print axioms WeightTwentyThree.mem_nbrs
#print axioms WeightTwentyThree.Flat.degree
#print axioms WeightTwentyThree.mem_rest
#print axioms WeightTwentyThree.Flat.split
#print axioms WeightTwentyThree.base_map
#print axioms WeightTwentyThree.tau_sub
#print axioms WeightTwentyThree.Flat.adjoin
#print axioms WeightTwentyThree.base3
#print axioms WeightTwentyThree.six_avoids
#print axioms WeightTwentyThree.edge_covered
#print axioms WeightTwentyThree.six_any
#print axioms WeightTwentyThree.Flat.local
#print axioms WeightTwentyThree.Flat.four
#print axioms WeightTwentyThree.flat
end

section
#print axioms OneIsolatedTriple.threeTwice
#print axioms OneIsolatedTriple.times_two
#print axioms OneIsolatedTriple.two_ordinary
end

section
#print axioms EightAtTwentyThree.eight
#print axioms EightAtTwentyThree.cap
#print axioms EightAtTwentyThree.all_weights
#print axioms EightAtTwentyThree.third
#print axioms EightAtTwentyThree.saturated
#print axioms EightAtTwentyThree.external
#print axioms EightAtTwentyThree.adjoin
#print axioms EightAtTwentyThree.twenty_six
#print axioms EightAtTwentyThree.list_system
#print axioms EightAtTwentyThree.sum_avail
#print axioms EightAtTwentyThree.lift
#print axioms EightAtTwentyThree.four_marks
#print axioms EightAtTwentyThree.failure
#print axioms EightAtTwentyThree.weight_22
#print axioms EightAtTwentyThree.prescribe
#print axioms EightAtTwentyThree.prescribe_external
end

section
#print axioms DisjointAtTwentyThree.sym
#print axioms DisjointAtTwentyThree.base_mem
#print axioms DisjointAtTwentyThree.no_base
#print axioms DisjointAtTwentyThree.square
#print axioms DisjointAtTwentyThree.Unit23.triangle
#print axioms DisjointAtTwentyThree.Unit23.uncovered
#print axioms DisjointAtTwentyThree.two_edges
#print axioms DisjointAtTwentyThree.exists_centre
#print axioms DisjointAtTwentyThree.unit_run
#print axioms DisjointAtTwentyThree.disjoint_bases
end

section
#print axioms FiveExternalRays.edge_any
#print axioms FiveExternalRays.label_free
#print axioms FiveExternalRays.label_apart
#print axioms FiveExternalRays.join
#print axioms FiveExternalRays.two_labels
#print axioms FiveExternalRays.twenty_six_sharp
end

section
#print axioms NineteenAvailable.nineteen_available
#print axioms NineteenAvailable.times_two
#print axioms NineteenAvailable.two_ordinary
end

section
#print axioms ThreeUnitLabels.insert_indep
#print axioms ThreeUnitLabels.lower
#print axioms ThreeUnitLabels.times_pos
#print axioms ThreeUnitLabels.free_avail
#print axioms ThreeUnitLabels.no_more
#print axioms ThreeUnitLabels.sum_free
#print axioms ThreeUnitLabels.weight_eq
#print axioms ThreeUnitLabels.first_step
#print axioms ThreeUnitLabels.self_label
#print axioms ThreeUnitLabels.after
#print axioms ThreeUnitLabels.two_triples
#print axioms ThreeUnitLabels.neighbours
#print axioms ThreeUnitLabels.through_22
end

section
#print axioms TwentyAvailable.mem_av
#print axioms TwentyAvailable.mem_rep
#print axioms TwentyAvailable.weights
#print axioms TwentyAvailable.degree_three
#print axioms TwentyAvailable.same_times
#print axioms TwentyAvailable.two_choices
#print axioms TwentyAvailable.threefold
end

section
#print axioms DegreeAtTwentyTwo.low_le
#print axioms DegreeAtTwentyTwo.low_total
#print axioms DegreeAtTwentyTwo.restore
#print axioms DegreeAtTwentyTwo.sixteen_support
#print axioms DegreeAtTwentyTwo.five_of
#print axioms DegreeAtTwentyTwo.System.sym
#print axioms DegreeAtTwentyTwo.System.three_two
#print axioms DegreeAtTwentyTwo.System.axes
#print axioms DegreeAtTwentyTwo.System.seventeen
#print axioms DegreeAtTwentyTwo.degree
#print axioms DegreeAtTwentyTwo.consequence
end

section
#print axioms PrimeRetraction.ball2_eq
#print axioms PrimeRetraction.volume_ball2
#print axioms PrimeRetraction.ball2_convex
#print axioms PrimeRetraction.short
#print axioms PrimeRetraction.dot_comm
#print axioms PrimeRetraction.ext3
#print axioms PrimeRetraction.integral
#print axioms PrimeRetraction.exists_mul
#print axioms PrimeRetraction.base
#print axioms PrimeRetraction.comb
#print axioms PrimeRetraction.two_units
#print axioms PrimeRetraction.dot_sum
#print axioms PrimeRetraction.dot_perm
#print axioms PrimeRetraction.cell_perm
#print axioms PrimeRetraction.frame
#print axioms PrimeRetraction.mem_box
#print axioms PrimeRetraction.pairs_ok
#print axioms PrimeRetraction.orbit_ok
#print axioms PrimeRetraction.vec_eta
#print axioms PrimeRetraction.pairs
#print axioms PrimeRetraction.orbit
#print axioms PrimeRetraction.smul_apply'
#print axioms PrimeRetraction.coords
#print axioms PrimeRetraction.parallel
#print axioms PrimeRetraction.mem_smul
#print axioms PrimeRetraction.half_turn
#print axioms PrimeRetraction.exists_step
#print axioms PrimeRetraction.turn_step
#print axioms PrimeRetraction.self_mem
#print axioms PrimeRetraction.same_cell
#print axioms PrimeRetraction.level_dvd
#print axioms PrimeRetraction.div_dot
#print axioms PrimeRetraction.div_level
#print axioms PrimeRetraction.turn_level
#print axioms PrimeRetraction.red_short
#print axioms PrimeRetraction.red_orth
#print axioms PrimeRetraction.red_neg
#print axioms PrimeRetraction.level_spec
#print axioms PrimeRetraction.level_zero
#print axioms PrimeRetraction.retraction_of_steps
#print axioms PrimeRetraction.retraction
#print axioms PrimeRetraction.retraction_two
#print axioms PrimeRetraction.thirty
end

section
#print axioms OverlapCertificate.loss_nonneg
#print axioms OverlapCertificate.norm_le_iff
#print axioms OverlapCertificate.overlap_zero
#print axioms OverlapCertificate.overlap
#print axioms OverlapCertificate.atom_meas
#print axioms OverlapCertificate.atom_sum
#print axioms OverlapCertificate.mixture
#print axioms OverlapCertificate.sumTo_eq
#print axioms OverlapCertificate.allTo_spec
#print axioms OverlapCertificate.pairs_ok
#print axioms OverlapCertificate.rows_ok
#print axioms OverlapCertificate.mass_sum
#print axioms OverlapCertificate.right_ok
#print axioms OverlapCertificate.left_ok
#print axioms OverlapCertificate.tang_ok
#print axioms OverlapCertificate.arctan_series
#print axioms OverlapCertificate.growth
#print axioms OverlapCertificate.arcsin_tangent
#print axioms OverlapCertificate.div_cast_le
#print axioms OverlapCertificate.exp_low
#print axioms OverlapCertificate.exp_high
#print axioms OverlapCertificate.angle_of_cos
#print axioms OverlapCertificate.table
#print axioms OverlapCertificate.ble_iff
#print axioms OverlapCertificate.z_deriv
#print axioms OverlapCertificate.z_deriv2
#print axioms OverlapCertificate.z_pos
#print axioms OverlapCertificate.z_lt
#print axioms OverlapCertificate.z_half
#print axioms OverlapCertificate.z_mono
#print axioms OverlapCertificate.chord_left
#print axioms OverlapCertificate.chord_right
#print axioms OverlapCertificate.row
#print axioms OverlapCertificate.quot_mem
#print axioms OverlapCertificate.lv_mem
#print axioms OverlapCertificate.rv_mem
#print axioms OverlapCertificate.frac_mem
#print axioms OverlapCertificate.node_lv
#print axioms OverlapCertificate.node_rv
#print axioms OverlapCertificate.exp_steps
#print axioms OverlapCertificate.at_right
#print axioms OverlapCertificate.at_left
#print axioms OverlapCertificate.wgt_sum
#print axioms OverlapCertificate.wgt_nonneg
#print axioms OverlapCertificate.marginal
#print axioms OverlapCertificate.corner_nonneg
#print axioms OverlapCertificate.corner_comm
#print axioms OverlapCertificate.term_b
#print axioms OverlapCertificate.term_a
#print axioms OverlapCertificate.term_ge
#print axioms OverlapCertificate.corner_sum
#print axioms OverlapCertificate.corners
#print axioms OverlapCertificate.loss_convex
#print axioms OverlapCertificate.row_le
#print axioms OverlapCertificate.pair_le
#print axioms OverlapCertificate.overlap_certificate
#print axioms OverlapCertificate.first
#print axioms OverlapCertificate.second
#print axioms OverlapCertificate.prescribed15
#print axioms OverlapCertificate.distribution
#print axioms OverlapCertificate.sixteen
#print axioms OverlapCertificate.three_marks
end

section
#print axioms FrameTree.IsVal.one
#print axioms FrameTree.IsVal.neg_one
#print axioms FrameTree.IsVal.neg
#print axioms FrameTree.IsVal.inv
#print axioms FrameTree.IsVal.div
#print axioms FrameTree.IsVal.sq
#print axioms FrameTree.Ge.mono
#print axioms FrameTree.ge_iff
#print axioms FrameTree.ge_self
#print axioms FrameTree.Ge.mul
#print axioms FrameTree.Ge.add
#print axioms FrameTree.Ge.neg
#print axioms FrameTree.Ge.sub
#print axioms FrameTree.IsVal.add_eq
#print axioms FrameTree.exists_prim
#print axioms FrameTree.det_trans
#print axioms FrameTree.det_comm
#print axioms FrameTree.det_self
#print axioms FrameTree.det_ge
#print axioms FrameTree.le_toEnd
#print axioms FrameTree.le_meet
#print axioms FrameTree.le_ht
#print axioms FrameTree.ge_comm
#print axioms FrameTree.meet_comm
#print axioms FrameTree.ht_comm
#print axioms FrameTree.meet_self
#print axioms FrameTree.meet_nonneg
#print axioms FrameTree.meet_le
#print axioms FrameTree.toEnd_le
#print axioms FrameTree.um_ppp
#print axioms FrameTree.um_ppe
#print axioms FrameTree.um_pep
#print axioms FrameTree.um_pee
#print axioms FrameTree.um_epe
#print axioms FrameTree.um_eee
#print axioms FrameTree.four
#print axioms FrameTree.four_pppp
#print axioms FrameTree.four_ppee
#print axioms FrameTree.four_pppe
#print axioms FrameTree.four_eeee
#print axioms FrameTree.d_nonneg
#print axioms FrameTree.d_self
#print axioms FrameTree.d_comm
#print axioms FrameTree.d_tri
#print axioms FrameTree.d_four
#print axioms FrameTree.geodesic
#print axioms FrameTree.median
#print axioms FrameTree.end_le
#print axioms FrameTree.dl_nonneg
#print axioms FrameTree.dl_lip
#print axioms FrameTree.toEnd_mk
#print axioms FrameTree.toEnd_mk_self
#print axioms FrameTree.ht_nonneg
#print axioms FrameTree.dl_proj
#print axioms FrameTree.dl_convex
#print axioms FrameTree.gapL_nonneg
#print axioms FrameTree.gapL_le
#print axioms FrameTree.gapL_attained
#print axioms FrameTree.between_paths
#print axioms FrameTree.from_gap
#print axioms FrameTree.half
#print axioms FrameTree.overlap_bound
#print axioms FrameTree.ip_comm
#print axioms FrameTree.two_nonneg
#print axioms FrameTree.exists_ends
#print axioms FrameTree.ent2
#print axioms FrameTree.entm
#print axioms FrameTree.entp
#print axioms FrameTree.ends_ne
#print axioms FrameTree.cross
#print axioms FrameTree.gap_nonneg
#print axioms FrameTree.gap_eq_zero
#print axioms FrameTree.same_end
#print axioms FrameTree.dl_eq
#print axioms FrameTree.mem_S
#print axioms FrameTree.S_neg
#print axioms FrameTree.S_convex
#print axioms FrameTree.two_rays
#print axioms FrameTree.dist_rays
#print axioms FrameTree.overlap_rays
#print axioms FrameTree.perp_one
#print axioms FrameTree.genuine_of_real
#print axioms FrameTree.tree
#print axioms FrameTree.helly
#print axioms FrameTree.frame_point
#print axioms FrameTree.S_zero
#print axioms FrameTree.at_one
#print axioms FrameTree.ordered
#print axioms FrameTree.along_one
#print axioms FrameTree.far
#print axioms FrameTree.gap_le
#print axioms FrameTree.frame_block
#print axioms FrameTree.frame_dist
#print axioms FrameTree.four_point
#print axioms FrameTree.uses_mem
#print axioms FrameTree.integral_at_frame
#print axioms FrameTree.share_one
#print axioms FrameTree.separator
#print axioms FrameTree.gate
#print axioms FrameTree.chordal
end

section
#print axioms DyadicBranches.choose_down
#print axioms DyadicBranches.bits
#print axioms DyadicBranches.Small.ge
#print axioms DyadicBranches.small_of_ge
#print axioms DyadicBranches.Small.add
#print axioms DyadicBranches.Small.neg
#print axioms DyadicBranches.Small.sub
#print axioms DyadicBranches.Small.mul
#print axioms DyadicBranches.not_small_one
#print axioms DyadicBranches.ge_one
#print axioms DyadicBranches.Small.of_sq
#print axioms DyadicBranches.One.ge
#print axioms DyadicBranches.ge_of_sq
#print axioms DyadicBranches.not_both
#print axioms DyadicBranches.small_two
#print axioms DyadicBranches.One.of_sq
#print axioms DyadicBranches.three
#print axioms DyadicBranches.parseval
#print axioms DyadicBranches.label
#print axioms DyadicBranches.labels_perp
#print axioms DyadicBranches.at_half
#print axioms DyadicBranches.dl_strict
#print axioms DyadicBranches.along_exists
#print axioms DyadicBranches.along_same
#print axioms DyadicBranches.along_split
#print axioms DyadicBranches.one_along
#print axioms DyadicBranches.ip_neg_right
#print axioms DyadicBranches.ip_neg_left
#print axioms DyadicBranches.uses_genuine
#print axioms DyadicBranches.uses_sq
#print axioms DyadicBranches.one_label
#print axioms DyadicBranches.labels_ne
#print axioms DyadicBranches.at_zero
#print axioms DyadicBranches.colour_of
#print axioms DyadicBranches.dir_exists
#print axioms DyadicBranches.degree_three
#print axioms DyadicBranches.label_dir
#print axioms DyadicBranches.between
#print axioms DyadicBranches.all_one
#print axioms DyadicBranches.exists_rep
#print axioms DyadicBranches.three_branches
#print axioms DyadicBranches.d_congr
#print axioms DyadicBranches.link_alternative
#print axioms DyadicBranches.exists_all_one
#print axioms DyadicBranches.four_marked
#print axioms DyadicBranches.exists_points
end

section
#print axioms ManyMisses.isB_of
#print axioms ManyMisses.not_adj
#print axioms ManyMisses.protect
#print axioms ManyMisses.base_mk
#print axioms ManyMisses.exc_data
#print axioms ManyMisses.rest_le
#print axioms ManyMisses.with_zero
#print axioms ManyMisses.no_contact
#print axioms ManyMisses.no_common
#print axioms ManyMisses.contacts_in
#print axioms ManyMisses.private_contact
#print axioms ManyMisses.exists_normal
#print axioms ManyMisses.two_bases
#print axioms ManyMisses.no_double
#print axioms ManyMisses.many_misses
#print axioms ManyMisses.cutting_bases
#print axioms ManyMisses.many_generating
end

section
#print axioms FlatThirteen.sq
#print axioms FlatThirteen.ad
#print axioms FlatThirteen.third
#print axioms FlatThirteen.in_base
#print axioms FlatThirteen.base_mk
#print axioms FlatThirteen.blocked
#print axioms FlatThirteen.axis_unique
#print axioms FlatThirteen.matching_of
#print axioms FlatThirteen.old
#print axioms FlatThirteen.sole
#print axioms FlatThirteen.seven_of
#print axioms FlatThirteen.exchange
#print axioms FlatThirteen.blockers
#print axioms FlatThirteen.h_le
#print axioms FlatThirteen.one_each
#print axioms FlatThirteen.q_le
#print axioms FlatThirteen.reach
#print axioms FlatThirteen.k_eq
#print axioms FlatThirteen.priorities
#print axioms FlatThirteen.exists_seven
#print axioms FlatThirteen.noFlat
#print axioms FlatThirteen.oneOrTwo
end

section
#print axioms NoFullBases.numbers
#print axioms NoFullBases.rows_ok
#print axioms NoFullBases.sum_k0
#print axioms NoFullBases.two_profiles
#print axioms NoFullBases.noFullBase
#print axioms NoFullBases.threeOdd
#print axioms NoFullBases.fifteen
end

section
#print axioms TwoPrescribed.mem_Av
#print axioms TwoPrescribed.av_ne
#print axioms TwoPrescribed.failure
#print axioms TwoPrescribed.mates_card
#print axioms TwoPrescribed.mates_adj
#print axioms TwoPrescribed.split
#print axioms TwoPrescribed.room
#print axioms TwoPrescribed.common_le
#print axioms TwoPrescribed.count
#print axioms TwoPrescribed.Choice.symm
#print axioms TwoPrescribed.good_symm
#print axioms TwoPrescribed.all_but_one
#print axioms TwoPrescribed.prescribe
#print axioms TwoPrescribed.one_covered
#print axioms TwoPrescribed.critical_of
#print axioms TwoPrescribed.any_order
#print axioms TwoPrescribed.thirteen_up
#print axioms TwoPrescribed.all
end

section
#print axioms GenerationFifteen.select
#print axioms GenerationFifteen.inside_le
#print axioms GenerationFifteen.selectable_in
#print axioms GenerationFifteen.selectable_all
#print axioms GenerationFifteen.generates
#print axioms GenerationFifteen.many_generating
end

section
#print axioms PrimeClearing.dot_dp
#print axioms PrimeClearing.minors
#print axioms PrimeClearing.triple
#print axioms PrimeClearing.same_line
#print axioms PrimeClearing.frame3
#print axioms PrimeClearing.step
#print axioms PrimeClearing.sc
#print axioms PrimeClearing.dot_smul
#print axioms PrimeClearing.dot_mul
#print axioms PrimeClearing.star
#print axioms PrimeClearing.at_iff
#print axioms PrimeClearing.at_mul
#print axioms PrimeClearing.at_add
#print axioms PrimeClearing.at_neg
#print axioms PrimeClearing.at_sub
#print axioms PrimeClearing.at_int
#print axioms PrimeClearing.at_nat
#print axioms PrimeClearing.at_pow
#print axioms PrimeClearing.at_sq
#print axioms PrimeClearing.at_cancel
#print axioms PrimeClearing.at_div_pow
#print axioms PrimeClearing.dvd_of_at
#print axioms PrimeClearing.at_dq
#print axioms PrimeClearing.exists_level
#print axioms PrimeClearing.lev_spec
#print axioms PrimeClearing.lev_le
#print axioms PrimeClearing.lev_zero
#print axioms PrimeClearing.integral_model
#print axioms PrimeClearing.clear_one
#print axioms PrimeClearing.turn_one
#print axioms PrimeClearing.mulVec_apply
#print axioms PrimeClearing.dq_turn
#print axioms PrimeClearing.at_turn
#print axioms PrimeClearing.clear_all
#print axioms PrimeClearing.proposition
#print axioms PrimeClearing.bad_subset_iff
#print axioms PrimeClearing.deficit
#print axioms PrimeClearing.isotropic_square
#print axioms PrimeClearing.square_cancel
#print axioms PrimeClearing.pair_model
#print axioms PrimeClearing.nonsplit_row
#print axioms PrimeClearing.level_of_row
#print axioms PrimeClearing.along
#print axioms PrimeClearing.singular_row
#print axioms PrimeClearing.no_nonsplit_singular
#print axioms PrimeClearing.singular_pair
#print axioms PrimeClearing.descend_star
#print axioms PrimeClearing.clear_vector
#print axioms PrimeClearing.dq_comm
#print axioms PrimeClearing.three
#print axioms PrimeClearing.five
#print axioms PrimeClearing.nonsplit_iff
#print axioms PrimeClearing.ns31
#print axioms PrimeClearing.ns52
#print axioms PrimeClearing.ns53
#print axioms PrimeClearing.int_square
#print axioms PrimeClearing.base_square
#print axioms PrimeClearing.small
#print axioms PrimeClearing.types
#print axioms PrimeClearing.zero_of_dq
#print axioms PrimeClearing.pair_zero
#print axioms PrimeClearing.excl
#print axioms PrimeClearing.nbr_A
#print axioms PrimeClearing.nbr_W
#print axioms PrimeClearing.base_type
#print axioms PrimeClearing.pass
#print axioms PrimeClearing.pass_conn
#print axioms PrimeClearing.ok3
#print axioms PrimeClearing.ok5
#print axioms PrimeClearing.mates
#print axioms PrimeClearing.at_all_int
#print axioms PrimeClearing.self_at
#print axioms PrimeClearing.Family15.turned
#print axioms PrimeClearing.star_integral
#print axioms PrimeClearing.sum_sq_one
#print axioms PrimeClearing.no_unit_star
#print axioms PrimeClearing.two_C
#print axioms PrimeClearing.at_three
#print axioms PrimeClearing.at_five
#print axioms PrimeClearing.conn_turn
#print axioms PrimeClearing.test_three
#print axioms PrimeClearing.test_five
#print axioms PrimeClearing.component_has
#print axioms PrimeClearing.connected_A
#print axioms PrimeClearing.one_bad_prime
#print axioms PrimeClearing.den_up
#print axioms PrimeClearing.uncol_turn
#print axioms PrimeClearing.denominator_three
#print axioms PrimeClearing.denominator_five
end

section
#print axioms CapThrough.R_deriv
#print axioms CapThrough.R_nonneg
#print axioms CapThrough.H_pos
#print axioms CapThrough.quarter0
#print axioms CapThrough.quarter1
#print axioms CapThrough.quarter2
#print axioms CapThrough.quarter3
#print axioms CapThrough.D_pos
#print axioms CapThrough.sqrt2
#print axioms CapThrough.J_pos
#print axioms CapThrough.J_sq
#print axioms CapThrough.compare
#print axioms CapThrough.moments
#print axioms CapThrough.low_le
#print axioms CapThrough.integral_low
#print axioms CapThrough.c_sq
#print axioms CapThrough.c_pos
#print axioms CapThrough.c_lt
#print axioms CapThrough.sin_pos'
#print axioms CapThrough.w_pos
#print axioms CapThrough.one_sub_m
#print axioms CapThrough.m_deriv
#print axioms CapThrough.angle
#print axioms CapThrough.half
#print axioms CapThrough.slice
#print axioms CapThrough.B_ge
#print axioms CapThrough.B_deriv
#print axioms CapThrough.mass
#print axioms CapThrough.mass_f
#print axioms CapThrough.meas_f
#print axioms CapThrough.ν_apply
#print axioms CapThrough.ν_univ
#print axioms CapThrough.ν_good
#print axioms CapThrough.inner_pole
#print axioms CapThrough.ii
#print axioms CapThrough.pole_zero
#print axioms CapThrough.norm_eq
#print axioms CapThrough.pole_norm
#print axioms CapThrough.pole_meas
#print axioms CapThrough.cap_meas
#print axioms CapThrough.arc
#print axioms CapThrough.cap_mass
#print axioms CapThrough.exists_basis
#print axioms CapThrough.random_cap
#print axioms CapThrough.one_hit
#print axioms CapThrough.thirteen
end

section
#print axioms TwoPrimePentagons.descent
#print axioms TwoPrimePentagons.T_zero
#print axioms TwoPrimePentagons.T_one
#print axioms TwoPrimePentagons.T_add
#print axioms TwoPrimePentagons.T_mul
#print axioms TwoPrimePentagons.T_three
#print axioms TwoPrimePentagons.T_five
#print axioms TwoPrimePentagons.norm_add_lt
#print axioms TwoPrimePentagons.quad
#print axioms TwoPrimePentagons.norm_nat_le
#print axioms TwoPrimePentagons.lift
#print axioms TwoPrimePentagons.bound
#print axioms TwoPrimePentagons.p3
#print axioms TwoPrimePentagons.p5
#print axioms TwoPrimePentagons.o_norm
#print axioms TwoPrimePentagons.o_val
#print axioms TwoPrimePentagons.o_nonneg
#print axioms TwoPrimePentagons.ord_nat
#print axioms TwoPrimePentagons.pw_T
#print axioms TwoPrimePentagons.int_of_sq
#print axioms TwoPrimePentagons.quarter_of_int
#print axioms TwoPrimePentagons.prime_power
#print axioms TwoPrimePentagons.shape
#print axioms TwoPrimePentagons.orders
#print axioms TwoPrimePentagons.lifted
#print axioms TwoPrimePentagons.o_zero
#print axioms TwoPrimePentagons.quarter_orders
#print axioms TwoPrimePentagons.other_of
#print axioms TwoPrimePentagons.modA
#print axioms TwoPrimePentagons.modD
#print axioms TwoPrimePentagons.modB
#print axioms TwoPrimePentagons.modC
#print axioms TwoPrimePentagons.cubeC
#print axioms TwoPrimePentagons.awayC
#print axioms TwoPrimePentagons.th3
#print axioms TwoPrimePentagons.o_three
#print axioms TwoPrimePentagons.rowA
#print axioms TwoPrimePentagons.rowD
#print axioms TwoPrimePentagons.rowB
#print axioms TwoPrimePentagons.rowC
#print axioms TwoPrimePentagons.dcomm
#print axioms TwoPrimePentagons.dq_zero
#print axioms TwoPrimePentagons.dq_nonneg
#print axioms TwoPrimePentagons.cr_sq
#print axioms TwoPrimePentagons.cr_ne
#print axioms TwoPrimePentagons.square_class
#print axioms TwoPrimePentagons.no_four
#print axioms TwoPrimePentagons.recurrence
#print axioms TwoPrimePentagons.sing_dot
#print axioms TwoPrimePentagons.cos_at
#print axioms TwoPrimePentagons.check_true
#print axioms TwoPrimePentagons.finite
#print axioms TwoPrimePentagons.rows_good
#print axioms TwoPrimePentagons.Pentagon.shift
#print axioms TwoPrimePentagons.tt_shift
#print axioms TwoPrimePentagons.Pentagon.pos
#print axioms TwoPrimePentagons.Pentagon.prev
#print axioms TwoPrimePentagons.Pentagon.range
#print axioms TwoPrimePentagons.Pentagon.recur
#print axioms TwoPrimePentagons.sqf
#print axioms TwoPrimePentagons.Pentagon.at4
#print axioms TwoPrimePentagons.Pentagon.square
#print axioms TwoPrimePentagons.Pentagon.kind
#print axioms TwoPrimePentagons.exponents
#print axioms TwoPrimePentagons.quarter_label
#print axioms TwoPrimePentagons.value_mem
#print axioms TwoPrimePentagons.Pentagon.mem
#print axioms TwoPrimePentagons.twelve
#print axioms TwoPrimePentagons.fits
#print axioms TwoPrimePentagons.same_length
#print axioms TwoPrimePentagons.occurs
end

section
#print axioms SixToEight.mem_inner
#print axioms SixToEight.components
#print axioms SixToEight.acyclic
#print axioms SixToEight.critical_eight
#print axioms SixToEight.retained
#print axioms SixToEight.six_to_eight
#print axioms SixToEight.normal
#print axioms SixToEight.thin
#print axioms SixToEight.side_third
#print axioms SixToEight.side_orth
#print axioms SixToEight.pairs
#print axioms SixToEight.frame_of
#print axioms SixToEight.planar
#print axioms SixToEight.at_base
end

section
#print axioms PrescribedRay.ball
#print axioms PrescribedRay.girth_five
#print axioms PrescribedRay.Active.missable
#print axioms PrescribedRay.missed
#print axioms PrescribedRay.Active.notMem
#print axioms PrescribedRay.mem_bases_of
#print axioms PrescribedRay.exceptional
#print axioms PrescribedRay.count
#print axioms PrescribedRay.groups
#print axioms PrescribedRay.Groups.contact_off
#print axioms PrescribedRay.Groups.inj
#print axioms PrescribedRay.Groups.shared
#print axioms PrescribedRay.Groups.edges
#print axioms PrescribedRay.Groups.restore
#print axioms PrescribedRay.Groups.full
#print axioms PrescribedRay.Groups.but_one
#print axioms PrescribedRay.Groups.occurs
#print axioms PrescribedRay.numbers
#print axioms PrescribedRay.table
#print axioms PrescribedRay.prescribed
#print axioms PrescribedRay.weigh
#print axioms PrescribedRay.Groups.near
#print axioms PrescribedRay.Groups.angles
#print axioms PrescribedRay.two_groups
end

section
#print axioms NotAPower.shape
#print axioms NotAPower.eighth
#print axioms NotAPower.im_dvd
#print axioms NotAPower.real_mod
#print axioms NotAPower.lift
#print axioms NotAPower.unit_four
#print axioms NotAPower.norm_pow'
#print axioms NotAPower.odd_sq
#print axioms NotAPower.unit_root
#print axioms NotAPower.root
#print axioms NotAPower.not_power
#print axioms NotAPower.not_square
end

section
#print axioms FewExceptional.disjoint_exc
#print axioms FewExceptional.card_rays
#print axioms FewExceptional.six_each
#print axioms FewExceptional.left_pairs
#print axioms FewExceptional.left_bases
#print axioms FewExceptional.few
end

section
#print axioms LimitedExceptional.omitted
#print axioms LimitedExceptional.row_group
#print axioms LimitedExceptional.to_row
#print axioms LimitedExceptional.group_occurs
#print axioms LimitedExceptional.second_test
#print axioms LimitedExceptional.generated
#print axioms LimitedExceptional.prescribed
end

section
#print axioms GeneratingCap.area_nonneg
#print axioms GeneratingCap.area_mono
#print axioms GeneratingCap.area_union
#print axioms GeneratingCap.area_biUnion
#print axioms GeneratingCap.cap_indep
#print axioms GeneratingCap.self
#print axioms GeneratingCap.good_of
#print axioms GeneratingCap.good_area
#print axioms GeneratingCap.rows
#print axioms GeneratingCap.generates
end

section
#print axioms TwoForests.le_height
#print axioms TwoForests.height_le
#print axioms TwoForests.exists_height
#print axioms TwoForests.int_iff
#print axioms TwoForests.one_le
#print axioms TwoForests.height_mul
#print axioms TwoForests.height_transpose
#print axioms TwoForests.eq_one
#print axioms TwoForests.height_left
#print axioms TwoForests.height_right
#print axioms TwoForests.entry_height
#print axioms TwoForests.Big.height
#print axioms TwoForests.same_val
#print axioms TwoForests.row_one
#print axioms TwoForests.orth_mul
#print axioms TwoForests.big_start
#print axioms TwoForests.across
#print axioms TwoForests.Lab.row_iff
#print axioms TwoForests.dist_rel
#print axioms TwoForests.rel_iff
#print axioms TwoForests.one_le_dist
#print axioms TwoForests.one_lt_dist
#print axioms TwoForests.dist_tri
#print axioms TwoForests.dist_comm
#print axioms TwoForests.dist_right
#print axioms TwoForests.dist_left
#print axioms TwoForests.dist_opposite
#print axioms TwoForests.Way.last
#print axioms TwoForests.Way.first
#print axioms TwoForests.Way.pos
#print axioms TwoForests.Way.le
#print axioms TwoForests.Setting.row_three
#print axioms TwoForests.Setting.col_q
#print axioms TwoForests.Setting.col_add
#print axioms TwoForests.Setting.state
#print axioms TwoForests.Setting.row_add
#print axioms TwoForests.Setting.row_open
#print axioms TwoForests.thin
#print axioms TwoForests.rigid_of
#print axioms TwoForests.acyclic_of
#print axioms TwoForests.chain_of
#print axioms TwoForests.adj_side
#print axioms TwoForests.reach_pivot
#print axioms TwoForests.block_eq
#print axioms TwoForests.blockOf_eq
#print axioms TwoForests.Sides.acyclic
#print axioms TwoForests.Sides.cell
#print axioms TwoForests.side_true
#print axioms TwoForests.side_false
#print axioms TwoForests.way_of_chain
#print axioms TwoForests.Setting.sides
#print axioms TwoForests.Setting.rel_block
#print axioms TwoForests.Setting.opposite
#print axioms TwoForests.isolated_ray
#print axioms TwoForests.isolated_frame
#print axioms TwoForests.trees_eq
#print axioms TwoForests.Sides.count
#print axioms TwoForests.Sides.le_mul
#print axioms TwoForests.Near.symm
#print axioms TwoForests.Sides.no_four
#print axioms TwoForests.Sides.no_three
#print axioms TwoForests.Sides.one_or_two
#print axioms TwoForests.Sides.two_unique
#print axioms TwoForests.Around.corners
#print axioms TwoForests.Around.mixed
#print axioms TwoForests.Around.distinct
#print axioms TwoForests.Around.reverse
#print axioms TwoForests.Around.pentagon
#print axioms TwoForests.Sides.five_pivots
#print axioms TwoForests.distance_two
#print axioms TwoForests.patterns_fin
#print axioms TwoForests.patterns
#print axioms TwoForests.apart
#print axioms TwoForests.Sides.around
#print axioms TwoForests.Around.blocksOf
#print axioms TwoForests.pair_cases
#print axioms TwoForests.Sides.ring_unique
#print axioms TwoForests.Sides.bijection
#print axioms TwoForests.turn_of_frames
#print axioms TwoForests.Turns.setting
#print axioms TwoForests.noSquares
#print axioms TwoForests.near_iff
#print axioms TwoForests.Turns.sides
#print axioms TwoForests.Turns.forests
#print axioms TwoForests.Turns.count
#print axioms TwoForests.Turns.bijection
#print axioms TwoForests.Turns.lengths
end

section
#print axioms RankFourTable.exists_over
#print axioms RankFourTable.val_p
#print axioms RankFourTable.val_int
#print axioms RankFourTable.rat_mem
#print axioms RankFourTable.double_iff
#print axioms RankFourTable.power_iff
#print axioms RankFourTable.dependent_iff
#print axioms RankFourTable.rank_iff
#print axioms RankFourTable.at_val
#print axioms RankFourTable.at_of_exact
#print axioms RankFourTable.pole
#print axioms RankFourTable.exists_C
#print axioms RankFourTable.B_has_A
#print axioms RankFourTable.ns2
#print axioms RankFourTable.two_mod_three
#print axioms RankFourTable.ns3
#print axioms RankFourTable.exists_five
#print axioms RankFourTable.type_rules
#print axioms RankFourTable.table
#print axioms RankFourTable.two_forests
#print axioms RankFourTable.count
end

section
#print axioms ConnectedUnits.exists_rep
#print axioms ConnectedUnits.two_others
#print axioms ConnectedUnits.junction
#print axioms ConnectedUnits.int_of_four
#print axioms ConnectedUnits.Large.not_rel
#print axioms ConnectedUnits.start_rel
#print axioms ConnectedUnits.Large.start
#print axioms ConnectedUnits.Large.junction
#print axioms ConnectedUnits.Start.along
#print axioms ConnectedUnits.Start.alternate
#print axioms ConnectedUnits.rel_cos
#print axioms ConnectedUnits.cos_of_rel
#print axioms ConnectedUnits.frame_with
#print axioms ConnectedUnits.rel_of_turns
#print axioms ConnectedUnits.not_rel_of_turns
#print axioms ConnectedUnits.Link.reach
#print axioms ConnectedUnits.Rep.turns
#print axioms ConnectedUnits.diag_scalars
#print axioms ConnectedUnits.diagonal
#print axioms ConnectedUnits.contacts
#print axioms ConnectedUnits.Rep.symm'
#print axioms ConnectedUnits.Rep.same_side
#print axioms ConnectedUnits.labels_along
#print axioms ConnectedUnits.Rep.cos_A
#print axioms ConnectedUnits.Rep.aab
#print axioms ConnectedUnits.first_pivot
#print axioms ConnectedUnits.A_steps
#print axioms ConnectedUnits.B_steps
#print axioms ConnectedUnits.from_w
#print axioms ConnectedUnits.Rep.cos_mem
#print axioms ConnectedUnits.at_frac
#print axioms ConnectedUnits.no_move
#print axioms ConnectedUnits.no_labelling
#print axioms ConnectedUnits.labelling_without
#print axioms ConnectedUnits.all_linked
#print axioms ConnectedUnits.Rep.base_D
#print axioms ConnectedUnits.Rep.base_W
#print axioms ConnectedUnits.Rep.component
#print axioms ConnectedUnits.local_dots
#print axioms ConnectedUnits.family15
#print axioms ConnectedUnits.Rep.clear
#print axioms ConnectedUnits.Rep.main
#print axioms ConnectedUnits.Rep.label_iff
#print axioms ConnectedUnits.at_least_31
#print axioms ConnectedUnits.at_least_31'
#print axioms ConnectedUnits.powers_of_five
end

section
#print axioms ComponentsAtThree.cw_iff
#print axioms ComponentsAtThree.no_half
#print axioms ComponentsAtThree.two_cw
#print axioms ComponentsAtThree.contact_pair
#print axioms ComponentsAtThree.cw_path
#print axioms ComponentsAtThree.odd_multiple
#print axioms ComponentsAtThree.one_odd
#print axioms ComponentsAtThree.odd_of_sq
#print axioms ComponentsAtThree.one_odd'
#print axioms ComponentsAtThree.exists_index
#print axioms ComponentsAtThree.reach_frames
#print axioms ComponentsAtThree.cw_acyclic
#print axioms ComponentsAtThree.C_still
#print axioms ComponentsAtThree.power_of_prime
#print axioms ComponentsAtThree.double_re
#print axioms ComponentsAtThree.phase_power
#print axioms ComponentsAtThree.at_two
#print axioms ComponentsAtThree.C_turn
#print axioms ComponentsAtThree.dot_of_rel
#print axioms ComponentsAtThree.link_symm
#print axioms ComponentsAtThree.near_dots
#print axioms ComponentsAtThree.component_coordinates
#print axioms ComponentsAtThree.turns_at_two
#print axioms ComponentsAtThree.coordinates
end

section
#print axioms FourBodyDiagonals.pairs4
#print axioms FourBodyDiagonals.even4
#print axioms FourBodyDiagonals.triple4
#print axioms FourBodyDiagonals.kinds8
#print axioms FourBodyDiagonals.lo_cast
#print axioms FourBodyDiagonals.od_cast
#print axioms FourBodyDiagonals.exists_signs
#print axioms FourBodyDiagonals.rep_turned
#print axioms FourBodyDiagonals.bbb
#print axioms FourBodyDiagonals.ccc
#print axioms FourBodyDiagonals.bases_ok
#print axioms FourBodyDiagonals.pairs_ok
#print axioms FourBodyDiagonals.column
#print axioms FourBodyDiagonals.col_once
#print axioms FourBodyDiagonals.three_idx
#print axioms FourBodyDiagonals.first_test
#print axioms FourBodyDiagonals.second_test
#print axioms FourBodyDiagonals.row_symm
#print axioms FourBodyDiagonals.row_step
#print axioms FourBodyDiagonals.both_signs
#print axioms FourBodyDiagonals.cov3
#print axioms FourBodyDiagonals.rest3
#print axioms FourBodyDiagonals.two3
#print axioms FourBodyDiagonals.split3
#print axioms FourBodyDiagonals.third_ne
#print axioms FourBodyDiagonals.xor_agree
#print axioms FourBodyDiagonals.exists_three
#print axioms FourBodyDiagonals.Three.rowW
#print axioms FourBodyDiagonals.c_sgn
#print axioms FourBodyDiagonals.acc_or_two
#print axioms FourBodyDiagonals.blocked
#print axioms FourBodyDiagonals.signs_exist
#print axioms FourBodyDiagonals.shared
#print axioms FourBodyDiagonals.one_component
#print axioms FourBodyDiagonals.primitive
#print axioms FourBodyDiagonals.expand
#print axioms FourBodyDiagonals.normal_eq
#print axioms FourBodyDiagonals.dot_mult
#print axioms FourBodyDiagonals.iso_dw
#print axioms FourBodyDiagonals.iso_c
#print axioms FourBodyDiagonals.no_line
#print axioms FourBodyDiagonals.prop_trans
#print axioms FourBodyDiagonals.lines_agree
#print axioms FourBodyDiagonals.unit_five
#print axioms FourBodyDiagonals.five_dot
#print axioms FourBodyDiagonals.not_three
#print axioms FourBodyDiagonals.four_body_diagonals
#print axioms FourBodyDiagonals.two_outside
end
