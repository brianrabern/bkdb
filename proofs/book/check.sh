#!/usr/bin/env bash
# Use the same Lean toolchain and compiled dependencies as the full theorem.
set -euo pipefail
cd "$(dirname "$0")/../bk9-core"
modules=(ThreeEdges PaletteCut PalettePairs PaletteDeletion PaletteBrooks TwoExits Return Walk Exchanges Count BookEndgame Book HoldSets Support
         Separation Labels Direct Flow Supply Closed Routes FreeEight Initial Construction
         Carriers RegisterFour ReadFour EightPlaces CarrierLabels SameLabel SevenOrMore
         CanonicalRows NamedFrame Vacancy VacancyTurns VacancyClass VacancyBounds
         SharedSix VacancyFill VacancyRows VacancyBalance VacancySurplus SmallSupply Supplied
         CrossFree CrossFaces CrossSwap CrossIndex CrossSeed CrossCount CrossTriple Crossed RowMoves
         TreeContacts TreePaint TreeShore ReleaseTree PairedMoves TreeBarrier PersistRelease TrialTree TrialLaw PairedTrial Persistent
         ShoreCapacity ExitStar DomainWalk ActiveRow PairedRow Interior Reserved Qualification SinkRows BoardMoves FullRows Motion
         Pendant Simultaneous BoardWitness LocalShape WitnessBoard
         OrePeel OreSlack OreWitness FixedBoundary ForcedCore OreContact BoundaryReduction TwinCores ExitReduction
         OreSwitch OreRegions OreThird OreMarks PairCore PairMarks PairReturn MatchingCut DeletionCut CoreBalance LowCuts CutChildren
         FollowRow FixedFour FourReturn RowMatch SinkProjection ArtificialEdge FixedSupport EndpointLift
         TwinTags SingleTip TerminalTip NineReturn OreResidue
         HighPartition MarkRows DirectCensus FourLowEdges MatchingPalette
         TrianglePalette HighFork LocalGeometry TwinColour TwinWings IsolatedHigh
         SplitBridge BlockedTip NineOnly NineExposure OpenNine NineSeat NineLarge NineSix
         NoBridgeAfter NineEscape NineMinimum NineShift NinePair NineEndgame
         NineSpin NineTags NineBody NineCount NineAvoid NinePalette NineFan BookProof BookAudit CutBalance
         FourForest FourOffers RepairFive FourBrooks LowFours Excess
         BitRequests BitTriangle BitLoad BitRows BitColour BitCycles BitDefect BitMixed BitFlow BitDrain BitStars OneArrow TwoTails ArrowPairs TwoArrowsLimit LowEdgeArrows FreeClass Borrow RowReserve HallCore SharedRows Columns Patterns RotatePairs PairContact PairRows TwoDirections SpareBit ParityCircuit PaletteBalance
         LocalShifts FourForbids OddBudget TightFour OddContacts BalancedRows Singletons
         TwoSlots ChaseFive SwingPairs SwingHall SwingRows ClosedArrows OpenFives CommonHead MixedSlots MixedHall PathFork TwoGroups ContactMix BundleRows AgreeRows ReverseHall TreeRequests TreeCount
         PartialRows CycleRequests CycleCount CyclePacking
         BitForest BitAccount FirstSplit MiddleSplit SecondSplit Thirds MarkedEdges SixContacts OneVeto
         CommonPiece BridgeTest FixedTrace SpareBarrier RootedCut RivalCuts LastSpare PrivateSides SharedTarget
         FirstContact TightContact ReplaySpare RivalContact TwoNeutral
         FrontierCut SpareContacts ReplayFront Bypass FourInSink
         NestedCuts RowCharge SpareNesting NoBypass ReplayOrder ReplaySquare ReturningSpares
         ProperFour ThreeBeyond ReplayCharge FourContact FiveReplay FiveBoundary CommonFive
         SinkDegrees SinkSlices SinkMass SinkCores ShuffleProfile StaticCores ImmediateReturn LocalSix
         TwoRepairs HoleReset HoleFork HoleOverlap PrivateTriple HoleArrangement SinkRepairs
         PaletteMatch PalettePieces PaletteExits BlankCore BlankTrial BlankExits UsableExits
         RowClosure RowAlternatives BlankSupport BlankPacking BlankDistance BlankRow SinkPalette
         EdgeRepair PairRepair CommonOutside PrivateRepair PrivateContact JointRepair SharedRepair SharedPairs SharedRow
         BoundaryLists BoundaryBinary BoundaryContact BoundarySwitch BoundaryPack BoundaryForest
         BoundaryCells BoundaryTurn BoundaryFreeze BoundaryFour BoundaryCritical
         BoundaryWeight BoundarySignal BoundaryTriples BoundaryPrivate BoundaryMinimal
         BoundaryExtend BoundarySeparation BoundaryPath BoundaryOdd BoundaryBlock
         BoundaryOutside BoundaryRelay BoundaryEnds BoundaryCover BoundaryLinks
         BoundaryBridge BoundaryParallel BoundarySilent BoundaryPeel BoundaryCircuit
         BoundaryReach BoundaryNetwork BoundaryOre
         BoundaryDirection BoundaryBasin BoundaryParity BoundaryEntries BoundaryIncoming
         BoundarySpread BoundaryColumns BoundaryThree BoundarySpare BoundaryMove BoundaryTriangle
         BoundaryScore BoundaryForms BoundaryInherit BoundaryCertificate BoundaryTripleMove
         BoundaryPrivateColour BoundaryIndependent BoundaryParallelBound BoundarySources
         BoundaryLeaf BoundaryLeafMove BoundaryDivergence BoundarySourcePair BoundaryFourPieces
         BoundaryPivot BoundaryEliminate BoundaryPropagation BoundaryBasinLaw BoundaryJoint BoundaryTerminalCut
         BoundaryOrbit BoundaryTree BoundaryArrivals BoundaryLocalLaw BoundaryBypass
         BoundaryThreeChoices BoundaryDouble BoundaryJump BoundaryNoCut BoundaryArrivalCut
         BoundarySameSwap BoundaryTwoPairs BoundaryAcross BoundaryEndTree BoundaryEndLock
         BoundaryEndTrials BoundaryFeeders
         BoundaryPinned BoundaryReserve BoundaryFlood BoundaryMany BoundarySplitLeaves
         BoundaryFace BoundaryInstall BoundaryMajority
         RepairCount AlignCut AgreeCut MixedAlignment AlignmentBrooks
         EraseLink CommonLinks SinkLinks LinkBudget LinkCover OutsideColours
         OnePassage CommonPassage PassageCut FourNeighbours PrivatePassage
         RivalPassage PoolPassage PassageCost ExteriorAlternative
         LowComplement LowShore LowChild LowNeck LowPair CommonRim
         ExteriorHigh ExteriorLows ExteriorReach ExteriorPair ExteriorFour ExteriorTwo ExteriorMinimum
         ExteriorGrowth ExteriorCapacity
         UnseenBoundary UnseenCut UnseenFamily UnseenOffers UnseenExits
         ShoreColours ShoreTouch OneThinCut DisagreementCut DisagreementFamily
         DisagreementExits AvoidSmall WitnessUnion SmallPosition
         TransportMap TransportMass TransportCut TransportUnion TransportCore
         TransportFamily TransportTriple TransportFive TransportTrap TransportReserve
         CoreExclusion CoreRival SpareHoles CleanClass SpareCycle ExactRow RowCycle RowTest CommonPorts
         SinkTrim SinkPivot SinkLists SinkTransfer SinkWitnesses SinkDoors SinkTwo SinkFour SinkEight SinkRelay SinkCover SinkSimultaneous
         SinkContactPath SinkRowPalette SinkSeparation SinkPairRow SinkLoss SinkCharge
         SinkExterior SinkRoot SinkReadout SinkOutside SinkSwitch
         SinkKempe SinkTwoControls SinkFourConflicts SinkFrozen SinkTransport SinkKeepRow
         SinkOnePair SinkFourTests SinkTestFlow SinkSplitTests SinkTestPath
         SinkTestShore SinkTestLink SinkCommonTests
         SmallCutTrace SmallCutWalk SinkSmallCuts SinkFixedCut
         BlockPivot BlockBudget BlockSeparation BlockEdge SinkBlockCut SinkEdgeCut
         ColourMinimum CommonBlank BlankPivot BlankFour BlankRank BlankTurn BlankExchanges BlankOpposite BlankDescent BlankTerminal)
# Book oleans come first on LEAN_PATH. Shadowing a core dependency can
# cause a cycle even when the book modules themselves are ordered.
for module in "${modules[@]}"; do
    if [[ -f "Proof/$module.lean" ]]; then
        echo "Rename ../book/$module.lean to avoid shadowing Proof/$module.lean" >&2
        exit 1
    fi
done
lake build FourCut CutContraction NoBridge ForcedEdge CriticalDensity Reverse.Minimum Hitting Partition.FilledState Partition.Exit NoSecondFive LargeFive HighSquares \
    Partition.FreeOption Partition.WingRows BlockedThirteen SplitHighs PairDegrees ThreeTipsGroups DirectParent \
    LowComponents Partition.Sparse Slots.Assignment TriangleCut DensityTriangle DensityFour
# Compare only after the standalone audit. Neither proof imports CompareAudit.
if [[ "${1:-}" == "--compare" ]]; then
    lake build AllDegrees
    modules+=(CompareAudit)
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$deps"
for module in "${modules[@]}"; do
    lean -R ../book -o "$work/$module.olean" "../book/$module.lean" | tee "$work/$module.log"
    if grep -q 'sorryAx' "$work/$module.log"; then
        exit 1
    fi
done
