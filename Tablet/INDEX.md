# Tablet Index

| Name | Env | Kind | Status | Labels | Title | Imports |
|------|-----|------|--------|--------|-------|---------|
| ArmNormalization | lemma | proof | closed | - | - | ForestPackets |
| ChargeConservation | lemma | proof | closed | - | - | FinalCharge |
| CornerAvoidingFrame | lemma | proof | closed | - | - | Preamble |
| Discharging | lemma | proof | closed | - | - | ChargeConservation |
| DrawingEdgePorts | lemma | proof | closed | - | - | Preamble |
| DrawingVertexClearance | lemma | proof | closed | - | - | Preamble |
| EffectiveDegree | definition | definition | closed | - | - | Preamble |
| FaceOrbitGirth | lemma | proof | closed | - | - | NonbacktrackingWalkGirth |
| FinalCharge | definition | definition | closed | - | - | LightVertex |
| FirstReturnContourLists | lemma | proof | closed | - | - | Preamble |
| ForestPackets | definition | definition | closed | - | - | PacketMass |
| ForestStripSeparateMarks | lemma | proof | closed | - | - | Preamble |
| FractionalArborization | definition | definition | closed | - | - | Preamble |
| FractionalVertexArboricity | definition | definition | closed | - | - | FractionalArborization |
| FundamentalPolygonParity | lemma | proof | closed | - | - | PolygonalRayCrossingParity |
| InducedPlanarGirth | lemma | proof | closed | - | - | PlaneDrawable |
| LightPathConfiguration | definition | definition | closed | - | - | Preamble |
| LightVertex | definition | definition | closed | - | - | EffectiveDegree |
| MainTheorem | theorem | proof | closed | - | - | Discharging, FractionalArborization, FractionalVertexArboricity, InducedPlanarGirth, MinimalPacketObstruction, PacketMinDegree, PacketRealization, PathReduction, PlanarSparse, PlaneDrawable, StarReduction |
| MarkedIntervalCoversPiece | lemma | proof | closed | - | - | Preamble |
| MinimalPacketObstruction | lemma | proof | closed | - | - | PacketCritical |
| NonbacktrackingWalkGirth | lemma | proof | closed | - | - | Preamble |
| OffshootAllocate | lemma | proof | closed | - | - | OffshootMask, PacketTrim |
| OffshootMask | definition | definition | closed | - | - | Preamble |
| OrientedBoundarySplice | lemma | proof | closed | - | - | Preamble |
| OrientedContourDartCycles | lemma | proof | closed | - | - | Preamble |
| OrientedSquareContacts | lemma | proof | closed | - | - | SquareBoundaryPoint |
| PacketCritical | definition | definition | closed | - | - | ForestPackets |
| PacketMass | definition | definition | closed | - | - | Preamble |
| PacketMinDegree | lemma | proof | closed | - | - | PacketCritical, PacketTrim |
| PacketRealization | lemma | proof | closed | - | - | ForestPackets, FractionalArborization |
| PacketRestriction | lemma | proof | closed | - | - | ForestPackets |
| PacketTrim | lemma | proof | closed | - | - | ForestPackets |
| PathCoverage | lemma | proof | closed | - | - | PacketMass, PathDemand |
| PathDemand | definition | definition | closed | - | - | Preamble |
| PathGluing | lemma | proof | closed | - | - | LightPathConfiguration, OffshootMask |
| PathJointLists | lemma | proof | closed | - | - | ForestPackets, PathGluing |
| PathReduction | lemma | proof | closed | - | - | ArmNormalization, LightVertex, PacketRestriction, PathCoverage, PathJointLists, PathUnitAllocation, StarReduction |
| PathUnitAllocation | lemma | proof | closed | - | - | LightPathConfiguration, OffshootMask, PacketMass, PathDemand |
| PlanarFaceBound | lemma | proof | closed | - | - | FaceOrbitGirth, PlaneDrawable, PlaneDrawingRouting, PolygonalEulerRotation |
| PlanarSparse | lemma | proof | closed | - | - | InducedPlanarGirth, PlanarFaceBound |
| PlaneDrawable | definition | definition | closed | - | - | Preamble |
| PlaneDrawingRouting | lemma | proof | closed | - | - | DrawingEdgePorts, DrawingVertexClearance, PlaneDrawable, PolygonalCoreCorridors, PolygonalEdgeRouting |
| PolygonalCoreCorridors | lemma | proof | closed | - | - | Preamble |
| PolygonalEdgeRouting | definition | definition | closed | - | - | Preamble |
| PolygonalEulerRotation | lemma | proof | closed | - | - | CornerAvoidingFrame, OrientedContourDartCycles, PolygonalEdgeRouting, RoutedChainClipping, RoutedSubdivisionGeometry, RoutedSubdivisionGraph, SimplePolygonalChainExtraction, StraightDrawingEulerRotation, SubdivisionContourTrace |
| PolygonalRayCrossingParity | lemma | proof | closed | - | - | Preamble |
| Preamble | preamble | preamble | closed | - | - | - |
| RoutedChainClipping | lemma | proof | closed | - | - | PolygonalEdgeRouting, SegmentChainFirstContact |
| RoutedSubdivisionGeometry | lemma | proof | closed | - | - | SubdivisionPiece |
| RoutedSubdivisionGraph | lemma | proof | closed | - | - | SubdivisionPiece |
| SegmentArrangementMarks | lemma | proof | closed | - | - | Preamble |
| SegmentArrangementSubdivision | lemma | proof | closed | - | - | MarkedIntervalCoversPiece, SegmentArrangementMarks |
| SegmentChainFirstContact | lemma | proof | closed | - | - | Preamble |
| SimplePolygonalChainExtraction | lemma | proof | closed | - | - | SegmentArrangementSubdivision |
| SimpleSquarePerimeter | lemma | proof | closed | - | - | SquareBoundaryPoint |
| SquareBoundaryPoint | definition | definition | closed | - | - | Preamble |
| SquareMarkRotation | lemma | proof | closed | - | - | Preamble |
| SquarePerimeterGaps | lemma | proof | closed | - | - | Preamble |
| SquareStripChart | lemma | proof | closed | - | - | Preamble |
| StarConfiguration | definition | definition | closed | - | - | Preamble |
| StarCoverage | lemma | proof | closed | - | - | PacketMass, StarDemand |
| StarDemand | definition | definition | closed | - | - | Preamble |
| StarGluing | lemma | proof | closed | - | - | OffshootMask, StarConfiguration |
| StarLists | lemma | proof | closed | - | - | ForestPackets, StarGluing |
| StarReduction | lemma | proof | closed | - | - | EffectiveDegree, OffshootAllocate, PacketCritical, PacketRestriction, StarCoverage, StarLists, StarUnitAllocation |
| StarUnitAllocation | lemma | proof | closed | - | - | OffshootMask, PacketMass, StarConfiguration, StarDemand |
| StraightDrawingDisjointStrips | lemma | proof | closed | - | - | SquareStripChart |
| StraightDrawingEulerRotation | lemma | proof | closed | - | - | ForestStripSeparateMarks, OrientedBoundarySplice, OrientedSquareContacts, SimpleSquarePerimeter, SquareMarkRotation, SquarePerimeterGaps, StraightDrawingDisjointStrips, StraightDrawingSquareContacts, StraightStripSkeletonClearance, StripInsertionParity, StripMarkSuccessor |
| StraightDrawingSquareContacts | lemma | proof | closed | - | - | Preamble |
| StraightStripSkeletonClearance | lemma | proof | closed | - | - | Preamble |
| StripInsertionParity | lemma | proof | closed | - | - | FundamentalPolygonParity |
| StripMarkSuccessor | lemma | proof | closed | - | - | Preamble |
| SubdivisionContourTrace | lemma | proof | closed | - | - | FirstReturnContourLists, SubdivisionPiece |
| SubdivisionPiece | definition | definition | closed | - | - | PolygonalEdgeRouting |

**Total:** 74 nodes | **Closed:** 74 | **Open:** 0
