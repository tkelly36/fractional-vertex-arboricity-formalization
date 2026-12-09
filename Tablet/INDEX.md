# Tablet Index

| Name | Env | Kind | Status | Labels | Title | Imports |
|------|-----|------|--------|--------|-------|---------|
| ArmNormalization | lemma | proof | closed | - | - | ForestPackets |
| ChargeConservation | lemma | proof | closed | - | - | FinalCharge |
| Discharging | lemma | proof | closed | - | - | ChargeConservation |
| EffectiveDegree | definition | definition | closed | - | - | Preamble |
| FinalCharge | definition | definition | closed | - | - | LightVertex |
| ForestPackets | definition | definition | closed | - | - | PacketMass |
| FractionalArborization | definition | definition | closed | - | - | Preamble |
| FractionalVertexArboricity | definition | definition | closed | - | - | FractionalArborization |
| InducedPlanarGirth | lemma | proof | closed | - | - | PlaneDrawable |
| LightPathConfiguration | definition | definition | closed | - | - | Preamble |
| LightVertex | definition | definition | closed | - | - | EffectiveDegree |
| MainTheorem | theorem | proof | closed | - | - | Discharging, FractionalArborization, FractionalVertexArboricity, InducedPlanarGirth, MinimalPacketObstruction, PacketMinDegree, PacketRealization, PathReduction, PlanarSparse, PlaneDrawable, StarReduction |
| MinimalPacketObstruction | lemma | proof | closed | - | - | PacketCritical |
| OffshootAllocate | lemma | proof | closed | - | - | OffshootMask, PacketTrim |
| OffshootMask | definition | definition | closed | - | - | Preamble |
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
| PlanarFaceBound | lemma | proof | open | - | - | PlaneDrawable |
| PlanarSparse | lemma | proof | closed | - | - | InducedPlanarGirth, PlanarFaceBound |
| PlaneDrawable | definition | definition | closed | - | - | Preamble |
| Preamble | preamble | preamble | closed | - | - | - |
| StarConfiguration | definition | definition | closed | - | - | Preamble |
| StarCoverage | lemma | proof | closed | - | - | PacketMass, StarDemand |
| StarDemand | definition | definition | closed | - | - | Preamble |
| StarGluing | lemma | proof | closed | - | - | OffshootMask, StarConfiguration |
| StarLists | lemma | proof | closed | - | - | ForestPackets, StarGluing |
| StarReduction | lemma | proof | closed | - | - | EffectiveDegree, OffshootAllocate, PacketCritical, PacketRestriction, StarCoverage, StarLists, StarUnitAllocation |
| StarUnitAllocation | lemma | proof | closed | - | - | OffshootMask, PacketMass, StarConfiguration, StarDemand |

**Total:** 37 nodes | **Closed:** 36 | **Open:** 1
