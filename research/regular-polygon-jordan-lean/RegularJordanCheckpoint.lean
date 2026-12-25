import RegularJordan.Refinement
import RegularJordan.ModuloAngles
import RegularJordan.SideLengths
import RegularJordan.PolyAssembly
import RegularJordan.PolyGraphGlue
import RegularJordan.PolyCoverage
import RegularJordan.PolyLinear
import CurvedJ3.PhysicalEdges
import CurvedJ3.WeakClassification
import CurvedJ3.RimAssembly
import CurvedJ3.LedgerToPort36
import JordanDissection.PolygonalCoordinates
import audit.GapBridge

/-! Partial check target. The principal lower bound is not asserted here. -/
#print axioms RegularPolygonJordan.Physical.both_resources
#print axioms CurvedJ3.CellLedger.sideSum_le_22
#print axioms CurvedJ3.PolyReplace.exact_cover_of_dense_test
#print axioms CurvedJ3.PolyReplace.synchronous_round_connector
#print axioms RegularJordan.ModuloAngles.weakInput
#print axioms RegularJordan.splitJordan
