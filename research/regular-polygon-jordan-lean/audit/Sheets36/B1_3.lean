import audit.Sheets36.B1_3_0
import audit.Sheets36.B1_3_1
import audit.Sheets36.B1_3_2
import audit.Sheets36.B1_3_3
import audit.Sheets36.B1_3_4

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c1_3Bprefixes : capPods 2 [1,0,0,3,0,2,0,1] = [([3,0,3],[0,0,0,1,0,2,0,1]),([3,0,5],[0,0,0,2,0,1,0,1]),([3,0,7],[0,0,0,2,0,2,0,0]),([3,3,0],[0,0,0,1,0,2,0,1]),([3,3,3],[1,0,0,0,0,2,0,1]),([3,3,5],[1,0,0,1,0,1,0,1]),([3,3,7],[1,0,0,1,0,2,0,0]),([3,5,0],[0,0,0,2,0,1,0,1]),([3,5,3],[1,0,0,1,0,1,0,1]),([3,5,5],[1,0,0,2,0,0,0,1]),([3,5,7],[1,0,0,2,0,1,0,0]),([3,7,0],[0,0,0,2,0,2,0,0]),([3,7,3],[1,0,0,1,0,2,0,0]),([3,7,5],[1,0,0,2,0,1,0,0]),([5,0,3],[0,0,0,2,0,1,0,1]),([5,0,5],[0,0,0,3,0,0,0,1]),([5,0,7],[0,0,0,3,0,1,0,0]),([5,3,0],[0,0,0,2,0,1,0,1]),([5,3,3],[1,0,0,1,0,1,0,1]),([5,3,5],[1,0,0,2,0,0,0,1]),([5,3,7],[1,0,0,2,0,1,0,0]),([5,5,0],[0,0,0,3,0,0,0,1]),([5,5,3],[1,0,0,2,0,0,0,1]),([5,5,7],[1,0,0,3,0,0,0,0]),([5,7,0],[0,0,0,3,0,1,0,0]),([5,7,3],[1,0,0,2,0,1,0,0]),([5,7,5],[1,0,0,3,0,0,0,0]),([7,0,3],[0,0,0,2,0,2,0,0]),([7,0,5],[0,0,0,3,0,1,0,0]),([7,3,0],[0,0,0,2,0,2,0,0]),([7,3,3],[1,0,0,1,0,2,0,0]),([7,3,5],[1,0,0,2,0,1,0,0]),([7,5,0],[0,0,0,3,0,1,0,0]),([7,5,3],[1,0,0,2,0,1,0,0]),([7,5,5],[1,0,0,3,0,0,0,0])] := by decide +kernel
private theorem c1_3BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c1_3BCensus : census false [1,0,0,3,0,2,0,1] 2 (some c1_3K) = c1_3B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false (some c1_3K) 4)) c1_3Bprefixes).trans (c1_3BMerge c1_3Bp0 (c1_3BMerge c1_3Bp1 (c1_3BMerge c1_3Bp2 (c1_3BMerge c1_3Bp3 (c1_3BMerge c1_3Bp4 (c1_3BMerge c1_3Bp5 (c1_3BMerge c1_3Bp6 (c1_3BMerge c1_3Bp7 (c1_3BMerge c1_3Bp8 (c1_3BMerge c1_3Bp9 (c1_3BMerge c1_3Bp10 (c1_3BMerge c1_3Bp11 (c1_3BMerge c1_3Bp12 (c1_3BMerge c1_3Bp13 (c1_3BMerge c1_3Bp14 (c1_3BMerge c1_3Bp15 (c1_3BMerge c1_3Bp16 (c1_3BMerge c1_3Bp17 (c1_3BMerge c1_3Bp18 (c1_3BMerge c1_3Bp19 (c1_3BMerge c1_3Bp20 (c1_3BMerge c1_3Bp21 (c1_3BMerge c1_3Bp22 (c1_3BMerge c1_3Bp23 (c1_3BMerge c1_3Bp24 (c1_3BMerge c1_3Bp25 (c1_3BMerge c1_3Bp26 (c1_3BMerge c1_3Bp27 (c1_3BMerge c1_3Bp28 (c1_3BMerge c1_3Bp29 (c1_3BMerge c1_3Bp30 (c1_3BMerge c1_3Bp31 (c1_3BMerge c1_3Bp32 (c1_3BMerge c1_3Bp33 (c1_3BMerge c1_3Bp34 (rfl : ([] : List Pod).flatMap (readPod false (some c1_3K) 4) = []))))))))))))))))))))))))))))))))))))
#print axioms c1_3BCensus

end CurvedJ3.AuditSheets36
