import audit.Sheets36.B1_5_0
import audit.Sheets36.B1_5_1
import audit.Sheets36.B1_5_2

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c1_5Bprefixes : capPods 2 [0,0,0,3,0,2,0,1] = [([3,3,3],[0,0,0,0,0,2,0,1]),([3,3,5],[0,0,0,1,0,1,0,1]),([3,3,7],[0,0,0,1,0,2,0,0]),([3,5,3],[0,0,0,1,0,1,0,1]),([3,5,5],[0,0,0,2,0,0,0,1]),([3,5,7],[0,0,0,2,0,1,0,0]),([3,7,3],[0,0,0,1,0,2,0,0]),([3,7,5],[0,0,0,2,0,1,0,0]),([5,3,3],[0,0,0,1,0,1,0,1]),([5,3,5],[0,0,0,2,0,0,0,1]),([5,3,7],[0,0,0,2,0,1,0,0]),([5,5,3],[0,0,0,2,0,0,0,1]),([5,5,7],[0,0,0,3,0,0,0,0]),([5,7,3],[0,0,0,2,0,1,0,0]),([5,7,5],[0,0,0,3,0,0,0,0]),([7,3,3],[0,0,0,1,0,2,0,0]),([7,3,5],[0,0,0,2,0,1,0,0]),([7,5,3],[0,0,0,2,0,1,0,0]),([7,5,5],[0,0,0,3,0,0,0,0])] := by decide +kernel
private theorem c1_5BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c1_5BCensus : census false [0,0,0,3,0,2,0,1] 2 none = c1_5B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false none 3)) c1_5Bprefixes).trans (c1_5BMerge c1_5Bp0 (c1_5BMerge c1_5Bp1 (c1_5BMerge c1_5Bp2 (c1_5BMerge c1_5Bp3 (c1_5BMerge c1_5Bp4 (c1_5BMerge c1_5Bp5 (c1_5BMerge c1_5Bp6 (c1_5BMerge c1_5Bp7 (c1_5BMerge c1_5Bp8 (c1_5BMerge c1_5Bp9 (c1_5BMerge c1_5Bp10 (c1_5BMerge c1_5Bp11 (c1_5BMerge c1_5Bp12 (c1_5BMerge c1_5Bp13 (c1_5BMerge c1_5Bp14 (c1_5BMerge c1_5Bp15 (c1_5BMerge c1_5Bp16 (c1_5BMerge c1_5Bp17 (c1_5BMerge c1_5Bp18 (rfl : ([] : List Pod).flatMap (readPod false none 3) = []))))))))))))))))))))
#print axioms c1_5BCensus

end CurvedJ3.AuditSheets36
