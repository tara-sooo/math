import audit.Sheets36.A1_5_0
import audit.Sheets36.A1_5_1
import audit.Sheets36.A1_5_2

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c1_5Aprefixes : capPods 2 [2,0,0,0,1,1,0,2] = [([5,0,0],[0,0,0,0,1,0,0,2]),([5,0,4],[1,0,0,0,0,0,0,2]),([5,0,7],[1,0,0,0,1,0,0,1]),([5,4,0],[1,0,0,0,0,0,0,2]),([5,4,7],[2,0,0,0,0,0,0,1]),([5,7,0],[1,0,0,0,1,0,0,1]),([5,7,4],[2,0,0,0,0,0,0,1]),([5,7,7],[2,0,0,0,1,0,0,0]),([7,0,0],[0,0,0,0,1,1,0,1]),([7,0,4],[1,0,0,0,0,1,0,1]),([7,0,5],[1,0,0,0,1,0,0,1]),([7,0,7],[1,0,0,0,1,1,0,0]),([7,4,0],[1,0,0,0,0,1,0,1]),([7,4,5],[2,0,0,0,0,0,0,1]),([7,4,7],[2,0,0,0,0,1,0,0]),([7,5,0],[1,0,0,0,1,0,0,1]),([7,5,4],[2,0,0,0,0,0,0,1]),([7,5,7],[2,0,0,0,1,0,0,0]),([7,7,0],[1,0,0,0,1,1,0,0]),([7,7,4],[2,0,0,0,0,1,0,0]),([7,7,5],[2,0,0,0,1,0,0,0])] := by decide +kernel
private theorem c1_5AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c1_5ACensus : census true [2,0,0,0,1,1,0,2] 2 (some c1_5K) = c1_5A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true (some c1_5K) 3)) c1_5Aprefixes).trans (c1_5AMerge c1_5Ap0 (c1_5AMerge c1_5Ap1 (c1_5AMerge c1_5Ap2 (c1_5AMerge c1_5Ap3 (c1_5AMerge c1_5Ap4 (c1_5AMerge c1_5Ap5 (c1_5AMerge c1_5Ap6 (c1_5AMerge c1_5Ap7 (c1_5AMerge c1_5Ap8 (c1_5AMerge c1_5Ap9 (c1_5AMerge c1_5Ap10 (c1_5AMerge c1_5Ap11 (c1_5AMerge c1_5Ap12 (c1_5AMerge c1_5Ap13 (c1_5AMerge c1_5Ap14 (c1_5AMerge c1_5Ap15 (c1_5AMerge c1_5Ap16 (c1_5AMerge c1_5Ap17 (c1_5AMerge c1_5Ap18 (c1_5AMerge c1_5Ap19 (c1_5AMerge c1_5Ap20 (rfl : ([] : List Pod).flatMap (readPod true (some c1_5K) 3) = []))))))))))))))))))))))
#print axioms c1_5ACensus

end CurvedJ3.AuditSheets36
