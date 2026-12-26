import audit.Sheets36.A1_3_0
import audit.Sheets36.A1_3_1
import audit.Sheets36.A1_3_2

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c1_3Aprefixes : capPods 2 [1,0,0,0,1,1,0,2] = [([5,0,4],[0,0,0,0,0,0,0,2]),([5,0,7],[0,0,0,0,1,0,0,1]),([5,4,0],[0,0,0,0,0,0,0,2]),([5,4,7],[1,0,0,0,0,0,0,1]),([5,7,0],[0,0,0,0,1,0,0,1]),([5,7,4],[1,0,0,0,0,0,0,1]),([5,7,7],[1,0,0,0,1,0,0,0]),([7,0,4],[0,0,0,0,0,1,0,1]),([7,0,5],[0,0,0,0,1,0,0,1]),([7,0,7],[0,0,0,0,1,1,0,0]),([7,4,0],[0,0,0,0,0,1,0,1]),([7,4,5],[1,0,0,0,0,0,0,1]),([7,4,7],[1,0,0,0,0,1,0,0]),([7,5,0],[0,0,0,0,1,0,0,1]),([7,5,4],[1,0,0,0,0,0,0,1]),([7,5,7],[1,0,0,0,1,0,0,0]),([7,7,0],[0,0,0,0,1,1,0,0]),([7,7,4],[1,0,0,0,0,1,0,0]),([7,7,5],[1,0,0,0,1,0,0,0])] := by decide +kernel
private theorem c1_3AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c1_3ACensus : census true [1,0,0,0,1,1,0,2] 2 none = c1_3A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 2)) c1_3Aprefixes).trans (c1_3AMerge c1_3Ap0 (c1_3AMerge c1_3Ap1 (c1_3AMerge c1_3Ap2 (c1_3AMerge c1_3Ap3 (c1_3AMerge c1_3Ap4 (c1_3AMerge c1_3Ap5 (c1_3AMerge c1_3Ap6 (c1_3AMerge c1_3Ap7 (c1_3AMerge c1_3Ap8 (c1_3AMerge c1_3Ap9 (c1_3AMerge c1_3Ap10 (c1_3AMerge c1_3Ap11 (c1_3AMerge c1_3Ap12 (c1_3AMerge c1_3Ap13 (c1_3AMerge c1_3Ap14 (c1_3AMerge c1_3Ap15 (c1_3AMerge c1_3Ap16 (c1_3AMerge c1_3Ap17 (c1_3AMerge c1_3Ap18 (rfl : ([] : List Pod).flatMap (readPod true none 2) = []))))))))))))))))))))
#print axioms c1_3ACensus

end CurvedJ3.AuditSheets36
