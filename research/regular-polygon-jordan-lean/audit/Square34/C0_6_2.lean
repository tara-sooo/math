import audit.Square34.C0_6_1

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_6Bp18 : readPod false (some c0_6K) 4 ([5,3,0],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_6Bp19 : readPod false (some c0_6K) 4 ([5,3,3],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_6Bp20 : readPod false (some c0_6K) 4 ([5,3,5],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel

theorem c0_6Bp21 : readPod false (some c0_6K) 4 ([5,3,6],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_6Bp22 : readPod false (some c0_6K) 4 ([5,5,0],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_6Bp23 : readPod false (some c0_6K) 4 ([5,5,3],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_6Bp24 : readPod false (some c0_6K) 4 ([5,5,6],[2,0,0,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_6Bp25 : readPod false (some c0_6K) 4 ([5,6,0],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel

theorem c0_6Bp26 : readPod false (some c0_6K) 4 ([5,6,3],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_6Bp27 : readPod false (some c0_6K) 4 ([5,6,5],[2,0,0,2,0,0,0,0]) = [] := by decide +kernel

private theorem c0_6Bprefixes : capPods 2 [2,0,0,2,0,2,1,0] = [([3,0,0],[0,0,0,1,0,2,1,0]),([3,0,3],[1,0,0,0,0,2,1,0]),([3,0,5],[1,0,0,1,0,1,1,0]),([3,0,6],[1,0,0,1,0,2,0,0]),([3,3,0],[1,0,0,0,0,2,1,0]),([3,3,5],[2,0,0,0,0,1,1,0]),([3,3,6],[2,0,0,0,0,2,0,0]),([3,5,0],[1,0,0,1,0,1,1,0]),([3,5,3],[2,0,0,0,0,1,1,0]),([3,5,5],[2,0,0,1,0,0,1,0]),([3,5,6],[2,0,0,1,0,1,0,0]),([3,6,0],[1,0,0,1,0,2,0,0]),([3,6,3],[2,0,0,0,0,2,0,0]),([3,6,5],[2,0,0,1,0,1,0,0]),([5,0,0],[0,0,0,2,0,1,1,0]),([5,0,3],[1,0,0,1,0,1,1,0]),([5,0,5],[1,0,0,2,0,0,1,0]),([5,0,6],[1,0,0,2,0,1,0,0]),([5,3,0],[1,0,0,1,0,1,1,0]),([5,3,3],[2,0,0,0,0,1,1,0]),([5,3,5],[2,0,0,1,0,0,1,0]),([5,3,6],[2,0,0,1,0,1,0,0]),([5,5,0],[1,0,0,2,0,0,1,0]),([5,5,3],[2,0,0,1,0,0,1,0]),([5,5,6],[2,0,0,2,0,0,0,0]),([5,6,0],[1,0,0,2,0,1,0,0]),([5,6,3],[2,0,0,1,0,1,0,0]),([5,6,5],[2,0,0,2,0,0,0,0])] := by decide +kernel
private theorem c0_6BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c0_6BCensus : census false [2,0,0,2,0,2,1,0] 2 (some c0_6K) = c0_6B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false (some c0_6K) 4)) c0_6Bprefixes).trans (c0_6BMerge c0_6Bp0 (c0_6BMerge c0_6Bp1 (c0_6BMerge c0_6Bp2 (c0_6BMerge c0_6Bp3 (c0_6BMerge c0_6Bp4 (c0_6BMerge c0_6Bp5 (c0_6BMerge c0_6Bp6 (c0_6BMerge c0_6Bp7 (c0_6BMerge c0_6Bp8 (c0_6BMerge c0_6Bp9 (c0_6BMerge c0_6Bp10 (c0_6BMerge c0_6Bp11 (c0_6BMerge c0_6Bp12 (c0_6BMerge c0_6Bp13 (c0_6BMerge c0_6Bp14 (c0_6BMerge c0_6Bp15 (c0_6BMerge c0_6Bp16 (c0_6BMerge c0_6Bp17 (c0_6BMerge c0_6Bp18 (c0_6BMerge c0_6Bp19 (c0_6BMerge c0_6Bp20 (c0_6BMerge c0_6Bp21 (c0_6BMerge c0_6Bp22 (c0_6BMerge c0_6Bp23 (c0_6BMerge c0_6Bp24 (c0_6BMerge c0_6Bp25 (c0_6BMerge c0_6Bp26 (c0_6BMerge c0_6Bp27 (rfl : ([] : List Pod).flatMap (readPod false (some c0_6K) 4) = [])))))))))))))))))))))))))))))
#print axioms c0_6BCensus

end CurvedJ3.AuditSheets34
