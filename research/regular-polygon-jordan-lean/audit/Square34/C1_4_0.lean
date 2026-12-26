import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c1_4A : List (List Nat) := [[5,0,0,5,5],[5,0,5,0,5]]
def c1_4B : List (List Nat) := []
def c1_4K : List Nat := [1,1125899906842624]

theorem c1_4Ap0 : readPod true none 2 ([5,0,0],[0,0,0,0,0,2]) = [[5,0,0,5,5]] := by decide +kernel
theorem c1_4Ap1 : readPod true none 2 ([5,0,5],[1,0,0,0,0,1]) = [[5,0,5,0,5]] := by decide +kernel
theorem c1_4Ap2 : readPod true none 2 ([5,5,0],[1,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_4Ap3 : readPod true none 2 ([5,5,5],[2,0,0,0,0,0]) = [] := by decide +kernel

private theorem c1_4Aprefixes : capPods 2 [2,0,0,0,0,3] = [([5,0,0],[0,0,0,0,0,2]),([5,0,5],[1,0,0,0,0,1]),([5,5,0],[1,0,0,0,0,1]),([5,5,5],[2,0,0,0,0,0])] := by decide +kernel
private theorem c1_4AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c1_4ACensus : census true [2,0,0,0,0,3] 2 none = c1_4A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 2)) c1_4Aprefixes).trans (c1_4AMerge c1_4Ap0 (c1_4AMerge c1_4Ap1 (c1_4AMerge c1_4Ap2 (c1_4AMerge c1_4Ap3 (rfl : ([] : List Pod).flatMap (readPod true none 2) = [])))))
#print axioms c1_4ACensus

theorem c1_4Bp0 : readPod false (some c1_4K) 2 ([3,2,3],[0,0,0,0,0,2]) = [] := by decide +kernel
theorem c1_4Bp1 : readPod false (some c1_4K) 2 ([3,2,5],[0,0,0,1,0,1]) = [] := by decide +kernel
theorem c1_4Bp2 : readPod false (some c1_4K) 2 ([3,3,2],[0,0,0,0,0,2]) = [] := by decide +kernel
theorem c1_4Bp3 : readPod false (some c1_4K) 2 ([3,3,5],[0,0,1,0,0,1]) = [] := by decide +kernel
theorem c1_4Bp4 : readPod false (some c1_4K) 2 ([3,5,2],[0,0,0,1,0,1]) = [] := by decide +kernel
theorem c1_4Bp5 : readPod false (some c1_4K) 2 ([3,5,3],[0,0,1,0,0,1]) = [] := by decide +kernel
theorem c1_4Bp6 : readPod false (some c1_4K) 2 ([3,5,5],[0,0,1,1,0,0]) = [] := by decide +kernel
theorem c1_4Bp7 : readPod false (some c1_4K) 2 ([5,2,3],[0,0,0,1,0,1]) = [] := by decide +kernel

theorem c1_4Bp8 : readPod false (some c1_4K) 2 ([5,2,5],[0,0,0,2,0,0]) = [] := by decide +kernel
theorem c1_4Bp9 : readPod false (some c1_4K) 2 ([5,3,2],[0,0,0,1,0,1]) = [] := by decide +kernel
theorem c1_4Bp10 : readPod false (some c1_4K) 2 ([5,3,3],[0,0,1,0,0,1]) = [] := by decide +kernel
theorem c1_4Bp11 : readPod false (some c1_4K) 2 ([5,3,5],[0,0,1,1,0,0]) = [] := by decide +kernel
theorem c1_4Bp12 : readPod false (some c1_4K) 2 ([5,5,2],[0,0,0,2,0,0]) = [] := by decide +kernel
theorem c1_4Bp13 : readPod false (some c1_4K) 2 ([5,5,3],[0,0,1,1,0,0]) = [] := by decide +kernel

private theorem c1_4Bprefixes : capPods 2 [0,0,1,2,0,2] = [([3,2,3],[0,0,0,0,0,2]),([3,2,5],[0,0,0,1,0,1]),([3,3,2],[0,0,0,0,0,2]),([3,3,5],[0,0,1,0,0,1]),([3,5,2],[0,0,0,1,0,1]),([3,5,3],[0,0,1,0,0,1]),([3,5,5],[0,0,1,1,0,0]),([5,2,3],[0,0,0,1,0,1]),([5,2,5],[0,0,0,2,0,0]),([5,3,2],[0,0,0,1,0,1]),([5,3,3],[0,0,1,0,0,1]),([5,3,5],[0,0,1,1,0,0]),([5,5,2],[0,0,0,2,0,0]),([5,5,3],[0,0,1,1,0,0])] := by decide +kernel
private theorem c1_4BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c1_4BCensus : census false [0,0,1,2,0,2] 2 (some c1_4K) = c1_4B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false (some c1_4K) 2)) c1_4Bprefixes).trans (c1_4BMerge c1_4Bp0 (c1_4BMerge c1_4Bp1 (c1_4BMerge c1_4Bp2 (c1_4BMerge c1_4Bp3 (c1_4BMerge c1_4Bp4 (c1_4BMerge c1_4Bp5 (c1_4BMerge c1_4Bp6 (c1_4BMerge c1_4Bp7 (c1_4BMerge c1_4Bp8 (c1_4BMerge c1_4Bp9 (c1_4BMerge c1_4Bp10 (c1_4BMerge c1_4Bp11 (c1_4BMerge c1_4Bp12 (c1_4BMerge c1_4Bp13 (rfl : ([] : List Pod).flatMap (readPod false (some c1_4K) 2) = [])))))))))))))))
#print axioms c1_4BCensus

private theorem c1_4keys : c1_4A.all (fun w => c1_4K.contains (signature true w)) = true := by decide +kernel
private theorem c1_4pairs : pairList c1_4A c1_4B = [] := by decide +kernel
theorem exclude1_4 : Excludes (table34[1]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨3,2,false⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c1_4K) (us:=c1_4A) (vs:=c1_4B) (by decide +kernel) (by decide +kernel)
  · exact c1_4ACensus
  · exact c1_4keys
  · exact c1_4BCensus
  · rw [c1_4pairs]
    all_goals rfl
#print axioms exclude1_4

end CurvedJ3.AuditSheets34
