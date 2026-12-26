import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c5_1A : List (List Nat) := [[3,0,3,3]]
def c5_1B : List (List Nat) := [[1,3,1,3]]
def c5_1K : List Nat := [0]

theorem c5_1Ap0 : readPod true none 1 ([3,0,3],[0,0,0,1]) = [[3,0,3,3]] := by decide +kernel
theorem c5_1Ap1 : readPod true none 1 ([3,3,0],[0,0,0,1]) = [] := by decide +kernel
theorem c5_1Ap2 : readPod true none 1 ([3,3,3],[1,0,0,0]) = [] := by decide +kernel

private theorem c5_1Aprefixes : capPods 2 [1,0,0,3] = [([3,0,3],[0,0,0,1]),([3,3,0],[0,0,0,1]),([3,3,3],[1,0,0,0])] := by decide +kernel
private theorem c5_1AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c5_1ACensus : census true [1,0,0,3] 2 none = c5_1A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 1)) c5_1Aprefixes).trans (c5_1AMerge c5_1Ap0 (c5_1AMerge c5_1Ap1 (c5_1AMerge c5_1Ap2 (rfl : ([] : List Pod).flatMap (readPod true none 1) = []))))
#print axioms c5_1ACensus

theorem c5_1Bp0 : readPod false (some c5_1K) 1 ([1,1,3],[0,0,0,1]) = [] := by decide +kernel
theorem c5_1Bp1 : readPod false (some c5_1K) 1 ([1,3,1],[0,0,0,1]) = [[1,3,1,3]] := by decide +kernel
theorem c5_1Bp2 : readPod false (some c5_1K) 1 ([1,3,3],[0,1,0,0]) = [] := by decide +kernel
theorem c5_1Bp3 : readPod false (some c5_1K) 1 ([3,1,1],[0,0,0,1]) = [] := by decide +kernel
theorem c5_1Bp4 : readPod false (some c5_1K) 1 ([3,1,3],[0,1,0,0]) = [] := by decide +kernel
theorem c5_1Bp5 : readPod false (some c5_1K) 1 ([3,3,1],[0,1,0,0]) = [] := by decide +kernel

private theorem c5_1Bprefixes : capPods 2 [0,2,0,2] = [([1,1,3],[0,0,0,1]),([1,3,1],[0,0,0,1]),([1,3,3],[0,1,0,0]),([3,1,1],[0,0,0,1]),([3,1,3],[0,1,0,0]),([3,3,1],[0,1,0,0])] := by decide +kernel
private theorem c5_1BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c5_1BCensus : census false [0,2,0,2] 2 (some c5_1K) = c5_1B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false (some c5_1K) 1)) c5_1Bprefixes).trans (c5_1BMerge c5_1Bp0 (c5_1BMerge c5_1Bp1 (c5_1BMerge c5_1Bp2 (c5_1BMerge c5_1Bp3 (c5_1BMerge c5_1Bp4 (c5_1BMerge c5_1Bp5 (rfl : ([] : List Pod).flatMap (readPod false (some c5_1K) 1) = [])))))))
#print axioms c5_1BCensus

private theorem c5_1L0 : strongLayout 3 (table34[5]!) [⟨1,2,false⟩,⟨3,2,true⟩] [3,0,3,3] [1,3,1,3] = ⟨3,4,8,#[1,0,1,1,0,1,0,1],#[1,2,3,0,5,6,7,4],#[1,1,2,3,4,5,6,7],#[1,1,41,41,1,1,1,1],#[3,5],#[false,true],true⟩ := by rfl
theorem c5_1reject0 : joinedTest 3 (table34[5]!) [⟨1,2,false⟩,⟨3,2,true⟩] [3,0,3,3] [1,3,1,3] = false := by
  unfold joinedTest
  rw [c5_1L0]
  all_goals decide +kernel
#print axioms c5_1reject0

private theorem c5_1keys : c5_1A.all (fun w => c5_1K.contains (signature true w)) = true := by decide +kernel
private theorem c5_1pairs : pairList c5_1A c5_1B = [([3,0,3,3],[1,3,1,3])] := by decide +kernel
theorem exclude5_1 : Excludes (table34[5]!) [⟨1,2,false⟩,⟨3,2,true⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c5_1K) (us:=c5_1A) (vs:=c5_1B) (by decide +kernel) (by decide +kernel)
  · exact c5_1ACensus
  · exact c5_1keys
  · exact c5_1BCensus
  · rw [c5_1pairs]
    all_goals simp only [List.any_cons,List.any_nil,c5_1reject0,Bool.false_or]
#print axioms exclude5_1

end CurvedJ3.AuditSheets34
