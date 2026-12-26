import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c6_1A : List (List Nat) := [[3,0,3,3]]
def c6_1B : List (List Nat) := [[1,3,1,3]]
def c6_1K : List Nat := [0]

theorem c6_1Ap0 : readPod true none 1 ([3,0,3],[0,0,0,1]) = [[3,0,3,3]] := by decide +kernel
theorem c6_1Ap1 : readPod true none 1 ([3,3,0],[0,0,0,1]) = [] := by decide +kernel
theorem c6_1Ap2 : readPod true none 1 ([3,3,3],[1,0,0,0]) = [] := by decide +kernel

private theorem c6_1Aprefixes : capPods 2 [1,0,0,3] = [([3,0,3],[0,0,0,1]),([3,3,0],[0,0,0,1]),([3,3,3],[1,0,0,0])] := by decide +kernel
private theorem c6_1AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c6_1ACensus : census true [1,0,0,3] 2 none = c6_1A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 1)) c6_1Aprefixes).trans (c6_1AMerge c6_1Ap0 (c6_1AMerge c6_1Ap1 (c6_1AMerge c6_1Ap2 (rfl : ([] : List Pod).flatMap (readPod true none 1) = []))))
#print axioms c6_1ACensus

theorem c6_1Bp0 : readPod false (some c6_1K) 1 ([1,1,3],[0,0,0,1]) = [] := by decide +kernel
theorem c6_1Bp1 : readPod false (some c6_1K) 1 ([1,3,1],[0,0,0,1]) = [[1,3,1,3]] := by decide +kernel
theorem c6_1Bp2 : readPod false (some c6_1K) 1 ([1,3,3],[0,1,0,0]) = [] := by decide +kernel
theorem c6_1Bp3 : readPod false (some c6_1K) 1 ([3,1,1],[0,0,0,1]) = [] := by decide +kernel
theorem c6_1Bp4 : readPod false (some c6_1K) 1 ([3,1,3],[0,1,0,0]) = [] := by decide +kernel
theorem c6_1Bp5 : readPod false (some c6_1K) 1 ([3,3,1],[0,1,0,0]) = [] := by decide +kernel

private theorem c6_1Bprefixes : capPods 2 [0,2,0,2] = [([1,1,3],[0,0,0,1]),([1,3,1],[0,0,0,1]),([1,3,3],[0,1,0,0]),([3,1,1],[0,0,0,1]),([3,1,3],[0,1,0,0]),([3,3,1],[0,1,0,0])] := by decide +kernel
private theorem c6_1BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c6_1BCensus : census false [0,2,0,2] 2 (some c6_1K) = c6_1B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false (some c6_1K) 1)) c6_1Bprefixes).trans (c6_1BMerge c6_1Bp0 (c6_1BMerge c6_1Bp1 (c6_1BMerge c6_1Bp2 (c6_1BMerge c6_1Bp3 (c6_1BMerge c6_1Bp4 (c6_1BMerge c6_1Bp5 (rfl : ([] : List Pod).flatMap (readPod false (some c6_1K) 1) = [])))))))
#print axioms c6_1BCensus

private theorem c6_1L0 : strongLayout 3 (table34[6]!) [⟨1,2,true⟩,⟨3,2,false⟩] [3,0,3,3] [1,3,1,3] = ⟨3,4,8,#[1,0,1,1,0,1,0,1],#[1,2,3,0,5,6,7,4],#[1,1,2,3,4,5,6,7],#[1,1,41,41,1,1,1,1],#[3,5],#[true,false],true⟩ := by rfl
theorem c6_1reject0 : joinedTest 3 (table34[6]!) [⟨1,2,true⟩,⟨3,2,false⟩] [3,0,3,3] [1,3,1,3] = false := by
  unfold joinedTest
  rw [c6_1L0]
  all_goals decide +kernel
#print axioms c6_1reject0

private theorem c6_1keys : c6_1A.all (fun w => c6_1K.contains (signature true w)) = true := by decide +kernel
private theorem c6_1pairs : pairList c6_1A c6_1B = [([3,0,3,3],[1,3,1,3])] := by decide +kernel
theorem exclude6_1 : Excludes (table34[6]!) [⟨1,2,true⟩,⟨3,2,false⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c6_1K) (us:=c6_1A) (vs:=c6_1B) (by decide +kernel) (by decide +kernel)
  · exact c6_1ACensus
  · exact c6_1keys
  · exact c6_1BCensus
  · rw [c6_1pairs]
    all_goals simp only [List.any_cons,List.any_nil,c6_1reject0,Bool.false_or]
#print axioms exclude6_1

end CurvedJ3.AuditSheets34
