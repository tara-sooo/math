import CurvedDudeney.Epsilon.FastCheck

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

def r2Bench0 : Model := ⟨[1,2,1,2,1,2,3,1,1,2,1,1,2,3,3], [-4,-6,-4,-6,-4,-6,-6,3,3,6,3,3,6,6,6], [⟨0,1,0,true,0⟩,⟨1,2,0,true,0⟩,⟨2,3,1,true,0⟩,⟨3,4,1,true,0⟩,⟨4,5,2,true,0⟩,⟨5,0,2,true,0⟩,⟨7,8,3,true,1⟩,⟨8,9,4,true,1⟩,⟨9,10,4,true,1⟩,⟨10,11,5,true,1⟩,⟨11,12,6,true,1⟩,⟨12,7,6,true,1⟩], 7, 2⟩

def r2Bench35 : Model := ⟨[1,2,1,2,1,2,3,1,1,2,1,1,2,2,2,2,2,2,2], [-4,-6,-4,-6,-4,-6,-6,3,3,6,3,3,6,6,6,0,0,0,0], [⟨0,1,0,true,0⟩,⟨1,2,0,true,0⟩,⟨2,3,1,true,0⟩,⟨3,4,1,true,0⟩,⟨4,5,2,true,0⟩,⟨5,0,2,true,0⟩,⟨7,8,3,true,1⟩,⟨8,9,4,true,1⟩,⟨9,10,4,true,1⟩,⟨10,11,5,true,1⟩,⟨11,12,6,true,1⟩,⟨12,7,6,true,1⟩,⟨15,13,7,true,2⟩,⟨13,16,7,true,2⟩,⟨16,15,7,false,2⟩,⟨17,14,8,true,3⟩,⟨14,18,8,true,3⟩,⟨18,17,8,false,3⟩], 9, 4⟩

def r2Bench1000 : Model := ⟨[1,2,1,2,1,3,1,2,2,1,2,1,1,2], [-4,-6,-4,-6,-4,-12,3,6,6,3,6,3,3,6], [⟨0,1,0,true,0⟩,⟨1,2,0,true,0⟩,⟨2,3,1,true,0⟩,⟨3,4,1,true,0⟩,⟨4,5,2,true,0⟩,⟨5,0,2,true,0⟩,⟨6,7,3,true,1⟩,⟨7,8,3,true,1⟩,⟨8,9,3,true,1⟩,⟨9,10,4,true,1⟩,⟨10,11,4,true,1⟩,⟨11,12,5,true,1⟩,⟨12,13,6,true,1⟩,⟨13,6,6,true,1⟩], 7, 2⟩

def r2Bench938 : Model := ⟨[1,2,1,2,1,3,1,1,2,1,2,3], [-4,-6,-4,-6,-4,-12,3,3,6,3,9,12], [⟨0,1,0,true,0⟩,⟨1,2,0,true,0⟩,⟨2,3,1,true,0⟩,⟨3,4,1,true,0⟩,⟨4,5,2,true,0⟩,⟨5,0,2,true,0⟩,⟨6,7,3,true,1⟩,⟨7,8,4,true,1⟩,⟨8,9,4,true,1⟩,⟨9,10,5,true,1⟩,⟨10,11,6,true,1⟩,⟨11,6,6,true,1⟩], 7, 2⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem fastBenchSmall : fastCheckModel r2Bench938 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem fastBench0 : fastCheckModel r2Bench0 = true := by decide +kernel

#print axioms fastBenchSmall
#print axioms fastBench0
end CurvedDudeney.Epsilon
