import CurvedDudeney.Epsilon.FastUniverse

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

def r2Triangle0 : Delta.Profile := ⟨[⟨0,2,0⟩,⟨1,6,0⟩,⟨0,2,1⟩,⟨1,6,1⟩,⟨0,2,2⟩,⟨1,6,2⟩],1⟩

def r2Triangle1 : Delta.Profile := ⟨[⟨0,2,0⟩,⟨1,6,0⟩,⟨0,2,1⟩,⟨1,6,1⟩,⟨0,2,2⟩,⟨2,6,2⟩],0⟩

def r2Triangle2 : Delta.Profile := ⟨[⟨0,2,0⟩,⟨1,6,0⟩,⟨0,2,1⟩,⟨1,6,1⟩,⟨0,2,2⟩,⟨1,6,2⟩,⟨1,6,2⟩],0⟩

def r2Triangle3 : Delta.Profile := ⟨[⟨0,2,0⟩,⟨1,6,0⟩,⟨0,2,1⟩,⟨2,6,1⟩,⟨0,2,2⟩,⟨1,6,2⟩],0⟩

def r2Triangle4 : Delta.Profile := ⟨[⟨0,2,0⟩,⟨1,6,0⟩,⟨0,2,1⟩,⟨1,6,1⟩,⟨1,6,1⟩,⟨0,2,2⟩,⟨1,6,2⟩],0⟩

def r2Triangle5 : Delta.Profile := ⟨[⟨0,2,0⟩,⟨2,6,0⟩,⟨0,2,1⟩,⟨1,6,1⟩,⟨0,2,2⟩,⟨1,6,2⟩],0⟩

def r2Triangle6 : Delta.Profile := ⟨[⟨0,2,0⟩,⟨1,6,0⟩,⟨1,6,0⟩,⟨0,2,1⟩,⟨1,6,1⟩,⟨0,2,2⟩,⟨1,6,2⟩],0⟩
def r2TriangleStart0 : SideWord := ⟨0,[1]⟩
def r2TriangleStart1 : SideWord := ⟨0,[2]⟩
def r2TriangleStart2 : SideWord := ⟨0,[1,1]⟩
def r2TriangleStart3 : SideWord := ⟨0,[1,2]⟩
def r2TriangleStart4 : SideWord := ⟨0,[2,1]⟩
def r2TriangleStart5 : SideWord := ⟨0,[2,2]⟩
def r2TriangleStart6 : SideWord := ⟨0,[1,1,1]⟩
def r2TriangleStart7 : SideWord := ⟨0,[1,1,2]⟩
def r2TriangleStart8 : SideWord := ⟨0,[1,2,1]⟩
def r2TriangleStart9 : SideWord := ⟨0,[2,1,1]⟩
def r2TriangleStart10 : SideWord := ⟨0,[1,1,1,1]⟩

def r2TriangleStarts : List SideWord := [r2TriangleStart0,r2TriangleStart1,r2TriangleStart2,r2TriangleStart3,r2TriangleStart4,r2TriangleStart5,r2TriangleStart6,r2TriangleStart7,r2TriangleStart8,r2TriangleStart9,r2TriangleStart10]
def r2TriangleProfiles : List Delta.Profile := [r2Triangle0,
  r2Triangle1,
  r2Triangle2,
  r2Triangle3,
  r2Triangle4,
  r2Triangle5,
  r2Triangle6]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r2TriangleStarts_eq : Delta.sideOptions true = r2TriangleStarts := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk0_eq : profilesStarting true r2TriangleStart0 = [r2Triangle0,r2Triangle1,r2Triangle2,r2Triangle3,r2Triangle4] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk1_eq : profilesStarting true r2TriangleStart1 = [r2Triangle5] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk2_eq : profilesStarting true r2TriangleStart2 = [r2Triangle6] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk3_eq : profilesStarting true r2TriangleStart3 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk4_eq : profilesStarting true r2TriangleStart4 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk5_eq : profilesStarting true r2TriangleStart5 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk6_eq : profilesStarting true r2TriangleStart6 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk7_eq : profilesStarting true r2TriangleStart7 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk8_eq : profilesStarting true r2TriangleStart8 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk9_eq : profilesStarting true r2TriangleStart9 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk10_eq : profilesStarting true r2TriangleStart10 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem fastProfiles_true_eq : fastProfiles true = r2TriangleProfiles := by
  rw [fastProfiles_split,r2TriangleStarts_eq]
  simp only [r2TriangleStarts,List.flatMap_cons,List.flatMap_nil,r2TriangleChunk0_eq,
    r2TriangleChunk1_eq,
    r2TriangleChunk2_eq,
    r2TriangleChunk3_eq,
    r2TriangleChunk4_eq,
    r2TriangleChunk5_eq,
    r2TriangleChunk6_eq,
    r2TriangleChunk7_eq,
    r2TriangleChunk8_eq,
    r2TriangleChunk9_eq,
    r2TriangleChunk10_eq,r2TriangleProfiles]
  rfl

def r2Square0 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],2⟩

def r2Square1 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨2,6,6⟩],1⟩

def r2Square2 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩,⟨1,6,6⟩],1⟩

def r2Square3 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩,⟨2,6,6⟩],0⟩

def r2Square4 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨2,6,6⟩,⟨1,6,6⟩],0⟩

def r2Square5 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩,⟨1,6,6⟩,⟨1,6,6⟩],0⟩

def r2Square6 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,3,6⟩,⟨1,6,6⟩],1⟩

def r2Square7 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,3,6⟩,⟨2,6,6⟩],0⟩

def r2Square8 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,3,6⟩,⟨1,6,6⟩,⟨1,6,6⟩],0⟩

def r2Square9 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],1⟩

def r2Square10 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨2,6,6⟩],0⟩

def r2Square11 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩,⟨1,6,6⟩],0⟩

def r2Square12 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square13 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨2,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square14 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square15 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],1⟩

def r2Square16 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,3,5⟩,⟨0,3,6⟩,⟨2,6,6⟩],0⟩

def r2Square17 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩,⟨1,6,6⟩],0⟩

def r2Square18 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,3,5⟩,⟨1,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square19 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square20 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨2,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],1⟩

def r2Square21 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨2,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨2,6,6⟩],0⟩

def r2Square22 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨2,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩,⟨1,6,6⟩],0⟩

def r2Square23 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨2,6,4⟩,⟨0,3,5⟩,⟨1,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square24 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨2,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square25 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨2,6,4⟩,⟨1,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square26 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],1⟩

def r2Square27 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨2,6,6⟩],0⟩

def r2Square28 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩,⟨1,6,6⟩],0⟩

def r2Square29 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square30 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square31 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,6,4⟩,⟨1,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square32 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨2,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square33 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨2,6,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square34 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,6,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square35 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],1⟩

def r2Square36 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨2,6,6⟩],0⟩

def r2Square37 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩,⟨1,6,6⟩],0⟩

def r2Square38 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,3,4⟩,⟨0,3,5⟩,⟨2,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square39 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square40 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,3,4⟩,⟨1,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],1⟩

def r2Square41 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,3,4⟩,⟨1,3,5⟩,⟨0,3,6⟩,⟨2,6,6⟩],0⟩

def r2Square42 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,3,4⟩,⟨1,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩,⟨1,6,6⟩],0⟩

def r2Square43 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],1⟩

def r2Square44 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨2,6,6⟩],0⟩

def r2Square45 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩,⟨1,6,6⟩],0⟩

def r2Square46 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,3,4⟩,⟨2,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square47 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,3,4⟩,⟨1,6,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square48 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],2⟩

def r2Square49 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],1⟩

def r2Square50 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨2,6,6⟩],0⟩

def r2Square51 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩,⟨1,6,6⟩],0⟩

def r2Square52 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,3,6⟩],1⟩

def r2Square53 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square54 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨2,6,5⟩,⟨0,3,6⟩],1⟩

def r2Square55 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨2,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square56 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨2,6,5⟩,⟨1,3,6⟩],0⟩

def r2Square57 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],1⟩

def r2Square58 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square59 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,6,5⟩,⟨1,3,6⟩],0⟩

def r2Square60 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨2,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square61 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨2,6,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square62 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,6,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square63 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],1⟩

def r2Square64 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,3,5⟩,⟨0,3,6⟩,⟨2,6,6⟩],0⟩

def r2Square65 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩,⟨1,6,6⟩],0⟩

def r2Square66 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,3,5⟩,⟨1,3,6⟩],1⟩

def r2Square67 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],1⟩

def r2Square68 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,3,5⟩,⟨2,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square69 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,3,5⟩,⟨1,6,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square70 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],1⟩

def r2Square71 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨2,6,6⟩],0⟩

def r2Square72 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩,⟨1,6,6⟩],0⟩

def r2Square73 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,3,6⟩],1⟩

def r2Square74 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],1⟩

def r2Square75 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨2,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square76 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square77 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square78 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨2,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square79 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨2,6,4⟩,⟨0,3,5⟩,⟨1,3,6⟩],0⟩

def r2Square80 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨2,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square81 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square82 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,3,6⟩],0⟩

def r2Square83 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square84 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],1⟩

def r2Square85 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,3,4⟩,⟨0,3,5⟩,⟨2,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square86 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square87 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,3,4⟩,⟨1,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square88 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square89 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square90 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨2,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],1⟩

def r2Square91 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨2,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square92 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨2,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,3,6⟩],0⟩

def r2Square93 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨2,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨2,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square94 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨2,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square95 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨2,6,3⟩,⟨0,3,4⟩,⟨1,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square96 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨2,6,3⟩,⟨0,3,4⟩,⟨1,3,5⟩,⟨1,3,6⟩],0⟩

def r2Square97 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨2,6,3⟩,⟨0,3,4⟩,⟨1,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square98 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨2,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square99 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨2,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,3,6⟩],0⟩

def r2Square100 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨2,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square101 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨2,6,3⟩,⟨1,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square102 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],1⟩

def r2Square103 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square104 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,3,6⟩],0⟩

def r2Square105 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨2,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square106 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square107 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square108 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,3,5⟩,⟨1,3,6⟩],0⟩

def r2Square109 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square110 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square111 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,3,6⟩],0⟩

def r2Square112 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square113 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,6,3⟩,⟨1,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square114 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨2,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square115 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨2,6,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square116 : Delta.Profile := ⟨[⟨0,3,3⟩,⟨1,6,3⟩,⟨1,6,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square117 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],1⟩

def r2Square118 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨2,6,6⟩],0⟩

def r2Square119 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩,⟨1,6,6⟩],0⟩

def r2Square120 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,3,6⟩],1⟩

def r2Square121 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],1⟩

def r2Square122 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨2,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square123 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square124 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨0,3,4⟩,⟨2,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square125 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨0,3,4⟩,⟨2,6,4⟩,⟨0,3,5⟩,⟨1,3,6⟩],0⟩

def r2Square126 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨0,3,4⟩,⟨2,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square127 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square128 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,3,6⟩],0⟩

def r2Square129 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square130 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨1,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],1⟩

def r2Square131 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨1,3,4⟩,⟨0,3,5⟩,⟨2,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square132 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨1,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square133 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨1,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square134 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],1⟩

def r2Square135 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square136 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,3,6⟩],0⟩

def r2Square137 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨2,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square138 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square139 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨1,6,4⟩,⟨0,3,5⟩,⟨0,3,6⟩,⟨1,6,6⟩],0⟩

def r2Square140 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨2,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩

def r2Square141 : Delta.Profile := ⟨[⟨1,3,3⟩,⟨1,6,3⟩,⟨1,6,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,6,5⟩,⟨0,3,6⟩],0⟩
def r2SquareStart0 : SideWord := ⟨0,[]⟩
def r2SquareStart1 : SideWord := ⟨0,[1]⟩
def r2SquareStart2 : SideWord := ⟨0,[2]⟩
def r2SquareStart3 : SideWord := ⟨0,[1,1]⟩
def r2SquareStart4 : SideWord := ⟨0,[1,2]⟩
def r2SquareStart5 : SideWord := ⟨0,[2,1]⟩
def r2SquareStart6 : SideWord := ⟨0,[2,2]⟩
def r2SquareStart7 : SideWord := ⟨0,[1,1,1]⟩
def r2SquareStart8 : SideWord := ⟨0,[1,1,2]⟩
def r2SquareStart9 : SideWord := ⟨0,[1,2,1]⟩
def r2SquareStart10 : SideWord := ⟨0,[2,1,1]⟩
def r2SquareStart11 : SideWord := ⟨0,[1,1,1,1]⟩
def r2SquareStart12 : SideWord := ⟨1,[]⟩
def r2SquareStart13 : SideWord := ⟨1,[1]⟩
def r2SquareStart14 : SideWord := ⟨1,[2]⟩
def r2SquareStart15 : SideWord := ⟨1,[1,1]⟩
def r2SquareStart16 : SideWord := ⟨1,[1,2]⟩
def r2SquareStart17 : SideWord := ⟨1,[2,1]⟩
def r2SquareStart18 : SideWord := ⟨1,[1,1,1]⟩
def r2SquareStart19 : SideWord := ⟨2,[]⟩
def r2SquareStart20 : SideWord := ⟨2,[1]⟩
def r2SquareStart21 : SideWord := ⟨2,[2]⟩
def r2SquareStart22 : SideWord := ⟨2,[1,1]⟩

def r2SquareStarts : List SideWord := [r2SquareStart0,r2SquareStart1,r2SquareStart2,r2SquareStart3,r2SquareStart4,r2SquareStart5,r2SquareStart6,r2SquareStart7,r2SquareStart8,r2SquareStart9,r2SquareStart10,r2SquareStart11,r2SquareStart12,r2SquareStart13,r2SquareStart14,r2SquareStart15,r2SquareStart16,r2SquareStart17,r2SquareStart18,r2SquareStart19,r2SquareStart20,r2SquareStart21,r2SquareStart22]
def r2SquareProfiles : List Delta.Profile := [r2Square0,
  r2Square1,
  r2Square2,
  r2Square3,
  r2Square4,
  r2Square5,
  r2Square6,
  r2Square7,
  r2Square8,
  r2Square9,
  r2Square10,
  r2Square11,
  r2Square12,
  r2Square13,
  r2Square14,
  r2Square15,
  r2Square16,
  r2Square17,
  r2Square18,
  r2Square19,
  r2Square20,
  r2Square21,
  r2Square22,
  r2Square23,
  r2Square24,
  r2Square25,
  r2Square26,
  r2Square27,
  r2Square28,
  r2Square29,
  r2Square30,
  r2Square31,
  r2Square32,
  r2Square33,
  r2Square34,
  r2Square35,
  r2Square36,
  r2Square37,
  r2Square38,
  r2Square39,
  r2Square40,
  r2Square41,
  r2Square42,
  r2Square43,
  r2Square44,
  r2Square45,
  r2Square46,
  r2Square47,
  r2Square48,
  r2Square49,
  r2Square50,
  r2Square51,
  r2Square52,
  r2Square53,
  r2Square54,
  r2Square55,
  r2Square56,
  r2Square57,
  r2Square58,
  r2Square59,
  r2Square60,
  r2Square61,
  r2Square62,
  r2Square63,
  r2Square64,
  r2Square65,
  r2Square66,
  r2Square67,
  r2Square68,
  r2Square69,
  r2Square70,
  r2Square71,
  r2Square72,
  r2Square73,
  r2Square74,
  r2Square75,
  r2Square76,
  r2Square77,
  r2Square78,
  r2Square79,
  r2Square80,
  r2Square81,
  r2Square82,
  r2Square83,
  r2Square84,
  r2Square85,
  r2Square86,
  r2Square87,
  r2Square88,
  r2Square89,
  r2Square90,
  r2Square91,
  r2Square92,
  r2Square93,
  r2Square94,
  r2Square95,
  r2Square96,
  r2Square97,
  r2Square98,
  r2Square99,
  r2Square100,
  r2Square101,
  r2Square102,
  r2Square103,
  r2Square104,
  r2Square105,
  r2Square106,
  r2Square107,
  r2Square108,
  r2Square109,
  r2Square110,
  r2Square111,
  r2Square112,
  r2Square113,
  r2Square114,
  r2Square115,
  r2Square116,
  r2Square117,
  r2Square118,
  r2Square119,
  r2Square120,
  r2Square121,
  r2Square122,
  r2Square123,
  r2Square124,
  r2Square125,
  r2Square126,
  r2Square127,
  r2Square128,
  r2Square129,
  r2Square130,
  r2Square131,
  r2Square132,
  r2Square133,
  r2Square134,
  r2Square135,
  r2Square136,
  r2Square137,
  r2Square138,
  r2Square139,
  r2Square140,
  r2Square141]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r2SquareStarts_eq : Delta.sideOptions false = r2SquareStarts := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk0_eq : profilesStarting false r2SquareStart0 = [r2Square0,r2Square1,r2Square2,r2Square3,r2Square4,r2Square5,r2Square6,r2Square7,r2Square8,r2Square9,r2Square10,r2Square11,r2Square12,r2Square13,r2Square14,r2Square15,r2Square16,r2Square17,r2Square18,r2Square19,r2Square20,r2Square21,r2Square22,r2Square23,r2Square24,r2Square25,r2Square26,r2Square27,r2Square28,r2Square29,r2Square30,r2Square31,r2Square32,r2Square33,r2Square34,r2Square35,r2Square36,r2Square37,r2Square38,r2Square39,r2Square40,r2Square41,r2Square42,r2Square43,r2Square44,r2Square45,r2Square46,r2Square47] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk1_eq : profilesStarting false r2SquareStart1 = [r2Square48,r2Square49,r2Square50,r2Square51,r2Square52,r2Square53,r2Square54,r2Square55,r2Square56,r2Square57,r2Square58,r2Square59,r2Square60,r2Square61,r2Square62,r2Square63,r2Square64,r2Square65,r2Square66,r2Square67,r2Square68,r2Square69,r2Square70,r2Square71,r2Square72,r2Square73,r2Square74,r2Square75,r2Square76,r2Square77,r2Square78,r2Square79,r2Square80,r2Square81,r2Square82,r2Square83,r2Square84,r2Square85,r2Square86,r2Square87,r2Square88,r2Square89] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk2_eq : profilesStarting false r2SquareStart2 = [r2Square90,r2Square91,r2Square92,r2Square93,r2Square94,r2Square95,r2Square96,r2Square97,r2Square98,r2Square99,r2Square100,r2Square101] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk3_eq : profilesStarting false r2SquareStart3 = [r2Square102,r2Square103,r2Square104,r2Square105,r2Square106,r2Square107,r2Square108,r2Square109,r2Square110,r2Square111,r2Square112,r2Square113] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk4_eq : profilesStarting false r2SquareStart4 = [r2Square114] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk5_eq : profilesStarting false r2SquareStart5 = [r2Square115] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk6_eq : profilesStarting false r2SquareStart6 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk7_eq : profilesStarting false r2SquareStart7 = [r2Square116] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk8_eq : profilesStarting false r2SquareStart8 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk9_eq : profilesStarting false r2SquareStart9 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk10_eq : profilesStarting false r2SquareStart10 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk11_eq : profilesStarting false r2SquareStart11 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk12_eq : profilesStarting false r2SquareStart12 = [r2Square117,r2Square118,r2Square119,r2Square120,r2Square121,r2Square122,r2Square123,r2Square124,r2Square125,r2Square126,r2Square127,r2Square128,r2Square129,r2Square130,r2Square131,r2Square132,r2Square133] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk13_eq : profilesStarting false r2SquareStart13 = [r2Square134,r2Square135,r2Square136,r2Square137,r2Square138,r2Square139] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk14_eq : profilesStarting false r2SquareStart14 = [r2Square140] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk15_eq : profilesStarting false r2SquareStart15 = [r2Square141] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk16_eq : profilesStarting false r2SquareStart16 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk17_eq : profilesStarting false r2SquareStart17 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk18_eq : profilesStarting false r2SquareStart18 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk19_eq : profilesStarting false r2SquareStart19 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk20_eq : profilesStarting false r2SquareStart20 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk21_eq : profilesStarting false r2SquareStart21 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk22_eq : profilesStarting false r2SquareStart22 = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem fastProfiles_false_eq : fastProfiles false = r2SquareProfiles := by
  rw [fastProfiles_split,r2SquareStarts_eq]
  simp only [r2SquareStarts,List.flatMap_cons,List.flatMap_nil,r2SquareChunk0_eq,
    r2SquareChunk1_eq,
    r2SquareChunk2_eq,
    r2SquareChunk3_eq,
    r2SquareChunk4_eq,
    r2SquareChunk5_eq,
    r2SquareChunk6_eq,
    r2SquareChunk7_eq,
    r2SquareChunk8_eq,
    r2SquareChunk9_eq,
    r2SquareChunk10_eq,
    r2SquareChunk11_eq,
    r2SquareChunk12_eq,
    r2SquareChunk13_eq,
    r2SquareChunk14_eq,
    r2SquareChunk15_eq,
    r2SquareChunk16_eq,
    r2SquareChunk17_eq,
    r2SquareChunk18_eq,
    r2SquareChunk19_eq,
    r2SquareChunk20_eq,
    r2SquareChunk21_eq,
    r2SquareChunk22_eq,r2SquareProfiles]
  rfl

#print axioms fastProfiles_true_eq
#print axioms fastProfiles_false_eq
end CurvedDudeney.Epsilon
