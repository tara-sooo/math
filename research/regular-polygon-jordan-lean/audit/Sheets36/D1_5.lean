import audit.GapExclude

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c1_5A : List (List Nat) := [[5,0,7,4,7,0],[5,7,0,4,0,7]]
def c1_5B : List (List Nat) := [[3,3,3,5,5,7],[3,3,3,5,7,5],[3,3,5,3,5,7],[3,3,5,3,7,5],[3,3,5,5,3,7],[3,5,3,5,3,7]]
def c1_5K : List Nat := [789504,0,527872,262656]

end CurvedJ3.AuditSheets36
