import audit.GapExclude

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c1_3A : List (List Nat) := [[5,0,4,7,7],[5,0,7,4,7],[5,0,7,7,4],[5,4,0,7,7],[5,4,7,0,7],[5,7,0,4,7]]
def c1_3B : List (List Nat) := [[3,3,3,5,0,7,5]]
def c1_3K : List Nat := [578712552117633024,2251799813685260,576460752304209932,578712552117370892,2251799814471680,524300]

end CurvedJ3.AuditSheets36
