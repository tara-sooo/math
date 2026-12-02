import RandomPascal.FastCheckerCore

open RandomPascal

def main (args : List String) : IO UInt32 := do
  let ps3 := planes cert1
  if ps3 != planes cert2 || ps3 != planes cert1Extended then
    IO.eprintln "k=3 plane arrays differ"
    return 2
  let rs3 := rays ps3
  IO.println s!"k=3 planes={ps3.size} rays={rs3.size}"
  if ps3.size != 817 || rs3.size != 2981448 then return 2
  if !args.contains "--extended" || args.contains "--all" then
    if !(checkAllFast cert1 rs3) then return 1
    IO.println "first certificate: PASS"
  if args.contains "--extended" || args.contains "--all" then
    if !(checkAllFast cert1Extended rs3) then return 1
    IO.println "extended first certificate: PASS"
  if !(checkAllFast cert2 rs3) then return 1
  IO.println "second certificate: PASS"
  let ps2 := planes cert3
  let rs2 := rays ps2
  IO.println s!"k=2 planes={ps2.size} rays={rs2.size}"
  if ps2.size != 237 || rs2.size != 70871 then return 2
  if !(checkAllFast cert3 rs2) then return 1
  IO.println "third certificate: PASS"
  return 0
