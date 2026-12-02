import RandomPascal.RayEnumerationCore
import RandomPascal.FastCheckerCore

open RandomPascal

-- Benchmark native decision on the smallest entire certificate before
-- spending resources on the three large certificates.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert3_native_acceptance :
    checkAllFast cert3 (raysCertified (planes cert3)) = true := by
  decide +native

#print axioms cert3_native_acceptance
