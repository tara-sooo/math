import RandomPascal.RayEnumerationCore
import RandomPascal.FastCheckerCore

/-!
Experimental kernel-only reduction of the smallest full certificate.
Unlike decide +native, this asks the kernel to reduce the actual
executable Boolean expression. This is kept outside the default library
and may exceed CI time or memory limits.
-/

open RandomPascal

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert3_kernel_acceptance :
    checkAllFast cert3 (raysCertified (planes cert3)) = true := by
  decide +kernel

#print axioms cert3_kernel_acceptance
