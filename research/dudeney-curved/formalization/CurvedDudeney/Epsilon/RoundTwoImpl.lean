import CurvedDudeney.Epsilon.RoundTwoProfileData
import CurvedDudeney.Epsilon.RoundTwoT0
import CurvedDudeney.Epsilon.RoundTwoT1
import CurvedDudeney.Epsilon.RoundTwoT2
import CurvedDudeney.Epsilon.RoundTwoT3
import CurvedDudeney.Epsilon.RoundTwoT4
import CurvedDudeney.Epsilon.RoundTwoT5
import CurvedDudeney.Epsilon.RoundTwoT6

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem roundTwoAllFastProfilesChecked : ((fastProfiles true).flatMap (fun t =>
    (fastProfiles false).flatMap (Delta.modelsFor t))).all fastCheckModel = true := by
  rw [fastProfiles_true_eq,fastProfiles_false_eq,List.all_flatMap]
  simp only [r2TriangleProfiles,List.all_cons,List.all_nil,Bool.true_and,r2Triangle0_checked,r2Triangle1_checked,r2Triangle2_checked,r2Triangle3_checked,r2Triangle4_checked,r2Triangle5_checked,r2Triangle6_checked]

theorem roundTwoChecked : fastSharedCheck = true := by
  apply List.all_eq_true.mpr
  intro M hm
  obtain ⟨t,ht,hrest⟩ := List.mem_flatMap.mp hm
  obtain ⟨s,hs,hM⟩ := List.mem_flatMap.mp hrest
  exact List.all_eq_true.mp roundTwoAllFastProfilesChecked M
    (List.mem_flatMap.mpr ⟨t,profiles_mem_fast true t ht,
      List.mem_flatMap.mpr ⟨s,profiles_mem_fast false s hs,hM⟩⟩)

theorem roundTwoFiniteClaim : FiniteClaim sharedModels Admissible :=
  fastSharedCheckerSound roundTwoChecked

#print axioms roundTwoChecked
#print axioms roundTwoFiniteClaim

end CurvedDudeney.Epsilon
