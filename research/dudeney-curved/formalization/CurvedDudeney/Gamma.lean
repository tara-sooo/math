import CurvedDudeney.Beta

namespace CurvedDudeney.Gamma

def Circularity : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I)
    (R : SimpleRay F) (G : RecurrentCore R), G.graph.Circular

def Terminal : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I)
    (R : SimpleRay F) (G : RecurrentCore R), G.graph.Circular → False

theorem infinite (ray : InfiniteRay) (rank : Beta.RankReduction)
    (circle : Circularity) (terminal : Terminal) : InfiniteCase := by
  intro D I F h
  obtain ⟨R⟩ := ray D I F h
  obtain ⟨G⟩ := rank D I F R
  exact terminal D I F R G (circle D I F R G)

end CurvedDudeney.Gamma
