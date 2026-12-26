import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elementary half-plane geometry with open neighborhoods. There is no
Jordan, Schoenflies, regular-polygon, or ported-library import. -/
noncomputable section
namespace CurvedJ3.PolyReplace.GermKernel
open Set Metric
abbrev V := ℝ×ℝ
def signed (p u z : V) := u.1*(z.2-p.2)-u.2*(z.1-p.1)
def Germ (P : Set V) (p u : V) : Prop :=
  ∃ U : Set V, IsOpen U ∧ p∈U ∧ ∀ z∈U,z∈interior P ↔ 0<signed p u z

theorem antipodal {P Q : Set V} (hd : Disjoint (interior P) (interior Q))
    (p u v : V) (hu : u.1^2+u.2^2=1) (hv : v.1^2+v.2^2=1)
    (pu : Germ P p u)
    (qv : Germ Q p v) : u= -v := by
  by_contra ne
  have pos : 0<(u.1+v.1)^2+(u.2+v.2)^2 := by
    by_contra! hn
    have e1 : (u.1+v.1)^2=0 := by linarith [sq_nonneg (u.1+v.1),sq_nonneg (u.2+v.2)]
    have e2 : (u.2+v.2)^2=0 := by linarith [sq_nonneg (u.1+v.1),sq_nonneg (u.2+v.2)]
    have h1 := sq_eq_zero_iff.mp e1
    have h2 := sq_eq_zero_iff.mp e2
    apply ne; apply Prod.ext
    · change u.1= -v.1; linarith only [h1]
    · change u.2= -v.2; linarith only [h2]
  have posU : 0<u.1*(u.1+v.1)+u.2*(u.2+v.2) := by nlinarith only [hu,hv,pos]
  have posV : 0<v.1*(u.1+v.1)+v.2*(u.2+v.2) := by nlinarith only [hu,hv,pos]
  let f (t : ℝ) : V := (p.1-t*(u.2+v.2),p.2+t*(u.1+v.1))
  have fc : Continuous f := by exact (continuous_const.sub (continuous_id.mul continuous_const)).prodMk (continuous_const.add (continuous_id.mul continuous_const))
  have zero : f 0=p := by ext <;> simp [f]
  obtain ⟨U,uo,up,ug⟩ := pu
  obtain ⟨V',vo,vp,vg⟩ := qv
  have ho := (uo.inter vo).preimage fc
  have hm : (0:ℝ)∈f ⁻¹' (U∩V') := by rw [mem_preimage,zero]; exact ⟨up,vp⟩
  obtain ⟨r,hr,within⟩ := Metric.isOpen_iff.mp ho _ hm
  let t := r/2
  have ht : 0<t := half_pos hr
  have hz : f t∈U∩V' := within (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]; exact half_lt_self hr)
  have su : signed p u (f t)=t*(u.1*(u.1+v.1)+u.2*(u.2+v.2)) := by
    dsimp [signed,f]; ring
  have sv : signed p v (f t)=t*(v.1*(u.1+v.1)+v.2*(u.2+v.2)) := by
    dsimp [signed,f]; ring
  exact disjoint_left.mp hd ((ug _ hz.1).mpr (su.symm ▸ mul_pos ht posU))
    ((vg _ hz.2).mpr (sv.symm ▸ mul_pos ht posV))

/-- A true positive-left piece germ in a closed left supporting half-plane
must point forward along that wall, not just parallel to it. The host
need not supply a second side germ or a boundary-length comparison. -/
theorem wall {K : Set V} (p u v : V) (hu : u.1^2+u.2^2=1) (hv : v.1^2+v.2^2=1)
    (ku : Germ K p u)
    (side : ∀ z∈K,0≤signed p v z) : u=v := by
  let negHalf := {z : V | 0<signed p (-v) z}
  have op : IsOpen negHalf := by
    apply isOpen_lt continuous_const
    exact (continuous_const.mul (continuous_snd.sub continuous_const)).sub (continuous_const.mul (continuous_fst.sub continuous_const))
  have law (z : V) : signed p (-v) z=
      -signed p v z := by
    dsimp [signed]; ring
  have dis : Disjoint (interior K) (interior negHalf) := by
    apply disjoint_left.mpr
    intro z hz hy
    have neg : 0<signed p (-v) z := show z ∈ negHalf from interior_subset hy
    rw [law] at neg
    linarith only [neg,side z (interior_subset hz)]
  have b : Germ negHalf p (-v) := by
    refine ⟨univ,isOpen_univ,mem_univ _,?_⟩
    intro z _
    rw [op.interior_eq]
    rfl
  have nv : (-v).1^2+(-v).2^2=1 := by
    change (-v.1)^2+(-v.2)^2=1; nlinarith only [hv]
  simpa only [neg_neg] using antipodal dis p u (-v) hu nv ku b

end CurvedJ3.PolyReplace.GermKernel
#print axioms CurvedJ3.PolyReplace.GermKernel.antipodal
#print axioms CurvedJ3.PolyReplace.GermKernel.wall
