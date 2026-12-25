import CurvedJ3.PhysicalReturn
import CurvedJ3.FiniteRecords

/-! # Actual finite routes with constant tags, owners and affine coordinate charts
Each prefix is a single isometry on the whole exterior interval. The
corresponding spatial maps stay in the *actual* closed carrier even at the
interval's two ends, and successive maps still obey the original rigid
motion there (no assumption that the endpoint itself may be iterated). -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Return
open Set Function Reversal
open scoped Classical

theorem connected_one_piece {X J : Type*} [TopologicalSpace X] {P : J → Set X} {A : Set X}
    (ho : ∀ i, IsOpen (P i)) (hd : Pairwise fun i j => Disjoint (P i) (P j))
    (hc : IsConnected A) (hcov : A ⊆ ⋃ i, P i) : ∃ i, A ⊆ P i := by
  obtain ⟨t,ht⟩ := hc.nonempty
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov ht)
  let O := ⋃ j : {j : J // j ≠ i}, P j.1
  have hO : IsOpen O := isOpen_iUnion fun j => ho j.1
  have H : Disjoint (P i) O := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (hd j.2.symm) hx hj
  have hh : A ⊆ P i ∪ O := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcov hx)
    by_cases he : j = i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
  exact ⟨i,(hc.isPreconnected.subset_or_subset (ho i) hO H hh).resolve_right
    (fun hs => disjoint_left.mp H hi (hs ht))⟩

theorem prefix_isometry {F : ℝ → ℝ} {J : Type*} {S E B A : Set ℝ}
    (atls : Atlas F S E B J) (hs : A ⊆ S) (hm : MapsTo F S S) (hc : IsConnected A)
    {n : ℕ} (hb : ∀ j, 0 < j → j ≤ n → ∀ x ∈ A, F^[j] x ∉ B) :
    ∀ j ≤ n, ∃ g : ℝ ≃ᵢ ℝ, EqOn (F^[j]) g A := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨IsometryEquiv.refl ℝ,fun _ _ => rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨g,hg⟩ := ih (by omega)
    let Z := F^[j] '' A
    have hZc : IsConnected Z := hg.image_eq ▸ hc.image g g.continuous.continuousOn
    have hsub : Z ⊆ ⋃ i, atls.dom i := by
      rintro _ ⟨x,hx,rfl⟩
      apply mem_iUnion.mpr
      apply atls.covers _ ((hm.iterate j) (hs hx))
      simpa only [iterate_succ_apply'] using hb (j+1) (by omega) hj x hx
    obtain ⟨i,hi⟩ := connected_one_piece atls.isOpen_dom atls.disj hZc hsub
    refine ⟨g.trans (atls.isom i),?_⟩
    intro x hx
    rw [iterate_succ_apply',atls.step i (hi ⟨x,hx,rfl⟩),hg hx]
    rfl

end RegularPolygonJordan.Return

namespace RegularPolygonJordan.Dynamics
open Set Function CurvedDudeney Coordinates Reversal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

structure Route (d : System D) (U : Set ℝ) where
  time : ℕ
  positive : 0 < time
  iso : Fin (time+1) → (ℝ ≃ᵢ ℝ)
  chart : Fin (time+1) → Chart d
  eval : ∀ j, EqOn ((realF d)^[j.val]) (iso j) U
  fits : ∀ j, iso j '' U ⊆ (packing d).block (chart j)
  first : ∀ x ∈ U, First (realF d) (rE d) (rB d) time x (iso (Fin.last time) x)

theorem route_on_record (d : System D) (A : Record d) : Nonempty (Route d A.1) := by
  obtain ⟨r,hr,hA⟩ := A.2
  obtain ⟨n,g,first,_,_⟩ := actual_component_pairing d hr
  let U := A.1
  have fr : ∀ x ∈ U, First (realF d) (rE d) (rB d) n x (g x) := hA ▸ first
  have rU : r ∈ U := hA ▸ mem_connectedComponentIn hr
  have hUS : U ⊆ (packing d).space := by
    intro x hx
    have hh := connectedComponentIn_subset (good d) r (hA.ge hx)
    obtain ⟨v,_,rfl⟩ := hh.1
    exact (encode_range d).le ⟨v,rfl⟩
  have maps : MapsTo (realF d) (packing d).space (packing d).space := by
    rintro x hx
    obtain ⟨v,rfl⟩ := (encode_range d).ge hx
    rw [realF_encode]
    exact (encode_range d).le ⟨_,rfl⟩
  have hc : IsConnected U := hA ▸ isConnected_connectedComponentIn_iff.mpr hr
  have hB (i : ℕ) (h0 : 0<i) (hin : i≤n) (x : ℝ) (hx : x∈U) : (realF d)^[i] x ∉ rB d := by
    rcases lt_or_eq_of_le hin with h | rfl
    · exact fun he => (fr x hx).2.2.2.2 i h0 h (Or.inr he)
    · rw [(fr x hx).2.2.2.1]
      exact fun h => disjoint_left.mp (exterior_singular_disjoint d) (fr x hx).2.1 h
  choose iso he using fun j : Fin (n+1) => Return.prefix_isometry (actualAtlas d) hUS maps hc hB j.val (by omega)
  have hfit (j : Fin (n+1)) : ∃ c : Chart d, iso j '' U ⊆ (packing d).block c := by
    apply Return.connected_one_piece (packing d).block_open (fun _ _ h => (packing d).block_disjoint h)
      (hc.image _ (iso j).continuous.continuousOn)
    rintro _ ⟨x,hx,rfl⟩
    exact he j hx ▸ (maps.iterate j.val (hUS hx))
  choose ch hch using hfit
  refine ⟨⟨n,(fr r rU).2.2.1,iso,ch,he,hch,?_⟩⟩
  intro x hx
  have h := (fr x hx).2.2.2.1
  have hh : (iso (Fin.last n)) x = g x := (he (Fin.last n) hx).symm.trans h
  exact hh ▸ fr x hx

def Route.point {d : System D} {U : Set ℝ} (R : Route d U) (j : Fin (R.time+1)) (r : ℝ) : Plane :=
  (R.chart j).axis (R.iso j r - (packing d).off (R.chart j))

theorem Route.point_continuous {d : System D} {U : Set ℝ} (R : Route d U) (j : Fin (R.time+1)) :
    Continuous (R.point j) := (R.chart j).unitSpeed.continuous.comp ((R.iso j).continuous.sub continuous_const)

theorem Route.lifting {d : System D} {U : Set ℝ} (R : Route d U) (j : Fin (R.time+1)) {t : ℝ} (ht : t ∈ U) :
    ∃ u : State d, encode d u = (realF d)^[j.val] t ∧ chartOf d u = R.chart j ∧
      u.1.1 = (R.chart j).1.1 ∧ u.1.2.1 = (R.chart j).1.2.1 ∧ u.1.2.2 = R.point j t := by
  obtain ⟨u,he,hc,hb,hi,hp⟩ := encode_on_block d (R.chart j) (R.iso j t) (R.fits j ⟨t,ht,rfl⟩)
  exact ⟨u,he.trans (R.eval j ht).symm,hc,hb,hi,hp⟩

theorem Route.on_closed_carrier {d : System D} {U : Set ℝ} (R : Route d U) (j : Fin (R.time+1)) :
    MapsTo (R.point j) (closure U) (R.chart j).1.2.2 := by
  have hcl : IsClosed (R.chart j).1.2.2 := (R.chart j).ends.2 ▸ isClosed_segment _ _
  apply closure_minimal _ (hcl.preimage (R.point_continuous j))
  intro t ht
  obtain ⟨u,_,hc,_,_,hp⟩ := R.lifting j ht
  have h := (carrier_spec d u).2.2.mem
  change u.1.2.2 ∈ (chartOf d u).1.2.2 at h
  rw [hc,hp] at h
  exact h

theorem Route.motion_on_closure {d : System D} {U : Set ℝ} (R : Route d U) (j : Fin R.time) :
    EqOn (R.point j.succ) (motionAt D (R.chart j.castSucc).1.1 (R.chart j.castSucc).1.2.1 ∘ R.point j.castSucc) (closure U) := by
  apply EqOn.closure _ (R.point_continuous _) ((motionAt D _ _).continuous.comp (R.point_continuous _))
  intro t ht
  obtain ⟨u,he,_,hb,hi,hp⟩ := R.lifting j.castSucc ht
  obtain ⟨v,hv,_,_,_,hq⟩ := R.lifting j.succ ht
  have hvu : F d u = v := by
    apply encode_injective d
    rw [← realF_encode,he,hv]
    exact (iterate_succ_apply' (realF d) j.val t).symm
  change R.point j.succ t = motionAt D (R.chart j.castSucc).1.1 (R.chart j.castSucc).1.2.1 (R.point j.castSucc t)
  rw [← hp,← hq,← hvu,F_point,hb,hi]

#print axioms route_on_record
#print axioms Route.on_closed_carrier
#print axioms Route.motion_on_closure
end RegularPolygonJordan.Dynamics
