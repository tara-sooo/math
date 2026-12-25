import CurvedJ3.Routes
import CurvedJ3.RimRows

/-! # Honest endpoints of every physical exterior domain
The ends of each refined interval are either actual carrier ends or
actual singular-path cuts. Inside the source carrier no auxiliary
subdivision marks are inserted. Endpoints of exterior carriers on a
finite polygon rim belong to a true site or to the prescribed side ends. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set Function CurvedDudeney Straight Coordinates
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

theorem component_closed_within {W : Set ℝ} {x : ℝ} (hx : x ∈ W) :
    closure (connectedComponentIn W x) ∩ W ⊆ connectedComponentIn W x := by
  let A := connectedComponentIn W x
  intro y hy
  have hs : IsConnected (insert y A) := (isConnected_connectedComponentIn_iff.mpr hx).subset_closure
    (subset_insert _ _) (insert_subset hy.1 subset_closure)
  have hW : insert y A ⊆ W := insert_subset hy.2 (connectedComponentIn_subset W x)
  exact (hs.isPreconnected.subset_connectedComponentIn (mem_insert_of_mem y (mem_connectedComponentIn hx)) hW)
    (mem_insert y A)

theorem open_interval_description {U : Set ℝ} (hc : IsConnected U) (ho : IsOpen U)
    (hb : BddBelow U) (ha : BddAbove U) : U = Ioo (sInf U) (sSup U) := by
  refine subset_antisymm ?_ (hc.Ioo_csInf_csSup_subset hb ha)
  intro x hx
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp ho x hx
  have hl : x-δ/2 ∈ U := hball (by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (show x-δ/2-x ≤ 0 by linarith)]; linarith)
  have hr : x+δ/2 ∈ U := hball (by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (show 0 ≤ x+δ/2-x by linarith)]; linarith)
  exact ⟨(csInf_le hb hl).trans_lt (by linarith), (show x < x+δ/2 by linarith).trans_le (le_csSup ha hr)⟩

/-- One complete refined exterior domain, with exact corner/cut alternatives
in its global real coordinates. The cutoff l,r may coincide with a block
endpoint in one chart even when the same actual point is another chart's
endpoint. -/
theorem record_ends (d : System D) (A : Record d) :
    ∃ c : Chart d, ∃ l r : ℝ, l < r ∧ A.1 = Ioo l r ∧
      (packing d).off c ≤ l ∧ r ≤ (packing d).off c + (packing d).len c ∧
      (l = (packing d).off c ∨ l ∈ rQ d) ∧
      (r = (packing d).off c + (packing d).len c ∨ r ∈ rQ d) ∧
      (packing d).block c ⊆ rE d := by
  obtain ⟨x,hx,hA⟩ := A.2
  let U := A.1
  have hc : IsConnected U := hA ▸ isConnected_connectedComponentIn_iff.mpr hx
  have hUG : U ⊆ good d := hA ▸ connectedComponentIn_subset (good d) x
  have hUo : IsOpen U := hA ▸ (rE_open d |>.sdiff (rQ_finite d).isClosed).connectedComponentIn
  have hUS : U ⊆ (packing d).space := by
    intro r hr
    obtain ⟨v,_,rfl⟩ := (hUG hr).1
    exact (encode_range d).le ⟨v,rfl⟩
  obtain ⟨c,hcU⟩ := Return.connected_one_piece (packing d).block_open
    (fun _ _ h => (packing d).block_disjoint h) hc hUS
  have xU : x ∈ U := hA ▸ mem_connectedComponentIn hx
  obtain ⟨v,hv,rfl⟩ := hx.1
  have hcv : chartOf d v = c := by
    by_contra hn
    exact disjoint_left.mp ((packing d).block_disjoint hn) (encode_block d v) (hcU xU)
  have hcc : (packing d).block c ⊆ rE d := hcv ▸ block_exterior d v hv
  let a := (packing d).off c
  let b := a+(packing d).len c
  let l := sInf U; let r := sSup U
  have ha : a ∈ lowerBounds U := fun _ hz => (hcU hz).1.le
  have hb : b ∈ upperBounds U := fun _ hz => (hcU hz).2.le
  have hbd : BddBelow U := ⟨a,ha⟩
  have hbu : BddAbove U := ⟨b,hb⟩
  have descr : U = Ioo l r := open_interval_description hc hUo hbd hbu
  have hLR : l<r := let hx' := descr.le xU; hx'.1.trans hx'.2
  have hla : a≤l := le_csInf hc.nonempty ha
  have hrb : r≤b := csSup_le hc.nonempty hb
  have clim : closure U ∩ good d ⊆ U := by simpa only [← hA] using component_closed_within hx
  have no (t : ℝ) (ht : t∈closure U) (ht' : t∉U) (htc : t∈(packing d).block c) : t∈rQ d := by
    by_contra hn
    exact ht' (clim ⟨ht,hcc htc,hn⟩)
  refine ⟨c,l,r,hLR,descr,hla,hrb,?_,?_,hcc⟩
  · rcases eq_or_lt_of_le hla with he | hl
    · exact Or.inl he.symm
    · exact Or.inr (no l (csInf_mem_closure hc.nonempty hbd) (fun h => (lt_irrefl l) (descr.le h).1)
        ⟨hl,hLR.trans_le hrb⟩)
  · rcases eq_or_lt_of_le hrb with he | hr
    · exact Or.inl he
    · exact Or.inr (no r (csSup_mem_closure hc.nonempty hbu) (fun h => (lt_irrefl r) (descr.le h).2)
        ⟨hla.trans_lt hLR,hr⟩)

theorem middle_thirds {d : System D} (A : Record d) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ A.1 := by
  obtain ⟨_,l,r,hlr,hA,_⟩ := record_ends d A
  refine ⟨(2*l+r)/3,(l+2*r)/3,by linarith,?_⟩
  intro t ht
  exact hA.ge ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem Route.point_isometry {d : System D} {U : Set ℝ} (R : Route d U) (j : Fin (R.time+1)) :
    Isometry (R.point j) := by
  apply isometry_iff_dist_eq.mpr
  intro s t
  change dist ((R.chart j).axis (R.iso j s - (packing d).off (R.chart j)))
    ((R.chart j).axis (R.iso j t - (packing d).off (R.chart j))) = _
  rw [(R.chart j).unitSpeed.dist_eq,← (R.iso j).dist_eq s t,Real.dist_eq,Real.dist_eq]
  congr 1
  ring

/-- Any continuous extension of the physical open visit agrees pointwise
with its formula on both ends. No endpoint is declared regular. -/
theorem Route.unique_limit {d : System D} {U : Set ℝ} (R : Route d U) (j : Fin (R.time+1))
    {g : ℝ → Plane} (hg : Continuous g) (he : EqOn g (R.point j) U) :
    EqOn g (R.point j) (closure U) := he.closure hg (R.point_continuous j)

theorem endpoint_is_original (d : System D) (b : Bool) (m : Bool → Finset Plane) (hm : Retains d m)
    (side : ∀ x ∈ frontier (host X Y b), ∃ p ∈ m b, ∃ q ∈ m b, p ≠ q ∧
      segment ℝ p q ⊆ frontier (host X Y b) ∧ x ∈ segment ℝ p q)
    (c : Chart d) (hc : c.1.1 = b) {x : Plane} (hr : x ∈ frontier (host X Y b))
    (hx : x = c.p ∨ x = c.q) : x ∈ Physical.sites (d.cuts b) ∪ m b := by
  by_contra hn
  obtain ⟨p,hp,q,hq,hne,hside,hseg⟩ := side x hr
  obtain ⟨i,A,hA,_,ha,ht⟩ := full_rim_side d b m hm hne hp hq hside hseg
  have hxin : x ∈ c.1.2.2 := c.ends.2.ge (hx.elim
    (fun h => h ▸ left_mem_segment _ _ _) (fun h => h ▸ right_mem_segment _ _ _))
  let H := partition D b
  have hmi : x ∈ piece D b i := (H.closed i).closure_eq.le (frontier_subset_closure (hA.2.1 ha))
  have hmc : x ∈ piece D b c.1.2.1 := (H.closed _).closure_eq.le (frontier_subset_closure
    (hc ▸ c.2.1.2.1 hxin))
  have hidx : i = c.1.2.1 := by
    by_contra hd
    exact hn (Finset.mem_union_left _ (Finset.mem_union_left _ ((Physical.mem_rimSites H (d.cuts b) x).mpr
      ⟨hr,Physical.two_le_owners hd hmi hmc⟩)))
  have hAc : A = c.1.2.2 := unique_maximal_of_through
    ((Alpha.jordanPieceTopology _ (H.jordan i)).2.2.2.2) hA
    (by simpa only [hc,← hidx] using c.2.1) (ht hn) hxin
  obtain ⟨s,hs,hsx⟩ := (c.positions x).mp (hAc ▸ ht hn)
  have z0 : c.axis 0 = c.p := by simp [Chart.axis,line_apply]
  have z1 : c.axis ((packing d).len c) = c.q := by
    change Coordinates.line c.p c.q (dist c.p c.q) = _
    simp [line_apply,div_self (dist_pos.mpr c.ends.1).ne']
  rcases hx with rfl | rfl
  · exact hs.1.ne' (c.unitSpeed.injective (hsx.trans z0.symm))
  · exact hs.2.ne (c.unitSpeed.injective (hsx.trans z1.symm))

#print axioms record_ends
#print axioms Route.unique_limit
#print axioms endpoint_is_original
end RegularPolygonJordan.Dynamics
