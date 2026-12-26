import CurvedJ3.PhysicalReturnCore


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
    have hZc : IsConnected Z := by
      unfold Z
      rw [hg.image_eq]
      exact hc.image g g.continuous.continuousOn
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
  change connectedComponentIn (good d) r = U at hA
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
  have hB (i : ℕ) (h0 : 0 < i) (hin : i≤n) (x : ℝ) (hx : x∈U) : (realF d)^[i] x ∉ rB d := by
    rcases lt_or_eq_of_le hin with h | rfl
    · exact fun he => (fr x hx).2.2.2.2 i h0 h (Or.inr he)
    · rw [(fr x hx).2.2.2.1]
      exact fun h => disjoint_left.mp (exterior_singular_disjoint d) (fr x hx).2.1 h
  choose iso he using fun j : Fin (n+1) => Return.prefix_isometry (actualAtlas d) hUS maps hc hB j.val (by omega)
  have hfit (j : Fin (n+1)) : ∃ c : Chart d, iso j '' U ⊆ (packing d).block c := by
    apply Return.connected_one_piece (packing d).block_open (fun _ _ h => (packing d).block_disjoint h)
      (hc.image _ (iso j).continuous.continuousOn)
    rintro _ ⟨x,hx,rfl⟩
    rw [← he j hx]; exact maps.iterate j.val (hUS hx)
  choose ch hch using hfit
  refine ⟨⟨n,(fr r rU).2.2.1,iso,ch,he,hch,?_⟩⟩
  intro x hx
  have h := (fr x hx).2.2.2.1
  have hh : (iso (Fin.last n)) x = g x := (he (Fin.last n) hx).symm.trans h
  rw [hh]; exact fr x hx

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
  have hcl : IsClosed (R.chart j).1.2.2 := by
    rw [(R.chart j).ends.2,← Coordinates.line_image (R.chart j).ends.1]
    exact (isCompact_Icc.image (R.chart j).unitSpeed.continuous).isClosed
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
  change connectedComponentIn (good d) x = U at hA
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
    (fun h => by rw [h]; exact left_mem_segment _ _ _) (fun h => by rw [h]; exact right_mem_segment _ _ _))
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


/-! # Actual finite exterior bands, counted once
Every regular component determines one other whole component. This is a
fixed-point-free involution of a finite type; an intrinsic band may thus
be represented by the endpoint with the smaller finite index without any
geometric orientation convention. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set Function CurvedDudeney Reversal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

def Paired (d : System D) (A B : Record d) : Prop :=
  ∃ n : ℕ, ∃ g : ℝ ≃ᵢ ℝ, (∀ x ∈ A.1, First (realF d) (rE d) (rB d) n x (g x)) ∧ g '' A.1 = B.1

theorem Paired.unique {d : System D} {A B B' : Record d} (h : Paired d A B) (h' : Paired d A B') :
    B = B' := by
  obtain ⟨n,g,hh,hg⟩ := h
  obtain ⟨m,f,hf,hf'⟩ := h'
  have eqs : EqOn g f A.1 := fun z hz => (Return.first_unique (hh z hz) (hf z hz)).2
  exact Subtype.ext (hg.symm.trans (eqs.image_eq.trans hf'))

theorem Paired.reverse {d : System D} {A B : Record d} (h : Paired d A B) : Paired d B A := by
  obtain ⟨n,g,hh,hg⟩ := h
  have hC : Involutive (realC d) :=
    Conjugacy.lift_involutive _ (encode_injective d) (congruence_involutive d)
  have hI : Involutive (realI d) :=
    Conjugacy.lift_involutive _ (encode_injective d) (seam_involutive d)
  have hE (t : ℝ) (ht : t ∈ rE d) : realI d t = t := by
    obtain ⟨v,hv,rfl⟩ := ht
    rw [realI,Conjugacy.lift_at _ (encode_injective d),(fixed_iff_terminal d _).mpr (Or.inl hv)]
  have hB (t : ℝ) (ht : t ∈ rB d) : realI d t = t := by
    obtain ⟨v,hv,rfl⟩ := ht
    rw [realI,Conjugacy.lift_at _ (encode_injective d),(fixed_iff_terminal d _).mpr (Or.inr hv)]
  refine ⟨n,g.symm,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hg.ge hy
    rw [g.symm_apply_apply]
    exact (hh x hx).reverse hC hI hE hB
  · ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,hx,rfl⟩ := hg.ge hy
      simpa only [g.symm_apply_apply] using hx
    · intro hz
      exact ⟨g z,hg.le ⟨z,hz,rfl⟩,g.symm_apply_apply z⟩

theorem partner_exists (d : System D) (A : Record d) : ∃ B : Record d, Paired d A B ∧ A≠B := by
  obtain ⟨x,hx,hA⟩ := A.2
  obtain ⟨n,g,hfirst,himage,hne⟩ := actual_component_pairing d hx
  have gx : g x ∈ good d := connectedComponentIn_nonempty_iff.mp
    ⟨g x,himage.le ⟨x,mem_connectedComponentIn hx,rfl⟩⟩
  let B : Record d := ⟨connectedComponentIn (good d) (g x),⟨g x,gx,rfl⟩⟩
  refine ⟨B,⟨n,g,hA ▸ hfirst,hA ▸ himage⟩,?_⟩
  intro he
  exact hne (hA.trans (congrArg Subtype.val he))

def partner (d : System D) (A : Record d) : Record d := (partner_exists d A).choose
theorem paired_partner (d : System D) (A : Record d) : Paired d A (partner d A) :=
  (partner_exists d A).choose_spec.1
theorem partner_free (d : System D) (A : Record d) : partner d A ≠ A :=
  (partner_exists d A).choose_spec.2.symm
theorem partner_involutive (d : System D) : Involutive (partner d) := fun A =>
  (paired_partner d (partner d A)).unique (paired_partner d A).reverse

noncomputable instance recordFintype (d : System D) : Fintype (Record d) := Fintype.ofFinite _
def orderRecord (d : System D) := Fintype.equivFin (Record d)
def Band (d : System D) := {A : Record d // orderRecord d A < orderRecord d (partner d A)}

instance bandFinite (d : System D) : Finite (Band d) := Finite.of_injective _ Subtype.val_injective

theorem exactly_one_band (d : System D) (A : Record d) :
    ∃! B : Band d, B.1 = A ∨ partner d B.1 = A := by
  let p := partner d
  let e := orderRecord d
  have hp : p (p A)=A := partner_involutive d A
  have hne : e A≠e (p A) := e.injective.ne (partner_free d A).symm
  have uniqueB (B C : Band d) (h : B.1=A ∨ p B.1=A) (h' : C.1=A ∨ p C.1=A) : B=C := by
    apply Subtype.ext
    have hB : e B.1 < e (p B.1) := B.2
    have hC : e C.1 < e (p C.1) := C.2
    rcases h with h|h <;> rcases h' with h'|h'
    · exact h.trans h'.symm
    · have eq := h.trans h'.symm
      have rev : p B.1 = C.1 := (congrArg p eq).trans (partner_involutive d C.1)
      have hbad : e (p C.1) < e C.1 := calc
        e (p C.1) = e B.1 := congrArg e eq.symm
        _ < e (p B.1) := hB
        _ = e C.1 := congrArg e rev
      exact (lt_asymm hC hbad).elim
    · have eq := h'.trans h.symm
      have rev : p C.1 = B.1 := (congrArg p eq).trans (partner_involutive d B.1)
      have hbad : e (p B.1) < e B.1 := calc
        e (p B.1) = e C.1 := congrArg e eq.symm
        _ < e (p C.1) := hC
        _ = e B.1 := congrArg e rev
      exact (lt_asymm hB hbad).elim
    · exact (partner_involutive d).injective (h.trans h'.symm)
  rcases lt_or_gt_of_ne hne with hl | hr
  · exact ⟨⟨A,hl⟩,Or.inl rfl,fun C hC => uniqueB _ _ hC (Or.inl rfl)⟩
  · let B : Band d := ⟨p A,show e (p A) < e (p (p A)) from by rw [hp]; exact hr⟩
    exact ⟨B,Or.inr hp,fun C hC => uniqueB _ _ hC (Or.inr hp)⟩

#print axioms partner_involutive
#print axioms exactly_one_band
end RegularPolygonJordan.Dynamics
