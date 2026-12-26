import audit.SquarePhysical
import audit.HexPhysical
import audit.PhysicalScale

/-! Collapse every metric premise at the 3x4 and 3x6 terminals to
the length of each true band and the measured mass of each true side.
The same original B is used at its two globally renumbered ends.
There is no numerical assumption about a long bit, existence of blocks,
bounds on one target cell, or passing a sheet. -/
namespace CurvedJ3.AuditRim
open AuditGap AuditPort GapLeafDisk GapLeafRows GapLongIndex GapCensusGuard

theorem measured_triangle {Band : Type*} {sh : List Shape} {ys : List Occupancy}
    {a b : List Nat} (sc : a∈capWords (quotas sh ys true)) (tc : b∈capWords (quotas sh ys false))
    (ca : canonical a=true) (cb : canonical b=true)
    (allocation : List.Forall₂ (fun x y=>∃ u≤x.w,split x u=y) sh ys)
    (tag : Band×Bool→Bool) (S : Fin a.length≃{z // tag z=false})
    (T : Fin b.length≃{z // tag z=true}) (bs : List Band) (nd : bs.Nodup) (all : ∀ e,e∈bs)
    (ell : Band→ℝ) (pos : ∀ e,0<ell e) (A M : ℝ) (nonneg : 0≤M)
    (three : Rows.numberTips a=3)
    (sMass : ∀ j : Fin (Rows.numberTips a),
      (∑ i,if Rows.rowId a (Rows.tipStart_of_capWord sc) i=j then ell (S i).val.1 else 0)=A)
    (tMass : ∀ j : Fin (Rows.numberTips b),
      (∑ i,if Rows.rowId b (Rows.tipStart_of_capWord tc) i=j then ell (T i).val.1 else 0)=M)
    (kind : (sh∈table34 ∧ M<A ∧ A<2*M) ∨ (sh∈table36 ∧ 2*M<A))
    (actS : source ys=a.length) (actT : target ys=b.length) :
    let P:=numberedPairs (number tag S T) bs
    portTest ys (P.countP (cross a.length))=true →
    DiskWalks (layout 3 sh ys a b) P →
    (∀ p∈P,SameColors (entry a b p.1) (entry a b p.2)) → False := by
  intro P port walks colors
  let num:=number tag S T
  let L:=numberLen num ell
  let start:=Rows.tipStart_of_capWord sc
  let finish:=Rows.tipStart_of_capWord tc
  have Hcov:=cover num bs nd all
  have SL (i : Fin a.length) : L i.val=ell (S i).val.1:=Rows.src_length tag S T ell i
  have TL (i : Fin b.length) : L (a.length+i.val)=ell (T i).val.1:=Rows.dst_length tag S T ell i
  have measuredS (j : Fin (Rows.numberTips a)) :
      (∑ i,if Rows.rowId a start i=j then L i.val else 0)=A := by simpa only [SL] using sMass j
  have measuredT (j : Fin (Rows.numberTips b)) :
      (∑ i,if Rows.rowId b finish i=j then L (a.length+i.val) else 0)=M := by simpa only [TL] using tMass j
  have lt : M<A := by rcases kind with ⟨_,h,k⟩|⟨_,h⟩ <;> linarith
  have ne : A≠M+M := by rcases kind with ⟨_,h,k⟩|⟨_,h⟩ <;> linarith
  let E := Rows.actual_lengths (sh:=sh) (ys:=ys) a b start finish three.symm L A M lt.ne' ne
    P Hcov (fun _ _ h=>paired_length num ell bs h) measuredS measuredT
  obtain ⟨s,t,u,H⟩:=Rows.triangle_runs a start three
  obtain ⟨X,Y,Z⟩:=Rows.triangle_blocks H start three L A (fun i=>by rw [SL]; exact pos _) measuredS
  have bound (j : Nat) (hj : j∈List.range' a.length b.length) : L j≤M := by
    obtain ⟨lo,hi⟩:=List.mem_range'_1.mp hj
    let q : Fin b.length:=⟨j-a.length,by omega⟩
    have eq : j=a.length+q.val := by dsimp [q]; omega
    have B := Rows.occ_le_row (Rows.rowId b finish) (fun i=>L (a.length+i.val))
      (fun i=>by rw [TL]; exact (pos _).le) measuredT q
    rw [eq]; exact B
  rcases kind with ⟨table,_,_⟩|⟨table,strict⟩
  · exact AuditSquareTerminal.actual_square_negative table allocation sc tc ca cb H Hcov port walks E
      X Y Z (fun j h=>(bound j h).trans_lt lt) colors actS actT
  · exact AuditHexTerminal.actual_hex_negative table allocation sc tc ca cb H Hcov (Rows.real_cross_bound port)
      port walks E X Y Z nonneg strict bound colors actS

#print axioms measured_triangle
end CurvedJ3.AuditRim
