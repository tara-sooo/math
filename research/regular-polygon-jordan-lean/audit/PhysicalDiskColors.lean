import audit.PhysicalDiskFlags
import CurvedJ3.GapLongIndex

/-! Coordinates and colors of the two *individual* physical flags are
transported through the actual global numbering. This supplies the
unordered color-pair condition without inventing an orientation. -/
namespace CurvedJ3.AuditRim.Disk
open AuditGap GapMachine GapLongIndex

private theorem col_left {m sh ys} (a b : List Nat) (i : Fin a.length) :
    col (layout m sh ys a b) i.val=digit a i.val/2 := by
  change (((a++b).map (·/2)).toArray[i.val]?).getD 0=_
  rw [List.getElem?_toArray,List.getElem?_map,List.getElem?_append_left i.isLt]
  rw [List.getElem?_eq_getElem i.isLt]
  simp [digit]

private theorem col_right {m sh ys} (a b : List Nat) (i : Fin b.length) :
    col (layout m sh ys a b) (a.length+i.val)=digit b i.val/2 := by
  change (((a++b).map (·/2)).toArray[a.length+i.val]?).getD 0=_
  rw [List.getElem?_toArray,List.getElem?_map,List.getElem?_append_right (by omega)]
  simp [digit]

private theorem next_val {n : Nat} [NeZero n] (i : Fin n) : next n i.val=(succC i).val := by
  by_cases e : i.val+1=n
  · simp [next,succC,e]
  · have lt : i.val+1<n := by have := i.isLt; omega
    simp [next,succC,e,Nat.mod_eq_of_lt lt]

private theorem nextL {m sh ys} (a b : List Nat) [NeZero a.length] [NeZero b.length]
    (i : Fin a.length) : nx (layout m sh ys a b) i.val=(succC i).val := by
  have h:= (numbered_next (k:=m) (sh:=sh) (ys:=ys) a b (finSumFinEquiv (Sum.inl i))).symm
  simpa [nextBoth] using h

private theorem nextR {m sh ys} (a b : List Nat) [NeZero a.length] [NeZero b.length]
    (i : Fin b.length) : nx (layout m sh ys a b) (a.length+i.val)=a.length+(succC i).val := by
  have h:= (numbered_next (k:=m) (sh:=sh) (ys:=ys) a b (finSumFinEquiv (Sum.inr i))).symm
  simpa [nextBoth] using h

theorem entries {m sh ys} (a b : List Nat) [NeZero a.length] [NeZero b.length]
    (j : Fin (a.length+b.length)) :
    Sym2.mk ((entry a b j.val).a/2) ((entry a b j.val).b/2) =
    Sym2.mk (col (layout m sh ys a b) j.val) (col (layout m sh ys a b) (nx (layout m sh ys a b) j.val)) := by
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i|i
  · change Sym2.mk ((entry a b i.val).a/2) ((entry a b i.val).b/2)=
      Sym2.mk (col (layout m sh ys a b) i.val) (col (layout m sh ys a b) (nx (layout m sh ys a b) i.val))
    rw [nextL (m:=m) (sh:=sh) (ys:=ys) a b i,col_left a b i,col_left a b (succC i)]
    simp [entry,i.isLt,next_val i]
  · change Sym2.mk ((entry a b (a.length+i.val)).a/2) ((entry a b (a.length+i.val)).b/2)=
      Sym2.mk (col (layout m sh ys a b) (a.length+i.val)) (col (layout m sh ys a b) (nx (layout m sh ys a b) (a.length+i.val)))
    rw [nextR a b i,col_right a b i,col_right a b (succC i)]
    simp [entry,next_val i]

/-- Numeric layouts recover the original symbol printed at a specified
site of the physical reading. -/
theorem physical_digit {V E : Type*} {n : Nat} [NeZero n] {e : E→Sym2 V}
    (c : PhysicalCircle n e) (sym : V→Nat) (i : Fin n) : digit (c.word sym) i.val = sym (c.sites i) := by
  simp [digit,PhysicalCircle.word,List.getElem_ofFn]

/-- Compute the layout color on the same sum of true vertices as siteNumber;
the size equalities are consequences of a word of an actual rim reading. -/
theorem reading_color {V W E F : Type*} {n t : Nat} [NeZero n] [NeZero t]
    {es : E→Sym2 V} {et : F→Sym2 W} (s : PhysicalCircle n es) (r : PhysicalCircle t et)
    (f : V⊕W→Nat) {m sh ys} (x : V⊕W) :
    col (layout m sh ys (s.word fun v=>f (.inl v)) (r.word fun v=>f (.inr v)))
      (siteNumber s.sites r.sites x).val=f x/2 := by
  let a := s.word (fun v=>f (.inl v))
  let b := r.word (fun v=>f (.inr v))
  have la : a.length=n := by simp [a,PhysicalCircle.word]
  have lb : b.length=t := by simp [b,PhysicalCircle.word]
  rcases x with v|v
  · let j := s.sites.symm v
    change col (layout m sh ys a b) j.val=_
    have eq := col_left (m:=m) (sh:=sh) (ys:=ys) a b (Fin.cast la.symm j)
    change col _ j.val=digit a j.val/2 at eq
    rw [eq,physical_digit s _ j,s.sites.apply_symm_apply]
  · let j := r.sites.symm v
    change col (layout m sh ys a b) (n+j.val)=_
    have eq := col_right (m:=m) (sh:=sh) (ys:=ys) a b (Fin.cast lb.symm j)
    change col _ (a.length+j.val)=digit b j.val/2 at eq
    rw [←la,eq,physical_digit r _ j,r.sites.apply_symm_apply]

theorem colored_letters {V W : Type*} {m sh ys} (a b : List Nat)
    (s : Fin a.length ≃ V) (t : Fin b.length ≃ W) (f : V⊕W→Nat)
    (sa : ∀ i,a.get i/2=f (.inl (s i))) (tb : ∀ i,b.get i/2=f (.inr (t i)))
    (v : V⊕W) : col (layout m sh ys a b) (siteNumber s t v).val=f v := by
  rcases v with x|y
  · change col (layout m sh ys a b) (s.symm x).val=_
    rw [col_left a b (s.symm x)]
    simpa [digit] using sa (s.symm x)
  · change col (layout m sh ys a b) (a.length+(t.symm y).val)=_
    rw [col_right a b (t.symm y)]
    simpa [digit] using tb (t.symm y)

theorem matching_colors {B G : Type*} {m sh ys} (a b : List Nat) [NeZero a.length] [NeZero b.length]
    (sites : G ≃ Fin (a.length+b.length)) (num : (B×Bool) ≃ Fin (a.length+b.length))
    (endpt : B×Bool→Bool→G) (bs : List B)
    (flags : ∀ z,Sym2.mk (sites (endpt z false)).val (sites (endpt z true)).val =
      Sym2.mk (num z).val (nx (layout m sh ys a b) (num z).val))
    (color : G→Nat) (atSite : ∀ x,col (layout m sh ys a b) (sites x).val=color x)
    (matched : ∀ h e,color (endpt (h,false) e)=color (endpt (h,true) e))
    (p : Nat×Nat) (hp : p∈numberedPairs num bs) : SameColors (entry a b p.1) (entry a b p.2) := by
  obtain ⟨h,_,rfl⟩:=List.mem_map.mp hp
  let L := layout m sh ys a b
  have g (z : B×Bool) : Sym2.mk (color (endpt z false)) (color (endpt z true)) =
      Sym2.mk ((entry a b (num z).val).a/2) ((entry a b (num z).val).b/2) := by
    rw [entries (m:=m) (sh:=sh) (ys:=ys) a b (num z)]
    have E := congrArg (Sym2.map (col L)) (flags z)
    simpa only [Sym2.map_mk,atSite,L] using E
  have eq := calc
    _ = _ := (g (h,false)).symm
    _ = _ := congrArg₂ Sym2.mk (matched h false) (matched h true)
    _ = _ := g (h,true)
  exact Sym2.eq_iff.mp eq

#print axioms entries
#print axioms reading_color
#print axioms matching_colors
end CurvedJ3.AuditRim.Disk
