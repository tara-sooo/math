import audit.GapFast

/-! Prefix pieces are separately reducible: an expensive global reduction
is not part of the trusted path. Every genuine cap with the prescribed
symbol counts is represented, even when several readings tie for least. -/
namespace CurvedJ3.AuditGap
open AuditPort

abbrev Pod := List Nat × List Nat

def stages : Nat → List Nat → List Pod
  | 0,q => [([],q)]
  | k+1,q => (picks q).flatMap fun (i,v) =>
    (stages k v).map fun (p,r) => (i::p,r)

def capPods (d : Nat) (q : List Nat) : List Pod :=
  (picks q).flatMap fun (i,v) => if i%2=1 then
    (stages d v).map (fun (p,r) => (i::p,r)) else []

private theorem stages_cover {k n : Nat} {q w : List Nat}
    (h : w ∈ words (k+n) q) :
    ∃ p ∈ stages k q, ∃ z ∈ words n p.2, w=p.1++z := by
  induction k generalizing q w with
  | zero =>
    exact ⟨([],q), by simp [stages],w,by simpa using h,rfl⟩
  | succ k ih =>
    rw [Nat.succ_add,words,List.mem_flatMap] at h
    obtain ⟨⟨i,v⟩,hi,vw⟩ := h
    obtain ⟨w',hw,rfl⟩ := List.mem_map.mp vw
    obtain ⟨⟨p,r⟩,hp,z,hz,eq⟩ := ih hw
    refine ⟨(i::p,r), List.mem_flatMap.mpr ⟨(i,v),hi,
      List.mem_map.mpr ⟨(p,r),hp,rfl⟩⟩, z,hz,?_⟩
    simp [eq]

theorem pods_cover {q w : List Nat} {d : Nat} (hd : d ≤ q.sum-1)
    (hw : w ∈ capWords q) :
    ∃ p ∈ capPods d q, ∃ z ∈ words (q.sum-1-d) p.2, w=p.1++z := by
  obtain ⟨⟨i,v⟩,hi,hv⟩ := List.mem_flatMap.mp hw
  by_cases hti : i%2=1
  · simp only [hti,if_true] at hv
    obtain ⟨w',hw',rfl⟩ := List.mem_map.mp hv
    have e : d+(q.sum-1-d)=q.sum-1 := by omega
    have hh : w' ∈ words (d+(q.sum-1-d)) v := by simpa [e] using hw'
    obtain ⟨⟨p,r⟩,hp,z,hz,eq⟩ := stages_cover hh
    refine ⟨(i::p,r), List.mem_flatMap.mpr ⟨(i,v),hi,?_⟩,z,hz,?_⟩
    · simp only [hti,if_true]
      exact List.mem_map.mpr ⟨(p,r),hp,rfl⟩
    · simp [eq]
  · simp [hti] at hv

/-- A partition of a cap census records just the needed half-signatures.
none is the unrestricted small cap; some keys is the large cap, searched
only after its possible counterpart signatures are known. -/
def takeSig (src : Bool) (keys : Option (List Nat)) (w : List Nat) : Bool :=
  match keys with
  | none => true
  | some ks => ks.contains (signature src w)

def readPod (src : Bool) (keys : Option (List Nat)) (fuel : Nat) (p : Pod) : List (List Nat) :=
  (words fuel p.2).filterMap fun z =>
    let w := p.1++z
    if takeSig src keys w && canonical w then some w else none

def census (src : Bool) (q : List Nat) (d : Nat) (keys : Option (List Nat)) : List (List Nat) :=
  (capPods d q).flatMap (readPod src keys (q.sum-1-d))

theorem census_mem {src : Bool} {q w : List Nat} {d : Nat} {keys : Option (List Nat)}
    (hd : d ≤ q.sum-1) (hw : w ∈ capWords q) (hc : canonical w = true)
    (hk : takeSig src keys w = true) : w ∈ census src q d keys := by
  obtain ⟨p,hp,z,hz,rfl⟩ := pods_cover hd hw
  exact List.mem_flatMap.mpr ⟨p,hp,List.mem_filterMap.mpr ⟨z,hz,by simp [hk,hc]⟩⟩

def pairList (us vs : List (List Nat)) : List (List Nat × List Nat) :=
  us.flatMap fun a => vs.filterMap fun b =>
    if signature true a == signature false b then some (a,b) else none

theorem pairList_mem {us vs : List (List Nat)} {a b : List Nat}
    (ha : a∈us) (hb : b∈vs) (h : signature true a=signature false b) :
    (a,b) ∈ pairList us vs := by
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_filterMap.mpr ⟨b,hb,by simp [h]⟩⟩

#print axioms census_mem
#print axioms pairList_mem
end CurvedJ3.AuditGap
