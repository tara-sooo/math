import RegularJordan.PolyAnchoredCuts
import RegularJordan.PolyMarkedComponents
import CurvedJ3.PhysicalEdges
import Schoenflies.RealizeSubdiv

/-! The actual owner circles cut at the same physical sites, not fitted graph data. -/
noncomputable section
open Set CurvedDudeney CurvedDudeney.Alpha RegularPolygonJordan.Physical
namespace CurvedJ3.PolyReplace

structure OwnerRows (P : Fin 3→Set Plane) (V : Set Plane) where
  n : Fin 3→ℕ
  arc : (i : Fin 3)→Fin (n i)→Arc
  sub : ∀ i k,(arc i k).carrier⊆frontier (P i)
  cover : ∀ i x,x∈frontier (P i)→∃ k,x∈(arc i k).carrier
  sep : ∀ i k l,k≠l→Disjoint (Beta.arcOpen (arc i k)) (arc i l).carrier
  avoids : ∀ i k,Disjoint (Beta.arcOpen (arc i k)) V
  ends : ∀ i k,(arc i k).start∈V ∧ (arc i k).finish∈V

theorem owner_rows_from_true_partition {H : Set Plane} {P : Fin 3→Set Plane}
    (h : Partition H P) (T : TwoCuts H P) (V : Set Plane) (hv : V.Finite)
    (hs : (sites T : Set Plane) ⊆ V) : Nonempty (OwnerRows P V) := by
  have row (i : Fin 3) : ∃ n : ℕ, ∃ a : Fin n→Arc,
        (∀ k,(a k).carrier⊆frontier (P i)) ∧
        (∀ x∈frontier (P i),∃ k,x∈(a k).carrier) ∧
        (∀ k l,k≠l→Disjoint (Beta.arcOpen (a k)) (a l).carrier) ∧
        (∀ k,Disjoint (Beta.arcOpen (a k)) V) ∧
        ∀ k,(a k).start∈V ∧ (a k).finish∈V := by
    obtain ⟨p,hp,q,hq,hpC,hqC,hpq⟩ := two_anchors h T i
    exact jordan_partition_with_ends (jordanPieceTopology _ (h.jordan i)).2.2.2.2
      V hv p q hpC hqC hpq (hs hp) (hs hq)
  choose n a sub cov sep av ends using row
  exact ⟨⟨n,a,sub,cov,sep,av,ends⟩⟩

theorem full_neighbor_from_one_point {H : Set Plane} {P : Fin 3→Set Plane}
    (h : Partition H P) (T : TwoCuts H P) {i j : Fin 3} {a : Arc}
    (ha : a.carrier⊆frontier (P i)) (hd : Disjoint (Beta.arcOpen a) (sites T))
    {x : Plane} (hx : x∈Beta.arcOpen a) (hj : x∈frontier (P j)) :
    a.carrier⊆frontier (P j) := by
  by_cases hij : i=j
  · subst j; exact ha
  obtain ⟨l,hl,hs⟩ := continuous_edge_neighbor h T i a ha hd
  have u := unique_neighbor h T (ha hx.1) (fun hm => disjoint_left.mp hd hx hm)
  have e : l=some j := u.unique ⟨hl,hs hx.1⟩ ⟨by simpa using Ne.symm hij,hj⟩
  rw [e] at hs
  exact hs

namespace OwnerRows
variable {P : Fin 3→Set Plane} {V : Set Plane} (R : OwnerRows P V)

theorem open_eq (i : Fin 3) (k : Fin (R.n i)) :
    (R.arc i k).carrier \ V = Beta.arcOpen (R.arc i k) := by
  ext x
  constructor
  · rintro ⟨hx,hn⟩; refine ⟨hx,?_⟩
    rintro (hc|hc)
    · exact hn (hc ▸ (R.ends i k).1)
    · exact hn (hc ▸ (R.ends i k).2)
  · exact fun hx => ⟨hx.1,fun hz => disjoint_left.mp (R.avoids i k) hx hz⟩

theorem marked (i : Fin 3) : MarkedEdgeCover (fun k => (R.arc i k).carrier) V where
  closed k := (arc_upstream _).isArc.isClosed
  connected k := by rw [R.open_eq]; exact (arc_upstream _).isConnected_diff
  dense k := by rw [R.open_eq]; exact (arc_upstream _).closure_diff_eq
  meet k l hn x hx := by
    by_contra ho
    exact disjoint_left.mp (R.sep i k l hn) ((R.open_eq i k).le ⟨hx.1,ho⟩) hx.2

theorem union_eq (i : Fin 3) : (⋃ k,(R.arc i k).carrier)=frontier (P i) :=
  subset_antisymm (iUnion_subset (R.sub i)) (fun x hx => mem_iUnion.mpr (R.cover i x hx))

theorem in_component (i : Fin 3) (k : Fin (R.n i)) {x : Plane}
    (hx : x∈Beta.arcOpen (R.arc i k)) :
    connectedComponentIn (frontier (P i) \ V) x=Beta.arcOpen (R.arc i k) := by
  rw [← R.union_eq i,← R.open_eq i k]
  exact (R.marked i).real_component ((R.open_eq i k).ge hx)

theorem physical_overlap {H : Set Plane} (h : Partition H P) (T : TwoCuts H P)
    (hs : (sites T : Set Plane)⊆V) (i j : Fin 3) (k : Fin (R.n i)) (l : Fin (R.n j))
    (x : Plane) (hx : x∈(R.arc i k).carrier) (hy : x∈(R.arc j l).carrier) :
    (R.arc i k).carrier=(R.arc j l).carrier ∨
    ((x=(R.arc i k).start ∨ x=(R.arc i k).finish) ∧
     (x=(R.arc j l).start ∨ x=(R.arc j l).finish)) := by
  by_cases hv : x∈V
  · right
    have pick (q : Fin 3) (m : Fin (R.n q)) (hh : x∈(R.arc q m).carrier) :
        x=(R.arc q m).start ∨ x=(R.arc q m).finish := by
      by_contra hn; exact disjoint_left.mp (R.avoids q m) ⟨hh,hn⟩ hv
    exact ⟨pick i k hx,pick j l hy⟩
  · left
    have hxo := (R.open_eq i k).le ⟨hx,hv⟩
    have hyo := (R.open_eq j l).le ⟨hy,hv⟩
    have contain (q u : Fin 3) (m : Fin (R.n q)) (v : Fin (R.n u))
        (hm : x∈Beta.arcOpen (R.arc q m)) (hh : x∈Beta.arcOpen (R.arc u v)) :
        (R.arc q m).carrier⊆(R.arc u v).carrier := by
      have rim := full_neighbor_from_one_point h T (R.sub q m) ((R.avoids q m).mono_right hs)
        hm ((R.sub u v) hh.1)
      have part : Beta.arcOpen (R.arc q m) ⊆ frontier (P u) \ V := by
        intro y hy'
        exact ⟨rim hy'.1,fun hv' => disjoint_left.mp (R.avoids q m) hy' hv'⟩
      have small := (arc_upstream (R.arc q m)).isPreconnected_diff.subset_connectedComponentIn hm part
      rw [R.in_component u v hh] at small
      have cc := closure_mono small
      simpa only [Beta.arcOpen,(arc_upstream _).closure_diff_eq] using cc
    exact subset_antisymm (contain i j k l hxo hyo) (contain j i l k hyo hxo)
end OwnerRows
end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.OwnerRows.physical_overlap
