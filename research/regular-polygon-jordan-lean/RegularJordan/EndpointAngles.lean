import RegularJordan.AngleInventory

/-! Only the two *actual straight collar* vectors of each residual
rectangle contribute. Reindex their starts and ends separately.
There are no directed germs, vertices, or curved-edge turns to choose
inside an owner. The internal cut-end parity equals the original
resource parity by the previously derived handshake. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.EndpointAngles
open Finset Module
open scoped Real
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V=2)] (o : Orientation ℝ V (Fin 2))

theorem reindex {D K : Type*} [Fintype D] [Fintype K]
    (s t : D → V) (sn : ∀ d,s d≠0) (tn : ∀ d,t d≠0) (a b : K ≃ D)
    (u : V) (hu : u≠0) :
    (∑ d,o.oangle (s d) (t d)) = ∑ k,o.oangle (s (a k)) (t (b k)) := by
  have dif (x y : V) (hx : x≠0) (hy : y≠0) :
      o.oangle x y=o.oangle u y-o.oangle u x := by
    have e := o.oangle_add hu hx hy
    exact eq_sub_of_add_eq' e
  calc
    _ = ∑ d,(o.oangle u (t d)-o.oangle u (s d)) :=
      sum_congr rfl (fun d _ => dif _ _ (sn d) (tn d))
    _ = (∑ d,o.oangle u (t d))-(∑ d,o.oangle u (s d)) := by rw [sum_sub_distrib]
    _ = (∑ k,o.oangle u (t (b k)))-(∑ k,o.oangle u (s (a k))) := by
      rw [Equiv.sum_comp b (fun d => o.oangle u (t d)),Equiv.sum_comp a (fun d => o.oangle u (s d))]
    _ = ∑ k,(o.oangle u (t (b k))-o.oangle u (s (a k))) := by rw [sum_sub_distrib]
    _ = _ := sum_congr rfl (fun k _ => (dif _ _ (sn _) (tn _)).symm)

/-- Every internal cut-end receives the two different owners, with
opposite unit *forward* directions. On the rim gap, the before and after
directions are those lifted from the positively oriented host boundary.
These are only straight-collar comparisons. -/
theorem angle_at_ends {D I G : Type*} [Fintype D] [Fintype I] [Fintype G]
    (s t : D → V) (sn : ∀ d,s d≠0) (tn : ∀ d,t d≠0) (a b : I ⊕ G ≃ D)
    (u : V) (hu : u≠0) (flag : G → Bool) (delta : Real.Angle)
    (opp : ∀ i,t (b (.inl i)) = -s (a (.inl i)))
    (rim : ∀ j,o.oangle (s (a (.inr j))) (t (b (.inr j))) = if flag j then delta else 0) :
    (∑ d,o.oangle (s d) (t d)) =
      Fintype.card I • (π:Real.Angle)+(univ.filter (fun j => flag j)).card • delta := by
  have neg (i : I) : o.oangle (s (a (.inl i))) (t (b (.inl i))) = π := by
    rw [opp i,o.oangle_neg_self_right (sn _)]
  have nf : (∑ j,if flag j then delta else 0)=(univ.filter (fun j => flag j)).card • delta := by
    rw [← Finset.sum_filter]; simp
  rw [reindex o s t sn tn a b u hu,Fintype.sum_sum_type]
  simp only [neg,rim,nf,sum_const,card_univ]

/-- The measured turn from either tag need involve only the number i
of internal cut ends. The rectangle-end identity and the horizontal
Euler identity convert its parity to the original resource p. -/
theorem weak_from_cut_ends {m n r v i j R g h p q : ℕ} {cs ct : ℤ}
    (hm : 0<m) (hn : 0<n) (rs : R=i+g) (rt : R=j+h)
    (es : 2*cs-(R:ℤ)=(g:ℤ)-p) (et : 2*ct-(R:ℤ)=(h:ℤ)-q)
    (turn : i • (π:Real.Angle)+r • ((2/(m:ℝ)*π:ℝ):Real.Angle) =
      j • (π:Real.Angle)+v • ((2/(n:ℝ)*π:ℝ):Real.Angle)) :
    ∃ d : ℤ,d*((m:ℤ)*n)=2*((r:ℤ)*n-(v:ℤ)*m) ∧ d%2=((p:ℤ)+(q:ℤ))%2 := by
  rw [AngleInventory.as_fraction,AngleInventory.as_fraction] at turn
  obtain ⟨d,hd,hpar⟩ := ModuloAngles.weakInput hm hn turn
  exact ⟨d,hd,by omega⟩

#print axioms angle_at_ends
#print axioms weak_from_cut_ends
end RegularJordan.EndpointAngles
