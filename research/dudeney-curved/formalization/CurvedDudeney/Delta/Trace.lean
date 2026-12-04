import CurvedDudeney.Finite

set_option autoImplicit false
namespace CurvedDudeney.Delta

/-- The local slot system of R3 §4.1. These conditions must be proved for
the actual retained corners in each placement. Sites are tags, not points.
The bound is on retained corners (not arbitrary edges of a planar drawing). -/
structure TraceSiteSystem (Corner Site : Type) where
  site : Corner → Site
  twin : Corner × Bool → Corner × Bool
  sameSite : ∀ s, site (twin s).1 = site s.1
  otherCorner : ∀ s, twin s ≠ s → (twin s).1 ≠ s.1
  atMostThree : ∀ a b c d, site b = site a → site c = site a → site d = site a →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False
  doubleContact : ∀ a, twin (a, false) ≠ (a, false) →
    twin (a, true) ≠ (a, true) →
    (twin (a, false)).1 = (twin (a, true)).1 →
    ∀ b, site b = site a → b = a ∨ b = (twin (a, false)).1

/-- If the mod-two edge subset is zero, the two flags of each corner
have a common value. A contrasting corner must then have a fixed flag:
otherwise the other corner and its partners violate the three-owner
bound or the double-contact property. -/
theorem contrast_hasFixed {Corner Site : Type} (S : TraceSiteSystem Corner Site)
    (value : Corner → Bool)
    (preserve : ∀ s, value (S.twin s).1 = value s.1)
    (a b : Corner) (hs : S.site b = S.site a) (hc : value a ≠ value b) :
    S.twin (a, false) = (a, false) ∨ S.twin (a, true) = (a, true) := by
  by_contra h
  have hf : S.twin (a, false) ≠ (a, false) := fun he => h (Or.inl he)
  have ht : S.twin (a, true) ≠ (a, true) := fun he => h (Or.inr he)
  let u := (S.twin (a, false)).1
  let v := (S.twin (a, true)).1
  have hua : u ≠ a := S.otherCorner (a, false) hf
  have hva : v ≠ a := S.otherCorner (a, true) ht
  have hab : a ≠ b := fun he => hc (congrArg value he)
  have huv₁ : value u = value a := preserve (a, false)
  have huv₂ : value v = value a := preserve (a, true)
  have hbu : b ≠ u := by
    intro he
    apply hc
    rw [he]
    exact huv₁.symm
  have hbv : b ≠ v := by
    intro he
    apply hc
    rw [he]
    exact huv₂.symm
  by_cases huv : u = v
  · rcases S.doubleContact a hf ht huv b hs with he | he
    · exact hab he.symm
    · exact hbu he
  · exact S.atMostThree a u v b (S.sameSite (a, false))
      (S.sameSite (a, true)) hs hua.symm hva.symm hab huv hbu.symm hbv.symm

/-- Local kernel of the trace map: the zero edge subset forces all corner
values at each site to agree. Fixed slots share their touched-site color. -/
theorem trace_local_kernel {Corner Site : Type} (S : TraceSiteSystem Corner Site)
    (value : Corner → Bool)
    (preserve : ∀ s, value (S.twin s).1 = value s.1)
    (fixedValue : ∀ a b x y, S.site b = S.site a →
      S.twin (a, x) = (a, x) → S.twin (b, y) = (b, y) → value a = value b)
    (a b : Corner) (hs : S.site b = S.site a) : value a = value b := by
  by_contra hc
  rcases contrast_hasFixed S value preserve a b hs hc with hf | ht
  · rcases contrast_hasFixed S value preserve b a hs.symm (fun he => hc he.symm) with hf' | ht'
    · exact hc (fixedValue a b false false hs hf hf')
    · exact hc (fixedValue a b false true hs hf ht')
  · rcases contrast_hasFixed S value preserve b a hs.symm (fun he => hc he.symm) with hf' | ht'
    · exact hc (fixedValue a b true false hs ht hf')
    · exact hc (fixedValue a b true true hs ht ht')

private theorem two_pow_strict (n m : ℕ) (h : n < m) : 2^n < 2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Nat.pow_succ]
    have hp : 0 < 2^m := by positivity
    by_cases he : n = m
    · rw [he]
      omega
    · have hlt : n < m := by omega
      have hh := ih hlt
      omega

/-- Last cardinality step of the elementary trace bound. The injection
has to be constructed by coloring fixed-slot classes, then restricting
even-incidence subsets to the complement of an actual spanning tree. -/
theorem trace_card_bound (classes rank : ℕ)
    (encode : (Fin (classes - 1) → Bool) → (Fin rank → Bool))
    (hinj : Function.Injective encode) : classes ≤ rank + 1 := by
  have h := Fintype.card_le_of_injective encode hinj
  have hp : 2^(classes - 1) ≤ 2^rank := by simpa using h
  by_contra hn
  have hlt : rank < classes - 1 := by omega
  have hh := two_pow_strict rank (classes - 1) hlt
  omega

end CurvedDudeney.Delta
