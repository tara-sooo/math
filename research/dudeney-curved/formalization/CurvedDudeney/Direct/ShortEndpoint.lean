import Init

/-!
Local comparison experiment for Direct Shortening, round 04, §7.
No geometry, order between the two occurrences of a pair, skew forms or
cardinality enumeration are assumed. Intervals are labelled by representatives
of their unordered pairs of endpoint classes. A face side starts and ends in
a specified class. We use only the consequences stated by Full, Two and Three.
-/

set_option autoImplicit false
namespace CurvedDudeney.Direct.ShortEndpoint
variable {C : Type}

abbrev Edge (C : Type) := C × C

def Fits (e : Edge C) (x y : C) : Prop :=
  (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x)

def Touch (e : Edge C) (x : C) : Prop := e.1 = x ∨ e.2 = x

def Same (e f : Edge C) : Prop := Fits e f.1 f.2

def Full (r : C) (e : Edge C) : Prop := Fits e r r

def Two (r : C) (e f : Edge C) : Prop :=
  ∃ x, Fits e r x ∧ Fits f x r

/-- Three intervals. Two have the same unordered type e, the third has type f.
    The disjunction accounts for each possible position of f. -/
def Three (r : C) (e f : Edge C) : Prop :=
  ∃ x y, (Fits f r x ∧ Fits e x y ∧ Fits e y r) ∨
         (Fits e r x ∧ Fits f x y ∧ Fits e y r) ∨
         (Fits e r x ∧ Fits e x y ∧ Fits f y r)

theorem two {r : C} {e f : Edge C} (h : Two r e f) :
    Touch e r ∧ Touch f r ∧ Same e f := by
  grind [Two, Fits, Touch, Same]

theorem three {r : C} {e f : Edge C} (h : Three r e f) :
    Touch e r ∧ f.1 = f.2 ∧ Touch e f.1 := by
  grind [Three, Fits, Touch]

/-- A closed side of three intervals supplied in unspecified order. -/
def Triple (r : C) (e f g : Edge C) : Prop :=
  ∃ x z, (Fits g r x ∧ Fits e x z ∧ Fits f z r) ∨
         (Fits e r x ∧ Fits g x z ∧ Fits f z r) ∨
         (Fits e r x ∧ Fits f x z ∧ Fits g z r) ∨
         (Fits g r x ∧ Fits f x z ∧ Fits e z r) ∨
         (Fits f r x ∧ Fits g x z ∧ Fits e z r) ∨
         (Fits f r x ∧ Fits e x z ∧ Fits g z r)

theorem relabel {x y : C} {a b : Edge C} (s : Same a b) (p : Fits b x y) : Fits a x y := by
  grind [Same, Fits]

theorem compress {r : C} {e f g h : Edge C} (a : Same h e) (b : Same h f)
    (t : Triple r e f g) : Three r h g := by
  obtain ⟨x,z,w⟩ := t
  refine ⟨x,z,?_⟩
  rcases w with w | w | w | w | w | w
  · exact .inl ⟨w.1, relabel a w.2.1, relabel b w.2.2⟩
  · exact .inr (.inl ⟨relabel a w.1, w.2.1, relabel b w.2.2⟩)
  · exact .inr (.inr ⟨relabel a w.1, relabel b w.2.1, w.2.2⟩)
  · exact .inl ⟨w.1, relabel b w.2.1, relabel a w.2.2⟩
  · exact .inr (.inl ⟨relabel b w.1, w.2.1, relabel a w.2.2⟩)
  · exact .inr (.inr ⟨relabel b w.1, relabel a w.2.1, w.2.2⟩)

theorem tooMany {e : Edge C} {y u v : C}
    (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v)
    (a : Touch e y) (b : Touch e u) (c : Touch e v) : False := by
  grind [Touch]

/-- m=6. F is full. B has two intervals, and the B-Q interval touches V. -/
theorem noExtra {y u v : C} {bf bq : Edge C}
    (hyv : y ≠ v) (hF : Full u bf) (hB : Two y bf bq) (hQ : Touch bq v) : False := by
  grind [Full, Two, Fits, Touch]

/-- m=7, extra F-F. The loop has two occurrences on F, of type ff. -/
theorem extraFF {y u v : C} {bf bq ff : Edge C}
    (hyv : y ≠ v) (hF : Three u ff bf) (hB : Two y bf bq) (hQ : Touch bq v) : False := by
  have hh := three hF
  grind [Two, Fits, Touch]

/-- m=7, extra F-Q. The B-Q and F-Q intervals have the same type, so either
    can be used as the repeated type in the three-interval description of Q.
    Here we use actual, possibly differently oriented labels for both. -/
theorem extraFQ {y u v : C} {bf bq fq qa : Edge C}
    (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v)
    (hB : Two y bf bq) (hF : Two u bf fq)
    (hQ : Triple v bq fq qa) : False := by
  have a := two hB
  have b := two hF
  have c := compress a.2.2 b.2.2 hQ
  exact tooMany hyu hyv huv a.1 b.1 (three c).1

/-- m=7, extra F-A. -/
theorem extraFA {y u v : C} {bf bq : Edge C}
    (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v)
    (hB : Two y bf bq) (hF : Touch bf u) (hQ : Touch bq v) : False := by
  have a := two hB
  exact tooMany hyu hyv huv a.1 hF (by grind [Same, Fits, Touch])

/-- m=7, extra F-B. B contains both F intervals in arbitrary order and one
    Q interval. The two F labels can always be identified using Two on F. -/
theorem extraFB {y u v : C} {bf bf' bq : Edge C}
    (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v)
    (hF : Two u bf bf') (hQ : Touch bq v)
    (hB : Triple y bf bf' bq) : False := by
  have b := two hF
  have c := compress (h := bf) (by simp [Same, Fits]) b.2.2 hB
  have a := three c
  exact tooMany hyu hyv huv a.1 b.1 (by grind [Touch])

end CurvedDudeney.Direct.ShortEndpoint
