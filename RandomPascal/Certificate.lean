import RandomPascal.Framework

/-!
Exact integer certificate data transcribed programmatically from the pinned
C++ source (commit c251ac6c8d0d030bca599451648e8892922f65c4).
This is an executable checker draft, not a proof of its acceptance or of
completeness of the ray enumeration. No external computation is asserted
as a Lean theorem.
-/

namespace RandomPascal

structure V3 where
  a : Int
  b : Int
  c : Int
  deriving Repr, BEq, Inhabited

structure V4 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving Repr, BEq, Hashable, Inhabited

structure Term where
  v : V3
  w : V3
  f : Int
  h : Int
  deriving Repr, Inhabited

structure Certificate where
  lo : Int
  hi : Int
  den : Int
  h0 : Int
  terms : Array Term
  deriving Repr, Inhabited

def cert1 : Certificate :=
  ⟨200, 203, 1000, 6764, #[
    ⟨⟨0, 1, (-3)⟩, ⟨3, (-1), 0⟩, 7659, 447⟩,
    ⟨⟨0, 1, (-2)⟩, ⟨2, (-1), 0⟩, (-464557), 115207⟩,
    ⟨⟨0, 1, (-1)⟩, ⟨1, (-1), 0⟩, (-500000), 133987⟩,
    ⟨⟨0, 2, (-3)⟩, ⟨3, (-2), 0⟩, (-7738), (-111)⟩,
    ⟨⟨0, 2, (-1)⟩, ⟨1, (-2), 0⟩, 500000, (-123563)⟩,
    ⟨⟨0, 3, (-2)⟩, ⟨2, (-3), 0⟩, (-24063), (-4134)⟩,
    ⟨⟨0, 3, (-1)⟩, ⟨1, (-3), 0⟩, 332, 730⟩,
    ⟨⟨1, (-3), (-3)⟩, ⟨3, 3, (-1)⟩, 86695, 81⟩,
    ⟨⟨1, (-3), (-2)⟩, ⟨2, 3, (-1)⟩, 1119, (-36515)⟩,
    ⟨⟨1, (-3), (-1)⟩, ⟨1, 3, (-1)⟩, 42903, 7773⟩,
    ⟨⟨1, (-3), 1⟩, ⟨1, (-3), 1⟩, 35755, 0⟩,
    ⟨⟨1, (-3), 2⟩, ⟨2, (-3), 1⟩, 153251, (-144133)⟩,
    ⟨⟨1, (-3), 3⟩, ⟨3, (-3), 1⟩, (-9788), 335⟩,
    ⟨⟨1, (-2), (-3)⟩, ⟨3, 2, (-1)⟩, (-46536), (-1930)⟩,
    ⟨⟨1, (-2), (-2)⟩, ⟨2, 2, (-1)⟩, 12488, 512⟩,
    ⟨⟨1, (-2), (-1)⟩, ⟨1, 2, (-1)⟩, 7899, 1297⟩,
    ⟨⟨1, (-2), 1⟩, ⟨1, (-2), 1⟩, 54380, 0⟩,
    ⟨⟨1, (-2), 2⟩, ⟨2, (-2), 1⟩, 9942, 8951⟩,
    ⟨⟨1, (-2), 3⟩, ⟨3, (-2), 1⟩, 13589, 7707⟩,
    ⟨⟨1, (-1), (-3)⟩, ⟨3, 1, (-1)⟩, (-2933), (-2619)⟩,
    ⟨⟨1, (-1), (-2)⟩, ⟨2, 1, (-1)⟩, (-1070), (-7750)⟩,
    ⟨⟨1, (-1), (-1)⟩, ⟨1, 1, (-1)⟩, 53622, 3023⟩,
    ⟨⟨1, (-1), 1⟩, ⟨1, (-1), 1⟩, 10426, 0⟩,
    ⟨⟨1, (-1), 2⟩, ⟨2, (-1), 1⟩, 2434, (-35383)⟩,
    ⟨⟨1, (-1), 3⟩, ⟨3, (-1), 1⟩, (-6694), (-1770)⟩,
    ⟨⟨1, 0, (-3)⟩, ⟨3, 0, (-1)⟩, 9748, 854⟩,
    ⟨⟨1, 0, (-2)⟩, ⟨2, 0, (-1)⟩, (-3778), 3743⟩,
    ⟨⟨1, 0, (-1)⟩, ⟨1, 0, (-1)⟩, 49941, 0⟩,
    ⟨⟨1, 1, (-3)⟩, ⟨3, (-1), (-1)⟩, 5004, (-4976)⟩,
    ⟨⟨1, 1, (-2)⟩, ⟨2, (-1), (-1)⟩, 25540, (-144520)⟩,
    ⟨⟨1, 2, (-3)⟩, ⟨3, (-2), (-1)⟩, 65156, (-5854)⟩,
    ⟨⟨1, 2, (-2)⟩, ⟨2, (-2), (-1)⟩, 6220, 4773⟩,
    ⟨⟨1, 3, (-3)⟩, ⟨3, (-3), (-1)⟩, 3901, (-360)⟩,
    ⟨⟨1, 3, (-2)⟩, ⟨2, (-3), (-1)⟩, 64417, (-44821)⟩,
    ⟨⟨2, (-3), (-3)⟩, ⟨3, 3, (-2)⟩, 797, (-4665)⟩,
    ⟨⟨2, (-3), (-2)⟩, ⟨2, 3, (-2)⟩, 37317, (-291)⟩,
    ⟨⟨2, (-3), 2⟩, ⟨2, (-3), 2⟩, 22194, 0⟩,
    ⟨⟨2, (-3), 3⟩, ⟨3, (-3), 2⟩, 12809, (-9974)⟩,
    ⟨⟨2, (-2), (-3)⟩, ⟨3, 2, (-2)⟩, (-10312), 4892⟩,
    ⟨⟨2, (-2), 3⟩, ⟨3, (-2), 2⟩, 3238, 6844⟩,
    ⟨⟨2, (-1), (-3)⟩, ⟨3, 1, (-2)⟩, 4117, (-26)⟩,
    ⟨⟨2, (-1), (-2)⟩, ⟨2, 1, (-2)⟩, 8383, (-2170)⟩,
    ⟨⟨2, (-1), 2⟩, ⟨2, (-1), 2⟩, 21076, 0⟩,
    ⟨⟨2, (-1), 3⟩, ⟨3, (-1), 2⟩, (-6099), 715⟩,
    ⟨⟨2, 0, (-3)⟩, ⟨3, 0, (-2)⟩, 1271, 3625⟩,
    ⟨⟨2, 1, (-3)⟩, ⟨3, (-1), (-2)⟩, 32848, 2163⟩,
    ⟨⟨2, 2, (-3)⟩, ⟨3, (-2), (-2)⟩, (-1373), 68⟩,
    ⟨⟨2, 3, (-3)⟩, ⟨3, (-3), (-2)⟩, (-6121), 2548⟩,
    ⟨⟨3, (-2), (-3)⟩, ⟨3, 2, (-3)⟩, 21402, 2427⟩,
    ⟨⟨3, (-2), 3⟩, ⟨3, (-2), 3⟩, 6951, 0⟩,
    ⟨⟨3, (-1), (-3)⟩, ⟨3, 1, (-3)⟩, 3270, (-753)⟩,
    ⟨⟨3, (-1), 3⟩, ⟨3, (-1), 3⟩, 9714, 0⟩
  ]⟩

def cert2 : Certificate :=
  ⟨203, 206, 1000, 26313, #[
    ⟨⟨0, 1, (-3)⟩, ⟨3, (-1), 0⟩, 528, 4415⟩,
    ⟨⟨0, 1, (-2)⟩, ⟨2, (-1), 0⟩, (-144638), 25426⟩,
    ⟨⟨0, 1, (-1)⟩, ⟨1, (-1), 0⟩, (-500000), 10719⟩,
    ⟨⟨0, 2, (-3)⟩, ⟨3, (-2), 0⟩, (-11881), 6053⟩,
    ⟨⟨0, 2, (-1)⟩, ⟨1, (-2), 0⟩, 154123, (-42329)⟩,
    ⟨⟨0, 3, (-2)⟩, ⟨2, (-3), 0⟩, (-17731), (-1860)⟩,
    ⟨⟨0, 3, (-1)⟩, ⟨1, (-3), 0⟩, 12986, (-5694)⟩,
    ⟨⟨1, (-3), (-3)⟩, ⟨3, 3, (-1)⟩, 107163, 9083⟩,
    ⟨⟨1, (-3), (-2)⟩, ⟨2, 3, (-1)⟩, (-31276), (-8997)⟩,
    ⟨⟨1, (-3), (-1)⟩, ⟨1, 3, (-1)⟩, 42170, (-1088)⟩,
    ⟨⟨1, (-3), 1⟩, ⟨1, (-3), 1⟩, 45514, 0⟩,
    ⟨⟨1, (-3), 2⟩, ⟨2, (-3), 1⟩, 144715, (-38340)⟩,
    ⟨⟨1, (-3), 3⟩, ⟨3, (-3), 1⟩, (-17729), (-1861)⟩,
    ⟨⟨1, (-2), (-3)⟩, ⟨3, 2, (-1)⟩, (-25189), (-13855)⟩,
    ⟨⟨1, (-2), (-2)⟩, ⟨2, 2, (-1)⟩, 13525, 15669⟩,
    ⟨⟨1, (-2), (-1)⟩, ⟨1, 2, (-1)⟩, 9665, (-13684)⟩,
    ⟨⟨1, (-2), 1⟩, ⟨1, (-2), 1⟩, 86153, 0⟩,
    ⟨⟨1, (-2), 2⟩, ⟨2, (-2), 1⟩, (-1587), 9726⟩,
    ⟨⟨1, (-2), 3⟩, ⟨3, (-2), 1⟩, 18210, 9744⟩,
    ⟨⟨1, (-1), (-3)⟩, ⟨3, 1, (-1)⟩, (-11561), (-7573)⟩,
    ⟨⟨1, (-1), (-2)⟩, ⟨2, 1, (-1)⟩, 27477, 3771⟩,
    ⟨⟨1, (-1), (-1)⟩, ⟨1, 1, (-1)⟩, 96847, 5504⟩,
    ⟨⟨1, (-1), 1⟩, ⟨1, (-1), 1⟩, 10761, 0⟩,
    ⟨⟨1, (-1), 2⟩, ⟨2, (-1), 1⟩, 12928, (-1609)⟩,
    ⟨⟨1, (-1), 3⟩, ⟨3, (-1), 1⟩, (-14634), (-7706)⟩,
    ⟨⟨1, 0, (-3)⟩, ⟨3, 0, (-1)⟩, 9312, 470⟩,
    ⟨⟨1, 0, (-2)⟩, ⟨2, 0, (-1)⟩, (-15325), 6692⟩,
    ⟨⟨1, 0, (-1)⟩, ⟨1, 0, (-1)⟩, 67431, 0⟩,
    ⟨⟨1, 1, (-3)⟩, ⟨3, (-1), (-1)⟩, 10321, (-9199)⟩,
    ⟨⟨1, 1, (-2)⟩, ⟨2, (-1), (-1)⟩, 12817, (-38819)⟩,
    ⟨⟨1, 2, (-3)⟩, ⟨3, (-2), (-1)⟩, 57483, (-6125)⟩,
    ⟨⟨1, 2, (-2)⟩, ⟨2, (-2), (-1)⟩, 12374, 5785⟩,
    ⟨⟨1, 3, (-3)⟩, ⟨3, (-3), (-1)⟩, 1745, (-1953)⟩,
    ⟨⟨1, 3, (-2)⟩, ⟨2, (-3), (-1)⟩, 59926, (-8920)⟩,
    ⟨⟨2, (-3), (-3)⟩, ⟨3, 3, (-2)⟩, (-6120), 328⟩,
    ⟨⟨2, (-3), (-2)⟩, ⟨2, 3, (-2)⟩, 41774, 6907⟩,
    ⟨⟨2, (-3), 2⟩, ⟨2, (-3), 2⟩, 29430, 0⟩,
    ⟨⟨2, (-3), 3⟩, ⟨3, (-3), 2⟩, 23690, (-7284)⟩,
    ⟨⟨2, (-2), (-3)⟩, ⟨3, 2, (-2)⟩, (-31293), 405⟩,
    ⟨⟨2, (-2), 3⟩, ⟨3, (-2), 2⟩, 972, 7224⟩,
    ⟨⟨2, (-1), (-3)⟩, ⟨3, 1, (-2)⟩, 18973, (-948)⟩,
    ⟨⟨2, (-1), (-2)⟩, ⟨2, 1, (-2)⟩, 18824, (-589)⟩,
    ⟨⟨2, (-1), 2⟩, ⟨2, (-1), 2⟩, 28514, 0⟩,
    ⟨⟨2, (-1), 3⟩, ⟨3, (-1), 2⟩, (-1042), 1406⟩,
    ⟨⟨2, 0, (-3)⟩, ⟨3, 0, (-2)⟩, 5710, 2888⟩,
    ⟨⟨2, 1, (-3)⟩, ⟨3, (-1), (-2)⟩, 45289, 3562⟩,
    ⟨⟨2, 2, (-3)⟩, ⟨3, (-2), (-2)⟩, 1117, (-2473)⟩,
    ⟨⟨2, 3, (-3)⟩, ⟨3, (-3), (-2)⟩, (-11334), (-2736)⟩,
    ⟨⟨3, (-2), (-3)⟩, ⟨3, 2, (-3)⟩, 14755, 497⟩,
    ⟨⟨3, (-2), 3⟩, ⟨3, (-2), 3⟩, 10501, 0⟩,
    ⟨⟨3, (-1), (-3)⟩, ⟨3, 1, (-3)⟩, (-1064), (-2006)⟩,
    ⟨⟨3, (-1), 3⟩, ⟨3, (-1), 3⟩, 6912, 0⟩
  ]⟩

def cert3 : Certificate :=
  ⟨103, 500, 500, (-3352), #[
    ⟨⟨0, 1, (-2)⟩, ⟨2, (-1), 0⟩, (-12925), 3231⟩,
    ⟨⟨0, 1, (-1)⟩, ⟨1, (-1), 0⟩, (-90195), (-1176)⟩,
    ⟨⟨0, 2, (-1)⟩, ⟨1, (-2), 0⟩, 22301, (-8996)⟩,
    ⟨⟨1, (-2), (-2)⟩, ⟨2, 2, (-1)⟩, 15806, (-988)⟩,
    ⟨⟨1, (-2), (-1)⟩, ⟨1, 2, (-1)⟩, 27819, 1697⟩,
    ⟨⟨1, (-2), 1⟩, ⟨1, (-2), 1⟩, 74029, 0⟩,
    ⟨⟨1, (-2), 2⟩, ⟨2, (-2), 1⟩, 11134, (-995)⟩,
    ⟨⟨1, (-1), (-2)⟩, ⟨2, 1, (-1)⟩, 1037, (-2391)⟩,
    ⟨⟨1, (-1), (-1)⟩, ⟨1, 1, (-1)⟩, 42313, 4642⟩,
    ⟨⟨1, (-1), 1⟩, ⟨1, (-1), 1⟩, 13339, 0⟩,
    ⟨⟨1, (-1), 2⟩, ⟨2, (-1), 1⟩, 13081, 876⟩,
    ⟨⟨1, 0, (-2)⟩, ⟨2, 0, (-1)⟩, 3691, (-3282)⟩,
    ⟨⟨1, 0, (-1)⟩, ⟨1, 0, (-1)⟩, 25921, 0⟩,
    ⟨⟨1, 1, (-2)⟩, ⟨2, (-1), (-1)⟩, 42905, (-1201)⟩,
    ⟨⟨1, 2, (-2)⟩, ⟨2, (-2), (-1)⟩, 2614, 4183⟩,
    ⟨⟨2, (-1), (-2)⟩, ⟨2, 1, (-2)⟩, 2708, 2279⟩,
    ⟨⟨2, (-1), 2⟩, ⟨2, (-1), 2⟩, 9039, 0⟩
  ]⟩

/-- The proposed endpoint extension, not asserted to pass in Lean. -/
def cert1Extended : Certificate :=
  { cert1 with lo := 19964, hi := 20300, den := 100000 }

def D : Int := 100000

def dot (v x : V3) : Int := v.a*x.a + v.b*x.b + v.c*x.c

def left3 (x : V4) : V3 := ⟨x.a,x.b,x.c⟩
def right3 (x : V4) : V3 := ⟨x.b,x.c,x.d⟩

def iabs (x : Int) : Int := Int.ofNat x.natAbs

def f6 (c : Certificate) (x : V3) : Int :=
  c.terms.foldl (fun acc t =>
    acc + 3*t.f*(iabs (dot t.v x)+iabs (dot t.w x)))
    (2*D*(x.a+x.b+x.c))

def h6 (c : Certificate) (x : V3) : Int :=
  c.terms.foldl (fun acc t =>
    acc + 6*t.h*(iabs (dot t.v x)-iabs (dot t.w x)))
    (6*c.h0*(x.a-x.c))

def bit (n j : Nat) : Bool := (n / 2^j) % 2 == 1

def pop3 (n : Nat) : Nat :=
  (if bit n 0 then 1 else 0) +
  (if bit n 1 then 1 else 0) +
  (if bit n 2 then 1 else 0)

def child (add : Bool) (a b : Int) : Int :=
  if add then a+b else iabs (a-b)

def output (x : V4) (z : Nat) : V3 :=
  ⟨child (bit z 0) x.a x.b, child (bit z 1) x.b x.c,
   child (bit z 2) x.c x.d⟩

def probabilityFactor (c : Certificate) (mask z j : Nat) : Int :=
  let p := if bit mask j then c.hi else c.lo
  if bit z j then p else c.den-p

def weight (c : Certificate) (mask z : Nat) : Int :=
  probabilityFactor c mask z 0 * probabilityFactor c mask z 1 *
    probabilityFactor c mask z 2

def weights (c : Certificate) (k z : Nat) : Int :=
  (List.range 8).foldl
    (fun acc mask => if pop3 mask == k then acc+weight c mask z else acc) 0

def bin3 (k : Nat) : Int := if k == 0 || k == 3 then 1 else 3

/-- The same scaled integer inequality as the C++ verifier. -/
def rayCoefficient (c : Certificate) (x : V4) (k : Nat) : Int :=
  let base := -f6 c (left3 x)-f6 c (right3 x) +
    2*(h6 c (left3 x)-h6 c (right3 x))
  let initial := bin3 k * c.den^3 * base
  (List.range 8).foldl
    (fun acc z => acc+weights c k z * (2*f6 c (output x z))) initial

def checkRay (c : Certificate) (x : V4) : Bool :=
  (List.range 4).all fun k =>
    decide (rayCoefficient c x k * 100000 ≥
      12*D*bin3 k*c.den^3*(x.a+x.b+x.c+x.d))

def coordinates (x : V4) : List Int := [x.a,x.b,x.c,x.d]

def scale4 (s : Int) (x : V4) : V4 :=
  ⟨s*x.a,s*x.b,s*x.c,s*x.d⟩

def normalize (x : V4) : V4 :=
  let g := x.a.natAbs.gcd (x.b.natAbs.gcd (x.c.natAbs.gcd x.d.natAbs))
  if g == 0 then x else
    let y : V4 := ⟨x.a / Int.ofNat g, x.b / Int.ofNat g,
      x.c / Int.ofNat g, x.d / Int.ofNat g⟩
    let first := if y.a != 0 then y.a else if y.b != 0 then y.b
      else if y.c != 0 then y.c else y.d
    if first < 0 then scale4 (-1) y else y

def relevantPlane (x : V4) : Bool :=
  let cs := coordinates x
  (cs.filter (fun a => a != 0)).length == 1 ||
    (cs.any (fun a => decide (a < 0)) && cs.any (fun a => decide (0 < a)))

def branchSign (e : Nat) : Int × Int :=
  if e == 0 then (1,1) else if e == 1 then (1,-1) else (-1,1)

def outputPlane (w : V3) (i : Nat) : V4 :=
  let (l0,r0) := branchSign (i%3)
  let (l1,r1) := branchSign (i/3%3)
  let (l2,r2) := branchSign (i/9%3)
  ⟨w.a*l0, w.a*r0+w.b*l1, w.b*r1+w.c*l2, w.c*r2⟩

def termPlanes (w : V3) : List V4 :=
  [⟨w.a,w.b,w.c,0⟩, ⟨0,w.a,w.b,w.c⟩] ++
  (List.range 27).map (outputPlane w)

def planes (c : Certificate) : Array V4 :=
  let base : List V4 :=
    [⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩,
     ⟨1,-1,0,0⟩,⟨0,1,-1,0⟩,⟨0,0,1,-1⟩]
  let raw := base ++ c.terms.toList.flatMap
    (fun t => termPlanes t.v ++ termPlanes t.w)
  ((raw.map normalize).filter relevantPlane).eraseDups.toArray

/-- Four-dimensional cross product of three hyperplane normals. -/
def cross (a b c : V4) : V4 :=
  let w01 := a.a*b.b-a.b*b.a
  let w02 := a.a*b.c-a.c*b.a
  let w03 := a.a*b.d-a.d*b.a
  let w12 := a.b*b.c-a.c*b.b
  let w13 := a.b*b.d-a.d*b.b
  let w23 := a.c*b.d-a.d*b.c
  ⟨w12*c.d-w13*c.c+w23*c.b,
   -w02*c.d+w03*c.c-w23*c.a,
   w01*c.d-w03*c.b+w13*c.a,
   -w01*c.c+w02*c.b-w12*c.a⟩

def isRay (x : V4) : Bool :=
  let cs := coordinates x
  cs.any (fun a => a != 0) &&
    (cs.all (fun a => decide (0 ≤ a)) || cs.all (fun a => decide (a ≤ 0)))

/-- Enumerate unique nonnegative primitive cross-product rays.
The geometric statement that they suffice is not yet proved in Lean. -/
def rays (ps : Array V4) : Array V4 := Id.run do
  let mut seen : Std.HashSet V4 := {}
  let mut out : Array V4 := #[]
  for i in [:ps.size] do
    for j in [i+1:ps.size] do
      for k in [j+1:ps.size] do
        let v := cross ps[i]! ps[j]! ps[k]!
        if isRay v then
          let r := normalize v
          if !seen.contains r then
            seen := seen.insert r
            out := out.push r
  return out

def reflected (x : V4) : V4 := ⟨x.d,x.c,x.b,x.a⟩

/-- Check every ray, without relying on the reflection shortcut in C++. -/
def checkAll (c : Certificate) (rs : Array V4) : Bool :=
  rs.all (checkRay c)


/-- Real-valued potential corresponding to the integer coefficient data. -/
noncomputable def realDot (v : V3) (a b c : ℝ) : ℝ :=
  (v.a : ℝ)*a + (v.b : ℝ)*b + (v.c : ℝ)*c

noncomputable def potential (cert : Certificate) (a b c : ℝ) : ℝ :=
  (a+b+c)/3 + cert.terms.toList.foldr (fun t acc =>
    (t.f : ℝ) * (|realDot t.v a b c| + |realDot t.w a b c|) /
      (2*100000) + acc) 0

noncomputable def correction (cert : Certificate) (a b c : ℝ) : ℝ :=
  (cert.h0 : ℝ)*(a-c)/100000 +
    cert.terms.toList.foldr (fun t acc =>
      (t.h : ℝ) * (|realDot t.v a b c| - |realDot t.w a b c|) /
        100000 + acc) 0

/-- The unscaled local inequality that must follow from the exact checker. -/
def LocalCertificate (cert : Certificate) (p : ℝ) : Prop :=
  ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    (a+b+c+d)/100000 ≤
      gap (potential cert) (correction cert) p p p a b c d

/-- Interval coverage is independent of the ray-completeness argument. -/
theorem certificate_cover
    (h1 : ∀ p : ℝ, 1/5 ≤ p → p ≤ 203/1000 → LocalCertificate cert1 p)
    (h2 : ∀ p : ℝ, 203/1000 ≤ p → p ≤ 206/1000 → LocalCertificate cert2 p)
    (h3 : ∀ p : ℝ, 206/1000 ≤ p → p ≤ 1 → LocalCertificate cert3 p)
    (p : ℝ) (hp : 1/5 ≤ p) (hp' : p ≤ 1) :
    ∃ cert : Certificate, LocalCertificate cert p := by
  by_cases h : p ≤ 203/1000
  · exact ⟨cert1, h1 p hp h⟩
  by_cases h' : p ≤ 206/1000
  · exact ⟨cert2, h2 p (le_of_lt (lt_of_not_ge h)) h'⟩
  · exact ⟨cert3, h3 p (le_of_lt (lt_of_not_ge h')) hp'⟩

end RandomPascal
