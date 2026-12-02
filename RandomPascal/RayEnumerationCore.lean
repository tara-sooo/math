import RandomPascal.Certificate
import Std.Data.HashSet.Lemmas

namespace RandomPascal

deriving instance ReflBEq for V4
deriving instance LawfulBEq for V4

/-- A proof-friendly enumerator. Each triple i < j < k is visited once.
Deduplication uses the library HashSet with lawful equality. -/
def addRay (s : Std.HashSet V4) (v : V4) : Std.HashSet V4 :=
  if isRay v then s.insert (normalize v) else s

def thirdLoop (ps : Array V4) (i j : Nat) (s : Std.HashSet V4) : Std.HashSet V4 :=
  (List.range' (j+1) (ps.size-(j+1))).foldl
    (fun acc k => addRay acc (cross ps[i]! ps[j]! ps[k]!)) s

def secondLoop (ps : Array V4) (i : Nat) (s : Std.HashSet V4) : Std.HashSet V4 :=
  (List.range' (i+1) (ps.size-(i+1))).foldl (fun acc j => thirdLoop ps i j acc) s

def raySet (ps : Array V4) : Std.HashSet V4 :=
  (List.range ps.size).foldl (fun acc i => secondLoop ps i acc) {}

def raysCertified (ps : Array V4) : Array V4 := (raySet ps).toArray

end RandomPascal
