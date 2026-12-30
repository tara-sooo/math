"""Translation strips for a particular four-part dodecagon cut, exactly.

A coordinate is doubled in units of one dodecagon side, and represented
by two integers a,b for a+b*sqrt(3). Angles are in steps of pi/6.
"""
from functools import lru_cache
from itertools import product
from typing import NamedTuple


class Q(NamedTuple):
    a: int
    b: int = 0

    def __add__(self, r):
        return Q(self.a+r.a, self.b+r.b)

    def __sub__(self, r):
        return Q(self.a-r.a, self.b-r.b)

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __mul__(self, r):
        if isinstance(r, int):
            return Q(self.a*r, self.b*r)
        return Q(self.a*r.a + 3*self.b*r.b, self.a*r.b + self.b*r.a)

    def positive(self):
        a, b = self
        if a >= 0:
            return b > 0 or a*a > 3*b*b
        return b > 0 and 3*b*b > a*a


Z, E, L, H = Q(0), Q(1), Q(1, 1), Q(2, 1)
AREA = Q(24, 12)
COS = (Q(2),Q(0,1),E,Z,-E,Q(0,-1),Q(-2),Q(0,-1),-E,Z,E,Q(0,1))
DIR = [(COS[j], COS[(j-3) % 12]) for j in range(12)]
# Edge directions and ordinary lengths in counterclockwise order.
CUT = (
    ((5,E),(6,E),(7,E),(0,L)),
    ((4,E),(8,E),(0,E)),
    ((0,E),(1,E),(2,E),(3,E),(6,E),(8,L)),
    ((6,L),(8,E),(9,E),(10,E),(11,E),(2,H)),
)


class Tile(NamedTuple):
    label: int
    points: tuple
    directions: tuple

    def moved(self, x, y=Z):
        return Tile(self.label, tuple((a+x,b+y) for a,b in self.points), self.directions)


def orientations(i, first):
    """All possible starting corners and chiralities with a prescribed ray."""
    data = CUT[i]
    for sense in [1,-1]:
        for j,(base,_) in enumerate(data):
            x = y = Z
            points, directions = [], []
            for n in range(len(data)):
                d, length = data[(j+sense*n) % len(data)]
                d = (first+sense*(d-base)) % 12
                points.append((x,y))
                directions.append(d)
                dx, dy = DIR[d]
                x, y = x+length*dx, y+length*dy
            assert x == y == Z
            yield Tile(i, tuple(points), tuple(directions))


def angle(tile, i):
    return (tile.directions[i-1]+6-tile.directions[i]) % 12


@lru_cache(None)
def options(i, direction, gap):
    return tuple(dict.fromkeys(t for t in orientations(i, direction) if angle(t, 0) <= gap))


def cross(d, p, q):
    dx, dy = DIR[d]
    return dx*(q[1]-p[1]) - dy*(q[0]-p[0])


def separates(s, t):
    for p,d in zip(s.points, s.directions):
        if not any(cross(d,p,q).positive() for q in t.points):
            return True
    return False


def overlaps(s, t):
    return not (separates(s,t) or separates(t,s))


def copies(tile, p):
    return tuple(tile.moved(p*j) for j in [-2,-1,0,1,2])


def eligible(tile, p, placed):
    if any((-y).positive() or (p*y-AREA).positive() for x,y in tile.points):
        return None
    # Keep each leftmost x in [0,p). Tile diameter < 2 periods.
    left = tile.points[0][0]
    for x,y in tile.points:
        if (left-x).positive():
            left = x
    dx = Z
    while (-left-dx).positive():
        dx += p
    while not (p-left-dx).positive():
        dx -= p
    tile = tile.moved(dx)
    if overlaps(tile, tile.moved(p)) or any(overlaps(tile,t) for t in placed):
        return None
    return tile


def sectors(d, n):
    return sum(1 << ((d+j) % 12) for j in range(n))


def occupied(z, tile):
    for i,pt in enumerate(tile.points):
        if pt == z:
            return sectors(tile.directions[i], angle(tile,i))
    for i,a in enumerate(tile.points):
        b = tile.points[(i+1) % len(tile.points)]
        d = tile.directions[i]
        if cross(d,a,z) == Z:
            if ((z[0]-a[0])*(b[0]-z[0]) + (z[1]-a[1])*(b[1]-z[1])).positive():
                return sectors(d, 6)
    return 0


def find_gap(tiles, p, placed):
    for tile in tiles:
        for z in tile.points:
            mask = 0
            if z[1] == Z:
                mask |= sectors(6, 6)
            if p*z[1] == AREA:
                mask |= sectors(0, 6)
            for other in placed:
                mask |= occupied(z, other)
            for d in range(12):
                if mask & (1 << d) or not (mask & (1 << ((d-1) % 12))):
                    continue
                for n in range(1, 6):
                    if mask & (1 << ((d+n) % 12)):
                        return z,d,n
    # A free sliding component could escape a vertex enumeration.
    # Abort in that case. This never fires for the specified input.
    raise ArithmeticError("Unresolved partial packing without a sharp gap")


def complete(p, tiles, placed, unused):
    if not unused:
        yield tiles
        return
    (x,y),d,n = find_gap(tiles,p,placed)
    for i in sorted(unused):
        for shape in options(i,d,n):
            t = eligible(shape.moved(x,y),p,placed)
            if t is not None:
                yield from complete(p,tiles+(t,),placed+copies(t,p),unused-{i})


def periods():
    # Each convex tile can expose at most one entire edge to the bottom.
    choices = [{Z} | {length for d,length in edges} for edges in CUT]
    candidates = {sum(c,Z)*2 for c in product(*choices)}
    return sorted(p for p in candidates if not (Q(24)-p*5).positive())


def all_strips():
    """Quotient by translation only. Keep reflected arrangements separate."""
    for p in periods():
        found = {}
        for i in range(4):
            for first in options(i,0,6):
                t = eligible(first,p,())
                if t is None:
                    continue
                for row in complete(p,(t,),copies(t,p),set(range(4))-{i}):
                    # Anchor at the left end of the lowest-index bottom edge.
                    label = min(a.label for a in row if any(
                        d == 0 and y == Z for d,(x,y) in zip(a.directions,a.points)))
                    if i == label:
                        key = tuple(sorted((a.label,tuple(sorted(a.points))) for a in row))
                        found[key] = row
        yield p, list(found.values())


if __name__ == "__main__":
    for period, layouts in all_strips():
        print("twice the period", period, "layouts", len(layouts))
