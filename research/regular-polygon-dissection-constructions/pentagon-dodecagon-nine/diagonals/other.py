"""Check the second precursor assembly for coincidence of induced maps."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import motions
from count import ROOT3, D


def other():
    red,blue=original()
    # Reflect parts 1 and 2 together in the bisector of D0...D5.
    # On the twelve vertices this sends j to 5-j.
    a=D/2
    sine=-ROOT3/2   # angle of reflection axis doubled is -pi/3
    cosine=a/D
    for j in (1,2):
        blue[j]=[(cosine*x+sine*y,sine*x-cosine*y) for x,y in blue[j]]
    return red,blue


if __name__=='__main__':
    original=motions.parts
    motions.parts=other
    motions.main()
