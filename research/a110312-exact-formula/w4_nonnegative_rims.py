"""All independent dihedral rim representatives with four unspecified flats."""
from itertools import product
from cross_labels_rims import rims
for hfl in range(5):
    for h,s in product(rims(8,0,hfl),rims(4,0,4-hfl)):
        print(h,s)
