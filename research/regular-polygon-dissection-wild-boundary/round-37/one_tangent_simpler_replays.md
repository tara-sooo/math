# Round 37 -- simpler same-domain replays for two ordinary-tangent theorems

## A. The unconditional (2,0,2) exclusion without shared switch terminals

For the 24 quarter-0,2,3 charts use the basic courses check exactly as in [the main archive](tangent_top_gap_dominoes_all_runs.txt). On **all eight** quarter-1 charts, the [packet checker](check_tangent_full_east_west_packet_cuts.js) at c036e141111da195797e08c9b6c6d1651afccd19 completes. Thus [the (2,0,2) theorem](one_tangent_top_gap_dominoes_excluded.md) can dispense entirely with its section on named-terminal clipping and two-way switch contraction. This is not a different theorem; it provides an alternative proof with fewer ingredients. Full output for this quarter, in the same record format as the main archive:

```
[[1,1,1,0,1],1208189,0,39,[604094,1178,494467,24835,9,0,62771,16257,43,4535],0,[]]
[[1,1,-1,0,1],1673963,0,38,[836981,3801,628128,66402,1,23,102304,28349,6219,1755],0,[]]
[[1,-1,1,0,1],74821,0,26,[37410,542,34428,1232,5,0,1019,115,0,70],0,[]]
[[-1,-1,1,0,1],94029,0,26,[47014,704,42798,2099,10,2,1192,67,2,141],0,[]]
[[1,-1,-1,0,1],880129,0,39,[440064,3295,274365,100013,0,9,26410,30023,4452,1498],0,[]]
[[-1,-1,-1,0,1],651501,0,36,[325750,4205,214235,68247,0,20,4279,30087,2804,1874],0,[]]
[[-1,1,1,0,1],1176937,0,36,[588468,1200,423304,60748,4,5,89215,11754,90,2149],0,[]]
[[-1,1,-1,0,1],1019069,0,36,[509534,4345,412206,39084,0,1,32219,18505,823,2352],0,[]]
quarter total [8,6778638,39,0,[3389315,19270,2523931,362660,29,60,319409,135157,14433,14374]]
all total [32,14064364,39,0,[7032166,70204,4894547,1172794,29,60,432127,250792,53955,157690]]
```

## B. The triple owner at the sole ordinary tangent: the eastern (2,1,1) case without packet-forest cuts

In the proof [every square-rim tip is a two-material wedge](every_square_rim_tip_is_a_two_material_wedge.md), the original eastern-case 32 charts used a packet/area enhancement. They also complete with the [basic east checker](check_tangent_east_domino_third_switch.js) at 546c5442d75ae79bfc6cd0bf09dfbce3c2f2ca3e. This outer relaxation does **not** require the added packet forest or optional continuous area nomination; the original strict open competition and closed-word tests remain. As before, the eastern calculation assumes that the third owner is present at the landing. It proves that this is impossible, not an unconditional elimination of the (2,1,1) allocation itself. The west and top-gap triple-owner replays in the main wedge archive are unchanged. Counts:

```
[[1,1,1,0,0],27885,0,31,[13942,562,5197,2514,0,0,0,1256,132,4282],0,[]]
[[1,1,-1,0,0],17461,0,28,[8730,481,5144,1333,0,0,0,1,25,1747],0,[]]
[[1,-1,1,0,0],21383,0,26,[10691,200,7106,3147,0,0,48,6,0,185],0,[]]
[[1,-1,-1,0,0],16881,0,26,[8440,273,3243,4781,0,0,57,0,0,87],0,[]]
[[-1,1,1,0,0],1623,0,26,[811,37,589,184,0,0,0,0,0,2],0,[]]
[[-1,1,-1,0,0],40889,0,32,[20444,992,12923,4761,0,0,63,19,63,1624],0,[]]
[[-1,-1,1,0,0],4269,0,24,[2134,69,981,1085,0,0,0,0,0,0],0,[]]
[[-1,-1,-1,0,0],484157,0,35,[242078,1069,110171,105861,0,0,1913,4489,4007,14569],0,[]]
[[1,1,1,0,2],185477,0,44,[92738,927,29777,45020,0,0,445,348,86,16136],0,[]]
[[1,1,-1,0,2],39495,0,29,[19747,287,9601,8294,0,0,395,0,3,1168],0,[]]
[[1,-1,1,0,2],415,0,13,[207,43,88,77,0,0,0,0,0,0],0,[]]
[[1,-1,-1,0,2],201,0,10,[100,17,47,37,0,0,0,0,0,0],0,[]]
[[-1,1,1,0,2],3123,0,23,[1561,116,386,1060,0,0,0,0,0,0],0,[]]
[[1,1,1,0,1],170353,0,33,[85176,680,36480,33039,0,0,654,2368,237,11719],0,[]]
[[1,1,-1,0,1],109033,0,36,[54516,434,32379,16411,0,0,373,86,30,4804],0,[]]
[[1,-1,1,0,1],19029,0,26,[9514,194,5763,2972,0,0,273,13,0,300],0,[]]
[[1,-1,-1,0,1],13665,0,28,[6832,148,2479,3848,0,0,162,0,0,196],0,[]]
[[-1,1,1,0,1],8583,0,28,[4291,157,2886,1190,0,0,0,8,0,51],0,[]]
[[-1,1,-1,0,2],402483,0,38,[201241,1965,127124,47474,0,0,2034,0,9742,12903],0,[]]
[[-1,-1,1,0,2],551,0,15,[275,37,123,116,0,0,0,0,0,0],0,[]]
[[-1,-1,-1,0,2],1799,0,16,[899,108,466,326,0,0,0,0,0,0],0,[]]
[[1,1,1,0,3],435,0,13,[217,33,125,60,0,0,0,0,0,0],0,[]]
[[1,1,-1,0,3],183,0,9,[91,16,51,25,0,0,0,0,0,0],0,[]]
[[1,-1,1,0,3],821,0,18,[410,109,123,175,0,0,0,4,0,0],0,[]]
[[1,-1,-1,0,3],323,0,16,[161,80,29,53,0,0,0,0,0,0],0,[]]
[[-1,1,1,0,3],503,0,14,[251,21,111,120,0,0,0,0,0,0],0,[]]
[[-1,1,-1,0,3],1473,0,17,[736,118,267,352,0,0,0,0,0,0],0,[]]
[[-1,-1,1,0,3],413,0,15,[206,55,82,70,0,0,0,0,0,0],0,[]]
[[-1,-1,-1,0,3],573,0,17,[286,150,83,54,0,0,0,0,0,0],0,[]]
[[-1,1,-1,0,1],930669,0,38,[465334,2652,275151,124948,0,0,8424,1067,14474,38619],0,[]]
[[-1,-1,1,0,1],2735,0,24,[1367,48,709,611,0,0,0,0,0,0],0,[]]
[[-1,-1,-1,0,1],404885,0,36,[202442,2140,105799,79144,0,0,2735,920,3701,8004],0,[]]
total [32,2911768,44,0,[1455868,14218,775483,489142,0,0,17576,10585,32500,116396]]
```

All listed rooted searches have zero depth survivors and empty final stacks. These are author replays; an independent reproduction is a separate matter. The stronger kernels in the original reports are independently usable.
