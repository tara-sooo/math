# 第125報　Five supplemental pieces per group, including the interfaces between consecutive groups

Let $a_+(n)$ be the minimum when reflections are forbidden, and $a(n)$ the ordinary minimum. For the regular $n$-gon and its equal-area square, under the usual simple-Jordan-polygon convention,
$$
 a(n)\ \le\ a_+(n)\ \le\ \frac n4+5\log_3\log_2 n+C \qquad(n\ge3)
$$
with an absolute $C$. This is a genuine improvement on the coefficient 7 in R111, not a constant-additive bound or a determination of the exact minimum. We use the actual strips in R89 and the all-$n$ main-piece and outer-square construction of R111. Only the placement of the supplemental source components and the joins of pieces change. Even if the first or last output is compared with a large explicit $C$, the new assertion is about the asymptotic coefficient, not a practical improvement for every small $n$.

## 1. A rephasing inside each actual strip

Use R89 notation: $0<W\le1/4$, $B>0$, strip height $J=F+B$, consecutive groups use the same horizontal width 1, and $t=1-W$. The target lower right residual rectangle is $[W,1]\times[0,B]$. Reserve the entire bottom part of the source strip $R_0=[0,1]\times[0,tB]$ for the final rectangular exchange. Above it put the two R89 section 5 stocks in the *opposite horizontal positions*: the side stock of width $t$ occupies $[0,t]\times[tB,tB+F]$, and the cap stock occupies $[t,1]\times[tB,tB+F]$. The source strip thus still has height $J-WB=F+tB$. The target is exactly the original R89 strip, main pieces included.

In the side stock use the original split $x=f(y-tB)$; call the left and right pieces $L_s$ and $R_s$. Compared to the original source coordinates of R89 the side stock has moved by $(-W,tB)$, so the actual motions, in the local strip frame, are
$$
  L_s:(0,WB),\qquad R_s:(W,WB).
$$
The right material has bottom edge $[0,t]\times\{tB\}$ since $f(0)=0$. The left material has on the source top edge $[0,D]\times\{tB+F\}$ since $f(F)=D>0$. The lower tip of the left material is its two-dimensional closure as in R89; no isolated line segment is added. The two cap origin changes are translations only and do not change their number or their two target regions.

Use the rectangular exchange of R111 section 3 from the actual $R_0$ to the target lower right rectangle. For clarity, in the unreflected version put $X=x/t$ and $Y=y/(tB)$, with $\lambda=1/t\in(1,4/3]$. The source normalized rectangle is $[0,\lambda]\times[0,1]$; the target before adding its offset is $[0,1]\times[0,\lambda]$. In the inverse of the R111 exchange the fixed piece $A$ is
$$
 0\le X\le1,\quad 0\le Y\le1,\quad X+Y\le\lambda.
$$
The inverse third triangular piece $C$ lies at $X+Y\ge\lambda$ in the source rectangle and moves by $(1-\lambda,\lambda-1)$. Its entire upper edge is $[\lambda-1,\lambda]\times\{1\}$. The third unchanged count is the inverse second triangle. The three are exact Jordan pieces by the R111 straight-section proof.

Now mirror this rectangular exchange in *both* local rectangles about their respective vertical middle lines (source $x\mapsto1-x$, target $x\mapsto1+W-x$ after its offset). Its transfers are still translations. The local horizontal displacement of an old source-to-target move $v$ becomes $W-v_x$, and the vertical displacement stays the same. In the unreflected version $A$ moves by $(W,0)$ and $C$ moves by $(0,WB)$. Thus $A$ now moves by $(0,0)$ and its entire source bottom edge is $[W,1]\times\{0\}$, while $C$ now moves by $(W,WB)$ and its source top edge is exactly $[0,t]\times\{tB\}$.

In particular $C$ and $R_s$ have the **same** motion, the same whole interface, and interiors in opposite vertical open half-planes. Their union is a genuine polygonal disk; its image is their previous union under that same translation. This leaves six, not seven, supplemental pieces within one group. There is no small-angle or asymptotic approximation.

## 2. One more join between every two groups

Place the $G$ groups consecutively along the width-one central strips as in R111, in both parents. Write $d_k$ for the difference between target and source bottom ordinates of group $k$, in the common oriented strip. Since their respective heights are $F_k+B_k$ and $F_k+(1-W_k)B_k$,
$$
 d_{k+1}=d_k+W_kB_k.
$$
Separately reflect the *entire layout of every other group*, in both parents, about $x=1/2$. The original left/right choices when a main binary node is cut are free. R89 sections 1--2 explicitly implement a vertically mirrored main polygon by exchanging the two children $K(p,r)$ and $K(r,p)$ and rotating; this also holds when the two subtrees have equal sizes, since the shape then has the indicated reflection symmetry. The choice can be made separately for each labeled node before placing its material. The multiset of subtree sizes and all previous width/height bounds are unchanged. The extra reflection of a diagram is not a reflection of a piece between the two parents: the supplemental maps remain translations, and the alternative actual source main pieces reach their target by direct isometries. Alternatively, if only $a(n)$ is needed, reflections are allowed by definition.

The global motions of $L_s$ in group $k$ and of $A$ in group $k+1$ are both $(0,d_{k+1})$. In local horizontal coordinates the former has a positive length of source *top* edge starting at 0 in an unreflected group and ending at 1 in a reflected one. The latter has a positive length of source *bottom* edge ending at 1 in an unreflected group and starting at 0 in a reflected group. The alternation makes these edges lie on the same common strip boundary at the same end. They overlap in a single segment of length $\min(D_k,1-W_{k+1})>0$. There are no other contacts: the two pieces are in consecutive separate horizontal slabs and their respective edge intersections with their common boundary are exactly the specified intervals. Hence their union is another single closed Jordan polygon, now used with one common translation.

The joins within groups use only $C,R_s$; those between groups use only $L_s,A$, with different pieces at the two ends of every interior group. Thus the total true supplemental count is at most
$$
 7G-G-(G-1)=5G+1 .
$$
The set of interiors covered in either parent is unchanged by replacing a pair with its union. Consequently this is a count for the exact square construction, not a count for an intermediate packing.

## 3. Consequence

R111 uses at most $G\le\log_3\log_2 n+3$ groups for all its sufficiently large $n$, with at most $n/4$ main pieces and a uniformly bounded outer-square completion. The source and target heights of every individual group and their equal common width are untouched, so the same material is available and the same exact outer completion works. Substitution gives the displayed inequality. The remaining finitely many smaller $n$ are covered by increasing $C$ using R111's elementary square construction. No conclusion $n/4+O(1)$ follows from these joins.


R111 §4の明示費用（大nの外枠は $2^{90}$ 未満、小nは $216n$ 以下）を使えば、$5G+1\le5\log_3\log_2 n+16$ なので、同じ過大定数 $C=2^{1100}$ が実際に十分である。

独立監査：R89の主片の左右交換と各段内の同一運動、交互段間の正長共辺・材料非共有・全閉被覆・向き保存をすべて紙上確認済み。