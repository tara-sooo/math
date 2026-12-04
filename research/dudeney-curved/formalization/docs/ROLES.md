# 実装仕様（圧縮第3巡優先）

共通定義の追加・強化は統合担当と合意する。すべての命題は監査済みStatementの意味を維持し、反転可、任意Jordan境界、内部互いに素、厳密閉被覆を保つ。

## α — Alpha
R2 §§1, 2.3, 7.1、R3 §1。Schoenfliesの球面曲線→loop橋、Jordan分離/延長、一般crosscut（polygonal版をhomeomorphismで運ぶ）、Split、2回の抽出・所有者ラベル、有限接触・局所link、portCount + interiorTriples=4。marks を真の頂点・全所有者・外周tipに結び付ける。局所正方向、first-exit sector と -det の符号を提供。小k排除、半境界重みのa.e.分割、面積剛性は k<4 で足りる。任意曲線に零測度・有限周長を仮定しない。出力 JordanDiskEquivalence, JordanPieceTopology, CutExtraction, SmallExclusion, SmallScaleRigidity と局所幾何API。

## β — Beta
R2 §§2–4。IntrinsicPoint/State/Ordinary を局所一致・一意な部分等長写像と結び付ける。最大直線の例外連結成分有限、選択閉性、両色の残余mark閉包を定義し有限/無限を分岐。無限時 simple ray→tail closure→有限gap diameters→有限非線形core→minimal material graph。各arcは同じ実dissectionのintrinsic境界、両色別の完全部分割、全端点の実写像を保持。端点circuit・gap・switch・符号付き回転相殺、active triple parity、I=2, e-v=1、連結・min degree≥2・dense rayの対応。RankReductionをこれらの依存証明込みの具体的型へ拡張する。グラフが存在するだけでは不足。出力 BuildSkeleton, InfiniteRay, rank-two recurrent witness。

## γ — Gamma
R2 §§5–7（§7.1はαと分担）。実material graphのdegree2縮約、bouquet/theta/dumbbell分類、自己等長包含のcompact性、二分arc等長、二分interval exchangeの順序とdet、非周期dense returnから共通中心・円弧。active triplesのsmooth charges、有限角度対応グラフ、両端sector、直交seamの交差矛盾。円弧だけから矛盾とはせず同じ実core、端点・角度・所有者を保持。βの具体的 witness を引数にし、InfiniteCaseへ組立。

## δ — Delta
R3 §§2–5, §7前半（ζと接続）。有限residualの全弧matching、端点swapping stabilizer分割、first exitと仮想4辺path、人工siteは座標で同一視しない。保持角πはgenuine passとは別。両色full-edge/overlap involution・slot方向・長さ、degree/charge/trace bound、pseudo-flat符号、pass≤2、外周port word、runと端点再利用。Modelは degrees/charges/leaves/rows/groups; Leafの方向は明示bit。CoverとPairingは同一実図式から抽出し、全cover条件・palette・正rank・metricを形式化。generatorを総有限再帰で実装し網羅性を証明。正rank可視性はζの一般射影補題を引数にし、Eventsを用いない。Half/Anchor/Connected を実slotへ戻す等価を証明。R3 gen.py は参照実装でありLean側網羅性の証明は別。

## ε — Epsilon
R3 §6。δと同じ Model/Cover/Pairing、admissible を合意。cover partition と pairing recursion の網羅性、整数ternary dualの係数≥0、需要<0 または=0かつ正係数、L>0 による健全性。Metricの和は mateの小さい側のみ。B=2/a ∈(3/2,2) と有限整数符号比較、または4乗比較を証明。枝刈り（palette・既成立events・support memo）ごとの健全性/網羅性。List/Arrayで実行可能Bool、反射補題と証明書検証、kernelで評価した check=true から FiniteClaim。生成外部データは未信頼入力、検査結果のみ使用。294モデル・最大19 sites/18 leaves/9 rowsは参考期待値であり証明の仮定にしない。外部C++の0 survivorsはLean計算証明の代替ではない。kernelの decide / 分割したrfl等を用いる。

## ζ — Zeta
R3 §7。Half/Anchor/Connectedから実transportの位相式±x+nδ+2k、mixed handedness、δと全group位相の有理性、motion行列とgenuine pass方向の有理角。実円分体Kと全実性、X^4−3 Eisenstein/nonreal roots、B∉K、√3∈K、K線形射影 ℓ(1)=0 ℓ(B)=1。座標は共通相似でsquare side 1 / triangle side B。正式タグを保つretained cyclic determinant、raw twin相殺、K方向でのみflat除去、isometry反転符号取消、T double area √3 vs S 0。δが使う一般K方向矛盾はeventsに先行し独立に証明。非埋込の形式pathをJordan領域と仮定しない。FiniteCaseをδ/εの具体的証明と合成。

## η — Eta
R2 §8 のE5.2 witness。監査枝の verify-witness.py とINDEPENDENT-AUDIT.md（指定commit）を参照。正規化相似、4凸多角形の厳密座標、非退化・JordanPiece（αの一般変換補題は明示引数可）、両配置の厳密union・disjoint interior、各同型の isometry equivalence（反転可）。数値近似で面積を比較しない。面積＋包含＋閉性で被覆する場合は正の開欠損領域の証明を含める。UpperBoundの実証明を提出。

## 共有ファイル追補
- FiniteWitness.overlap / path / pathSlots / siteTag / actualMetric は有限枝の実対応・長さに対する共通契約。β/γの RecurrentCore は同一 SimpleRay を添字にする。Gamma.infinite と Zeta.finite は実装者の証明を引数にした結合補題。
- RawFinite.lean の raw データと検証用 Bool、DecodeCover/DecodePairing をδ/ε間で共有する。RawPairing.check 等の3件は小型テストのみ。Admissible は cover/palette の数学的述語、実 checker の網羅性は別の証明義務。
- Delta.Coverage は Admissible を満たす実 FiniteWitness の存在を証明する。Epsilon.CheckerSound はこの Admissible を固定するため、別の弱い述語で代用しない。ζの EventContradiction は同一Wを受け取る。必要な追加実幾何証明は共通型に明示する。
