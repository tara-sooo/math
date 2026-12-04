# 圧縮第3巡から第4巡への依存関係変更

基準: R4 README.md / LEAN-HANDOFF.md @ c73239ab42e732c2f1ed65d1ac139a1707a45c19。旧R2/R3と同じ監査済みStatement。有限側の列挙は変更なし。

旧: 実incidence → 選択直線骨格・残余 → 無限SimpleRay → phaseCore・tail・denseVisits → CertifiedCoreConstruction → 端点回路・回転相殺・rank2 → degree2縮約・bouquet/theta/dumbbell → ordered root return・交換・反転排除 → CertifiedCircularity → 共通中心・円弧性・charge/bend → 極限角対応・CertifiedTerminal → 矛盾。
新: 実incidence → 選択直線骨格・残余 → 全残余閉包K・非孤立L・有限補区間・周期ordinary排除 → 二色有限partition・port偶奇 → TwoBadTriples → 真の直線角グラフ（非均衡頂点許容）→ T三tip木・S二junction対向性 → 全長辺whole matchingと両端点追跡 → 二本の実法線 → 矛盾。
新終端では有限残余を仮定しない。finiteResidual_v4 が両providerを同一D,I,Fに適用してから CertifiedCoverage に接続する。旧SimpleRay等を経由する証明を要求しない。旧補題や旧条件付き assemble_v2 は保存。

R4 の接続上の注意:
- K の非直線性は開直線区間の内部にKが入らないという意味。選択線分の端点では片側が直線でもKに属し得る。StraightClosure.ClosureDecomposition.noStraightInterior のように表現。空・singletonの閉包を分け、普通gapの周期から実端点近傍の周期を作る点は独立の証明。
- 外部三叉の中間ownerは外周への一点接触のみでもよい。SkeletonCertificate.outerCovered を ExteriorStraight に限定し、未マーク外周と各ownerの実外周区間供給を別定理で要求する。
- 三叉は内外両方。単なる owner 数で局所starを代用しない。二つのbad siteが座標同じでも色が異なれば区別する。PortInventory の式は実partition・pairingから証明する必要があり、宣言だけでは結果でない。
- 直線角グラフで非均衡の次数1頂点を認め、まだ残っていない平方隅を初めから数えない。rank2等を仮定しない。法線は人工tagでなく実全長辺、交差の二cut割当を全て処理する。
- R4 §5.2 の幅評価には軸平行例外と内部点条件がある。任意の四点を対象にした無条件の強い幅評価は採らない。
- BundleAllowed: 実raw tagの束相殺は反転対応で許可する。K方向を持たない内部辺でも相殺可能。K方向の制約は実flat rewriteに残す。旧singleton calculusの証明はlegacyとして保存。raw provenanceはevent-free。
- PhysicalPhaseCertificate: 同一Wと実orientation・chart・labels・passPathsを保持して方向制御・射影へ渡す。任意ActualLeafPhasesの実現性を新主経路では仮定しない。

この段階で紙上R4の決定的な矛盾は確認していない。上記の実局所link・補区間・port・角グラフ・全長辺の構成が紙上の主張をLeanに接続する残存義務。新しいprovider型の宣言はそれらの証明ではない。

最終組立: RoundThree.lean の exclude_three_v4, assemble_v4, assemble_arbitrary_v4, assemble_v4_with_rigidity。7引数。Eta.upper, Eta.smallScaleRigidity, Eta.squareSideRigidity を直接使用。面積保存一般定理は全有限kで保存。
