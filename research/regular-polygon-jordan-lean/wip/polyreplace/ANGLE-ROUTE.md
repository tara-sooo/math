# 真の一所有片の向きから、両配置の角度帳へ

**状態の区別**: 有限な真seed成分軌道から弱多角形E入力へは06:26:26 UTCにLean 4.32.2で検証済み (check/ProbeFull.log)。ここに記すANGLE経路は別の検証単位。各ソースはcheck/ProbeAngle.logおよび分割正規検証が通るまではWIPで、全定理の証明ではない。統括の独立の§4/負Euler/上流Eもこのファイルには含まれない。

1. **一つの実閉円板だけを描き直す**。全ての観測middleを固定。各中央で元の外部にコンパクトな逃走用の経路を保存し、半平面で旧・新のinside判定が一致する古い球を得る（PolyOneOwnerCollars）。固定辺は点ごと不変（PolyFixedTraversal）。
2. **平らでもよい目印**。Schoenfliesの既存exists_prePolygon_pointsでmiddle両端・中央を全て一つのPrePolygonの頂点にする。正規化ClosedPolygonで平坦点を消すことはしない。上流の本物のraw_face_sideをここで一度だけ用いる（PolyCycleRaw、PolyMarkedSide）。新規にライブラリ本文をコピーする必要はない。PolyOrderedRawは本線外。
3. **実部分弧の両端**。同じ二頂点を結ぶraw循環の二つの弧（PrePolygon.arc）に関し、元の弧を同相で押した真の弧はどちらか一つと等しい。ゆえに端点の一方だけで外向きのraw小辺を含む。隣接する二弧は共有端でちょうど片方、共有端の入れ子の二弧は同じ判定（PolyArcDirections）。元の円板のどの切断弧に対しても適用できる（PolyMarkedSide.Drawing.old_arc_ends/old_arc_join）。
4. **同じbitで実insideを読む**。middleの左・中央・右の3点を用い、元middleのleft→right向きは、中央から出るraw小辺が右半分にあることと同値。その小辺のguard内の点でinsideを読み、元の実Jordan境界が直線部分の相対開集合であることとsideAt_constantで全middleへ移す。ownerに対し一つだけグローバルな反転を許す（PolyStraightSide、PolyObservedSign、PolyPhysicalRead.model_exists/at_tip、PolyVisitSign.true_along）。
5. **真のトリム端**。各Visitの元のopen Record内で左右を少しずつ延長した閉区間を取る。全体が元の直線chartの弧で、トリム端は厳密に内部。sideAt_constantをそこへ拡張できる。一般のJordan片端での接ベクトルを仮定しない（PolyEndpointSide）。
6. **二つの物理配置・正規化方向**。実曲線片の一方の配置で向きが決まれば、その同じD.motionを使って他方に移す。符号交換は当該一つのdeterminantだけ。異なるowner・真の同一点pでの正向き単位u,vは反対：u≠−vなら(u+v)の90°回転方向へpから少し動かした点が両方の内部に入る（PolySeamSign.actual_antipodal, PolyInterfaceDir.opposite_actual_seam）。rimは実regular hostの全点が左閉半面にあるためtrue単位方向は実CCW原辺と一致（PolySeamSign.actual_wall、PolyRegularRimSign.actual_regular_wall）。
7. **実残余矩形へ**。(Rect.matching d (z,e))のownerも位置も真の旧intrinsic端に等しい。そこで上の一つのraw bitへ評価し、元と反射後どちらでも矩形の2端は相反する（PolyRectSign.read_end, PolyAngleFlags.real_pair）。同一点の二印のenter対立には、反平行な正規化ベクトルに加えて、2つの中間がそこから同じ向きに伸びることが要る。これは統括が実route stageで確認する項目で、反平行だけからの誤った推論はしない（PolyFlagDir）。

## 結合先
主体の沿線符号: RegularJordan.ActualSlots.PhysicalRead.senseAt d/tag（dは暗黙）。
実単位方向: PhysicalRead.Model.outputDir。実点: PhysicalRead.Model.outputPoint。
元と先の符号: PhysicalRead.Model.output_dir_transport、統括側CollarMotion.original_orientation。
実rim: ActualRegularChords.actual_left。実角度: ActualRegularChords.true_turn。
