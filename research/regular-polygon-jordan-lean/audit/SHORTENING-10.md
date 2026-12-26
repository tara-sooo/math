# 続開監査10：同じ実cap・実帯で有限表を読む

## カーネルで確認した境界（Lean 4.32.2、-E hasSorry、warningAsError）
- `PhysicalMass`: 番号付き各bandの両portの対応と、各原辺上の同じ実長を足した式から、各rowの全辺長・三つの真の連続blockが従う。別のrowシステムは仮定しない。元の閉Jordan片の境界長／面積は使わない。
- `PhysicalDiskFlags`: 旗の順番を固定しなくとも、同じ元bandの実wingの二siteはまさに再読後の区間の両端。両capそれぞれの末尾→先頭も含む。54.71秒、最大1,457,216 KiB、標準公理 propext・Quot.sound のみ。
- `PhysicalDiskWalk`: 同じ真band・同じwing indexで生成する無向EqvGenを、数値判定器の四通りの隣接の**両方向**へ送れる。片側の色だけ合わせた別bandを許さない。75.72秒、最大1,645,316 KiB。
- `PhysicalDisk`: 閉路の固定色の出現個数は、同じ2本の実capが持つquota accountと、同じrowのflat splitそのものに還元され、存在しない色番号も0を返す。36.70秒、最大1,684,656 KiB。
- `PhysicalDiskColors`: 同じ実番号の二つの両翼の色を、反転を含む無向ペアとして有限機械のSameColorsに転送する。7.76秒、最大1,693,848 KiB。いずれも終了0、標準公理3個以内。

最初のDisk3ファイルと物理側ActualCapCircleは統括が固定コミット
`dd00e6d0371b49eab97546165b1250da71d712a4` から37件を読み戻して照合済。
`PhysicalDiskColors.lean` のSHA256は
`1a1b65d2834a55b2fc62892f70bcfcbc7c198124518a0f6cef9d49db1807cd41`。

## 残る接続を短くする仕方
1. 数値の頂点型は実の二つのcapにある残余gapの直和 `Σ b,Cap.Gap0 d b` そのものにする。両capで `vertexToGap` の逆を合成すれば、数値側の生成関係は位相側の `HLevel.boundaryStep` と定義上同一で、異なるグラフの経路を再建する必要はない。
2. 同じ実経路をcap tagだけに射影すれば、mixed diskの `ColorStep` 条件も出るので、4×6と両三角形の場合に共用可能。実終点を同一視してからF₂の意味を変えるような操作はしない。
3. 真のflat頂点数はOpenRoot+LocalCutの定義とは一致しないが、同じ実gap全数から真tip全数を引けば同じ値。新しい三分割の全単射を作る必要はない。
4. `Accounting.classify` の既に返した `(r,v,w,p+q)` の表とその順列だけから非負rowでχ=1が分かる。物理側のp単独・q単独と仮想表のp,qを同一視しない。一度選んだ元成分名の順列を両capで再利用して重複する同じshapeを区別する。
5. 実長は元の各bandに一つだけ。どちらの読みでも同じportの長さはこの値。正長とtarget一辺に含まれる区間長の総和だけで各区間はその辺長以下、別の「短辺」仮定は付加しない。

この5点の実Jordan幾何への一括接合、弱角度、非負Euler枝、正式上流最終定理を含む末端の**完成はここでは主張しない**。検査中の実統合ソースは完成した数値証明と区別して保管する。
