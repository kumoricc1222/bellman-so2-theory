## C5 至 C6.2　方向分配、尾力與有向切口

**結論**　固定合格走訪、測度、分配及展開接縫後，真尾力檢驗與有向切口檢驗等價。前次多驗 $\sqrt2$ 弦的問題已修正。新版也補上同一角序下真切口、規範遮罩與包絡的組合證明，以及從頂點塊內重定計量原點的公式。**包絡檢驗仍是充分條件**，各分支必須證明自己的包絡確實包含所需的切口。

依據原稿 §C5–C6.1 第 213–279、300–339 行、教學稿第 8–13 頁及交接規格 §C5–C6.2，對照修訂稿 §C5–C6.1、前次審稿 `calibration.md` 及舊提交 `b21cffa` 的定義。以下核讀本版 Lean 原始碼與證明，檔名相對於 `Bellman/`。本節只作數學語義審查，編譯與公理稽核另計。有限方向逼近與候選弧長積分分屬 C6.3、C6.4。

### C5　從方向質量到式 (3.8)

| 對照項 | 判定與證據 |
|---|---|
| 原稿 215–220，教學第 8、10 頁。旋轉域、三類力源與質量 | **符合。** `Triangle/Certified.lean` 的 `Forest.source` 為 $qu,qv,qw$，`sum_source`、`sum_support` 分別證平衡與支撐和。`Triangle/CircleAllocation.lean` 的 `Direction`、`circle_measures` 證明圓上測度與幾乎處處在單位圓的複平面測度可相互推回，保留總質量。`Forest.extend_circle` 在圓上保留原分配，圓外用最早接觸者延拓，逐頂點保留分配力積分。有限非空線序索引可取走訪時序。|
| 可測選取、並列與無原子部分 | **符合。** `Calibration/Contacts.lean` 的 `measurableSet_firstWin`、`exists_unique_firstWin`、`measurable_contactWeight`、`contactWeight_sum`、`contactWeight_support` 用有限次投影比較構造合法選取。`Certification/Finite.lean` 的 `tie_mem`、`finite_schedule` 把不同支撐點的並列收進有限集合，三角形非退化保證三個法向皆非零。無原子部分在此集合上為零。最早選取只用來證存在，可另選可測比例。|
| 有限原子及拆分 | **分配層已證，封裝須區分。** `Calibration/AtomicIntegral.lean` 的 `atomic_integral` 容許重複方向和零質量。`Calibration/SplitAtom.lean` 的 `split_atom` 用 $a_{0i}a_{1j}a_{2k}$ 構造總和一的非負三元權重，三個邊緣逐項等於指定比例，每個正權項三個落點均來自原非零份額。因此乘原質量、捨去零權項後，每步合力不變。`Triangle/Atomic.lean` 的 `Forest.AtomicAt` 每筆每類只收一個落點，連零權項也要求真支撐。`split_atom` 給出展開所需的代數，未直接輸出整份 `AtomicAt` 證書。|
| 原稿 222–232，教學第 9–10 頁。平衡、積分與真尾力 | **符合。** `Triangle/DiscreteWork.lean` 的 `finite_tail_work` 允許任意有限平衡族，將訪時嚴格大於步號的力加總，可多源落在同一步或重複位置。`Forest.assigned_tail_work` 由可測非負、和一及真支撐得可積性、總力零與積分等於尾力做功。`Triangle/ProfileWork.lean` 的 `Forest.profile_identity` 已把舊版證明內的功等式公開，`Forest.profile_work` 再以下確界估計。三類源用 $\mu\times\#_{\mathrm{Fin}\,3}$ 做標記積分，質量下界只用 $\mu(\mathbb S^1)$ 一次。|
| 原稿 232–233。零步及一般上界 $C$ | **符合。** `Analysis/ExactLength.lean` 的 `RealSteps`、`true_step_work` 只在相鄰位置不同時要求力界。`finite_tail_work` 中 $n=0$ 時右邊為空和。`virtual_discrete_sharp` 在證明中把零位移的輔助向量設為零，沒有約束原尾力。$C=0$ 仍可得做功上界零，僅在 $C>0$ 時才用 `Triangle/RescaleGrid.lean` 的 `scaled_mass_integral` 取比例 $1/C$ 同時縮放質量與力。|

### C5.1　量詞、遮罩與可行集合

| 對照項 | 判定與證據 |
|---|---|
| 原稿 235–247，教學第 10 頁。共同權重 | **量詞保留。** `Triangle/Lower.lean` 的 `full` 要求三個非共線點，`shortest` 要求無重複、點集恰為凸包極點且長度不超過任意排列。`Forest.CalibrationAt` 先量化每條此類正面積走訪，`Forest.Certified` 接著選一個有限測度與一套分配，最後才驗全部 $k<n$。$n+1$ 個位置有 $n$ 個真步。`Forest.ProfileCertificate` 也在全部真前綴之前選定分配及接縫。`Forest.dual`、`Forest.profile_lower` 取得的是 $M\ge0$ 且所有合格走訪均有證書時的全域下界。|
| 兩種分配介面 | **效力相符，型別有別。** `Certified` 用時序索引並要求所有複數方向合法。`Triangle/ProfileCertificate.lean` 用真頂點作索引，對源測度幾乎處處要求非負、和一及真支撐，另要求可測與可積。無重複的走訪可在位置與頂點間換索引。若須補齊零測例外，可在不合法的可測集合上改採最早支撐者，積分不變。`Forest.directed_iff` 比較同一分配的兩種力界，未直接比較兩個存在型證書。`source_geometry` 等代數引理只需非零項真支撐與和一，不能據此省掉正式證書中的非負性。|
| 原稿 247–250。補集與規範化 | **符合。** `Calibration/MaskCode.lean` 的 `bits_inj`、`canonicalBits_eq`、`canonicalBits_zero` 在固定 $k$ 位內證明編碼單射，規範值相等恰指同集或互補，零恰為空或全。`canonicalBits_force` 與 `Calibration/WeightStates.lean` 的 `maskTest_complement` 另用總力零得到相同範數。編碼本身不推出力的結論，合欄也不免逐源支撐檢查。|
| 原稿 252–259。交集、遞推與合併 | **符合所需充分條件。** `Calibration/Cuts.lean` 的 `surviving_nonempty_iff` 與 `Calibration/WeightStates.lean` 的 `mem_feasibleFrom_iff` 要求同一候選滿足所有已走前綴。初始集合也受檢，須先納入質量與合法分割。`feasibleFrom_append`、`feasibleFrom_equiv`、`feasible_merge` 要求未來檢查與轉移保持相容，且過去的可行交集仍須保留。非法後繼可編入空可行態。`feasible_zero_step` 需要狀態不變，位置相同而分配有變時應用做功的零步定理。|

### C6　真切口存在及反向涵蓋

1. **實際推前。** `Triangle/SourceChord.lean` 的 `liftAngle_spec` 取 $(c,c+2\pi]$ 代表，`Forest.source_geometry` 從實際分配導出全圈平衡及逐源支撐。`Triangle/Pushforward.lean` 的 `Forest.measurable_lifted_ray`、`angularLoad`、`profile_load` 將累積量拆成開弧積分及切口與接縫兩處已分給前塊的份額。端點用集合 $\{t,c+2\pi\}$，兩者重合只算一次。若要求可數可加的型別，以 `Triangle/TimeMeasure.lean` 的 `timeLoad_apply` 代入可測角度和可積源向量，所得 `VectorMeasure ℝ ℂ` 在每個 Borel 集上的值正是 `angularLoad`。此處 `profile` 才是稿中輪廓，Lean 的 `G` 是頂點清單所受合力。
2. **幾何導出存在。** `Triangle/AngularSplit.lean` 的 `angular_split` 從嚴格代表角序得到兩側所有弱支撐方向的不等式。`Triangle/Profile.lean` 的 `profile_split`、`Triangle/ProfileChord.lean` 的 `prefix_angle` 給出真正分界，含空前塊與全前塊。`angular_tail_fixed` 先排序一次，從最短走訪的兩端刪除性得到未訪塊，再用 `restore_seam` 將兩端帶回同一接縫。`Forest.source_chord_fixed` 匯出共同邊界、與 $c$ 相容的嚴格支撐代表角及其嚴格遞增性，然後才量化 $0<m\le\operatorname{length}(xs)$。末項可為空尾，真步只取嚴格小於長度者。弦等式從幾何與分配證出。
3. **所有通過篩選的切口。** 新 `Located` 要求 `Separates`，即在開週期內，前塊每個支撐角皆不晚於 $t$，後塊的皆不早於 $t$。`separated_integral` 在非端點處排除錯側的非零分配，端點則照實分配。`Triangle/Directed.lean` 的 `Located.value` 逐端把輪廓值還原為該前塊合力。`TraceBlock.total` 由同一循環平移與全圈平衡消去共同偏移，得到尾力等於兩前塊合力之差。故 `Forest.directed_iff` 的正向涵蓋**所有**符合條件的兩端，逆向使用 `source_chord_at` 實現真尾力，排除了空泛全稱。

#### 前次反例的獨立核算

取森林頂點 $(0,0),(-1,0),(0,-1)$，在旋轉 $1$ 放一單位質量。走訪 $A=(1,0),B=(0,0),C=(0,1)$ 的兩步都是長度一，已達任兩條邊長和的最小值。三個源分別唯一支撐於 $A,C,B$，故 $W_A=(1,0), W_B=(-1,-1), W_C=(0,1)$，兩個真尾力為 $(-1,0),(0,1)$。

走完 $AB$ 後只剩 $C$。舊 `Located` 對邊界 $ACB$、前塊 $A$ 與 $AC$，容許把第一分界 $AC$ 換成 $AB$，其法向 $3\pi/2$ 和第二分界 $\pi$ 產生 $(1,1)$。新版可直接逐接縫拒絕這一對。

- 若 $c=\pi/4$ 或 $\pi$，則 $A$ 的支撐角 $2\pi$ 位於開週期內，晚於錯誤分界 $3\pi/2$，違反 `Separates` 前半。
- 若 $c=3\pi/2$，這條錯邊取週期右端時，後塊 $B$ 的支撐角 $5\pi/4+2\pi$ 嚴格早於右端，違反後半。若取左端，前塊 $A$ 的支撐角 $2\pi$ 已違反前半。

三條邊已窮盡非嚴格接縫，其他等價角只差整圈。正確分界 $AC,CB$ 給 $W_C$。這項核算驗證舊例被阻擋，一般性由 `directed_iff` 保證，亦不據此宣稱該分配適用於別條走訪。

#### 任意計量原點與展開接縫

`edge_origin` 給出可展開的非嚴格接縫 $c$，`source_chord_at` 允許任意滿足此條件的 $c$。修訂稿第 267 行保留舊編號，把計量原點 $o$ 與展開接縫分開。此處有三層證明。

- `Triangle/Origin.lean` 的 `split_origin` 可取 $v$ 為已分給頂點 $x$ 的可積向量。選互斥可測集 $E,A$ 分別表示該塊內早於原點的來源及位於該角的來源，在 $A$ 上用可測 $f(w)\in[0,1]$ 及 $1-f(w)$ 分割。兩份均可積且其積分 $L+R=W_x$。不同同角來源可用不同份額。通常用角度小於及等於指定值的逆像，接縫原子則依它已分配的端點排在首或尾。定理容許任意這類可測分割，應用時須按實際次序指定集合與比例。
- 令展開邊界為 $p,[x],s$，$o=G(p)+L$。`split_rebase` 對 $s=a+b$ 中的前段給 $R+G(a)=G(p,[x],a)-o$，對 $p=a+b$ 中的前段給跨界式 $R+G(s)+G(a)=G(a)-o$，並證 $R+G(s)+G(p)+L=0$。因此從頂點塊內起算到每個原真頂點分界，重新合計均只減同一偏移。這裡 $+$ 表示清單串接時，$a$ 為所取前段。
- `rebase_chord` 消去兩端共同偏移。`Calibration/OrderedCuts.lean` 的 `partialProfile_same`、`partialProfile_forward`、`circular_force_complement`、`coincident_cut_complement` 分別處理同角、前向、跨界及重合。結論允許在固定標號下任選計量原點。若把頂點法向錐內方向直接拿來當 `source_chord_at` 的展開接縫，仍不滿足 `hc`。

### C6.1　離散標記與連續包絡

| 對照項 | 判定與證據 |
|---|---|
| 原稿 302–316，教學第 12 頁。真前綴與固定編號 | **已補組合證明。** `Triangle/MarkProjection.lean` 的 `whole_block_prefix`、`whole_block_prefix_perm` 處理整塊歸屬。`Triangle/FixedMask.lean` 的 `TraceBlock.fixed_mask` 在 `b.flatMap word = List.range k` 下計算同一編號的尾塊或補塊。`Triangle/GapEnvelope.lean` 的 `code_balance`、`TraceBlock.prefix_key` 把已訪碼的規範值接到 $2^{\max(i,j)}-2^{\min(i,j)}$ 的規範值，亦處理接縫兩份端點。沒有旋轉位元編號。|
| 原稿 314–316、335–339。實際涵蓋 | **充分性成立。** `Forest.fixed_envelope` 先選同一嚴格角序邊界，再對任何合格標號及各隙集合 `box`，要求每個 `Located` 的輪廓值都落入對應集合，並檢查全部符合規範碼的 $0\le i\le j\le k$ 和所有獨立的 $x\in\mathrm{box}(i),y\in\mathrm{box}(j)$。證明將構造出的兩端逐一送入集合，反序時用 `norm_sub_rev`。$i=j$ 時仍需控制集合直徑，空、全碼與 $k=0$ 均未排除。真前綴屬於必檢隙對是證明結論。實例仍須證標號、槽位、集合包含及全窗數值界。若聲稱外包涵蓋整個連續窗內一切位置，須另給該較強包含證明，定理只要求合法真切點。|
| 原稿 318–325。刪零、合隙與端隙 | **通用規則成立。** `Calibration/GapCuts.lean` 的 `cutRank`、`filter_gapSlice`、`cut_force_filter`、`gap_force_filter` 保持原切點與非零跳之和，`Calibration/CutEnvelope.lean` 的 `merged_envelope` 按粗隙號的逆像取聯集。跨接縫要讓兩端細隙落入同一粗隙並保留原零跳點。只能在有整隙為零的證據時把它存為單點零，單一原點值為零不足以推出。|
| 原稿 327–336。部分原子與同角來源 | **符合。** 同一分配作用於所有前綴，`common_atom_fraction` 處理共同比例，`same_ray_share` 將同向非負分量的可達值包入總弦。`Calibration/Independent.lean` 的 `independent_hull`、`independent_pair_bound` 對獨立份額使用全部子集和角點及兩側全部角點對。合併同向力不保證保留細標記次序，若用細遮罩仍須保留相應槽位。|

### C6.2　線段、凸包及圓弧

- `Calibration/Cuts.lean` 的 `segment_difference_le` 對兩個獨立比例作兩次凸插值，四個端點對全部使用。`Triangle/Sagitta.lean` 的 `hull_distance` 用兩次閉球凸性，對任意兩集合都成立。`Triangle/Origin.lean` 的 `envelope_difference` 已直接以 mathlib 的 `convexHull_sub` 給出 $\operatorname{conv}(Y)-\operatorname{conv}(X)=\operatorname{conv}(Y-X)$。
- `Calibration/ArcIntegral.lean` 的 `angular_integral` 給 $c(\sin\beta-\sin\alpha,\cos\alpha-\cos\beta)$，即 $cJ(n(\alpha)-n(\beta))$，兩端相同為零。`Triangle/PlacedArc.lean` 的 `placed_sagitta_max` 合併逐點上界與中點達界，取 $a=h/2$、$r=\lVert v\rVert$。`Calibration/Angles.lean` 的 `radius_sagitta_le` 給 $r(1-\cos(h/2))\le rh^2/8$。允許零半徑及零角寬，最大距離的弦段論證要求 $0\le h\le\pi$。
- `placed_two_arc_bound` 對兩獨立弧點給出四端點最大距離加 $(r_Xh_X^2+r_Yh_Y^2)/8$。兩半徑至多一且兩角寬至多 $1/8$ 時，餘量至多 $1/256$，與教學第 13 頁的 $255/256$ 門檻一致。

**審稿判定**　未發現把共同存在量詞移入逐前綴檢驗，亦未發現前次錯側分界仍可通過。重定原點與固定標號的涵蓋已有可組合的證明。拆分原子轉為整份 `AtomicAt`，以及具體分支的槽位與連續窗覆蓋，應依上述範圍使用。
