# C1–C8 命題、假設與依賴

- `reviewed` 表示已對照該段的數學陳述、量詞及下述等價證法。驗收器核對每組引用的定理是否存在、是否列入逐項公理檢查，並遍歷所有本地定理。自然語言原稿的解讀由本文件說明，Lean 的信任範圍止於已寫下的型別。
- 原稿的 R 在一般模型是二倍面積。三個力源依 CA、AB、BC 排列，與按對頂點編號的版本只差排列。角度循環起算點可以改變。所有曲線的保證都針對同一固定手性。
- 參考稿《Atlas》第 3 節令底邊為 1，另把路線除以高。一般三角形稿以底邊 d、高 h 換算。原尺度的二倍面積為 dh，法向除以 d，路線除以 h，三支撐和因此除以 dh，門檻為 1。相似換算用 `similar_R`、`similar_normals`、`similar_m`、`scale_score`。沒有引用兩份參考稿的路形分類或候選表。





### C1、直角特化及式 (3.1)–(3.5)

先將三個非共線點重排成正向，保持頂點集合及行列式絕對值。由邊向量旋轉得到有長度的外法向，從半平面交求開內部。單位複數與保向正交矩陣雙向對應。點集是非空緊集，支撐值取到，嚴格容納用三個同值鬆弛量消元，所以逃逸包含等號。直接由原定義取得固定森林和固定路線兩種表述。

直角族限制在 0 < z ≤ 1/2，兩股為 √(1−z)、√z。固定森林時，旋轉改用逆旋轉。舊稿兩個順時針算子藉同步共軛取得。只鏡射路線並未被許可。以 E 計實長時斜邊為 H 的森林長度乘 H。特化取下確界、精確候選縮放和比較，普通入口沒有反向匯入特化。

### C2 及式 (3.6)–(3.7)

曲線為閉單位區間上的連續映射，長度用有限單調分割的變差上確界。弧長函數保序且連續，同長度時刻的距離為零。弧長重參數化對零長也成立。平移中點並規範尺度後，以緊性取到 D，以正得分的線段證 D > 0，得 E = R/D 與實現。

森林變動的估計用三個加權法向差的範數和之半。任意最優者序列先除以各自最短長度，再取一致收斂子列，極限乘回目標 E 仍最優。接合保證最優值連續，不推出形狀或不同根盒內的根唯一。直角族另對同一法向證角差估計。零角顯式變成最小寬度，條帶最短長度 ζ 取到，ζ = 1/D₀，比值極限及 O(z) 餘項見定理表。依交接範圍不辨識具體條帶曲線。

### C3、C4、C4.1

`first_extreme_traversal` 先按首次抵達捷徑化。舊歸約使用末次出現子列，兩條路徑都保留凸包且不增長。選定首次子列後，從有限排列取最短開放路徑。交叉反轉與凸位置異側弦內交排除後綴首邊為對角線，導出循環兩端刪除。固定首點後將其餘 k−1 點送入去重的遞迴，末點只取一次，k ≥ 2 時有 2^(k−2) 個未篩選字。舊枚舉輔助引理可重複末步，計數專用 `distinctEndOrders`。

交錯支撐的存在只用正寬及方向圓連通性。左右鏈的時序另用兩端刪除，四點投影分別取 F,P,M,T 和 F,M,P,T。反向路線保長，所選支撐面的兩端可據走訪時間命名。法向角序由各頂點的嚴格代表推出，弱接觸以任意小角度擾動證序，做功和分配始終在原始方向上。對指定邊界切分，兩側最後及第一個嚴格代表給出跨界邊，角度落在兩個見證的閉窗，同法向異端沿共同邊可用零窗，反向繞行要展成整圈。`adjacent_normal_cone` 給閉窗充要條件，`horizontal_chains` 給左右鏈與時間界。若兩見證在同頂點，用短槽引理。

同角標記先依邊端，再依端點內的既定次序展開。接縫的兩份位置分開，重複份額各有標籤。支撐邊內點可分給兩端，保持做功，但尾力仍須重驗。投影相容才可交織，固定端點已有逆序時沒有單調擴張。`initial_scan` 同時給出第一塊兩種取向，共同掃描先於新標記選定，無標記頂點也有空塊。只在整個真頂點塊完成後讀真前綴。退化凸包另以最長邊 d_T、點與線段公式處理，長 d 的線段得 R d/d_T。

### C5、C5.1 及式 (3.8)

方向測度為有限非負測度，集中在單位圓。每個旋轉的三個支撐值相加，總方向質量只算一次。有限原子和一般測度分別給出做功，有限首次獲勝集合可測。`circle_measures` 和 `extend_circle` 在圓上與複平面表示間轉換。`split_atom` 還原三個邊緣分配。`profile_identity` 匯出功的等號。每個方向及邊的分配非負、和為一、只給真支撐點。分部求和後已訪和與未訪和互為相反數，零長虛擬段的做功為零。

量詞是每一條正面積最短走訪存在一組分配，同時對全部真前綴成立。證書組用交集遞推。合併歷史需要保留可行集合及未來轉移。位元編碼以整數冪和定義，固定字長的編碼單射。規範化只辨認補集，使用相同力範數須有平衡。

### C6、C6.1、C6.2

三組方向在旋轉測度乘三個邊標籤的計數測度上積分。用角度映射的逆像表示推前力，保留來源以處理同角多份。內弧計全力，邊界與接縫只計已分配給相應端點的份額。`source_chord_at` 在指定合法原點處構造兩個切口，`source_chord` 也給出原點存在。其線性恆等式允許帶符號分解，`ProfileCertificate` 額外要求非負性和可測性。兩者的用途不同。

`Separates` 在同一展開中核對整個前後塊的支撐方向。`directed_iff` 對同一合法分配證明真尾力界與有向切口界等價。`split_origin` 和 `split_rebase` 允許從頂點塊內及部分原子處重定原點。`TraceBlock` 將兩切口約束在同一次旋轉。`fixed_envelope` 先給出依指定接縫排序的邊界，再量化標記和外包。固定編號以 0 起算，兩空隙間的欄位值為 2^j−2^i 或其補集，週期首尾同一點可能以第 0 及第 k 個空隙表示空尾段。全遮罩和空遮罩的規範值同為零。這不表示整個端空隙的力等於零。刪除零跳後，粗空隙仍要取所有細空隙值域的聯集。連續包絡核對全部切點對，包括同一空隙的兩個不同位置。取較大集合時仍須證明涵蓋性。

單個原子採共同份額，同向非負部分可合併，任意獨立份額由所有子集角點的凸包控制。圓弧積分以兩座標表示，等於 cJ(n₀−n)。寬度不超過 π 時，弧弦最大距離與二次餘量對半徑零、窗寬零仍成立。兩弧各加一次餘量。

### C6.3、C6.4 及式 (3.9)

用 `angular_grid` 同時切開三組支撐事件，單點窗可有並列，非單點窗各源有唯一固定支撐，免去假定事件全為單根。格的代表保留真支撐，零質量格可刪，分配為格上平均。角差控制弦距，全部頂點誤差範數和以及每個子集誤差均至多為周長乘總質量乘網格誤差。有限保護集不與其他格混合，原分配保持。若有無窮多個正原子，只能在每個有限近似中保護有限部分，其餘總質量可任意小。圓窗跨端點的誤差使用共同的保護集及窗寬，單獨控制方向移動量與跨界質量。有限近似的共同縮放因子為 1/(1+誤差)，極限傳遞的是下界，無須假設有限證書達界。

離散取等在 C > 0 且位移非零時給出同向飽和，零步與零界不除法。連續版本用 `timeLoad` 把原來源推成時間向量測度，`joint_work` 證明平衡、變差界及功的等號，以可測支撐時刻或條件機率核表示並列分配。由弧長參數化、絕對連續、幾乎處處單位速度與 Fubini 得開尾做功公式。時間原子至多可數，不影響弧長積分。支撐和與尾力同時取等時可算候選長度，全角可行性另驗。

### C7、C8 及式 (3.10)–(3.11)

多邊形有有限切換事件。`finite_windows` 給出覆蓋全週期的閉窗和支撐見證，短角窗可用正弦插值。`arc_support_cases` 在未命中徑向時化為兩端最大值。混合線弧另採等價的有限事件證法，在完整週期的每一角，真支撐和必等於有限個常數加一次三角式之一。用最左最小點及連續性將檢查化為兩端、不同式交點和非恆定駐點，處理恆定窗與並列。事件上要算真支撐值。多參數根盒把正對角權重移入座標，以導數行和及中心殘差控制自映射。已有自映射及收縮時可直接套 `RootBox`，無須中心殘差。根的識別另需共同收縮，僅盒子相交不足。

內接節點可非等距或重複。`timed` 按原時間節點插值，已證連續、一致逼近、精確長度及凸包 Hausdorff 控制。節點版本已足以把齊次界傳遞到任意連續可求長路線。低維折線用消失補段。只有逃逸折線界時，正分母先縮放，零分母另處理。內接折線無須逃逸。未加入單純、有限段或可微等限制。

### A–E 的適用邊界

逃逸判準、最優值及存在性對任意非退化森林有效。上界需要候選得分為正，下界需要共同校準。兩界相遇即給最優者及對全體競爭者的比較。這些條件定理沒有為每個三角形構造達界校準，也沒有求特定參數的最短路形。


## 分章定理

共 18 組、298 個相異定理。開啟檔案後可依短名搜尋，完整名稱見 [coverage.json](coverage.json)。另見[逐項處置與獨立複審](REVISION.md)。

### C1　(3.1)–(3.5)

TeX 39–79，教學稿第 1–2 頁。

- [`orient`](Bellman/Triangle/Basic.lean)、[`sides`](Bellman/Triangle/Basic.lean)、[`balance`](Bellman/Triangle/Basic.lean)、[`normal_span`](Bellman/Triangle/Sharp.lean)、[`sum_normals`](Bellman/Triangle/Diameter.lean)、[`inside`](Bellman/Triangle/Basic.lean)
- [`closed`](Bellman/Triangle/Basic.lean)、[`matrix_poses`](Bellman/Triangle/Diameter.lean)、[`moving`](Bellman/Triangle/Escape.lean)、[`support_attained`](Bellman/SO2/Model.lean)、[`support_cont`](Bellman/Triangle/Escape.lean)、[`hull`](Bellman/Triangle/Escape.lean)
- [`solve`](Bellman/Triangle/Basic.lean)、[`eliminate`](Bellman/Triangle/Basic.lean)、[`criterion`](Bellman/Triangle/Escape.lean)、[`escape_curve`](Bellman/Triangle/Escape.lean)、[`similar_E`](Bellman/Triangle/ForestSimilarity.lean)、[`compact_plane_hull`](Bellman/Analysis/CompactHull.lean)
- [`balanced_span_iff`](Bellman/Analysis/CompactHull.lean)、[`placement_interior`](Bellman/Analysis/StrictPartitions.lean)

### C2　(3.6)–(3.7)

TeX 80–130，教學稿第 3–4 頁。

- [`continuous_initial`](Bellman/Analysis/Variation.lean)、[`initial_variation_add`](Bellman/Analysis/Reparam.lean)、[`lsc_length`](Bellman/Analysis/Variation.lean)、[`arc_parameter`](Bellman/Analysis/ArcParameter.lean)、[`compact_normalized`](Bellman/Analysis/Compact.lean)、[`maximum`](Bellman/Triangle/Maximum.lean)
- [`existence`](Bellman/Triangle/Existence.lean)、[`continuous_D`](Bellman/Triangle/Maximum.lean)、[`continuous_E`](Bellman/Triangle/Existence.lean)、[`optimal_subsequence`](Bellman/Triangle/OptimalLimit.lean)、[`glue`](Bellman/Triangle/Existence.lean)、[`strip`](Bellman/Specialization/Width.lean)
- [`angle_cost_bound`](Bellman/Specialization/UniformCost.lean)、[`angleScore_lipschitz`](Bellman/Specialization/ClosedAngle.lean)、[`strip_limit`](Bellman/Specialization/Limit.lean)、[`limit`](Bellman/Specialization/Limit.lean)、[`asymptotic`](Bellman/Specialization/Limit.lean)、[`circle_lower_bound`](Bellman/Analysis/CircleBound.lean)
- [`circle_score`](Bellman/Analysis/CircleBound.lean)、[`unitCircumference_length`](Bellman/Analysis/CircleBound.lean)、[`unitCircumference_support`](Bellman/Analysis/CircleBound.lean)、[`matched_phi`](Bellman/Analysis/MatchedNormals.lean)、[`matched_score`](Bellman/Analysis/MatchedNormals.lean)、[`matched_stability`](Bellman/Analysis/MatchedNormals.lean)
- [`any_maximizer_limit`](Bellman/Analysis/OrderedOptimal.lean)、[`continuous_discrepancy`](Bellman/Analysis/OrderedOptimal.lean)、[`glue_endpoint`](Bellman/Analysis/OrderedOptimal.lean)、[`ordered_normalization`](Bellman/Analysis/OrderedOptimal.lean)、[`ordered_optimal_subsequence`](Bellman/Analysis/OrderedOptimal.lean)、[`orient_continuous_family`](Bellman/Analysis/OrderedOptimal.lean)
- [`rescale_maximizer`](Bellman/Analysis/OrderedOptimal.lean)、[`tendsto_E_of_discrepancy`](Bellman/Analysis/OrderedOptimal.lean)、[`length_strict_partitions`](Bellman/Analysis/StrictPartitions.lean)、[`reverse_curve`](Bellman/Analysis/StrictPartitions.lean)、[`matrix_placements`](Bellman/Analysis/StrictPartitions.lean)、[`scale_to_threshold_one`](Bellman/Analysis/StrictPartitions.lean)
- [`angle_cost_chord`](Bellman/Specialization/AngleChord.lean)、[`angle_cost_sine`](Bellman/Specialization/AngleChord.lean)、[`angle_parameters`](Bellman/Specialization/AngleChord.lean)、[`chord_identity`](Bellman/Specialization/AngleChord.lean)、[`angleScore_sine`](Bellman/Specialization/ThinConstants.lean)、[`angle_circle_bound`](Bellman/Specialization/ThinConstants.lean)
- [`arcsin_sqrt_asymptotic`](Bellman/Specialization/ThinConstants.lean)、[`arcsin_sqrt_bound`](Bellman/Specialization/ThinConstants.lean)、[`closed_angle_maximum`](Bellman/Specialization/ThinConstants.lean)、[`closed_angle_minimum`](Bellman/Specialization/ThinConstants.lean)、[`closed_score_sine`](Bellman/Specialization/ThinConstants.lean)、[`closed_strip_limit`](Bellman/Specialization/ThinConstants.lean)
- [`oldScore_zero`](Bellman/Specialization/ThinConstants.lean)、[`reciprocal_bound`](Bellman/Specialization/ThinConstants.lean)、[`threshold_asymptotic`](Bellman/Specialization/ThinConstants.lean)、[`threshold_error`](Bellman/Specialization/ThinConstants.lean)、[`value_continuousOn`](Bellman/Specialization/ThinConstants.lean)、[`width_circle_bound`](Bellman/Specialization/ThinConstants.lean)

### C3　有限凸包與兩端刪除

TeX 131–150，教學稿第 5 頁。

- [`shortest_boundary_route`](Bellman/Geometry/Traversal.lean)、[`shortest_extreme_remainder_one_side`](Bellman/SO2/ExtremeChords.lean)、[`exists_cyclic_shortest_extreme_traversal`](Bellman/SO2/FiniteBoundary.lean)、[`cyclic_endRemoval_of_shortest`](Bellman/SO2/GeometricBoundaryOrder.lean)、[`distinctEndOrders_length`](Bellman/Geometry/Counting.lean)、[`distinctEndOrders_nodup`](Bellman/Geometry/Counting.lean)
- [`distinctEndOrders_sound`](Bellman/Geometry/Counting.lean)、[`distinctEndOrders_complete`](Bellman/Geometry/Counting.lean)、[`disjoint_nonadjacent`](Bellman/Geometry/Bridges.lean)、[`alternating_interior_crossing`](Bellman/Geometry/FirstArrival.lean)、[`extreme_chord_hit`](Bellman/Geometry/FirstArrival.lean)、[`firstVisits_order`](Bellman/Geometry/FirstArrival.lean)
- [`firstVisits_sublist`](Bellman/Geometry/FirstArrival.lean)、[`first_extreme_traversal`](Bellman/Geometry/FirstArrival.lean)、[`mem_firstVisits`](Bellman/Geometry/FirstArrival.lean)

### C4　平行支撐與鏈序

TeX 151–168，教學稿第 6 頁。

- [`width_of_det`](Bellman/Geometry/Traversal.lean)、[`interleaved_of_width`](Bellman/Geometry/Traversal.lean)、[`chainLength_reverse`](Bellman/SO2/Crossing.lean)、[`chain_time_of_sublist`](Bellman/Geometry/ChainTimes.lean)、[`chain_time_left_of_sublist`](Bellman/Geometry/ChainTimes.lean)、[`witness_arc`](Bellman/Triangle/ClosedMarks.lean)
- [`supporting_face_segment`](Bellman/Geometry/Bridges.lean)、[`horizontal_chains`](Bellman/Geometry/HorizontalChains.lean)、[`top_successor`](Bellman/Geometry/HorizontalChains.lean)、[`adjacent_normal_cone`](Bellman/Geometry/NormalCone.lean)、[`lift_normal`](Bellman/Geometry/NormalCone.lean)、[`forward_face_arc`](Bellman/Geometry/OrderedTransition.lean)
- [`ordered_transition`](Bellman/Geometry/OrderedTransition.lean)、[`same_angle_transition`](Bellman/Geometry/OrderedTransition.lean)、[`rotated_length`](Bellman/Geometry/SupportFrame.lean)、[`support_frame`](Bellman/Geometry/SupportFrame.lean)、[`support_gap`](Bellman/Geometry/SupportFrame.lean)

### C4.1　標記塊與插入

TeX 180–212，教學稿第 7 頁。

- [`compact_face_force_split`](Bellman/Geometry/FaceSplit.lean)、[`coherent_closed_marks`](Bellman/Triangle/ClosedMarks.lean)、[`interleave`](Bellman/Geometry/Interleave.lean)、[`monotone_endpoint_choice`](Bellman/Triangle/MarkProjection.lean)、[`endpoint_choice_compatible`](Bellman/Triangle/MarkProjection.lean)、[`cyclic_whole_block_prefix`](Bellman/Triangle/MarkProjection.lean)
- [`expanded_time_sorted`](Bellman/Triangle/MarkProjection.lean)、[`weak_window_order`](Bellman/Triangle/AngularSplit.lean)、[`angular_split`](Bellman/Triangle/AngularSplit.lean)、[`adjacent_face`](Bellman/Triangle/AdjacentFace.lean)、[`open_cone`](Bellman/Triangle/AdjacentFace.lean)、[`same_vertex_slot`](Bellman/Triangle/ClosedMarks.lean)
- [`cut_at_vertex`](Bellman/Geometry/Bridges.lean)、[`insertion_barrier`](Bellman/Geometry/Bridges.lean)、[`two_table_scan`](Bellman/Geometry/Bridges.lean)、[`initial_scan`](Bellman/Geometry/InitialScan.lean)

### C4.2　退化凸包

TeX 169–179，教學稿第 6、17 頁。

- [`longest`](Bellman/Triangle/Diameter.lean)、[`dist_le`](Bellman/Triangle/Diameter.lean)、[`strict_dist`](Bellman/Triangle/Diameter.lean)、[`segment_score`](Bellman/Triangle/Diameter.lean)、[`point`](Bellman/Triangle/Diameter.lean)、[`degenerate_curve`](Bellman/Geometry/DegenerateCurve.lean)
- [`degenerate_hull`](Bellman/Geometry/DegenerateCurve.lean)

### C5　(3.8)

TeX 213–241，教學稿第 8–9 頁。

- [`balanced_work_le`](Bellman/SO2/Polygonal.lean)、[`edgeWork_eq`](Bellman/SO2/Polygonal.lean)、[`true_step_work`](Bellman/Analysis/ExactLength.lean)、[`finite_direction_bound`](Bellman/Calibration/Forces.lean)、[`atomic_integral`](Bellman/Calibration/AtomicIntegral.lean)、[`assigned_measure_bound`](Bellman/Calibration/Assignment.lean)
- [`certified_bound`](Bellman/Triangle/Certified.lean)、[`atomic_lower`](Bellman/Triangle/Atomic.lean)、[`split_atom`](Bellman/Calibration/SplitAtom.lean)、[`extend_circle`](Bellman/Triangle/CircleAllocation.lean)、[`circle_measures`](Bellman/Triangle/CircleAllocation.lean)、[`measurable_retract`](Bellman/Triangle/CircleAllocation.lean)
- [`assigned_tail_work`](Bellman/Triangle/DiscreteWork.lean)、[`finite_tail_work`](Bellman/Triangle/DiscreteWork.lean)、[`sharp_strict_step`](Bellman/Triangle/DiscreteWork.lean)、[`virtual_discrete_sharp`](Bellman/Triangle/DiscreteWork.lean)、[`profile_identity`](Bellman/Triangle/ProfileWork.lean)

### C5.1　共同權重

TeX 242–260，教學稿第 10 頁。

- [`measurableSet_firstWin`](Bellman/Calibration/Contacts.lean)、[`exists_unique_firstWin`](Bellman/Calibration/Contacts.lean)、[`surviving_nonempty_iff`](Bellman/Calibration/Cuts.lean)、[`mem_feasibleFrom_iff`](Bellman/Calibration/WeightStates.lean)、[`feasible_merge`](Bellman/Calibration/WeightStates.lean)、[`canonicalBits_eq`](Bellman/Calibration/MaskCode.lean)
- [`canonicalBits_zero`](Bellman/Calibration/MaskCode.lean)、[`canonicalBits_force`](Bellman/Calibration/MaskCode.lean)、[`maskTest_complement`](Bellman/Calibration/WeightStates.lean)

### C6　連續輪廓

TeX 261–275，教學稿第 11 頁。

- [`measurable_lifted_ray`](Bellman/Triangle/Pushforward.lean)、[`profile_load`](Bellman/Triangle/Pushforward.lean)、[`profile_split`](Bellman/Triangle/Profile.lean)、[`angular_tail`](Bellman/Triangle/ProfileChord.lean)、[`source_chord`](Bellman/Triangle/SourceChord.lean)、[`source_chord_at`](Bellman/Triangle/SourceChord.lean)
- [`profile_work`](Bellman/Triangle/ProfileWork.lean)、[`profile_bound`](Bellman/Triangle/ProfileCertificate.lean)、[`profile_lower`](Bellman/Triangle/ProfileCertificate.lean)、[`directed_iff`](Bellman/Triangle/Directed.lean)、[`value`](Bellman/Triangle/Directed.lean)、[`total`](Bellman/Triangle/Directed.lean)
- [`rebase_chord`](Bellman/Triangle/Directed.lean)、[`separated_integral`](Bellman/Triangle/Profile.lean)、[`source_geometry`](Bellman/Triangle/SourceChord.lean)、[`split_origin`](Bellman/Triangle/Origin.lean)、[`split_rebase`](Bellman/Triangle/Origin.lean)

### C6.1　切口、遮罩、份額

TeX 300–340，教學稿第 12 頁。

- [`fixed_mask`](Bellman/Triangle/FixedMask.lean)、[`gap_mask`](Bellman/Calibration/GapCuts.lean)、[`gap_mask_complement`](Bellman/Calibration/GapCuts.lean)、[`cutValue_erase`](Bellman/Calibration/CutEnvelope.lean)、[`merged_envelope`](Bellman/Calibration/CutEnvelope.lean)、[`envelope_chord`](Bellman/Calibration/CutEnvelope.lean)
- [`same_ray_share`](Bellman/Calibration/CutEnvelope.lean)、[`common_atom_fraction`](Bellman/Calibration/OrderedCuts.lean)、[`independent_pair_bound`](Bellman/Calibration/Independent.lean)、[`circular_force_complement`](Bellman/Calibration/OrderedCuts.lean)、[`fixed_envelope`](Bellman/Triangle/GapEnvelope.lean)、[`prefix_key`](Bellman/Triangle/GapEnvelope.lean)
- [`code_balance`](Bellman/Triangle/GapEnvelope.lean)、[`maskKey_complement`](Bellman/Triangle/GapEnvelope.lean)、[`angular_tail_fixed`](Bellman/Triangle/ProfileChord.lean)、[`source_chord_fixed`](Bellman/Triangle/SourceChord.lean)

### C6.2　弧弦界

TeX 276–280、323–334，教學稿第 13 頁。

- [`angular_integral`](Bellman/Calibration/ArcIntegral.lean)、[`hull_distance`](Bellman/Triangle/Sagitta.lean)、[`placed_sagitta_max`](Bellman/Triangle/PlacedArc.lean)、[`placed_two_arc_bound`](Bellman/Triangle/PlacedArc.lean)、[`envelope_difference`](Bellman/Triangle/Origin.lean)

### C6.3　有限方向極限

TeX 281–289，教學稿第 14 頁。

- [`grid_mass`](Bellman/Triangle/Grid.lean)、[`mesh_total`](Bellman/Triangle/MeshTotal.lean)、[`mesh_prefix`](Bellman/Triangle/Mesh.lean)、[`exists_protected_finite_witness`](Bellman/Triangle/ProtectedCertificate.lean)、[`protected_atom_average`](Bellman/Triangle/ProtectedFinite.lean)、[`finite_atomic_tail`](Bellman/Triangle/AtomTail.lean)
- [`protected_windows`](Bellman/Triangle/WindowTail.lean)、[`uniform_circle_cuts`](Bellman/Triangle/CircleCuts.lean)、[`finite_limit`](Bellman/Triangle/GridLimit.lean)、[`grid_limit_lower`](Bellman/Triangle/GridLimit.lean)、[`connected`](Bellman/Triangle/AngularGrid.lean)、[`between`](Bellman/Triangle/AngularGrid.lean)
- [`cut`](Bellman/Triangle/AngularGrid.lean)、[`symm`](Bellman/Triangle/AngularGrid.lean)、[`window_preserves`](Bellman/Triangle/AngularGrid.lean)、[`window_width`](Bellman/Triangle/AngularGrid.lean)、[`angular_grid`](Bellman/Triangle/AngularRepresentatives.lean)、[`window_contacts`](Bellman/Triangle/AngularRepresentatives.lean)
- [`window_representatives`](Bellman/Triangle/AngularRepresentatives.lean)、[`contacts`](Bellman/Triangle/ArcWindow.lean)、[`unique_support`](Bellman/Triangle/ArcWindow.lean)、[`angleDistance_rotate`](Bellman/Triangle/ArcWindow.lean)、[`arc_sign`](Bellman/Triangle/ArcWindow.lean)、[`moving_arc_windows`](Bellman/Triangle/ArcWindow.lean)
- [`all_atoms_grid`](Bellman/Triangle/AtomicMesh.lean)、[`finite_protection`](Bellman/Triangle/AtomicMesh.lean)、[`no_finite_support_all_atoms`](Bellman/Triangle/AtomicMesh.lean)、[`crossing_cell`](Bellman/Triangle/CutApprox.lean)、[`moving_circle_cuts`](Bellman/Triangle/CutApprox.lean)、[`splitCut_error`](Bellman/Triangle/CutApprox.lean)
- [`two_splitCut_error`](Bellman/Triangle/CutApprox.lean)

### C6.4　(3.9)

TeX 290–299，教學稿第 14 頁。

- [`discrete_sharp`](Bellman/Calibration/DiscreteSharp.lean)、[`arc_absolute_continuity`](Bellman/Analysis/Absolute.lean)、[`arc_speed`](Bellman/Triangle/ArcWork.lean)、[`arc_work`](Bellman/Triangle/ArcWork.lean)、[`tail_endpoints`](Bellman/Triangle/FirstContact.lean)、[`first_contact`](Bellman/Triangle/FirstContact.lean)
- [`source_law`](Bellman/Triangle/JointLaw.lean)、[`contact_length`](Bellman/Triangle/ContactLength.lean)、[`joint_equality`](Bellman/Triangle/JointEquality.lean)、[`contactPlan_equality`](Bellman/Triangle/ContactPlan.lean)、[`arc_candidate_upper`](Bellman/Triangle/ArcCandidate.lean)、[`joint_work_length`](Bellman/Triangle/ArcCandidate.lean)
- [`timeLoad_integrable`](Bellman/Triangle/ArcCandidate.lean)、[`joint_work`](Bellman/Triangle/TimeMeasure.lean)、[`source_time_data`](Bellman/Triangle/TimeMeasure.lean)、[`timeLoad_apply`](Bellman/Triangle/TimeMeasure.lean)、[`timeLoad_balance`](Bellman/Triangle/TimeMeasure.lean)、[`timeLoad_tail`](Bellman/Triangle/TimeMeasure.lean)
- [`timeLoad_tails_ae`](Bellman/Triangle/TimeMeasure.lean)、[`timeLoad_variation`](Bellman/Triangle/TimeMeasure.lean)

### C7　(3.10)

TeX 341–351，教學稿第 15 頁。

- [`finite_check`](Bellman/Certification/Finite.lean)、[`interpolate`](Bellman/Certification/Angular.lean)、[`weights`](Bellman/Certification/Angular.lean)、[`angular_escape`](Bellman/Certification/Angular.lean)、[`arc_support`](Bellman/Certification/Phases.lean)、[`finite_phase_check`](Bellman/Certification/Stationary.lean)
- [`finite_sinusoid_ties`](Bellman/Certification/Stationary.lean)、[`mixed_escape`](Bellman/Certification/MixedEscape.lean)、[`arc_endpoints`](Bellman/Certification/ArcCases.lean)、[`arc_support_cases`](Bellman/Certification/ArcCases.lean)、[`weights_sum`](Bellman/Certification/ArcCases.lean)、[`finite_windows`](Bellman/Certification/FiniteWindows.lean)
- [`window_closed_support`](Bellman/Certification/FiniteWindows.lean)

### C7.root　參數根盒

TeX 352–358，教學稿第 16 頁。

- [`weighted_existsUnique`](Bellman/Certification/WeightedBox.lean)、[`weighted_eq_of_roots`](Bellman/Certification/WeightedBox.lean)、[`common_contraction`](Bellman/Certification/Angular.lean)、[`cover_roots`](Bellman/Certification/Angular.lean)、[`glue`](Bellman/Triangle/Existence.lean)

### C8　(3.11)

TeX 359–384，教學稿第 17 頁。

- [`polygon_length`](Bellman/Analysis/ExactLength.lean)、[`interpolant_length_le`](Bellman/Analysis/Polygon.lean)、[`interpolant_near`](Bellman/Analysis/Polygon.lean)、[`interpolant_hausdorff`](Bellman/Analysis/Polygon.lean)、[`inscribed_score_tendsto`](Bellman/Analysis/Inscribed.lean)、[`inflate`](Bellman/Triangle/Lower.lean)
- [`from_escaping_chains`](Bellman/Triangle/Global.lean)、[`all_curves`](Bellman/Triangle/Lower.lean)、[`compact_nearest`](Bellman/Analysis/CompactDistance.lean)、[`compact_perturbation`](Bellman/Analysis/CompactDistance.lean)、[`timed_score`](Bellman/Analysis/CompactDistance.lean)、[`fraction_bounds`](Bellman/Analysis/TimedPolygon.lean)
- [`fraction_mono`](Bellman/Analysis/TimedPolygon.lean)、[`timed_cell`](Bellman/Analysis/TimedPolygon.lean)、[`timed_continuous`](Bellman/Analysis/TimedPolygon.lean)、[`timed_finished`](Bellman/Analysis/TimedPolygon.lean)、[`timed_length`](Bellman/Analysis/TimedPolygon.lean)、[`timed_length_le`](Bellman/Analysis/TimedPolygon.lean)
- [`timed_node`](Bellman/Analysis/TimedPolygon.lean)、[`timed_partial`](Bellman/Analysis/TimedPolygon.lean)、[`timed_uniform`](Bellman/Analysis/TimedPolygon.lean)

### AE　統一結論 A–E

TeX 全篇及 383–399，教學稿第 1–17 頁。

- [`escape_curve`](Bellman/Triangle/Escape.lean)、[`existence`](Bellman/Triangle/Existence.lean)、[`upper`](Bellman/Triangle/Scale.lean)、[`dual`](Bellman/Triangle/Certified.lean)、[`global_optimality`](Bellman/Triangle/Certified.lean)、[`unified`](Bellman/Common.lean)

### Right　直角相容與換算

TeX 39–130，教學稿第 1–4 頁。

- [`normals`](Bellman/Specialization/RightTriangle.lean)、[`old_cost`](Bellman/Specialization/RightTriangle.lean)、[`rotate`](Bellman/Specialization/RightTriangle.lean)、[`compatible`](Bellman/Specialization/RightTriangle.lean)、[`passive_coordinates`](Bellman/Specialization/Transfer.lean)、[`score_transfer`](Bellman/Specialization/Transfer.lean)
- [`value_infimum`](Bellman/Specialization/Transfer.lean)、[`old_optimality`](Bellman/Specialization/Transfer.lean)、[`old_operators`](Bellman/Specialization/Coordinates.lean)、[`simultaneous_coordinates`](Bellman/Specialization/Coordinates.lean)、[`conjugate_length`](Bellman/Specialization/Coordinates.lean)、[`zero_cost`](Bellman/Specialization/UniformCost.lean)
- [`angle_cost_chord`](Bellman/Specialization/AngleChord.lean)、[`angle_cost_sine`](Bellman/Specialization/AngleChord.lean)、[`angle_parameters`](Bellman/Specialization/AngleChord.lean)、[`chord_identity`](Bellman/Specialization/AngleChord.lean)、[`angleScore_sine`](Bellman/Specialization/ThinConstants.lean)、[`angle_circle_bound`](Bellman/Specialization/ThinConstants.lean)
- [`arcsin_sqrt_asymptotic`](Bellman/Specialization/ThinConstants.lean)、[`arcsin_sqrt_bound`](Bellman/Specialization/ThinConstants.lean)、[`closed_angle_maximum`](Bellman/Specialization/ThinConstants.lean)、[`closed_angle_minimum`](Bellman/Specialization/ThinConstants.lean)、[`closed_score_sine`](Bellman/Specialization/ThinConstants.lean)、[`closed_strip_limit`](Bellman/Specialization/ThinConstants.lean)
- [`oldScore_zero`](Bellman/Specialization/ThinConstants.lean)、[`reciprocal_bound`](Bellman/Specialization/ThinConstants.lean)、[`threshold_asymptotic`](Bellman/Specialization/ThinConstants.lean)、[`threshold_error`](Bellman/Specialization/ThinConstants.lean)、[`value_continuousOn`](Bellman/Specialization/ThinConstants.lean)、[`width_circle_bound`](Bellman/Specialization/ThinConstants.lean)


## 依賴與逐項驗證

本次 Lean 稽核涵蓋 168 個專案模組與 1338 項定理宣告，含私有及自動產生項目。完整公理回執見 [axioms.log](receipts/axioms.log)。

### [Bellman.Analysis.Absolute](Bellman/Analysis/Absolute.lean)

直接匯入 Bellman.Triangle.OptimalLimit, Bellman.Triangle.ArcWork。

- PASS `Bellman.Analysis.arc_absolute_continuity`

### [Bellman.Analysis.ArcParameter](Bellman/Analysis/ArcParameter.lean)

直接匯入 Bellman.Analysis.Reparam, Bellman.Triangle.FirstContact。

- PASS `Bellman.Analysis.arc_parameter`

### [Bellman.Analysis.CircleBound](Bellman/Analysis/CircleBound.lean)

直接匯入 Bellman.Triangle.Existence, Mathlib.Analysis.SpecialFunctions.Complex.Arg。

- PASS `Bellman.General.Forest.circle_lower_bound`
- PASS `Bellman.General.Forest.circle_score`
- PASS `Bellman.General.unitCircumference._proof_1`
- PASS `Bellman.General.unitCircumference_length`
- PASS `Bellman.General.unitCircumference_support`

### [Bellman.Analysis.Compact](Bellman/Analysis/Compact.lean)

直接匯入 Bellman.SO2.Model, Mathlib.Topology.UniformSpace.Ascoli, Mathlib.Topology.MetricSpace.Equicontinuity。

- PASS `Bellman.Analysis.compact_normalized`
- PASS `Bellman.Analysis.compact_pointwise._proof_3`
- PASS `Bellman.Analysis.normalized._proof_1`
- PASS `Bellman.Analysis.normalized._proof_2`
- PASS `Bellman.Analysis.normalized_bounded`
- PASS `Bellman.Analysis.normalized_length`
- PASS `Bellman.Analysis.normalized_length._proof_3`
- PASS `Bellman.Analysis.normalized_length._proof_4`
- PASS `Bellman.Analysis.normalized_length._proof_5`
- PASS `Bellman.Analysis.normalized_zero`
- PASS `Bellman.SO2.length.eq_1`
- PASS `_private.Bellman.Analysis.Compact.0.Bellman.Analysis.closed_pointwise`
- PASS `_private.Bellman.Analysis.Compact.0.Bellman.Analysis.compact_pointwise`
- PASS `_private.Bellman.Analysis.Compact.0.Bellman.Analysis.equicont_normalized`
- PASS `_private.Bellman.Analysis.Compact.0.Bellman.Analysis.image_normalized`

### [Bellman.Analysis.CompactDistance](Bellman/Analysis/CompactDistance.lean)

直接匯入 Bellman.Analysis.TimedPolygon。

- PASS `Bellman.Analysis.compact_nearest`
- PASS `Bellman.Analysis.compact_perturbation`
- PASS `Bellman.Analysis.timed_score`

### [Bellman.Analysis.CompactHull](Bellman/Analysis/CompactHull.lean)

直接匯入 Mathlib.Data.Complex.FiniteDimensional, Bellman.Triangle.Basic, Mathlib.Analysis.Convex.Caratheodory, Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional, Mathlib.Analysis.Convex.Topology。

- PASS `Bellman.Analysis.compact_plane_hull`
- PASS `Bellman.General.balanced_span_iff`

### [Bellman.Analysis.ExactLength](Bellman/Analysis/ExactLength.lean)

直接匯入 Bellman.Analysis.Polygon, Bellman.SO2.Polygonal。

- PASS `Bellman.Analysis.polygon_length`
- PASS `Bellman.Calibration.RealSteps.eq_1`
- PASS `Bellman.Calibration.RealSteps.eq_2`
- PASS `Bellman.Calibration.RealSteps.eq_3`
- PASS `Bellman.Calibration.true_step_work`
- PASS `Bellman.Calibration.virtual_edge`
- PASS `_private.Bellman.Analysis.ExactLength.0.Bellman.Calibration.RealSteps.match_1.eq_1`
- PASS `_private.Bellman.Analysis.ExactLength.0.Bellman.Calibration.RealSteps.match_1.eq_2`
- PASS `_private.Bellman.Analysis.ExactLength.0.Bellman.Calibration.RealSteps.match_1.eq_3`

### [Bellman.Analysis.Inscribed](Bellman/Analysis/Inscribed.lean)

直接匯入 Bellman.Analysis.Polygon, Bellman.Triangle.Lower。

- PASS `Bellman.Analysis.inscribed.eq_1`
- PASS `Bellman.Analysis.inscribed_approx`
- PASS `Bellman.Analysis.inscribed_length_le`
- PASS `Bellman.Analysis.inscribed_score_tendsto`
- PASS `Bellman.Analysis.mem_inscribed`
- PASS `Bellman.Analysis.mem_inscribed._proof_1`
- PASS `Bellman.Analysis.mem_inscribed._proof_2`
- PASS `Bellman.Analysis.mem_inscribed._proof_3`
- PASS `Bellman.Analysis.partition_net`
- PASS `Bellman.Analysis.partition_net._proof_1`
- PASS `Bellman.Analysis.partition_net._proof_2`
- PASS `Bellman.Analysis.partition_net._proof_3`

### [Bellman.Analysis.MatchedNormals](Bellman/Analysis/MatchedNormals.lean)

直接匯入 Bellman.Triangle.Maximum, Bellman.Triangle.Certified, Mathlib.Tactic.FinCases。

- PASS `Bellman.General.Forest.matchedDiscrepancy._proof_1`
- PASS `Bellman.General.Forest.matchedDiscrepancy.eq_1`
- PASS `Bellman.General.Forest.matched_phi`
- PASS `Bellman.General.Forest.matched_phi._proof_2`
- PASS `Bellman.General.Forest.matched_score`
- PASS `Bellman.General.Forest.matched_stability`
- PASS `_private.Bellman.Analysis.MatchedNormals.0.Bellman.General.Forest.source_mul`

### [Bellman.Analysis.OrderedOptimal](Bellman/Analysis/OrderedOptimal.lean)

直接匯入 Bellman.Triangle.OptimalLimit, Mathlib.Topology.ContinuousMap.Algebra。

- PASS `Bellman.General.Forest.any_maximizer_limit`
- PASS `Bellman.General.Forest.continuous_discrepancy`
- PASS `Bellman.General.Forest.glue_endpoint`
- PASS `Bellman.General.Forest.ordered_normalization`
- PASS `Bellman.General.Forest.ordered_optimal_subsequence`
- PASS `Bellman.General.Forest.orient_continuous_family`
- PASS `Bellman.General.Forest.rescale_maximizer`
- PASS `Bellman.General.Forest.tendsto_E_of_discrepancy`
- PASS `Bellman.General.Forest.tendsto_E_of_discrepancy._proof_1`

### [Bellman.Analysis.Polygon](Bellman/Analysis/Polygon.lean)

直接匯入 Bellman.SO2.Model, Mathlib.Analysis.Convex.Hull, Mathlib.Analysis.Normed.Module.Convex, Mathlib.Topology.MetricSpace.HausdorffDistance。

- PASS `Bellman.Analysis.continuous_interpolant`
- PASS `Bellman.Analysis.continuous_polygon`
- PASS `Bellman.Analysis.gridNode._proof_1`
- PASS `Bellman.Analysis.hausdorff_hull_le`
- PASS `Bellman.Analysis.hull_near._proof_1`
- PASS `Bellman.Analysis.interpolant.eq_1`
- PASS `Bellman.Analysis.interpolant_hausdorff`
- PASS `Bellman.Analysis.interpolant_length_le`
- PASS `Bellman.Analysis.interpolant_mem_hull`
- PASS `Bellman.Analysis.interpolant_near`
- PASS `Bellman.Analysis.interpolant_node`
- PASS `Bellman.Analysis.polygon.eq_1`
- PASS `Bellman.Analysis.polygon_cell`
- PASS `Bellman.Analysis.polygon_cell_near`
- PASS `Bellman.Analysis.polygon_length_le`
- PASS `Bellman.Analysis.polygon_length_le._proof_2`
- PASS `Bellman.Analysis.polygon_node`
- PASS `Bellman.Analysis.polygon_node._proof_2`
- PASS `Bellman.Analysis.polygon_node._proof_3`
- PASS `Bellman.Analysis.polygon_node._proof_4`
- PASS `Bellman.Analysis.ramp_before._proof_1`
- PASS `Bellman.Analysis.ramp_sum._proof_2`
- PASS `Bellman.Analysis.ramp_sum._proof_3`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.cell_exists`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.cell_exists._proof_2`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.cell_exists._proof_3`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.gridNode_mono`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.hull_near`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.node_near`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.node_near._proof_2`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.polygon_dist_le`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.ramp.eq_1`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.ramp_after`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.ramp_at`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.ramp_before`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.ramp_bounds`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.ramp_mono`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.ramp_partition`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.ramp_sum`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.ramp_sum._proof_1`
- PASS `_private.Bellman.Analysis.Polygon.0.Bellman.Analysis.ramp_sum._proof_4`

### [Bellman.Analysis.Reparam](Bellman/Analysis/Reparam.lean)

直接匯入 Bellman.Analysis.Compact, Bellman.Analysis.Variation。

- PASS `Bellman.Analysis.initial.eq_1`
- PASS `Bellman.Analysis.initial_dist`
- PASS `Bellman.Analysis.initial_one`
- PASS `Bellman.Analysis.initial_one._proof_1`
- PASS `Bellman.Analysis.initial_one._proof_2`
- PASS `Bellman.Analysis.initial_variation_add`
- PASS `Bellman.Analysis.initial_zero`
- PASS `Bellman.Analysis.represent`
- PASS `_private.Bellman.Analysis.Reparam.0.Bellman.Analysis.initial_bounds`
- PASS `_private.Bellman.Analysis.Reparam.0.Bellman.Analysis.initial_finite`
- PASS `_private.Bellman.Analysis.Reparam.0.Bellman.Analysis.initial_surj`
- PASS `_private.Bellman.Analysis.Reparam.0.Bellman.Analysis.retrace.eq_1`
- PASS `_private.Bellman.Analysis.Reparam.0.Bellman.Analysis.retrace_at`
- PASS `_private.Bellman.Analysis.Reparam.0.Bellman.Analysis.retrace_dist`

### [Bellman.Analysis.StrictPartitions](Bellman/Analysis/StrictPartitions.lean)

直接匯入 Bellman.Triangle.Existence, Bellman.SO2.Rotations。

- PASS `Bellman.Analysis.length_strict_partitions`
- PASS `Bellman.Analysis.partitionSum.eq_1`
- PASS `Bellman.Analysis.reverse_curve`
- PASS `Bellman.General.Forest.matrix_placements`
- PASS `Bellman.General.Forest.placement_interior`
- PASS `Bellman.General.Forest.scale_to_threshold_one`
- PASS `_private.Bellman.Analysis.StrictPartitions.0.Bellman.Analysis.append_time`
- PASS `_private.Bellman.Analysis.StrictPartitions.0.Bellman.Analysis.append_time._proof_1`

### [Bellman.Analysis.TimedPolygon](Bellman/Analysis/TimedPolygon.lean)

直接匯入 Bellman.Analysis.Inscribed。

- PASS `Bellman.Analysis.fraction_bounds`
- PASS `Bellman.Analysis.fraction_mono`
- PASS `Bellman.Analysis.timed.eq_1`
- PASS `Bellman.Analysis.timed_cell`
- PASS `Bellman.Analysis.timed_continuous`
- PASS `Bellman.Analysis.timed_finished`
- PASS `Bellman.Analysis.timed_length`
- PASS `Bellman.Analysis.timed_length_le`
- PASS `Bellman.Analysis.timed_node`
- PASS `Bellman.Analysis.timed_partial`
- PASS `Bellman.Analysis.timed_uniform`
- PASS `Bellman.Analysis.timed_uniform._proof_1`
- PASS `Bellman.Analysis.timed_uniform._proof_2`

### [Bellman.Analysis.Variation](Bellman/Analysis/Variation.lean)

直接匯入 Mathlib.Topology.ContinuousMap.Compact, Bellman.SO2.Model, Mathlib.Topology.Semicontinuous。

- PASS `Bellman.Analysis.continuous_initial`
- PASS `Bellman.Analysis.initial_add`
- PASS `Bellman.Analysis.lsc_family`
- PASS `Bellman.Analysis.lsc_length`
- PASS `Bellman.Analysis.real_lsc`

### [Bellman.Calibration.Angles](Bellman/Calibration/Angles.lean)

直接匯入 Bellman.SO2.Model, Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds, Mathlib.Algebra.BigOperators.Intervals。

- PASS `Bellman.Calibration.binary_gap_mask`
- PASS `Bellman.Calibration.binary_prefix_sum`
- PASS `Bellman.Calibration.radius_sagitta_le`
- PASS `Bellman.Calibration.sagitta_le`

### [Bellman.Calibration.Approximation](Bellman/Calibration/Approximation.lean)

直接匯入 Bellman.Calibration.Measure。

- PASS `Bellman.Calibration.integral_error_le`
- PASS `Bellman.Calibration.rescale_prefix`
- PASS `Bellman.Calibration.rotated_source_error`
- PASS `Bellman.Calibration.subset_error_le`

### [Bellman.Calibration.ArcIntegral](Bellman/Calibration/ArcIntegral.lean)

直接匯入 Mathlib.Analysis.SpecialFunctions.Integrals。

- PASS `Bellman.Calibration.angular_integral`

### [Bellman.Calibration.Assignment](Bellman/Calibration/Assignment.lean)

直接匯入 Bellman.Calibration.Measure。

- PASS `Bellman.Calibration.assigned.eq_1`
- PASS `Bellman.Calibration.assigned_balance`
- PASS `Bellman.Calibration.assigned_balance._proof_1`
- PASS `Bellman.Calibration.assigned_integrable`
- PASS `Bellman.Calibration.assigned_measure_bound`
- PASS `Bellman.Calibration.assigned_work`
- PASS `_private.Bellman.Calibration.Assignment.0.Bellman.Calibration.dot_finset_left`

### [Bellman.Calibration.AtomicIntegral](Bellman/Calibration/AtomicIntegral.lean)

直接匯入 Bellman.Calibration.Measure。

- PASS `Bellman.Calibration.atomic_integral`

### [Bellman.Calibration.Contacts](Bellman/Calibration/Contacts.lean)

直接匯入 Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic, Mathlib.Algebra.Order.BigOperators.Group.Finset, Mathlib.Data.Fintype.Order。

- PASS `Bellman.Calibration.contactWeight.eq_1`
- PASS `Bellman.Calibration.contactWeight_sum`
- PASS `Bellman.Calibration.contactWeight_support`
- PASS `Bellman.Calibration.exists_unique_firstWin`
- PASS `Bellman.Calibration.firstWin.eq_1`
- PASS `Bellman.Calibration.measurableSet_firstWin`
- PASS `Bellman.Calibration.measurableSet_wins`
- PASS `Bellman.Calibration.measurable_contactWeight`
- PASS `Bellman.Calibration.wins.eq_1`

### [Bellman.Calibration.CutEnvelope](Bellman/Calibration/CutEnvelope.lean)

直接匯入 Bellman.Calibration.GapCuts, Bellman.Calibration.Independent。

- PASS `Bellman.Calibration.cutValue_erase`
- PASS `Bellman.Calibration.envelope_chord`
- PASS `Bellman.Calibration.merged_envelope`
- PASS `Bellman.Calibration.merged_envelope._proof_1`
- PASS `Bellman.Calibration.merged_envelope._proof_2`
- PASS `Bellman.Calibration.same_ray_share`
- PASS `Bellman.Calibration.same_ray_share._proof_1`

### [Bellman.Calibration.Cuts](Bellman/Calibration/Cuts.lean)

直接匯入 Bellman.SO2.Model。

- PASS `Bellman.Calibration.mem_surviving`
- PASS `Bellman.Calibration.mem_surviving._proof_1`
- PASS `Bellman.Calibration.mem_surviving._proof_2`
- PASS `Bellman.Calibration.mem_surviving._proof_3`
- PASS `Bellman.Calibration.norm_interpolation_le`
- PASS `Bellman.Calibration.segment_difference_le`
- PASS `Bellman.Calibration.sum_complement_eq_neg`
- PASS `Bellman.Calibration.surviving.eq_1`
- PASS `Bellman.Calibration.surviving.eq_2`
- PASS `Bellman.Calibration.surviving_nonempty_iff`
- PASS `_private.Bellman.Calibration.Cuts.0.Bellman.Calibration.surviving.match_1.eq_1`
- PASS `_private.Bellman.Calibration.Cuts.0.Bellman.Calibration.surviving.match_1.eq_2`

### [Bellman.Calibration.DiscreteSharp](Bellman/Calibration/DiscreteSharp.lean)

直接匯入 Bellman.Calibration.EqualityMeasure。

- PASS `Bellman.Calibration.discrete_sharp`
- PASS `Bellman.Calibration.scaled_step_equality`

### [Bellman.Calibration.Equality](Bellman/Calibration/Equality.lean)

直接匯入 Bellman.SO2.Model, Mathlib.Tactic.FieldSimp。

- PASS `Bellman.Calibration.sum_work_eq_iff`
- PASS `Bellman.Calibration.unit_force_equality`

### [Bellman.Calibration.EqualityMeasure](Bellman/Calibration/EqualityMeasure.lean)

直接匯入 Bellman.Calibration.Equality, Bellman.Calibration.Tail。

- PASS `Bellman.Calibration.calibration_equality_iff`

### [Bellman.Calibration.FTC](Bellman/Calibration/FTC.lean)

直接匯入 Bellman.Calibration.Velocity, Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus。

- PASS `Bellman.Calibration.lipschitz_displacement`
- PASS `Bellman.Calibration.slope_integral_tendsto`
- PASS `_private.Bellman.Calibration.FTC.0.Bellman.Calibration.primitive_deriv`
- PASS `_private.Bellman.Calibration.FTC.0.Bellman.Calibration.shifted_integral`

### [Bellman.Calibration.Forces](Bellman/Calibration/Forces.lean)

直接匯入 Bellman.Calibration.Assignment, Bellman.Calibration.Cuts, Bellman.Calibration.Angles, Bellman.Calibration.Contacts, Bellman.Calibration.ArcIntegral, Bellman.Calibration.Approximation, Bellman.Calibration.TailIntegrability, Bellman.Calibration.EqualityMeasure, Bellman.Calibration.Velocity。

- PASS `Bellman.Calibration.finite_direction_bound`
- PASS `Bellman.Calibration.finite_direction_bound._proof_1`
- PASS `Bellman.Calibration.finite_direction_bound._proof_2`

### [Bellman.Calibration.GapCuts](Bellman/Calibration/GapCuts.lean)

直接匯入 Bellman.Calibration.Cuts, Bellman.Calibration.Angles。

- PASS `Bellman.Calibration.block_gapSlice`
- PASS `Bellman.Calibration.cutRank.eq_1`
- PASS `Bellman.Calibration.cutRank_eq_of_empty_gap`
- PASS `Bellman.Calibration.cut_force_filter`
- PASS `Bellman.Calibration.filter_gapSlice`
- PASS `Bellman.Calibration.filtered_block_gapSlice`
- PASS `Bellman.Calibration.gapSlice.eq_1`
- PASS `Bellman.Calibration.gapSlice_range`
- PASS `Bellman.Calibration.gapSlice_range._proof_1`
- PASS `Bellman.Calibration.gapSlice_range_finset`
- PASS `Bellman.Calibration.gapSlice_range_finset._proof_1`
- PASS `Bellman.Calibration.gapSlice_range_finset._proof_2`
- PASS `Bellman.Calibration.gapSlice_range_finset._proof_3`
- PASS `Bellman.Calibration.gapSlice_range_finset._proof_4`
- PASS `Bellman.Calibration.gapSlice_range_finset._proof_5`
- PASS `Bellman.Calibration.gapSlice_range_finset._proof_6`
- PASS `Bellman.Calibration.gapSlice_split`
- PASS `Bellman.Calibration.gap_complement_force`
- PASS `Bellman.Calibration.gap_force`
- PASS `Bellman.Calibration.gap_force_complement`
- PASS `Bellman.Calibration.gap_force_filter`
- PASS `Bellman.Calibration.gap_mask`
- PASS `Bellman.Calibration.gap_mask_complement`
- PASS `Bellman.Calibration.merged_gap`
- PASS `Bellman.Calibration.take_filter_rank`

### [Bellman.Calibration.Independent](Bellman/Calibration/Independent.lean)

直接匯入 Bellman.Triangle.Sagitta。

- PASS `Bellman.Calibration.finite_corners`
- PASS `Bellman.Calibration.independent_hull`
- PASS `Bellman.Calibration.independent_pair_bound`

### [Bellman.Calibration.MaskCode](Bellman/Calibration/MaskCode.lean)

直接匯入 Bellman.Calibration.GapCuts, Bellman.Calibration.WeightStates。

- PASS `Bellman.Calibration.bits.eq_1`
- PASS `Bellman.Calibration.bits_inj`
- PASS `Bellman.Calibration.bits_inj._proof_1`
- PASS `Bellman.Calibration.bits_inj._proof_2`
- PASS `Bellman.Calibration.bits_inj._proof_3`
- PASS `Bellman.Calibration.bits_lt`
- PASS `Bellman.Calibration.canonicalBits.eq_1`
- PASS `Bellman.Calibration.canonicalBits_eq`
- PASS `Bellman.Calibration.canonicalBits_eq._proof_1`
- PASS `Bellman.Calibration.canonicalBits_force`
- PASS `Bellman.Calibration.canonicalBits_zero`

### [Bellman.Calibration.Measure](Bellman/Calibration/Measure.lean)

直接匯入 Bellman.SO2.FiniteSources, Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap。

- PASS `Bellman.Calibration.dot_integral_right`
- PASS `Bellman.Calibration.measure_force_bound`

### [Bellman.Calibration.OrderedCuts](Bellman/Calibration/OrderedCuts.lean)

直接匯入 Mathlib.MeasureTheory.Integral.Bochner.Set。

- PASS `Bellman.Calibration.atom_force`
- PASS `Bellman.Calibration.circular_force_complement`
- PASS `Bellman.Calibration.coincident_cut_complement`
- PASS `Bellman.Calibration.common_atom_fraction`
- PASS `Bellman.Calibration.independent_atom_bound`
- PASS `Bellman.Calibration.interval_force_split`
- PASS `Bellman.Calibration.partialProfile.eq_1`
- PASS `Bellman.Calibration.partialProfile_forward`
- PASS `Bellman.Calibration.partialProfile_forward._proof_1`
- PASS `Bellman.Calibration.partialProfile_forward._proof_2`
- PASS `Bellman.Calibration.partialProfile_forward._proof_3`
- PASS `Bellman.Calibration.partialProfile_forward._proof_4`
- PASS `Bellman.Calibration.partialProfile_one`
- PASS `Bellman.Calibration.partialProfile_same`
- PASS `Bellman.Calibration.partialProfile_zero`
- PASS `Bellman.Calibration.split_right._proof_1`
- PASS `Bellman.Calibration.split_right._proof_2`
- PASS `Bellman.Calibration.split_right._proof_3`
- PASS `Bellman.Calibration.split_right._proof_4`
- PASS `_private.Bellman.Calibration.OrderedCuts.0.Bellman.Calibration.split_right`

### [Bellman.Calibration.SplitAtom](Bellman/Calibration/SplitAtom.lean)

直接匯入 Bellman.Calibration.Assignment, Bellman.Calibration.AtomicIntegral。

- PASS `Bellman.Calibration.split_atom`
- PASS `Bellman.Calibration.split_atom._proof_1`
- PASS `Bellman.Calibration.split_atom._proof_2`

### [Bellman.Calibration.Tail](Bellman/Calibration/Tail.lean)

直接匯入 Bellman.Calibration.Measure, Mathlib.MeasureTheory.Integral.Prod。

- PASS `Bellman.Calibration.calibrated_mass_length`
- PASS `Bellman.Calibration.tail_path_work`
- PASS `Bellman.Calibration.tail_work_fubini`

### [Bellman.Calibration.TailIntegrability](Bellman/Calibration/TailIntegrability.lean)

直接匯入 Bellman.Calibration.Tail。

- PASS `Bellman.Calibration.tail_integrability`
- PASS `_private.Bellman.Calibration.TailIntegrability.0.Bellman.Calibration.bounded_integrable`
- PASS `_private.Bellman.Calibration.TailIntegrability.0.Bellman.Calibration.measurable_dot`

### [Bellman.Calibration.Velocity](Bellman/Calibration/Velocity.lean)

直接匯入 Mathlib.Analysis.Calculus.Rademacher, Mathlib.Analysis.Calculus.Deriv.Basic, Mathlib.Analysis.Complex.Basic。

- PASS `Bellman.Calibration.velocity_exists_le`

### [Bellman.Calibration.WeightStates](Bellman/Calibration/WeightStates.lean)

直接匯入 Bellman.Calibration.Cuts, Mathlib.Data.Finset.Interval。

- PASS `Bellman.Calibration.feasibleFrom.eq_1`
- PASS `Bellman.Calibration.feasibleFrom.eq_2`
- PASS `Bellman.Calibration.feasibleFrom_append`
- PASS `Bellman.Calibration.feasibleFrom_append._proof_1`
- PASS `Bellman.Calibration.feasibleFrom_equiv`
- PASS `Bellman.Calibration.feasible_empty_block`
- PASS `Bellman.Calibration.feasible_merge`
- PASS `Bellman.Calibration.feasible_merge._proof_1`
- PASS `Bellman.Calibration.feasible_zero_step`
- PASS `Bellman.Calibration.gapMask.eq_1`
- PASS `Bellman.Calibration.gapMask_empty`
- PASS `Bellman.Calibration.gapMask_eq`
- PASS `Bellman.Calibration.gapMask_eq._proof_1`
- PASS `Bellman.Calibration.maskTest.eq_1`
- PASS `Bellman.Calibration.maskTest_complement`
- PASS `Bellman.Calibration.maskTest_delete_zero`
- PASS `Bellman.Calibration.maskTest_empty`
- PASS `Bellman.Calibration.mem_feasibleFrom_iff`
- PASS `Bellman.Calibration.mem_feasibleFrom_iff._proof_1`
- PASS `Bellman.Calibration.sum_filter_nonzero`
- PASS `_private.Bellman.Calibration.WeightStates.0.Bellman.Calibration.feasibleFrom.match_1.eq_1`
- PASS `_private.Bellman.Calibration.WeightStates.0.Bellman.Calibration.feasibleFrom.match_1.eq_2`

### [Bellman.Certification.Angular](Bellman/Certification/Angular.lean)

直接匯入 Bellman.Triangle.Escape, Bellman.SO2.Harmonic, Bellman.Certification.Roots, Mathlib.Analysis.SpecialFunctions.Complex.Arg。

- PASS `Bellman.Certification.angle_of_unit`
- PASS `Bellman.Certification.common_contraction`
- PASS `Bellman.Certification.cover_roots`
- PASS `Bellman.Certification.interpolate`
- PASS `Bellman.Certification.newtonStep.eq_1`
- PASS `Bellman.Certification.weights`
- PASS `Bellman.General.Forest.angular_escape`
- PASS `Bellman.General.Forest.angular_window`
- PASS `Bellman.General.Forest.harmonic`
- PASS `Bellman.General.Forest.witness.eq_1`
- PASS `Bellman.General.Forest.witness_le`

### [Bellman.Certification.ArcCases](Bellman/Certification/ArcCases.lean)

直接匯入 Bellman.Certification.MixedEscape。

- PASS `Bellman.Certification.arc_endpoints`
- PASS `Bellman.Certification.arc_support_cases`
- PASS `Bellman.Certification.weights_sum`

### [Bellman.Certification.Envelope](Bellman/Certification/Envelope.lean)

直接匯入 Bellman.Certification.Stationary。

- PASS `Bellman.Certification.continuous_phaseValue`
- PASS `Bellman.Certification.envelope_min_check`
- PASS `Bellman.Certification.envelope_min_event`
- PASS `Bellman.Certification.envelope_min_event._proof_1`
- PASS `Bellman.Certification.envelope_min_event._proof_2`
- PASS `Bellman.Certification.eventually_phaseValue`
- PASS `Bellman.Certification.finite_envelopeEvents`
- PASS `Bellman.Certification.phaseValue.eq_1`

### [Bellman.Certification.Events](Bellman/Certification/Events.lean)

直接匯入 Bellman.Certification.Angular, Bellman.Triangle.Diameter。

- PASS `Bellman.General.Forest.event_criterion`
- PASS `Bellman.General.Forest.event_minimum`
- PASS `Bellman.General.Forest.positive_pair`
- PASS `Bellman.General.Forest.positive_pair._proof_1`
- PASS `Bellman.General.Forest.positive_pair._proof_2`
- PASS `Bellman.General.stable`

### [Bellman.Certification.Finite](Bellman/Certification/Finite.lean)

直接匯入 Bellman.Certification.Events。

- PASS `Bellman.General.Forest.finite_check`
- PASS `Bellman.General.Forest.finite_schedule`
- PASS `Bellman.General.axes.eq_1`
- PASS `Bellman.General.finite_events`
- PASS `Bellman.General.tie_mem`
- PASS `Bellman.General.transverse`
- PASS `Bellman.General.transverse._proof_1`
- PASS `Bellman.General.transverse._proof_2`

### [Bellman.Certification.FiniteWindows](Bellman/Certification/FiniteWindows.lean)

直接匯入 Bellman.Triangle.AngularGrid。

- PASS `Bellman.General.Forest.finite_windows`
- PASS `Bellman.General.window_closed_support`
- PASS `_private.Bellman.Certification.FiniteWindows.0.Bellman.General.interior_window`

### [Bellman.Certification.Mixed](Bellman/Certification/Mixed.lean)

直接匯入 Bellman.Certification.Phases。

- PASS `Bellman.Certification.HasForms.add`
- PASS `Bellman.Certification.arc_forms`
- PASS `Bellman.Certification.mixed_forms`
- PASS `Bellman.Certification.mixed_forms._proof_1`
- PASS `Bellman.Certification.mixed_forms._proof_2`
- PASS `Bellman.Certification.pointForm.eq_1`
- PASS `Bellman.Certification.point_form`
- PASS `Bellman.Certification.union_forms`

### [Bellman.Certification.MixedEscape](Bellman/Certification/MixedEscape.lean)

直接匯入 Bellman.Certification.Mixed, Bellman.Certification.Envelope。

- PASS `Bellman.Certification.mixed_escape`

### [Bellman.Certification.Phases](Bellman/Certification/Phases.lean)

直接匯入 Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv, Bellman.Certification.Angular, Mathlib.Analysis.Calculus.LocalExtr.Basic。

- PASS `Bellman.Certification.arc_projection`
- PASS `Bellman.Certification.arc_radial`
- PASS `Bellman.Certification.arc_support`
- PASS `Bellman.Certification.derivative`
- PASS `Bellman.Certification.lower_phase`
- PASS `Bellman.Certification.phase_escape`
- PASS `Bellman.Certification.sinusoid.eq_1`
- PASS `Bellman.Certification.stationary_value`
- PASS `Bellman.Certification.winner`

### [Bellman.Certification.Roots](Bellman/Certification/Roots.lean)

直接匯入 Mathlib.Topology.MetricSpace.Contracting, Mathlib.Analysis.Normed.Module.Convex, Mathlib.Analysis.Calculus.MeanValue, Mathlib.Tactic.Linarith。

- PASS `Bellman.Certification.RootBox.closed_box`
- PASS `Bellman.Certification.RootBox.contraction`
- PASS `Bellman.Certification.RootBox.eq_root_of_image_subset`
- PASS `Bellman.Certification.RootBox.existsUnique`
- PASS `Bellman.Certification.RootBox.injective_preconditioner`
- PASS `Bellman.Certification.RootBox.maps_into`
- PASS `Bellman.Certification.RootBox.mk.inj`
- PASS `Bellman.Certification.RootBox.mk.injEq`
- PASS `Bellman.Certification.RootBox.mk.sizeOf_spec`
- PASS `Bellman.Certification.RootBox.nonempty_box`
- PASS `Bellman.Certification.RootBox.of_ball_derivative._proof_1`
- PASS `Bellman.Certification.RootBox.of_ball_derivative._proof_2`
- PASS `Bellman.Certification.RootBox.of_ball_derivative._proof_3`
- PASS `Bellman.Certification.RootBox.of_ball_derivative._proof_4`
- PASS `Bellman.Certification.RootBox.of_ball_derivative._proof_5`
- PASS `Bellman.Certification.RootBox.rate_lt_one`
- PASS `Bellman.Certification.RootBox.unique`
- PASS `Bellman.Certification.mapsTo_closedBall_of_center`
- PASS `Bellman.Certification.newtonStep_eq_self_iff`
- PASS `Bellman.Certification.pair_opNNNorm_le_of_rows`
- PASS `Bellman.Certification.pair_opNNNorm_le_of_rows._proof_6`
- PASS `Bellman.Certification.pair_opNNNorm_le_of_rows._proof_7`
- PASS `_private.Bellman.Certification.Roots.0.Bellman.Certification.abs_row_le`

### [Bellman.Certification.Stationary](Bellman/Certification/Stationary.lean)

直接匯入 Bellman.Certification.Phases。

- PASS `Bellman.Certification.constant_phase_check`
- PASS `Bellman.Certification.finite_phaseCandidates`
- PASS `Bellman.Certification.finite_phaseEvents`
- PASS `Bellman.Certification.finite_phase_check`
- PASS `Bellman.Certification.finite_pi_lattice`
- PASS `Bellman.Certification.finite_sinusoid_level`
- PASS `Bellman.Certification.finite_sinusoid_ties`
- PASS `Bellman.Certification.finite_sinusoid_ties._proof_1`
- PASS `Bellman.Certification.finite_stationary`
- PASS `Bellman.Certification.sinusoid_constant`
- PASS `Bellman.Certification.stationary.eq_1`
- PASS `Bellman.Certification.stationary_constant`
- PASS `Bellman.Certification.stationary_difference`

### [Bellman.Certification.WeightedBox](Bellman/Certification/WeightedBox.lean)

直接匯入 Bellman.Certification.Angular, Mathlib.Tactic。

- PASS `Bellman.Certification.boxDown._proof_1`
- PASS `Bellman.Certification.boxDown._proof_2`
- PASS `Bellman.Certification.boxDown.eq_1`
- PASS `Bellman.Certification.boxDown_apply`
- PASS `Bellman.Certification.boxDown_injective`
- PASS `Bellman.Certification.boxDown_up`
- PASS `Bellman.Certification.boxEquation.eq_1`
- PASS `Bellman.Certification.boxNewton_eq`
- PASS `Bellman.Certification.boxPreconditioner._proof_3`
- PASS `Bellman.Certification.boxPreconditioner.eq_1`
- PASS `Bellman.Certification.boxUp.eq_1`
- PASS `Bellman.Certification.boxUp_apply`
- PASS `Bellman.Certification.boxUp_down`
- PASS `Bellman.Certification.linear_pi_expand._proof_3`
- PASS `Bellman.Certification.mem_weightedBox`
- PASS `Bellman.Certification.weighted_eq_of_fixed`
- PASS `Bellman.Certification.weighted_eq_of_roots`
- PASS `Bellman.Certification.weighted_existsUnique`
- PASS `Bellman.Certification.weighted_opNorm`
- PASS `_private.Bellman.Certification.WeightedBox.0.Bellman.Certification.linear_pi_expand`

### [Bellman.Common](Bellman/Common.lean)

直接匯入 Bellman.Geometry.InitialScan, Bellman.Triangle.Origin, Bellman.Certification.FiniteWindows, Bellman.Geometry.Bridges, Bellman.Triangle.ArcCandidate, Bellman.Triangle.ArcWindow, Bellman.Triangle.AtomicMesh, Bellman.Triangle.DiscreteWork, Bellman.Analysis.CircleBound, Bellman.Analysis.CompactDistance, Bellman.Analysis.CompactHull, Bellman.Analysis.MatchedNormals, Bellman.Analysis.OrderedOptimal, Bellman.Analysis.StrictPartitions, Bellman.Analysis.TimedPolygon, Bellman.Calibration.SplitAtom, Bellman.Certification.ArcCases, Bellman.Geometry.DegenerateCurve, Bellman.Geometry.FirstArrival, Bellman.Geometry.HorizontalChains, Bellman.Geometry.NormalCone, Bellman.Geometry.OrderedTransition, Bellman.Geometry.SupportFrame, Bellman.Triangle.AngularGrid, Bellman.Triangle.AngularRepresentatives, Bellman.Triangle.CircleAllocation, Bellman.Triangle.CutApprox, Bellman.Triangle.Directed, Bellman.Triangle.GapEnvelope, Bellman.Triangle.TimeMeasure, Bellman.Calibration.AtomicIntegral, Bellman.Triangle.FixedMask, Bellman.Analysis.Absolute, Bellman.Triangle.MeshTotal, Bellman.Triangle.AdjacentFace, Bellman.Triangle.CircleCuts, Bellman.Analysis.ExactLength, Bellman.Calibration.MaskCode, Bellman.Calibration.CutEnvelope, Bellman.Triangle.ProfileCertificate, Bellman.Triangle.MarkProjection, Bellman.Triangle.ProtectedCertificate, Bellman.Triangle.WindowTail, Bellman.Triangle.GridLimit, Bellman.Triangle.TraceMask, Bellman.Triangle.Pushforward, Bellman.Calibration.Independent, Bellman.Geometry.ChainTimes, Bellman.Calibration.GapCuts, Bellman.Calibration.DiscreteSharp, Bellman.Triangle.ProtectedFinite, Bellman.Triangle.AtomTail, Bellman.Triangle.SourceChord, Bellman.Triangle.ContactPlan, Bellman.Triangle.GridExistence, Bellman.Certification.WeightedBox, Bellman.Triangle.GridCertificate, Bellman.Triangle.ForestSimilarity, Bellman.Certification.MixedEscape, Bellman.Certification.Stationary, Bellman.Triangle.JointEquality, Bellman.Analysis.Inscribed, Bellman.Triangle.PlacedArc, Bellman.Triangle.Coherent, Bellman.Geometry.Interleave, Bellman.Geometry.FaceSplit, Bellman.Calibration.WeightStates, Bellman.Calibration.OrderedCuts, Bellman.Triangle.FirstContact, Bellman.Triangle.RescaleGrid, Bellman.Triangle.ContactLength, Bellman.Triangle.ArcWork, Bellman.Calibration.FTC, Bellman.Triangle.Speed, Bellman.Triangle.Adaptive, Bellman.Triangle.Grid, Bellman.Triangle.Simultaneous, Bellman.Analysis.Polygon, Bellman.Triangle.Existence, Bellman.Triangle.Contour, Bellman.Triangle.Atomic, Bellman.Triangle.Mesh, Bellman.Triangle.Sagitta, Bellman.Certification.Finite, Bellman.Certification.Phases, Bellman.Geometry.Traversal, Bellman.Geometry.Counting, Bellman.Geometry.Markers, Bellman.Geometry.WeakAngles, Bellman.Geometry.Refinement, Bellman.Geometry.Contacts, Bellman.Geometry.Transitions, Bellman.Geometry.EdgeBlocks。

- PASS `Bellman.General.Forest.unified`

### [Bellman.Geometry.Bridges](Bellman/Geometry/Bridges.lean)

直接匯入 Bellman.Geometry.FaceSplit, Bellman.Triangle.MarkProjection, Bellman.SO2.MarkedChronology。

- PASS `Bellman.Geometry.ccw_rotate._proof_1`
- PASS `Bellman.Geometry.cut_at_vertex`
- PASS `Bellman.Geometry.disjoint_nonadjacent`
- PASS `Bellman.Geometry.insertion_barrier`
- PASS `Bellman.Geometry.supporting_face_segment`
- PASS `Bellman.Geometry.two_table_scan`
- PASS `_private.Bellman.Geometry.Bridges.0.Bellman.Geometry.ccw_rotate`
- PASS `_private.Bellman.Geometry.Bridges.0.Bellman.Geometry.ccw_step`
- PASS `_private.Bellman.Geometry.Bridges.0.Bellman.Geometry.side_affine`
- PASS `_private.Bellman.Geometry.Bridges.0.Bellman.Geometry.weighted_pos`

### [Bellman.Geometry.ChainTimes](Bellman/Geometry/ChainTimes.lean)

直接匯入 Bellman.SO2.GeometricBoundaryOrder, Bellman.SO2.MarkedChronology。

- PASS `Bellman.Geometry.chain_time_left_of_projection`
- PASS `Bellman.Geometry.chain_time_left_of_sublist`
- PASS `Bellman.Geometry.chain_time_of_projection`
- PASS `Bellman.Geometry.chain_time_of_sublist`
- PASS `Bellman.Geometry.filter_sublist_labels`
- PASS `Bellman.Geometry.filter_sublist_labels._proof_1`
- PASS `Bellman.Geometry.four_chain_time`
- PASS `Bellman.Geometry.four_chain_time._proof_1`
- PASS `Bellman.Geometry.four_chain_time._proof_10`
- PASS `Bellman.Geometry.four_chain_time._proof_11`
- PASS `Bellman.Geometry.four_chain_time._proof_12`
- PASS `Bellman.Geometry.four_chain_time._proof_13`
- PASS `Bellman.Geometry.four_chain_time._proof_14`
- PASS `Bellman.Geometry.four_chain_time._proof_15`
- PASS `Bellman.Geometry.four_chain_time._proof_16`
- PASS `Bellman.Geometry.four_chain_time._proof_17`
- PASS `Bellman.Geometry.four_chain_time._proof_18`
- PASS `Bellman.Geometry.four_chain_time._proof_2`
- PASS `Bellman.Geometry.four_chain_time._proof_3`
- PASS `Bellman.Geometry.four_chain_time._proof_4`
- PASS `Bellman.Geometry.four_chain_time._proof_5`
- PASS `Bellman.Geometry.four_chain_time._proof_6`
- PASS `Bellman.Geometry.four_chain_time._proof_7`
- PASS `Bellman.Geometry.four_chain_time._proof_8`
- PASS `Bellman.Geometry.four_chain_time._proof_9`
- PASS `Bellman.Geometry.four_chain_time_left`
- PASS `Bellman.Geometry.four_chain_time_left._proof_1`
- PASS `Bellman.Geometry.four_chain_time_left._proof_10`
- PASS `Bellman.Geometry.four_chain_time_left._proof_11`
- PASS `Bellman.Geometry.four_chain_time_left._proof_12`
- PASS `Bellman.Geometry.four_chain_time_left._proof_13`
- PASS `Bellman.Geometry.four_chain_time_left._proof_14`
- PASS `Bellman.Geometry.four_chain_time_left._proof_15`
- PASS `Bellman.Geometry.four_chain_time_left._proof_16`
- PASS `Bellman.Geometry.four_chain_time_left._proof_17`
- PASS `Bellman.Geometry.four_chain_time_left._proof_18`
- PASS `Bellman.Geometry.four_chain_time_left._proof_2`
- PASS `Bellman.Geometry.four_chain_time_left._proof_3`
- PASS `Bellman.Geometry.four_chain_time_left._proof_4`
- PASS `Bellman.Geometry.four_chain_time_left._proof_5`
- PASS `Bellman.Geometry.four_chain_time_left._proof_6`
- PASS `Bellman.Geometry.four_chain_time_left._proof_7`
- PASS `Bellman.Geometry.four_chain_time_left._proof_8`
- PASS `Bellman.Geometry.four_chain_time_left._proof_9`

### [Bellman.Geometry.Contacts](Bellman/Geometry/Contacts.lean)

直接匯入 Bellman.Geometry.Perturb。

- PASS `Bellman.Geometry.expose_contact_side`
- PASS `Bellman.Geometry.separate_face_contacts`

### [Bellman.Geometry.Counting](Bellman/Geometry/Counting.lean)

直接匯入 Bellman.SO2.MarkedChronology, Mathlib.Data.List.Nodup。

- PASS `Bellman.Geometry.distinctEndOrders._proof_1`
- PASS `Bellman.Geometry.distinctEndOrders.eq_1`
- PASS `Bellman.Geometry.distinctEndOrders.eq_2`
- PASS `Bellman.Geometry.distinctEndOrders.eq_3`
- PASS `Bellman.Geometry.distinctEndOrders.eq_4`
- PASS `Bellman.Geometry.distinctEndOrders.eq_5`
- PASS `Bellman.Geometry.distinctEndOrders.eq_6`
- PASS `Bellman.Geometry.distinctEndOrders_complete`
- PASS `Bellman.Geometry.distinctEndOrders_complete._proof_2`
- PASS `Bellman.Geometry.distinctEndOrders_complete._proof_3`
- PASS `Bellman.Geometry.distinctEndOrders_complete._proof_4`
- PASS `Bellman.Geometry.distinctEndOrders_complete._proof_5`
- PASS `Bellman.Geometry.distinctEndOrders_complete._proof_6`
- PASS `Bellman.Geometry.distinctEndOrders_length`
- PASS `Bellman.Geometry.distinctEndOrders_length._proof_2`
- PASS `Bellman.Geometry.distinctEndOrders_length._proof_3`
- PASS `Bellman.Geometry.distinctEndOrders_length._proof_4`
- PASS `Bellman.Geometry.distinctEndOrders_nodup`
- PASS `Bellman.Geometry.distinctEndOrders_nodup._proof_2`
- PASS `Bellman.Geometry.distinctEndOrders_nodup._proof_3`
- PASS `Bellman.Geometry.distinctEndOrders_nodup._proof_4`
- PASS `Bellman.Geometry.distinctEndOrders_sound`
- PASS `Bellman.Geometry.distinctEndOrders_sound._proof_2`
- PASS `Bellman.Geometry.distinctEndOrders_sound._proof_3`
- PASS `Bellman.Geometry.distinctEndOrders_sound._proof_4`
- PASS `Bellman.Geometry.distinctEndOrders_sound._proof_5`
- PASS `_private.Bellman.Geometry.Counting.0.Bellman.Geometry.distinctEndOrders.match_1.eq_1`
- PASS `_private.Bellman.Geometry.Counting.0.Bellman.Geometry.distinctEndOrders.match_1.eq_2`
- PASS `_private.Bellman.Geometry.Counting.0.Bellman.Geometry.distinctEndOrders.match_1.eq_3`
- PASS `_private.Bellman.Geometry.Counting.0.Bellman.Geometry.distinctEndOrders.match_1.eq_4`
- PASS `_private.Bellman.Geometry.Counting.0.Bellman.Geometry.distinctEndOrders.match_1.eq_5`
- PASS `_private.Bellman.Geometry.Counting.0.Bellman.Geometry.distinctEndOrders.match_1.eq_6`

### [Bellman.Geometry.DegenerateCurve](Bellman/Geometry/DegenerateCurve.lean)

直接匯入 Bellman.Triangle.Diameter, Bellman.Triangle.Lower, Mathlib.Analysis.Normed.Affine.Convex。

- PASS `Bellman.Geometry.degenerate_curve`
- PASS `Bellman.Geometry.degenerate_hull`
- PASS `_private.Bellman.Geometry.DegenerateCurve.0.Bellman.Geometry.between_diameter`

### [Bellman.Geometry.EdgeBlocks](Bellman/Geometry/EdgeBlocks.lean)

直接匯入 Bellman.Geometry.Perturb。

- PASS `Bellman.Geometry.cyclic_edge_blocks`
- PASS `Bellman.Geometry.perturb_edge_blocks`

### [Bellman.Geometry.FaceSplit](Bellman/Geometry/FaceSplit.lean)

直接匯入 Bellman.Triangle.Adaptive, Mathlib.Analysis.Convex.Extreme, Mathlib.Analysis.Convex.Topology。

- PASS `Bellman.Geometry.compact_face_endpoints`
- PASS `Bellman.Geometry.compact_face_force_split`
- PASS `Bellman.Geometry.face_tangent_max_extreme`
- PASS `_private.Bellman.Geometry.FaceSplit.0.Bellman.Geometry.continuous_dot_left_fixed`
- PASS `_private.Bellman.Geometry.FaceSplit.0.Bellman.Geometry.dot_pair_ext`
- PASS `_private.Bellman.Geometry.FaceSplit.0.Bellman.Geometry.weighted_max_eq`

### [Bellman.Geometry.FirstArrival](Bellman/Geometry/FirstArrival.lean)

直接匯入 Bellman.SO2.ExtremeTraversal, Bellman.SO2.GeometricBoundaryOrder。

- PASS `Bellman.Geometry.alternating_interior_crossing`
- PASS `Bellman.Geometry.extreme_chord_hit`
- PASS `Bellman.Geometry.firstVisits.eq_1`
- PASS `Bellman.Geometry.firstVisits.eq_2`
- PASS `Bellman.Geometry.firstVisits_order`
- PASS `Bellman.Geometry.firstVisits_sublist`
- PASS `Bellman.Geometry.first_extreme_traversal`
- PASS `Bellman.Geometry.first_extreme_traversal._proof_2`
- PASS `Bellman.Geometry.mem_firstVisits`
- PASS `_private.Bellman.Geometry.FirstArrival.0.Bellman.Geometry.firstVisits.match_1.eq_1`
- PASS `_private.Bellman.Geometry.FirstArrival.0.Bellman.Geometry.firstVisits.match_1.eq_2`
- PASS `_private.Bellman.Geometry.FirstArrival.0._proof_1`

### [Bellman.Geometry.HorizontalChains](Bellman/Geometry/HorizontalChains.lean)

直接匯入 Bellman.Triangle.ClosedMarks。

- PASS `Bellman.Geometry.horizontal_chains`
- PASS `Bellman.Geometry.horizontal_chains._proof_1`
- PASS `Bellman.Geometry.horizontal_chains._proof_2`
- PASS `Bellman.Geometry.top_successor`
- PASS `_private.Bellman.Geometry.HorizontalChains.0.Bellman.Geometry.pair_order`

### [Bellman.Geometry.InitialScan](Bellman/Geometry/InitialScan.lean)

直接匯入 Bellman.SO2.GeometricBoundaryOrder。

- PASS `Bellman.SO2.CyclicEndRemoval.initial_scan`
- PASS `Bellman.SO2.CyclicEndRemoval.initial_scan._proof_1`
- PASS `_private.Bellman.Geometry.InitialScan.0.Bellman.SO2.initial_left`
- PASS `_private.Bellman.Geometry.InitialScan.0.Bellman.SO2.initial_right`
- PASS `_private.Bellman.Geometry.InitialScan.0.Bellman.SO2.nonempty_visit`

### [Bellman.Geometry.Interleave](Bellman/Geometry/Interleave.lean)

直接匯入 Mathlib.Data.List.Sort。

- PASS `Bellman.Geometry.interleave`
- PASS `Bellman.Geometry.nodup_of_projections`

### [Bellman.Geometry.Markers](Bellman/Geometry/Markers.lean)

直接匯入 Bellman.SO2.MarkedChronology。

- PASS `Bellman.Geometry.expand_with_empty_blocks`
- PASS `Bellman.Geometry.expansion_times`
- PASS `Bellman.Geometry.flatMap_filter_nonempty`

### [Bellman.Geometry.NormalCone](Bellman/Geometry/NormalCone.lean)

直接匯入 Bellman.Triangle.AdjacentFace。

- PASS `Bellman.Geometry.adjacent_normal_cone`
- PASS `Bellman.Geometry.lift_normal`
- PASS `_private.Bellman.Geometry.NormalCone.0.Bellman.Geometry.edge_left`
- PASS `_private.Bellman.Geometry.NormalCone.0.Bellman.Geometry.edge_right`
- PASS `_private.Bellman.Geometry.NormalCone.0.Bellman.Geometry.endpoint_hull`
- PASS `_private.Bellman.Geometry.NormalCone.0.Bellman.Geometry.positive_normal`
- PASS `_private.Bellman.Geometry.NormalCone.0.Bellman.Geometry.scaled_cross`
- PASS `_private.Bellman.Geometry.NormalCone.0.Bellman.Geometry.short_window`
- PASS `_private.Bellman.Geometry.NormalCone.0.Bellman.Geometry.window_of_sines`

### [Bellman.Geometry.OrderedTransition](Bellman/Geometry/OrderedTransition.lean)

直接匯入 Bellman.Triangle.ClosedMarks, Bellman.Geometry.Transitions。

- PASS `Bellman.Geometry.forward_face_arc`
- PASS `Bellman.Geometry.ordered_transition`
- PASS `Bellman.Geometry.same_angle_transition`
- PASS `_private.Bellman.Geometry.OrderedTransition.0.Bellman.Geometry.direct_window`
- PASS `_private.Bellman.Geometry.OrderedTransition.0.Bellman.Geometry.normal_edge`

### [Bellman.Geometry.Perturb](Bellman/Geometry/Perturb.lean)

直接匯入 Bellman.SO2.MarkedChronology。

- PASS `Bellman.Geometry.perturb_strict_contacts`
- PASS `Bellman.Geometry.strict_support_left`
- PASS `Bellman.Geometry.strict_support_neighborhood`
- PASS `Bellman.Geometry.strict_support_neighborhood._proof_1`

### [Bellman.Geometry.Refinement](Bellman/Geometry/Refinement.lean)

直接匯入 Mathlib.Data.Finset.Sort, Mathlib.Data.List.Sort。

- PASS `Bellman.Geometry.common_sorted_refinement`

### [Bellman.Geometry.SupportFrame](Bellman/Geometry/SupportFrame.lean)

直接匯入 Bellman.Geometry.Traversal, Bellman.Triangle.Scale, Bellman.Triangle.Lower。

- PASS `Bellman.Geometry.rotated_length`
- PASS `Bellman.Geometry.rotated_length._proof_1`
- PASS `Bellman.Geometry.support_frame`
- PASS `Bellman.Geometry.support_gap`
- PASS `_private.Bellman.Geometry.SupportFrame.0.Bellman.Geometry.rotated_minimum`

### [Bellman.Geometry.Transitions](Bellman/Geometry/Transitions.lean)

直接匯入 Mathlib.Data.List.Basic。

- PASS `Bellman.Geometry.exists_transition`
- PASS `Bellman.Geometry.prefix_filter`

### [Bellman.Geometry.Traversal](Bellman/Geometry/Traversal.lean)

直接匯入 Bellman.SO2.FiniteBoundary, Bellman.SO2.Crossing, Bellman.SO2.MarkedChronology。

- PASS `Bellman.Geometry.interleaved_of_width`
- PASS `Bellman.Geometry.interleaved_support`
- PASS `Bellman.Geometry.shortest_boundary_route`
- PASS `Bellman.Geometry.width_of_det`

### [Bellman.Geometry.WeakAngles](Bellman/Geometry/WeakAngles.lean)

直接匯入 Bellman.Geometry.Perturb。

- PASS `Bellman.Geometry.cyclic_weak_angle_strict_contacts`

### [Bellman.SO2.Approximation](Bellman/SO2/Approximation.lean)

直接匯入 Bellman.SO2.Polygonal, Mathlib.Algebra.Order.Floor.Semiring, Mathlib.Data.ENNReal.BigOperators。

- PASS `Bellman.SO2.chainLength_range_map`
- PASS `Bellman.SO2.exists_polygon_near_curve`
- PASS `Bellman.SO2.length_lower_of_finite_support_bound`
- PASS `Bellman.SO2.sampled_chain_le_length`
- PASS `Bellman.SO2.support_le_of_near`
- PASS `_private.Bellman.SO2.Approximation.0.Bellman.SO2.grid._proof_1`
- PASS `_private.Bellman.SO2.Approximation.0.Bellman.SO2.grid_monotone`
- PASS `_private.Bellman.SO2.Approximation.0.Bellman.SO2.supportCost_le_of_near`

### [Bellman.SO2.BoundaryOrder](Bellman/SO2/BoundaryOrder.lean)

直接匯入 Mathlib.Data.List.Basic。

- PASS `Bellman.SO2.CyclicEndRemoval.mem_orders`
- PASS `Bellman.SO2.EndRemoval.brecOn`
- PASS `Bellman.SO2.EndRemoval.mem_orders`
- PASS `_private.Bellman.SO2.BoundaryOrder.0.Bellman.SO2.endRemovalOrdersAux.eq_1`
- PASS `_private.Bellman.SO2.BoundaryOrder.0.Bellman.SO2.endRemovalOrdersAux.eq_2`
- PASS `_private.Bellman.SO2.BoundaryOrder.0.Bellman.SO2.endRemovalOrdersAux.eq_3`
- PASS `_private.Bellman.SO2.BoundaryOrder.0.Bellman.SO2.endRemovalOrdersAux.match_1.eq_1`
- PASS `_private.Bellman.SO2.BoundaryOrder.0.Bellman.SO2.endRemovalOrdersAux.match_1.eq_2`
- PASS `_private.Bellman.SO2.BoundaryOrder.0.Bellman.SO2.endRemovalOrdersAux.match_1.eq_3`
- PASS `_private.Bellman.SO2.BoundaryOrder.0.Bellman.SO2.mem_endRemovalOrdersAux`
- PASS `_private.Bellman.SO2.BoundaryOrder.0.Bellman.SO2.mem_visitStarts`
- PASS `_private.Bellman.SO2.BoundaryOrder.0.Bellman.SO2.visitStarts.eq_1`
- PASS `_private.Bellman.SO2.BoundaryOrder.0.Bellman.SO2.visitStarts.eq_2`
- PASS `_private.Bellman.SO2.BoundaryOrder.0.Bellman.SO2.visitStarts.match_1.eq_1`
- PASS `_private.Bellman.SO2.BoundaryOrder.0.Bellman.SO2.visitStarts.match_1.eq_2`

### [Bellman.SO2.Chronological](Bellman/SO2/Chronological.lean)

直接匯入 Bellman.SO2.Polygonal。

- PASS `Bellman.SO2.chainLength_drop_le`
- PASS `Bellman.SO2.chainLength_map_le_of_ordered`
- PASS `Bellman.SO2.norm_getElem_sub_le`
- PASS `Bellman.SO2.norm_getElem_sub_le._proof_1`
- PASS `Bellman.SO2.norm_sub_le_chainLength_of_mem`
- PASS `_private.Bellman.SO2.Chronological.0.Bellman.SO2.chainLength_map_le_drop`

### [Bellman.SO2.Crossing](Bellman/SO2/Crossing.lean)

直接匯入 Bellman.SO2.SupportOrder, Mathlib.Analysis.Convex.StrictConvexBetween, Mathlib.Analysis.InnerProductSpace.Convex。

- PASS `Bellman.SO2.chainLength_reverse`
- PASS `Bellman.SO2.exists_shorter_of_crossing`
- PASS `Bellman.SO2.shortest_order_no_crossing`
- PASS `_private.Bellman.SO2.Crossing.0.Bellman.SO2.chainLength_append_head`
- PASS `_private.Bellman.SO2.Crossing.0.Bellman.SO2.reverse_middle`
- PASS `_private.Bellman.SO2.Crossing.0.Bellman.SO2.separated_edges_length`

### [Bellman.SO2.ExtremeChords](Bellman/SO2/ExtremeChords.lean)

直接匯入 Bellman.SO2.Crossing, Mathlib.Analysis.Convex.Extreme。

- PASS `Bellman.SO2.extreme_chord_crosses_opposite_sides`
- PASS `Bellman.SO2.shortest_extreme_remainder_one_side`
- PASS `Bellman.SO2.shortest_order_no_later_opposite_edge`
- PASS `Bellman.SO2.sideOfChord.eq_1`
- PASS `Bellman.SO2.sideOfChord_left`
- PASS `Bellman.SO2.sideOfChord_right`
- PASS `Bellman.SO2.third_extreme_off_chord`
- PASS `Bellman.SO2.weak_between_of_side_zero._proof_1`
- PASS `Bellman.SO2.weak_between_of_side_zero._proof_2`
- PASS `_private.Bellman.SO2.ExtremeChords.0.Bellman.SO2.on_line_of_side_zero`
- PASS `_private.Bellman.SO2.ExtremeChords.0.Bellman.SO2.same_sign_of_adjacent`
- PASS `_private.Bellman.SO2.ExtremeChords.0.Bellman.SO2.sideOfChord_affine`
- PASS `_private.Bellman.SO2.ExtremeChords.0.Bellman.SO2.weak_between_of_side_zero`

### [Bellman.SO2.ExtremeTraversal](Bellman/SO2/ExtremeTraversal.lean)

直接匯入 Bellman.SO2.SupportOrder, Mathlib.Analysis.Convex.KreinMilman, Mathlib.Analysis.Convex.Topology, Mathlib.Data.List.Dedup。

- PASS `Bellman.SO2.chainLength_le_of_sublist`
- PASS `Bellman.SO2.exists_shortest_extreme_traversal`
- PASS `Bellman.SO2.exists_shortest_extreme_traversal._proof_1`
- PASS `Bellman.SO2.exists_shortest_extreme_traversal._proof_2`
- PASS `_private.Bellman.SO2.ExtremeTraversal.0.Bellman.SO2.chainLength_cons_of_sublist`
- PASS `_private.Bellman.SO2.ExtremeTraversal.0.Bellman.SO2.length_insert_vertex`

### [Bellman.SO2.FiniteBoundary](Bellman/SO2/FiniteBoundary.lean)

直接匯入 Bellman.SO2.GeometricBoundaryOrder, Bellman.SO2.ExtremeTraversal, Mathlib.Analysis.NormedSpace.HahnBanach.Separation, Mathlib.Analysis.SpecialFunctions.Complex.Arg。

- PASS `Bellman.SO2.exists_cyclic_shortest_extreme_traversal`
- PASS `Bellman.SO2.exists_oriented_boundary`
- PASS `Bellman.SO2.exists_oriented_boundary._proof_1`
- PASS `Bellman.SO2.exists_strict_direction`
- PASS `_private.Bellman.SO2.FiniteBoundary.0.Bellman.SO2.linear_eq_dot`

### [Bellman.SO2.FiniteSources](Bellman/SO2/FiniteSources.lean)

直接匯入 Bellman.SO2.Polygonal, Mathlib.Algebra.BigOperators.Intervals。

- PASS `Bellman.SO2.finite_sources_work_le`
- PASS `Bellman.SO2.sum_from_visit._proof_1`
- PASS `Bellman.SO2.sum_from_visit._proof_2`
- PASS `Bellman.SO2.sum_from_visit._proof_3`
- PASS `Bellman.SO2.sum_from_visit._proof_4`
- PASS `_private.Bellman.SO2.FiniteSources.0.Bellman.SO2.dot_sum_left`
- PASS `_private.Bellman.SO2.FiniteSources.0.Bellman.SO2.sum_from_visit`

### [Bellman.SO2.GeometricBoundaryOrder](Bellman/SO2/GeometricBoundaryOrder.lean)

直接匯入 Bellman.SO2.SupportOrientation, Bellman.SO2.BoundaryOrder。

- PASS `Bellman.SO2.CyclicEndRemoval.expand_blocks`
- PASS `Bellman.SO2.CyclicEndRemoval.restrict`
- PASS `Bellman.SO2.CyclicEndRemoval.rotate_append`
- PASS `Bellman.SO2.CyclicEndRemoval.rotate_append._proof_1`
- PASS `Bellman.SO2.CyclicEndRemoval.uniform_scan`
- PASS `Bellman.SO2.CyclicEndRemoval.uniform_scan._proof_1`
- PASS `Bellman.SO2.EndRemoval.cyclic`
- PASS `Bellman.SO2.EndRemoval.expand_blocks`
- PASS `Bellman.SO2.EndRemoval.restrict`
- PASS `Bellman.SO2.EndRemoval.uniform_scan`
- PASS `Bellman.SO2.OrientedBoundary.first_to_last._proof_1`
- PASS `Bellman.SO2.OrientedBoundary.of_sorted_supports`
- PASS `Bellman.SO2.OrientedBoundary.of_sorted_supports._proof_1`
- PASS `Bellman.SO2.OrientedBoundary.of_sublist`
- PASS `Bellman.SO2.OrientedBoundary.rotate_append._proof_1`
- PASS `Bellman.SO2.cyclic_endRemoval_of_shortest`
- PASS `_private.Bellman.SO2.GeometricBoundaryOrder.0.Bellman.SO2.CyclicEndRemoval.first_to_last`
- PASS `_private.Bellman.SO2.GeometricBoundaryOrder.0.Bellman.SO2.EndRemoval.back_block`
- PASS `_private.Bellman.SO2.GeometricBoundaryOrder.0.Bellman.SO2.EndRemoval.front_block`
- PASS `_private.Bellman.SO2.GeometricBoundaryOrder.0.Bellman.SO2.OneSideRemainder.tail`
- PASS `_private.Bellman.SO2.GeometricBoundaryOrder.0.Bellman.SO2.OrientedBoundary.first_to_last`
- PASS `_private.Bellman.SO2.GeometricBoundaryOrder.0.Bellman.SO2.OrientedBoundary.last_to_first`
- PASS `_private.Bellman.SO2.GeometricBoundaryOrder.0.Bellman.SO2.OrientedBoundary.rotate_append`
- PASS `_private.Bellman.SO2.GeometricBoundaryOrder.0.Bellman.SO2.endRemoval_of_oneSide`
- PASS `_private.Bellman.SO2.GeometricBoundaryOrder.0.Bellman.SO2.side_cyclic`
- PASS `_private.Bellman.SO2.GeometricBoundaryOrder.0.Bellman.SO2.side_swap`

### [Bellman.SO2.Harmonic](Bellman/SO2/Harmonic.lean)

直接匯入 Bellman.SO2.PathLength。

- PASS `Bellman.SO2.cis_add_pi`
- PASS `Bellman.SO2.cis_periodic`
- PASS `Bellman.SO2.cis_pi`
- PASS `Bellman.SO2.cis_sub_pi`
- PASS `Bellman.SO2.dot_cis`
- PASS `Bellman.SO2.dot_cis_shift`
- PASS `Bellman.SO2.harmonic_lower`

### [Bellman.SO2.MarkedBoundary](Bellman/SO2/MarkedBoundary.lean)

直接匯入 Bellman.SO2.SupportTilt, Mathlib.Data.List.Sort。

- PASS `Bellman.SO2.cyclic_marked_traversal`
- PASS `Bellman.SO2.exists_strict_direction_in_cut`
- PASS `Bellman.SO2.flatten_at_cut`
- PASS `Bellman.SO2.flatten_at_cut._proof_1`
- PASS `Bellman.SO2.sort_vertices_at_cut`
- PASS `Bellman.SO2.sort_vertices_at_cut._proof_1`

### [Bellman.SO2.MarkedChronology](Bellman/SO2/MarkedChronology.lean)

直接匯入 Bellman.SO2.WeakMarkedBoundary, Bellman.SO2.Chronological, Mathlib.Data.List.Nodup。

- PASS `Bellman.SO2.CyclicEndRemoval.perm`
- PASS `Bellman.SO2.EndRemoval.perm`
- PASS `Bellman.SO2.chronological_mark_times`
- PASS `Bellman.SO2.idxOf_lt_of_mark_time_lt`
- PASS `Bellman.SO2.time_sorted_of_visit_blocks`
- PASS `_private.Bellman.SO2.MarkedChronology.0.Bellman.SO2.mem_block_of_mem_flatten`

### [Bellman.SO2.Model](Bellman/SO2/Model.lean)

直接匯入 Mathlib.Analysis.Complex.Basic, Mathlib.Topology.EMetricSpace.BoundedVariation, Mathlib.Topology.UnitInterval, Mathlib.Tactic.FunProp, Mathlib.Tactic.Linarith, Mathlib.Tactic.Positivity, Mathlib.Tactic.Ring。

- PASS `Bellman.SO2.abs_dot_le`
- PASS `Bellman.SO2.add_dot`
- PASS `Bellman.SO2.continuous_dot`
- PASS `Bellman.SO2.dot.eq_1`
- PASS `Bellman.SO2.dot_add`
- PASS `Bellman.SO2.dot_comm`
- PASS `Bellman.SO2.dot_eq_re`
- PASS `Bellman.SO2.dot_le`
- PASS `Bellman.SO2.dot_le_support`
- PASS `Bellman.SO2.dot_mul_right`
- PASS `Bellman.SO2.dot_neg`
- PASS `Bellman.SO2.dot_neg_I`
- PASS `Bellman.SO2.dot_neg_one`
- PASS `Bellman.SO2.dot_self`
- PASS `Bellman.SO2.dot_smul`
- PASS `Bellman.SO2.dot_sub`
- PASS `Bellman.SO2.dot_zero`
- PASS `Bellman.SO2.escapesAt_iff_supportCost`
- PASS `Bellman.SO2.escapes_iff_no_fit`
- PASS `Bellman.SO2.escapes_iff_placementCost`
- PASS `Bellman.SO2.escapes_iff_supportCost`
- PASS `Bellman.SO2.firstNormal.eq_1`
- PASS `Bellman.SO2.firstNormal_mul_normal`
- PASS `Bellman.SO2.legA_pos`
- PASS `Bellman.SO2.legA_sq`
- PASS `Bellman.SO2.legB_pos`
- PASS `Bellman.SO2.legB_sq`
- PASS `Bellman.SO2.legs_sq`
- PASS `Bellman.SO2.mem_placedInterior`
- PASS `Bellman.SO2.neg_dot`
- PASS `Bellman.SO2.normal.eq_1`
- PASS `Bellman.SO2.normal_norm`
- PASS `Bellman.SO2.normals_balance`
- PASS `Bellman.SO2.partition_le_length`
- PASS `Bellman.SO2.secondNormal.eq_1`
- PASS `Bellman.SO2.secondNormal_mul_normal`
- PASS `Bellman.SO2.smul_dot`
- PASS `Bellman.SO2.sub_dot`
- PASS `Bellman.SO2.supportCost_eq_placementCost`
- PASS `Bellman.SO2.support_attained`
- PASS `Bellman.SO2.support_le`
- PASS `Bellman.SO2.support_mono`
- PASS `Bellman.SO2.unit_mul_conj`
- PASS `_private.Bellman.SO2.Model.0.Bellman.SO2.exists_fit_of_placementCost`
- PASS `_private.Bellman.SO2.Model.0.Bellman.SO2.fits_less_placementCost`

### [Bellman.SO2.PathLength](Bellman/SO2/PathLength.lean)

直接匯入 Bellman.SO2.Model, Mathlib.Topology.Path, Mathlib.Analysis.Calculus.MeanValue, Mathlib.Analysis.Complex.RealDeriv, Mathlib.Analysis.SpecialFunctions.ExpDeriv, Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic, Mathlib.Tactic.FieldSimp。

- PASS `Bellman.SO2.arcAt.eq_1`
- PASS `Bellman.SO2.arcPath._proof_1`
- PASS `Bellman.SO2.arcPath._proof_2`
- PASS `Bellman.SO2.arcPath._proof_3`
- PASS `Bellman.SO2.cis.eq_1`
- PASS `Bellman.SO2.cis_add`
- PASS `Bellman.SO2.cis_im`
- PASS `Bellman.SO2.cis_re`
- PASS `Bellman.SO2.cis_zero`
- PASS `Bellman.SO2.continuous_cis`
- PASS `Bellman.SO2.dist_arcAt_le`
- PASS `Bellman.SO2.length_arcPath`
- PASS `Bellman.SO2.length_eq_variation_extend`
- PASS `Bellman.SO2.length_path_symm`
- PASS `Bellman.SO2.length_path_trans`
- PASS `Bellman.SO2.length_segmentPath`
- PASS `Bellman.SO2.norm_cis`
- PASS `Bellman.SO2.norm_tangent`
- PASS `Bellman.SO2.segmentPath._proof_4`
- PASS `Bellman.SO2.segmentPath._proof_5`
- PASS `Bellman.SO2.segmentPath._proof_6`
- PASS `Bellman.SO2.tangent.eq_1`
- PASS `Bellman.SO2.tangent_im`
- PASS `Bellman.SO2.tangent_re`
- PASS `Bellman.SO2.variation_arcAt`
- PASS `_private.Bellman.SO2.PathLength.0.Bellman.SO2.arc_chord_lower`
- PASS `_private.Bellman.SO2.PathLength.0.Bellman.SO2.variation_le_of_dist_le`

### [Bellman.SO2.Polygonal](Bellman/SO2/Polygonal.lean)

直接匯入 Bellman.SO2.Model。

- PASS `Bellman.SO2.balanced_work_le`
- PASS `Bellman.SO2.chainLength.eq_1`
- PASS `Bellman.SO2.chainLength.eq_2`
- PASS `Bellman.SO2.chainLength.eq_3`
- PASS `Bellman.SO2.chainLength_nonneg`
- PASS `Bellman.SO2.dot_sum_right`
- PASS `Bellman.SO2.edgeWork.eq_1`
- PASS `Bellman.SO2.edgeWork.eq_2`
- PASS `Bellman.SO2.edgeWork.eq_3`
- PASS `Bellman.SO2.edgeWork_eq`
- PASS `Bellman.SO2.edgeWork_le`
- PASS `Bellman.SO2.edgeWork_le._proof_1`
- PASS `Bellman.SO2.edgeWork_le._proof_2`
- PASS `Bellman.SO2.totalForce.eq_1`
- PASS `Bellman.SO2.totalWork.eq_1`
- PASS `_private.Bellman.SO2.Polygonal.0.Bellman.SO2.chainLength.match_1.eq_1`
- PASS `_private.Bellman.SO2.Polygonal.0.Bellman.SO2.chainLength.match_1.eq_2`
- PASS `_private.Bellman.SO2.Polygonal.0.Bellman.SO2.chainLength.match_1.eq_3`
- PASS `_private.Bellman.SO2.Polygonal.0.Bellman.SO2.edgeWork.match_1.eq_1`
- PASS `_private.Bellman.SO2.Polygonal.0.Bellman.SO2.edgeWork.match_1.eq_2`
- PASS `_private.Bellman.SO2.Polygonal.0.Bellman.SO2.edgeWork.match_1.eq_3`

### [Bellman.SO2.Rotations](Bellman/SO2/Rotations.lean)

直接匯入 Bellman.SO2.Model, Mathlib.LinearAlgebra.UnitaryGroup, Mathlib.Tactic.FinCases, Mathlib.Tactic.LinearCombination。

- PASS `Bellman.SO2.escapes_iff_matrix_poses`
- PASS `Bellman.SO2.exists_rotationMatrix_of_SO`
- PASS `Bellman.SO2.matrixAct._proof_1`
- PASS `Bellman.SO2.matrixAct.eq_1`
- PASS `Bellman.SO2.matrixAct_rotationMatrix`
- PASS `Bellman.SO2.rotationMatrix.eq_1`
- PASS `Bellman.SO2.rotationMatrix_mem_SO`

### [Bellman.SO2.SupportOrder](Bellman/SO2/SupportOrder.lean)

直接匯入 Bellman.SO2.Polygonal, Mathlib.Analysis.NormedSpace.Connected, Mathlib.Data.Complex.FiniteDimensional, Mathlib.Data.Finset.Max, Mathlib.Data.List.Permutation, Mathlib.Topology.Connected.Clopen。

- PASS `Bellman.SO2.MaxAt.eq_1`
- PASS `Bellman.SO2.exists_interleaved_supports`
- PASS `Bellman.SO2.exists_maxAt`
- PASS `Bellman.SO2.exists_shortest_order`
- PASS `Bellman.SO2.exists_shortest_order._proof_1`
- PASS `Bellman.SO2.exists_unseparated._proof_1`
- PASS `Bellman.SO2.isOpen_separated._proof_1`
- PASS `Bellman.SO2.isOpen_separated._proof_2`
- PASS `Bellman.SO2.isOpen_separated._proof_3`
- PASS `Bellman.SO2.isOpen_separated._proof_4`
- PASS `_private.Bellman.SO2.SupportOrder.0.Bellman.SO2.exists_unseparated`
- PASS `_private.Bellman.SO2.SupportOrder.0.Bellman.SO2.isClosed_maxAt`
- PASS `_private.Bellman.SO2.SupportOrder.0.Bellman.SO2.isOpen_separated`
- PASS `_private.Bellman.SO2.SupportOrder.0.Bellman.SO2.separated.eq_1`

### [Bellman.SO2.SupportOrientation](Bellman/SO2/SupportOrientation.lean)

直接匯入 Bellman.SO2.ExtremeChords, Bellman.SO2.PathLength。

- PASS `Bellman.SO2.cis_triple_signs`
- PASS `Bellman.SO2.cross.eq_1`
- PASS `Bellman.SO2.cross_cis`
- PASS `Bellman.SO2.support_extreme_triple_ccw`
- PASS `Bellman.SO2.support_triple_side_nonneg`
- PASS `Bellman.SO2.support_triple_side_nonneg._proof_1`
- PASS `_private.Bellman.SO2.SupportOrientation.0.Bellman.SO2.cross_cis_pos`
- PASS `_private.Bellman.SO2.SupportOrientation.0.Bellman.SO2.cross_coordinates`
- PASS `_private.Bellman.SO2.SupportOrientation.0.Bellman.SO2.side_eq_cross`
- PASS `_private.Bellman.SO2.SupportOrientation.0.Bellman.SO2.two_nonneg`

### [Bellman.SO2.SupportTilt](Bellman/SO2/SupportTilt.lean)

直接匯入 Bellman.SO2.FiniteBoundary, Bellman.SO2.Harmonic。

- PASS `Bellman.SO2.dot_cis_turn`
- PASS `Bellman.SO2.exists_strict_support_near`
- PASS `Bellman.SO2.expose_support_edge_ends`
- PASS `Bellman.SO2.extreme_face_eq_pair`
- PASS `Bellman.SO2.no_strict_support_at_edge_cut`
- PASS `Bellman.SO2.strict_support_after_tilt`
- PASS `Bellman.SO2.strict_support_angle_order`
- PASS `Bellman.SO2.strict_support_between`
- PASS `Bellman.SO2.strict_support_between_cut`
- PASS `Bellman.SO2.tangential_projection_ne`

### [Bellman.SO2.Triangle](Bellman/SO2/Triangle.lean)

直接匯入 Bellman.SO2.Model, Mathlib.Analysis.Convex.Combination, Mathlib.Tactic.FinCases。

- PASS `Bellman.SO2.closedHalfPlane.eq_1`
- PASS `Bellman.SO2.closedHalfPlane_convex`
- PASS `Bellman.SO2.closedTriangle.eq_1`
- PASS `Bellman.SO2.closedTriangle_eq_convexHull`
- PASS `Bellman.SO2.closedTriangle_eq_convexHull._proof_1`
- PASS `Bellman.SO2.closedTriangle_eq_convexHull._proof_2`
- PASS `Bellman.SO2.closedTriangle_eq_convexHull._proof_3`
- PASS `Bellman.SO2.closedTriangle_eq_convexHull._proof_4`
- PASS `Bellman.SO2.interior_halfPlane`
- PASS `Bellman.SO2.mem_closedTriangle`
- PASS `Bellman.SO2.mem_closedTriangle._proof_1`
- PASS `Bellman.SO2.mem_closedTriangle._proof_2`
- PASS `Bellman.SO2.support_convexHull_eq`
- PASS `Bellman.SO2.triangleInterior.eq_1`
- PASS `Bellman.SO2.triangleInterior_eq_convexHull_interior`
- PASS `Bellman.SO2.triangleInterior_eq_interior`
- PASS `Bellman.SO2.triangleInterior_eq_interior._proof_1`
- PASS `Bellman.SO2.triangleInterior_eq_interior._proof_2`
- PASS `Bellman.SO2.triangleVertices.eq_1`

### [Bellman.SO2.WeakMarkedBoundary](Bellman/SO2/WeakMarkedBoundary.lean)

直接匯入 Bellman.SO2.MarkedBoundary。

- PASS `Bellman.SO2.cyclic_weak_marked_traversal`
- PASS `_private.Bellman.SO2.WeakMarkedBoundary.0.Bellman.SO2.finite_angle_gap`

### [Bellman.Specialization.AngleChord](Bellman/Specialization/AngleChord.lean)

直接匯入 Bellman.Specialization.UniformCost, Bellman.Analysis.CircleBound, Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds, Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse, Mathlib.Tactic.LinearCombination。

- PASS `Bellman.Specialization.angle_cost_chord`
- PASS `Bellman.Specialization.angle_cost_sine`
- PASS `Bellman.Specialization.angle_parameters`
- PASS `Bellman.Specialization.chord_identity`

### [Bellman.Specialization.ClosedAngle](Bellman/Specialization/ClosedAngle.lean)

直接匯入 Bellman.Specialization.Limit。

- PASS `Bellman.Specialization.angleScore._proof_1`
- PASS `Bellman.Specialization.angleScore._proof_2`
- PASS `Bellman.Specialization.angleScore.eq_1`
- PASS `Bellman.Specialization.angleScore_continuousOn`
- PASS `Bellman.Specialization.angleScore_lipschitz`
- PASS `Bellman.Specialization.angleScore_of_pos`
- PASS `Bellman.Specialization.angleScore_tendsto_zero`
- PASS `Bellman.Specialization.angleScore_zero`
- PASS `_private.Bellman.Specialization.ClosedAngle.0.Bellman.Specialization.angle_pos`

### [Bellman.Specialization.Coordinates](Bellman/Specialization/Coordinates.lean)

直接匯入 Bellman.Specialization.Transfer。

- PASS `Bellman.Specialization.conjugate_length`
- PASS `Bellman.Specialization.conjugate_length._proof_1`
- PASS `Bellman.Specialization.old_operators`
- PASS `Bellman.Specialization.simultaneous_coordinates`

### [Bellman.Specialization.Limit](Bellman/Specialization/Limit.lean)

直接匯入 Bellman.Specialization.Thin。

- PASS `Bellman.SO2.legB.eq_1`
- PASS `Bellman.Specialization.asymptotic`
- PASS `Bellman.Specialization.estimate`
- PASS `Bellman.Specialization.formula`
- PASS `Bellman.Specialization.limit`
- PASS `Bellman.Specialization.near_zero`
- PASS `Bellman.Specialization.strip_limit`
- PASS `Bellman.Specialization.strip_limit._proof_4`
- PASS `Bellman.Specialization.value._proof_1`
- PASS `Bellman.Specialization.value._proof_2`
- PASS `Bellman.Specialization.value._proof_3`
- PASS `Bellman.Specialization.value.eq_1`

### [Bellman.Specialization.Revision](Bellman/Specialization/Revision.lean)

直接匯入 Bellman.Specialization.AngleChord, Bellman.Specialization.ThinConstants, Bellman.Specialization.UniformCost。


### [Bellman.Specialization.RightTriangle](Bellman/Specialization/RightTriangle.lean)

直接匯入 Bellman.Triangle.Escape。

- PASS `Bellman.SO2.supportCost.eq_1`
- PASS `Bellman.Specialization.compatible`
- PASS `Bellman.Specialization.normals`
- PASS `Bellman.Specialization.old_cost`
- PASS `Bellman.Specialization.right._proof_1`
- PASS `Bellman.Specialization.right.eq_1`
- PASS `Bellman.Specialization.rotate`
- PASS `Bellman.Specialization.support_smul`
- PASS `Bellman.Specialization.triangle._proof_2`
- PASS `Bellman.Specialization.triangle._proof_3`

### [Bellman.Specialization.Thin](Bellman/Specialization/Thin.lean)

直接匯入 Bellman.Specialization.Width, Bellman.Triangle.Existence。

- PASS `Bellman.Specialization.angle_lipschitz`
- PASS `Bellman.Specialization.direction_delta`
- PASS `Bellman.Specialization.direction_delta._proof_1`
- PASS `Bellman.Specialization.thin_D`
- PASS `Bellman.Specialization.thin_score`
- PASS `Bellman.Specialization.thin_window`

### [Bellman.Specialization.ThinConstants](Bellman/Specialization/ThinConstants.lean)

直接匯入 Bellman.Specialization.AngleChord。

- PASS `Bellman.SO2.legA.eq_1`
- PASS `Bellman.Specialization.angleScore_sine`
- PASS `Bellman.Specialization.angle_circle_bound`
- PASS `Bellman.Specialization.arcsin_sqrt_asymptotic`
- PASS `Bellman.Specialization.arcsin_sqrt_bound`
- PASS `Bellman.Specialization.closed_angle_maximum`
- PASS `Bellman.Specialization.closed_angle_minimum`
- PASS `Bellman.Specialization.closed_score_sine`
- PASS `Bellman.Specialization.closed_strip_limit`
- PASS `Bellman.Specialization.oldScore.eq_1`
- PASS `Bellman.Specialization.oldScore_zero`
- PASS `Bellman.Specialization.reciprocal_bound`
- PASS `Bellman.Specialization.threshold_asymptotic`
- PASS `Bellman.Specialization.threshold_error`
- PASS `Bellman.Specialization.value_continuousOn`
- PASS `Bellman.Specialization.width.eq_1`
- PASS `Bellman.Specialization.width_circle_bound`

### [Bellman.Specialization.Transfer](Bellman/Specialization/Transfer.lean)

直接匯入 Bellman.Specialization.ClosedAngle, Bellman.Triangle.Certified。

- PASS `Bellman.Specialization.old_optimality`
- PASS `Bellman.Specialization.passive_coordinates`
- PASS `Bellman.Specialization.right_inside`
- PASS `Bellman.Specialization.right_inside._proof_1`
- PASS `Bellman.Specialization.score_transfer`
- PASS `Bellman.Specialization.value_infimum`

### [Bellman.Specialization.UniformCost](Bellman/Specialization/UniformCost.lean)

直接匯入 Bellman.Specialization.Coordinates。

- PASS `Bellman.Specialization.angle_cost_bound`
- PASS `Bellman.Specialization.breadth.eq_1`
- PASS `Bellman.Specialization.zero_cost`

### [Bellman.Specialization.Width](Bellman/Specialization/Width.lean)

直接匯入 Bellman.Analysis.Reparam, Bellman.Triangle.Optimization, Bellman.Specialization.RightTriangle。

- PASS `Bellman.Specialization.D₀_pos`
- PASS `Bellman.Specialization.elbow._proof_1`
- PASS `Bellman.Specialization.elbow._proof_2`
- PASS `Bellman.Specialization.elbow.eq_1`
- PASS `Bellman.Specialization.elbow_norm`
- PASS `Bellman.Specialization.maximum_width`
- PASS `Bellman.Specialization.scale_width`
- PASS `Bellman.Specialization.scale_width._proof_1`
- PASS `Bellman.Specialization.strip`
- PASS `Bellman.Specialization.width_continuous`
- PASS `Bellman.Specialization.width_min`
- PASS `Bellman.Specialization.width_ratio`
- PASS `Bellman.Specialization.width_transform`

### [Bellman.Triangle.Adaptive](Bellman/Triangle/Adaptive.lean)

直接匯入 Bellman.Triangle.Escape, Bellman.SO2.Harmonic。

- PASS `Bellman.General.adaptive_face`
- PASS `Bellman.General.split_face`

### [Bellman.Triangle.AdjacentFace](Bellman/Triangle/AdjacentFace.lean)

直接匯入 Bellman.Triangle.AngularSplit, Bellman.Triangle.ClosedMarks。

- PASS `Bellman.General.adjacent_face`
- PASS `Bellman.General.open_cone`

### [Bellman.Triangle.AngularGrid](Bellman/Triangle/AngularGrid.lean)

直接匯入 Bellman.Certification.Finite, Bellman.Triangle.ProtectedFinite, Mathlib.MeasureTheory.Function.SpecialFunctions.Basic。

- PASS `Bellman.General.Forest.AngularMesh.connected`
- PASS `Bellman.General.sameWindow.between`
- PASS `Bellman.General.sameWindow.cut`
- PASS `Bellman.General.sameWindow.symm`
- PASS `Bellman.General.window_preserves`
- PASS `Bellman.General.window_width`
- PASS `_private.Bellman.Triangle.AngularGrid.0.Bellman.General.arg_cis_chart`

### [Bellman.Triangle.AngularRepresentatives](Bellman/Triangle/AngularRepresentatives.lean)

直接匯入 Bellman.Triangle.AngularGrid, Mathlib.Data.Real.Cardinality, Bellman.Triangle.AtomTail。

- PASS `Bellman.General.Forest.angular_grid`
- PASS `Bellman.General.Forest.window_contacts`
- PASS `Bellman.General.Forest.window_representatives`

### [Bellman.Triangle.AngularSplit](Bellman/Triangle/AngularSplit.lean)

直接匯入 Bellman.Triangle.Coherent, Bellman.Triangle.Adaptive。

- PASS `Bellman.General.angular_split`
- PASS `Bellman.General.weak_window_order`

### [Bellman.Triangle.ArcCandidate](Bellman/Triangle/ArcCandidate.lean)

直接匯入 Bellman.Triangle.TimeMeasure。

- PASS `Bellman.General.Forest.arc_candidate_upper`
- PASS `Bellman.General.Forest.joint_work_length`
- PASS `Bellman.General.timeLoad_integrable`
- PASS `Bellman.SO2.Rectifiable.eq_1`

### [Bellman.Triangle.ArcWindow](Bellman/Triangle/ArcWindow.lean)

直接匯入 Bellman.Triangle.CutApprox, Bellman.Triangle.AngularGrid。

- PASS `Bellman.General.Forest.AngularMesh.contacts`
- PASS `Bellman.General.Forest.AngularMesh.unique_support`
- PASS `Bellman.General.angleDistance.eq_1`
- PASS `Bellman.General.angleDistance_rotate`
- PASS `Bellman.General.arc_sign`
- PASS `Bellman.General.moving_arc_windows`

### [Bellman.Triangle.ArcWork](Bellman/Triangle/ArcWork.lean)

直接匯入 Bellman.Calibration.FTC, Bellman.Triangle.Speed, Bellman.Calibration.TailIntegrability。

- PASS `Bellman.General.arc_speed`
- PASS `Bellman.General.arc_work`
- PASS `Bellman.General.primitive_tail`

### [Bellman.Triangle.AtomTail](Bellman/Triangle/AtomTail.lean)

直接匯入 Bellman.Triangle.RescaleGrid, Mathlib.MeasureTheory.Measure.Regular。

- PASS `Bellman.General.countable_atoms`
- PASS `Bellman.General.finite_atomic_tail`
- PASS `Bellman.General.finite_atomic_tail._proof_1`
- PASS `Bellman.General.finite_atomic_tail._proof_2`
- PASS `Bellman.General.nonatomic_remainder`

### [Bellman.Triangle.Atomic](Bellman/Triangle/Atomic.lean)

直接匯入 Bellman.Triangle.Certified。

- PASS `Bellman.General.Forest.atomic_lower`
- PASS `Bellman.General.Forest.atomic_work`

### [Bellman.Triangle.AtomicMesh](Bellman/Triangle/AtomicMesh.lean)

直接匯入 Bellman.Triangle.ProtectedCertificate, Bellman.Triangle.CutApprox。

- PASS `Bellman.General.Forest.all_atoms_grid`
- PASS `Bellman.General.Forest.finite_protection`
- PASS `Bellman.General.Forest.no_finite_support_all_atoms`

### [Bellman.Triangle.Basic](Bellman/Triangle/Basic.lean)

直接匯入 Bellman.SO2.Triangle。

- PASS `Bellman.General.Forest.R.eq_1`
- PASS `Bellman.General.Forest.area`
- PASS `Bellman.General.Forest.balance`
- PASS `Bellman.General.Forest.ccw`
- PASS `Bellman.General.Forest.closed`
- PASS `Bellman.General.Forest.closed._proof_1`
- PASS `Bellman.General.Forest.closed._proof_2`
- PASS `Bellman.General.Forest.closed._proof_3`
- PASS `Bellman.General.Forest.independent`
- PASS `Bellman.General.Forest.inside`
- PASS `Bellman.General.Forest.mk.inj`
- PASS `Bellman.General.Forest.mk.injEq`
- PASS `Bellman.General.Forest.mk.sizeOf_spec`
- PASS `Bellman.General.Forest.pos`
- PASS `Bellman.General.Forest.projections`
- PASS `Bellman.General.Forest.sides`
- PASS `Bellman.General.Forest.third`
- PASS `Bellman.General.Forest.u.eq_1`
- PASS `Bellman.General.Forest.v.eq_1`
- PASS `Bellman.General.Forest.w.eq_1`
- PASS `Bellman.General.J.eq_1`
- PASS `Bellman.General.det.eq_1`
- PASS `Bellman.General.det_J`
- PASS `Bellman.General.eliminate`
- PASS `Bellman.General.norm_J`
- PASS `Bellman.General.orient`
- PASS `Bellman.General.solve`

### [Bellman.Triangle.Certified](Bellman/Triangle/Certified.lean)

直接匯入 Bellman.Triangle.Global, Bellman.Calibration.Assignment, Bellman.Calibration.Forces。

- PASS `Bellman.General.Forest.calibration_bound`
- PASS `Bellman.General.Forest.certified_bound`
- PASS `Bellman.General.Forest.dual`
- PASS `Bellman.General.Forest.global_optimality`
- PASS `Bellman.General.Forest.source.eq_1`
- PASS `Bellman.General.Forest.sum_source`
- PASS `Bellman.General.Forest.sum_source._proof_1`
- PASS `Bellman.General.Forest.sum_source._proof_2`
- PASS `Bellman.General.Forest.sum_support`
- PASS `Bellman.General.Forest.sum_support._proof_1`

### [Bellman.Triangle.Chord](Bellman/Triangle/Chord.lean)

直接匯入 Bellman.SO2.MarkedChronology, Bellman.SO2.FiniteBoundary, Bellman.Calibration.Measure。

- PASS `Bellman.General.actual_cut`
- PASS `Bellman.General.cut`
- PASS `Bellman.General.cut._proof_1`
- PASS `Bellman.General.tail_chord`
- PASS `Bellman.SO2.Contour.chronological_force_chord`
- PASS `Bellman.SO2.EndRemoval.drop_factor`
- PASS `_private.Bellman.Triangle.Chord.0.Bellman.SO2.Contour.filter_later_eq_drop`

### [Bellman.Triangle.CircleAllocation](Bellman/Triangle/CircleAllocation.lean)

直接匯入 Bellman.Triangle.GridCertificate, Bellman.Triangle.ContactPlan, Bellman.Calibration.Contacts。

- PASS `Bellman.General.Forest.extend_circle`
- PASS `Bellman.General.circle_measures`
- PASS `Bellman.General.measurable_retract`
- PASS `Bellman.General.retractCircle.eq_1`

### [Bellman.Triangle.CircleCuts](Bellman/Triangle/CircleCuts.lean)

直接匯入 Bellman.Triangle.WindowTail, Bellman.Triangle.ProtectedFinite。

- PASS `Bellman.General.circle_crossing`
- PASS `Bellman.General.circle_crossing._proof_1`
- PASS `Bellman.General.uniform_circle_cuts`
- PASS `Bellman.General.uniform_circle_cuts._proof_1`
- PASS `Bellman.General.uniform_circle_cuts._proof_2`

### [Bellman.Triangle.ClosedMarks](Bellman/Triangle/ClosedMarks.lean)

直接匯入 Bellman.Triangle.Coherent, Bellman.Certification.Angular, Bellman.Geometry.ChainTimes。

- PASS `Bellman.General.coherent_closed_marks`
- PASS `Bellman.General.same_vertex_slot`
- PASS `Bellman.General.seam_tilt`
- PASS `Bellman.General.witness_arc`
- PASS `Bellman.General.witness_arc._proof_1`
- PASS `Bellman.General.witness_arc._proof_10`
- PASS `Bellman.General.witness_arc._proof_11`
- PASS `Bellman.General.witness_arc._proof_12`
- PASS `Bellman.General.witness_arc._proof_13`
- PASS `Bellman.General.witness_arc._proof_14`
- PASS `Bellman.General.witness_arc._proof_15`
- PASS `Bellman.General.witness_arc._proof_16`
- PASS `Bellman.General.witness_arc._proof_17`
- PASS `Bellman.General.witness_arc._proof_18`
- PASS `Bellman.General.witness_arc._proof_2`
- PASS `Bellman.General.witness_arc._proof_3`
- PASS `Bellman.General.witness_arc._proof_4`
- PASS `Bellman.General.witness_arc._proof_5`
- PASS `Bellman.General.witness_arc._proof_6`
- PASS `Bellman.General.witness_arc._proof_7`
- PASS `Bellman.General.witness_arc._proof_8`
- PASS `Bellman.General.witness_arc._proof_9`

### [Bellman.Triangle.Coherent](Bellman/Triangle/Coherent.lean)

直接匯入 Bellman.Triangle.Simultaneous。

- PASS `Bellman.General.coherent_marks`

### [Bellman.Triangle.ContactLength](Bellman/Triangle/ContactLength.lean)

直接匯入 Bellman.Triangle.Sharp, Bellman.Triangle.Certified。

- PASS `Bellman.General.Forest.contact_length`

### [Bellman.Triangle.ContactPlan](Bellman/Triangle/ContactPlan.lean)

直接匯入 Bellman.Triangle.JointEquality, Mathlib.Probability.Kernel.Composition.MeasureCompProd。

- PASS `Bellman.General.contactPlan_equality`
- PASS `Bellman.General.contactPlan_marginal`
- PASS `Bellman.General.unitRotation.eq_1`
- PASS `Bellman.General.unitRotation_ae`
- PASS `Bellman.General.unitRotation_measurable`
- PASS `Bellman.General.unitRotation_unit`

### [Bellman.Triangle.Contour](Bellman/Triangle/Contour.lean)

直接匯入 Bellman.Triangle.Chord, Bellman.Triangle.Certified。

- PASS `Bellman.General.Forest.contour_certificate`
- PASS `Bellman.General.integral_balance`
- PASS `Bellman.General.prefix_of_chords`
- PASS `_private.Bellman.Triangle.Contour.0.Bellman.General.list_sum`

### [Bellman.Triangle.CutApprox](Bellman/Triangle/CutApprox.lean)

直接匯入 Bellman.Triangle.CircleCuts。

- PASS `Bellman.General.crossing_cell`
- PASS `Bellman.General.moving_circle_cuts`
- PASS `Bellman.General.splitCut_error`
- PASS `Bellman.General.two_splitCut_error`

### [Bellman.Triangle.Diameter](Bellman/Triangle/Diameter.lean)

直接匯入 Bellman.Triangle.Scale, Bellman.SO2.Rotations, Mathlib.Analysis.Normed.Module.Convex。

- PASS `Bellman.General.Forest.diameter_pos`
- PASS `Bellman.General.Forest.dist_le`
- PASS `Bellman.General.Forest.dist_le._proof_1`
- PASS `Bellman.General.Forest.dist_le._proof_2`
- PASS `Bellman.General.Forest.longest`
- PASS `Bellman.General.Forest.matrix_poses`
- PASS `Bellman.General.Forest.maximal_pair`
- PASS `Bellman.General.Forest.maximal_pair._proof_1`
- PASS `Bellman.General.Forest.maximal_pair._proof_2`
- PASS `Bellman.General.Forest.normal_values`
- PASS `Bellman.General.Forest.pair`
- PASS `Bellman.General.Forest.point`
- PASS `Bellman.General.Forest.segment_score`
- PASS `Bellman.General.Forest.strict_dist`
- PASS `Bellman.General.Forest.sum_normals`
- PASS `Bellman.General.Forest.vertices`

### [Bellman.Triangle.Directed](Bellman/Triangle/Directed.lean)

直接匯入 Bellman.Triangle.ProfileCertificate, Bellman.Triangle.FixedMask。

- PASS `Bellman.General.Forest.directed_iff`
- PASS `Bellman.General.Located.value`
- PASS `Bellman.General.TraceBlock.total`
- PASS `Bellman.General.rebase_chord`

### [Bellman.Triangle.DiscreteWork](Bellman/Triangle/DiscreteWork.lean)

直接匯入 Bellman.Triangle.GridExistence, Bellman.Calibration.DiscreteSharp。

- PASS `Bellman.General.Forest.assigned_tail_work`
- PASS `Bellman.General.finite_tail_work`
- PASS `Bellman.General.finite_tail_work._proof_1`
- PASS `Bellman.General.finite_tail_work._proof_2`
- PASS `Bellman.General.sharp_strict_step`
- PASS `Bellman.General.virtual_discrete_sharp`

### [Bellman.Triangle.Escape](Bellman/Triangle/Escape.lean)

直接匯入 Bellman.Triangle.Basic, Bellman.SO2.Approximation。

- PASS `Bellman.General.Forest.criterion`
- PASS `Bellman.General.Forest.criterion._proof_1`
- PASS `Bellman.General.Forest.criterion._proof_2`
- PASS `Bellman.General.Forest.escape_curve`
- PASS `Bellman.General.Forest.fit`
- PASS `Bellman.General.Forest.fit._proof_1`
- PASS `Bellman.General.Forest.fit._proof_2`
- PASS `Bellman.General.Forest.fit._proof_3`
- PASS `Bellman.General.Forest.hull`
- PASS `Bellman.General.Forest.le_m`
- PASS `Bellman.General.Forest.m.eq_1`
- PASS `Bellman.General.Forest.minimum`
- PASS `Bellman.General.Forest.moving`
- PASS `Bellman.General.Forest.moving._proof_1`
- PASS `Bellman.General.Forest.nonneg`
- PASS `Bellman.General.Forest.phi.eq_1`
- PASS `Bellman.General.support_cont`
- PASS `Bellman.General.support_diff`
- PASS `Bellman.General.transform`

### [Bellman.Triangle.Existence](Bellman/Triangle/Existence.lean)

直接匯入 Bellman.Triangle.Optimization, Bellman.Analysis.Reparam。

- PASS `Bellman.General.Forest.continuous_E`
- PASS `Bellman.General.Forest.existence`
- PASS `Bellman.General.Forest.glue`
- PASS `Bellman.General.Forest.sharp_normalized`
- PASS `Bellman.General.Forest.unit_score`

### [Bellman.Triangle.FirstContact](Bellman/Triangle/FirstContact.lean)

直接匯入 Bellman.Triangle.ContactLength。

- PASS `Bellman.General.extend_interval`
- PASS `Bellman.General.first_contact`
- PASS `Bellman.General.tail_endpoints`
- PASS `Bellman.General.tail_endpoints._proof_1`

### [Bellman.Triangle.FixedMask](Bellman/Triangle/FixedMask.lean)

直接匯入 Bellman.Triangle.TraceMask, Bellman.Calibration.MaskCode。

- PASS `Bellman.General.TraceBlock.fixed_mask`
- PASS `Bellman.General.TraceBlock.fixed_mask._proof_1`
- PASS `Bellman.General.TraceBlock.fixed_mask._proof_2`
- PASS `Bellman.General.TraceBlock.fixed_weights`
- PASS `Bellman.General.TraceBlock.fixed_weights._proof_1`
- PASS `Bellman.General.TraceBlock.fixed_weights._proof_2`
- PASS `Bellman.General.TraceBlock.fixed_weights._proof_3`
- PASS `Bellman.General.TraceBlock.fixed_weights._proof_4`

### [Bellman.Triangle.ForestSimilarity](Bellman/Triangle/ForestSimilarity.lean)

直接匯入 Bellman.Triangle.Existence。

- PASS `Bellman.General.Forest.similar._proof_1`
- PASS `Bellman.General.Forest.similar_D`
- PASS `Bellman.General.Forest.similar_E`
- PASS `Bellman.General.Forest.similar_K`
- PASS `Bellman.General.Forest.similar_K._proof_5`
- PASS `Bellman.General.Forest.similar_R`
- PASS `Bellman.General.Forest.similar_m`
- PASS `Bellman.General.Forest.similar_m_image`
- PASS `Bellman.General.Forest.similar_normals`
- PASS `Bellman.General.Forest.similar_phi`
- PASS `Bellman.General.simPoint.eq_1`
- PASS `Bellman.General.simPoint_det`
- PASS `_private.Bellman.Triangle.ForestSimilarity.0.Bellman.General.det_mul`
- PASS `_private.Bellman.Triangle.ForestSimilarity.0.Bellman.General.det_smul`
- PASS `_private.Bellman.Triangle.ForestSimilarity.0.Bellman.General.j_mul`
- PASS `_private.Bellman.Triangle.ForestSimilarity.0.Bellman.General.j_smul`
- PASS `_private.Bellman.Triangle.ForestSimilarity.0.Bellman.General.simAffine._proof_2`
- PASS `_private.Bellman.Triangle.ForestSimilarity.0.Bellman.General.simAffine._proof_3`
- PASS `_private.Bellman.Triangle.ForestSimilarity.0.Bellman.General.simAffine._proof_4`
- PASS `_private.Bellman.Triangle.ForestSimilarity.0.Bellman.General.simAffine_apply`
- PASS `_private.Bellman.Triangle.ForestSimilarity.0.Bellman.General.simPoint_sub`
- PASS `_private.Bellman.Triangle.ForestSimilarity.0.Bellman.General.support_smul_dir`

### [Bellman.Triangle.GapEnvelope](Bellman/Triangle/GapEnvelope.lean)

直接匯入 Bellman.Triangle.Directed。

- PASS `Bellman.General.Forest.fixed_envelope`
- PASS `Bellman.General.Forest.fixed_envelope._proof_1`
- PASS `Bellman.General.TraceBlock.prefix_key`
- PASS `Bellman.General.TraceBlock.prefix_key._proof_1`
- PASS `Bellman.General.code_balance`
- PASS `Bellman.General.columnCode.eq_1`
- PASS `Bellman.General.maskKey_complement`

### [Bellman.Triangle.Global](Bellman/Triangle/Global.lean)

直接匯入 Bellman.Triangle.Scale, Bellman.Triangle.Lower。

- PASS `Bellman.General.Forest.from_escaping_chains`
- PASS `Bellman.General.Forest.lower_E`
- PASS `Bellman.General.Forest.optimal`
- PASS `Bellman.General.Forest.sandwich`

### [Bellman.Triangle.Grid](Bellman/Triangle/Grid.lean)

直接匯入 Bellman.Triangle.Mesh。

- PASS `Bellman.General.Forest.contact_neighborhood`
- PASS `Bellman.General.Forest.grid`
- PASS `Bellman.General.Forest.grid_mass`
- PASS `Bellman.General.Forest.preserves.eq_1`
- PASS `Bellman.General.Forest.protected_grid`
- PASS `Bellman.General.choose_cell`

### [Bellman.Triangle.GridAlmost](Bellman/Triangle/GridAlmost.lean)

直接匯入 Bellman.Triangle.GridCertificate。

- PASS `Bellman.General.Forest.FinitelyCertified.toCertified`
- PASS `Bellman.General.Forest.certified_nonpos`
- PASS `Bellman.General.Forest.grid_certificate_ae`
- PASS `Bellman.General.Forest.grid_certificate_ae._proof_1`
- PASS `Bellman.General.Forest.grid_finitelyCertified_ae`
- PASS `Bellman.General.Forest.grid_finitelyCertified_ae._proof_1`
- PASS `Bellman.General.Forest.pruned_grid_certificate`
- PASS `Bellman.General.Forest.pruned_grid_finitelyCertified`
- PASS `Bellman.General.cellAverage_contact_ae`
- PASS `Bellman.General.prune_grid`
- PASS `Bellman.General.prune_grid._proof_1`
- PASS `Bellman.General.prune_grid._proof_2`

### [Bellman.Triangle.GridCertificate](Bellman/Triangle/GridCertificate.lean)

直接匯入 Bellman.Triangle.RescaleGrid。

- PASS `Bellman.General.Forest.grid_certificate`
- PASS `Bellman.General.Forest.grid_certificate._proof_1`
- PASS `Bellman.General.Forest.mesh_grid_certificate`
- PASS `Bellman.General.cellAverage.eq_1`
- PASS `Bellman.General.cellAverage_assigned`
- PASS `Bellman.General.cellAverage_contact`
- PASS `Bellman.General.cellAverage_integral`
- PASS `Bellman.General.cellAverage_nonneg`
- PASS `Bellman.General.cellAverage_quadrature`
- PASS `Bellman.General.cellAverage_sum`
- PASS `Bellman.General.cellAverage_sum._proof_1`
- PASS `Bellman.General.cell_integral_sum`
- PASS `Bellman.General.gridLift.eq_1`
- PASS `Bellman.General.gridLift_at`
- PASS `Bellman.General.gridLift_integral`
- PASS `Bellman.General.gridLift_measurable`
- PASS `Bellman.General.measurable_assigned`

### [Bellman.Triangle.GridExistence](Bellman/Triangle/GridExistence.lean)

直接匯入 Bellman.Triangle.GridAlmost, Bellman.Triangle.Grid。

- PASS `Bellman.General.Forest.finite_grid_exists`
- PASS `Bellman.General.Forest.finite_grid_exists_finitelyCertified`
- PASS `Bellman.General.Forest.finite_pushforward_support`
- PASS `Bellman.General.Forest.integrable_source_comp`

### [Bellman.Triangle.GridLimit](Bellman/Triangle/GridLimit.lean)

直接匯入 Bellman.Triangle.GridExistence。

- PASS `Bellman.General.Forest.Certified.finite_limit`
- PASS `Bellman.General.Forest.grid_limit_lower`

### [Bellman.Triangle.JointEquality](Bellman/Triangle/JointEquality.lean)

直接匯入 Bellman.Triangle.JointLaw。

- PASS `Bellman.General.Forest.joint_equality`

### [Bellman.Triangle.JointLaw](Bellman/Triangle/JointLaw.lean)

直接匯入 Bellman.Triangle.FirstContact, Bellman.Calibration.EqualityMeasure。

- PASS `Bellman.General.Forest.select_contacts`
- PASS `Bellman.General.source_law`
- PASS `Bellman.General.source_law._proof_1`

### [Bellman.Triangle.Lower](Bellman/Triangle/Lower.lean)

直接匯入 Mathlib.Topology.ContinuousMap.Compact, Bellman.Triangle.Escape, Bellman.SO2.ExtremeTraversal。

- PASS `Bellman.General.Forest.all_curves`
- PASS `Bellman.General.Forest.continuous_score`
- PASS `Bellman.General.Forest.lower`
- PASS `Bellman.General.Forest.near`
- PASS `Bellman.General.Forest.per_nonneg`
- PASS `Bellman.General.Forest.reduce`
- PASS `Bellman.General.compact_nodes`
- PASS `Bellman.General.inflate`
- PASS `Bellman.General.nodes.eq_1`

### [Bellman.Triangle.MarkProjection](Bellman/Triangle/MarkProjection.lean)

直接匯入 Bellman.Triangle.Coherent, Bellman.Geometry.Interleave, Bellman.Geometry.Markers。

- PASS `Bellman.General.cyclic_whole_block_prefix`
- PASS `Bellman.General.endpoint_choice_compatible`
- PASS `Bellman.General.expanded_time_sorted`
- PASS `Bellman.General.mem_expanded_blocks`
- PASS `Bellman.General.mem_expanded_blocks._proof_1`
- PASS `Bellman.General.mem_expanded_blocks._proof_2`
- PASS `Bellman.General.mem_expanded_blocks._proof_3`
- PASS `Bellman.General.monotone_endpoint_choice`
- PASS `Bellman.General.whole_block_prefix`
- PASS `Bellman.General.whole_block_prefix._proof_1`
- PASS `Bellman.General.whole_block_prefix._proof_2`
- PASS `Bellman.General.whole_block_prefix._proof_3`
- PASS `Bellman.General.whole_block_prefix_perm`
- PASS `Bellman.General.whole_block_prefix_perm._proof_1`

### [Bellman.Triangle.Maximum](Bellman/Triangle/Maximum.lean)

直接匯入 Bellman.Triangle.Lower, Bellman.Analysis.Compact。

- PASS `Bellman.General.Forest.compare_score`
- PASS `Bellman.General.Forest.compare_score._proof_2`
- PASS `Bellman.General.Forest.continuous_D`
- PASS `Bellman.General.Forest.discrepancy._proof_1`
- PASS `Bellman.General.Forest.discrepancy.eq_1`
- PASS `Bellman.General.Forest.limit_maximizer`
- PASS `Bellman.General.Forest.maximum`
- PASS `Bellman.General.Forest.stability`

### [Bellman.Triangle.Mesh](Bellman/Triangle/Mesh.lean)

直接匯入 Bellman.Calibration.Approximation, Bellman.Triangle.Certified, Mathlib.MeasureTheory.Measure.Regular。

- PASS `Bellman.General.Forest.joint_error`
- PASS `Bellman.General.Forest.joint_error._proof_1`
- PASS `Bellman.General.Forest.mesh_prefix`
- PASS `Bellman.General.Forest.perimeter.eq_1`
- PASS `Bellman.General.cut_error`
- PASS `Bellman.General.small_windows`

### [Bellman.Triangle.MeshTotal](Bellman/Triangle/MeshTotal.lean)

直接匯入 Bellman.Triangle.CircleCuts, Bellman.Triangle.GridLimit。

- PASS `Bellman.General.Forest.mesh_total`

### [Bellman.Triangle.OptimalLimit](Bellman/Triangle/OptimalLimit.lean)

直接匯入 Bellman.Triangle.Existence, Bellman.Analysis.ArcParameter。

- PASS `Bellman.General.Forest.normalize_optimal`
- PASS `Bellman.General.Forest.optimal_subsequence`

### [Bellman.Triangle.Optimization](Bellman/Triangle/Optimization.lean)

直接匯入 Bellman.Triangle.Maximum, Bellman.Triangle.Scale。

- PASS `Bellman.General.Forest.attained_of_unit`
- PASS `Bellman.General.Forest.ratio_of_unit`
- PASS `Bellman.General.Forest.translate_score`
- PASS `Bellman.General.homogeneous_bound`
- PASS `Bellman.General.normalized_real`
- PASS `Bellman.General.normalized_rect`
- PASS `Bellman.General.scale_real`

### [Bellman.Triangle.Origin](Bellman/Triangle/Origin.lean)

直接匯入 Bellman.Triangle.Directed。

- PASS `Bellman.General.envelope_difference`
- PASS `Bellman.General.split_origin`
- PASS `Bellman.General.split_rebase`

### [Bellman.Triangle.PlacedArc](Bellman/Triangle/PlacedArc.lean)

直接匯入 Bellman.Triangle.Sagitta。

- PASS `Bellman.General.placed_sagitta_max`
- PASS `Bellman.General.placed_sagitta_midpoint`
- PASS `Bellman.General.placed_two_arc_attains`
- PASS `Bellman.General.placed_two_arc_bound`
- PASS `Bellman.General.placed_two_arc_bound._proof_1`
- PASS `Bellman.General.placed_two_arc_bound._proof_2`

### [Bellman.Triangle.Profile](Bellman/Triangle/Profile.lean)

直接匯入 Bellman.Triangle.AngularSplit, Bellman.Triangle.Chord, Bellman.Certification.Angular。

- PASS `Bellman.General.G.eq_1`
- PASS `Bellman.General.g_integral`
- PASS `Bellman.General.profile._proof_1`
- PASS `Bellman.General.profile_split`
- PASS `Bellman.General.separated_integral`

### [Bellman.Triangle.ProfileCertificate](Bellman/Triangle/ProfileCertificate.lean)

直接匯入 Bellman.Triangle.ProfileWork。

- PASS `Bellman.General.Forest.ProfileCertificate._proof_1`
- PASS `Bellman.General.Forest.ProfileCertificate._proof_2`
- PASS `Bellman.General.Forest.profile_bound`
- PASS `Bellman.General.Forest.profile_bound._proof_3`
- PASS `Bellman.General.Forest.profile_bound._proof_4`
- PASS `Bellman.General.Forest.profile_bound._proof_5`
- PASS `Bellman.General.Forest.profile_lower`

### [Bellman.Triangle.ProfileChord](Bellman/Triangle/ProfileChord.lean)

直接匯入 Bellman.Triangle.Profile。

- PASS `Bellman.General.Located._proof_1`
- PASS `Bellman.General.angular_tail`
- PASS `Bellman.General.angular_tail._proof_2`
- PASS `Bellman.General.angular_tail_fixed`
- PASS `Bellman.General.prefix_angle`
- PASS `Bellman.General.restore_seam`

### [Bellman.Triangle.ProfileWork](Bellman/Triangle/ProfileWork.lean)

直接匯入 Bellman.Triangle.Pushforward, Bellman.Triangle.TraceMask, Bellman.Triangle.Certified。

- PASS `Bellman.General.Forest.profile_identity`
- PASS `Bellman.General.Forest.profile_work`
- PASS `Bellman.General.full_generators`
- PASS `Bellman.General.list_work_integral`

### [Bellman.Triangle.ProtectedCertificate](Bellman/Triangle/ProtectedCertificate.lean)

直接匯入 Bellman.Triangle.AngularRepresentatives, Bellman.Triangle.MeshTotal。

- PASS `Bellman.General.Forest.exists_protected_finite_witness`
- PASS `Bellman.General.Forest.exists_protected_finitelyCertified`
- PASS `Bellman.General.Forest.protected_finite_witness`
- PASS `Bellman.General.Forest.protected_finite_witness._proof_1`
- PASS `Bellman.General.Forest.protected_finite_witness._proof_2`

### [Bellman.Triangle.ProtectedFinite](Bellman/Triangle/ProtectedFinite.lean)

直接匯入 Bellman.Triangle.GridExistence, Bellman.Triangle.Grid。

- PASS `Bellman.General.Forest.protected_atom_average`
- PASS `Bellman.General.Forest.protected_atom_average._proof_1`
- PASS `Bellman.General.Forest.protected_atom_integral`
- PASS `Bellman.General.Forest.protected_atom_mass`
- PASS `Bellman.General.Forest.protected_fiber`
- PASS `Bellman.General.Forest.separated_protected_grid`

### [Bellman.Triangle.Pushforward](Bellman/Triangle/Pushforward.lean)

直接匯入 Bellman.Triangle.SourceChord, Mathlib.MeasureTheory.Function.SpecialFunctions.Basic。

- PASS `Bellman.General.Forest.measurable_lifted_ray`
- PASS `Bellman.General.measurable_liftAngle`
- PASS `Bellman.General.measurable_liftAngle._proof_1`
- PASS `Bellman.General.measurable_liftAngle._proof_2`
- PASS `Bellman.General.measurable_liftAngle._proof_3`
- PASS `Bellman.General.profile_load`

### [Bellman.Triangle.RescaleGrid](Bellman/Triangle/RescaleGrid.lean)

直接匯入 Bellman.Triangle.Mesh, Mathlib.Topology.Algebra.Order.LiminfLimsup。

- PASS `Bellman.General.Forest.normalized_mesh_prefix`
- PASS `Bellman.General.normalize_force`
- PASS `Bellman.General.normalize_tendsto`
- PASS `Bellman.General.normalized_error_tendsto`
- PASS `Bellman.General.normalized_force_error`
- PASS `Bellman.General.normalized_uniform_tendsto`
- PASS `Bellman.General.scaled_mass_integral`

### [Bellman.Triangle.Sagitta](Bellman/Triangle/Sagitta.lean)

直接匯入 Bellman.Calibration.Angles, Bellman.Calibration.Cuts, Bellman.SO2.PathLength, Mathlib.Analysis.Normed.Module.Convex。

- PASS `Bellman.General.chordPoint.eq_1`
- PASS `Bellman.General.hull_distance`
- PASS `Bellman.General.peak`
- PASS `Bellman.General.projection`
- PASS `Bellman.General.sagitta`
- PASS `Bellman.General.two_arcs`

### [Bellman.Triangle.Scale](Bellman/Triangle/Scale.lean)

直接匯入 Bellman.Triangle.Escape, Bellman.SO2.PathLength。

- PASS `Bellman.General.Forest.bounded`
- PASS `Bellman.General.Forest.candidate`
- PASS `Bellman.General.Forest.feasible`
- PASS `Bellman.General.Forest.positive_segment`
- PASS `Bellman.General.Forest.scale_score`
- PASS `Bellman.General.Forest.scale_score._proof_2`
- PASS `Bellman.General.Forest.similarity`
- PASS `Bellman.General.Forest.similarity._proof_2`
- PASS `Bellman.General.Forest.upper`
- PASS `Bellman.General.scale._proof_1`
- PASS `Bellman.General.scale_length`
- PASS `Bellman.General.scale_length_le`
- PASS `Bellman.General.scale_length_le._proof_2`
- PASS `Bellman.General.scale_length_le._proof_3`
- PASS `Bellman.General.scale_rect`

### [Bellman.Triangle.Sharp](Bellman/Triangle/Sharp.lean)

直接匯入 Bellman.Triangle.ArcWork, Bellman.Triangle.Basic。

- PASS `Bellman.General.Forest.normal_span`
- PASS `Bellman.General.sharp_arc`

### [Bellman.Triangle.Simultaneous](Bellman/Triangle/Simultaneous.lean)

直接匯入 Bellman.Geometry.WeakAngles, Bellman.Geometry.Contacts。

- PASS `Bellman.General.simultaneous_marks`
- PASS `Bellman.General.strictify_marks`

### [Bellman.Triangle.SourceChord](Bellman/Triangle/SourceChord.lean)

直接匯入 Bellman.Triangle.ProfileChord, Bellman.Triangle.JointLaw, Bellman.Geometry.Traversal。

- PASS `Bellman.General.Forest.load.eq_1`
- PASS `Bellman.General.Forest.source_chord`
- PASS `Bellman.General.Forest.source_chord_at`
- PASS `Bellman.General.Forest.source_chord_at._proof_3`
- PASS `Bellman.General.Forest.source_chord_fixed`
- PASS `Bellman.General.Forest.source_geometry`
- PASS `Bellman.General.edge_origin`
- PASS `Bellman.General.liftAngle._proof_1`
- PASS `Bellman.General.liftAngle._proof_2`
- PASS `Bellman.General.liftAngle_spec`

### [Bellman.Triangle.Speed](Bellman/Triangle/Speed.lean)

直接匯入 Bellman.Calibration.Velocity, Bellman.SO2.Model, Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus, Mathlib.Data.ENNReal.BigOperators。

- PASS `Bellman.General.speed_of_length`

### [Bellman.Triangle.TimeMeasure](Bellman/Triangle/TimeMeasure.lean)

直接匯入 Bellman.Triangle.JointLaw, Mathlib.MeasureTheory.VectorMeasure.WithDensity。

- PASS `Bellman.General.Forest.joint_work`
- PASS `Bellman.General.Forest.source_time_data`
- PASS `Bellman.General.timeLoad.eq_1`
- PASS `Bellman.General.timeLoad_apply`
- PASS `Bellman.General.timeLoad_balance`
- PASS `Bellman.General.timeLoad_tail`
- PASS `Bellman.General.timeLoad_tails_ae`
- PASS `Bellman.General.timeLoad_variation`

### [Bellman.Triangle.TraceMask](Bellman/Triangle/TraceMask.lean)

直接匯入 Bellman.Triangle.ProfileChord, Bellman.Calibration.GapCuts。

- PASS `Bellman.General.TraceBlock.force`
- PASS `Bellman.General.TraceBlock.masks`
- PASS `Bellman.General.TraceBlock.masks._proof_1`
- PASS `Bellman.General.TraceBlock.masks._proof_2`

### [Bellman.Triangle.WindowTail](Bellman/Triangle/WindowTail.lean)

直接匯入 Bellman.Triangle.AtomTail。

- PASS `Bellman.General.protected_windows`
- PASS `Bellman.General.two_window_cut_error`
