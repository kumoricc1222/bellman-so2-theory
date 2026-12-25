# C1～C8 定理對照與驗收範圍

下表採用交接包 spec/Bellman_SO2_Formal_Proof_ZH_C1-C8.tex 的 eq:proof-0001 至 0011。行號指原始 TeX。章節細項仍需與 [適用範圍](OPEN.md) 合讀。文末列出每個模組的檔案、直接依賴及核心檢查結果。命名空間以 Bellman.General.Forest 為主，舊引理在 Bellman.SO2，特化在 Bellman.Specialization。

|原稿及命題|一般化、前提與主要 Lean 入口|模組（省略 Bellman）|
|---|---|---|
|C1 (3.1) L43 森林與面積|任意三點非共線，orient 重排後 ccw。balance、independent、normal_span、sides、projections、area、normal_values、sum_normals 給出三個加權外法向及二倍面積。|Triangle.Basic、Diameter|
|C1 (3.2) L58 正旋轉及平衡|通用部分用單位複數。直角族在 0 < z ≤ 1/2 核對 compatible 及舊模型的支撐式。|SO2.Rotations、Specialization.RightTriangle|
|C1 (3.3) L60 嚴格容納|solve、eliminate 以非零行列式及平衡解嚴格不等式。開內部以嚴格半平面表示。|Triangle.Basic、Escape|
|C1 (3.4) L68 旋轉後的支撐和|對非空緊集以三個旋轉加權法向計算 phi。平移項因平衡而抵消。|Triangle.Escape、Scale|
|C1 (3.5) L71 取最小與逃逸|criterion、escape_curve 從無嚴格容納得到 m ≥ R，允許相切，凸包不改變支撐。|Triangle.Escape|
|C2 (3.6) L100 最短長度|lsc_length、continuous_initial、represent、compact_normalized、maximum、existence 證 D > 0、E = R/D 及實現。stability、continuous_D、continuous_E、limit_maximizer 控制參數變動及極限。|Analysis.Variation、Reparam、Compact，Triangle.Maximum、Optimization、Existence|
|C2 (3.7) L120 薄端|條帶寬度極值及存在，angle_lipschitz 在正邊角域，thin_D、limit、asymptotic、strip_limit 證比值極限、O(z) 餘項及給定收斂子列的極限性質。|Specialization.Width、Thin、Limit|
|C3 最短開放走訪|有限節點捷徑、真極點循環、交叉反轉、兩端刪除使用舊幾何證明。distinctEndOrders_length 計算固定首點後 k−1 個相異點的 2^(k−2) 個原始選項，k ≥ 2。|SO2.ExtremeTraversal、Crossing、FiniteBoundary、GeometricBoundaryOrder、Chronological，Geometry.Counting|
|C4 平行支撐|width_of_det、interleaved_of_width 由正面積的投影寬度導出交錯支撐。|Geometry.Traversal、SO2.SupportOrder|
|C4.1 展開|simultaneous_marks 對真極點最短序、非嚴格支撐切點、按角和端點側排序的相異標記給出分塊實現。adaptive_face 對兩個不交緊集在閉窗兩端交換優勢，證有共支撐方向。|Triangle.Simultaneous、Adaptive，Geometry.WeakAngles、Markers、Contacts、EdgeBlocks、Transitions、Refinement|
|C4.2 低維凸包|dist_le、strict_dist、segment_score 給出最長邊給出的直徑上界、內部嚴格界及線段的 R d / d_T，另處理單點。|Triangle.Diameter|
|C5 (3.8) L225 尾力做功|有限平衡力的分部求和，assigned_integrable、assigned_measure_bound、certified_bound 對有限非負測度與可測真支撐分配導出齊次界。|Calibration.Forces、Assignment、Measure、Contacts，Triangle.Certified|
|C5.1 共同權重|surviving_nonempty_iff 及 CalibrationAt 要求每條合格路徑的一套分配同時控制全部真前綴。atomic_lower 為有限來源輸入。|Calibration.Cuts、Triangle.Atomic、Certified|
|C6 累積弦|chronological_force_chord、actual_cut、prefix_of_chords、contour_certificate。後者要求已標號的兩端刪除序及所有指定區塊的弦界。|Triangle.Chord、Contour|
|C6.1 切口遮罩|binary_gap_mask 處理離散空隙，補集變號使用平衡。連續切口已接到 profile_lower，見本輪補證。|Calibration.Angles、Cuts、Triangle.Contour|
|C6.2 弧與弦|常密度積分，有限凸包差界，sagitta、peak、two_arcs 在局部對稱角座標給出弧弦誤差。|Calibration.ArcIntegral、Approximation，Triangle.Sagitta|
|C6.3 近似|protected_grid、grid_mass、small_windows、cut_error、joint_error、mesh_prefix。保護可測集合外用有限代表，在假設的網格誤差下同時控制前綴。|Triangle.Grid、Mesh|
|C6.4 (3.9) L293 等號及連續做功|calibration_equality_iff，arc_speed、primitive_tail、arc_work 對實線上 1-Lipschitz 路徑、有界可測平衡來源及合法區間時刻證速率與積分恆等式。sharp_arc 和 contact_length 從給定的聯合分布與幾乎處處等號導出 L = R μ(univ)。|Calibration.Equality、EqualityMeasure、Tail、TailIntegrability、FTC，Triangle.Speed、ArcWork、Sharp、ContactLength|
|C7 (3.10) L345 全角可行|interpolate、angular_window、angular_escape 給正弦插值和端點判準。finite_check 對至少兩個不同點的有限集提供完備有限檢查。arc_support、stationary_value、phase_escape 用於具覆蓋證明的相位。|Certification.Angular、Events、Finite、Phases|
|C7 參數盒|任意參數型別、閉盒及收縮條件，common_contraction 和 cover_roots 區別同一收縮映射與單純交疊。|Certification.Roots、Angular|
|C8 (3.11) L371 內接逼近與全域下界|interpolant_length_le、interpolant_mem_hull、inflate、all_curves、from_escaping_chains。固定 M ≥ 0，先推廣至全部連續可求長曲線，再套逃逸判準。|Analysis.Polygon、SO2.Approximation、Triangle.Lower、Global|
|統一 A–E|unified 合併 escape_curve、existence、upper、dual、global_optimality。D、E 須有 CalibrationAt M，最優候選另須滿足比值等號。|Common、Triangle.Certified|

## 本輪補證


以下各項只涉及一般理論。給定證書的充分條件保留在定理假設中，沒有主張每個三角形已有達界證書。

| 原稿 | 已建立的結論與適用條件 | Lean 入口 |
|---|---|---|
| C2 薄端 | 對閉區間 [0, π/4]，零角取最小寬度極值，延拓後滿足 √2 Lipschitz 界。 | [angleScore_lipschitz](Bellman/Specialization/ClosedAngle.lean) |
| C4.1 真走訪 | 固定最短真頂點序、切點和標記到頂點的映射，先選掃描，再量化所有相容插入。清除任意標記可回到同一掃描的投影，包含初始空塊。角度在切點後的開週期內，重角以端點側排序。 | [coherent_marks](Bellman/Triangle/Coherent.lean)、[uniform_scan](Bellman/SO2/GeometricBoundaryOrder.lean) |
| C4.1 共用字 | 兩個按幾何鍵弱排序的表在共用字投影相同時，可交織為一個同時精確投影回兩表的表。兩投影不重複且覆蓋時，合併表亦不重複。 | [interleave、nodup_of_projections](Bellman/Geometry/Interleave.lean) |
| C4.1 支撐面 | 緊集非零法向的支撐點可寫成切向兩個極端點的凸組合。非負力可分給兩端且保持總力與做功。 | [compact_face_force_split](Bellman/Geometry/FaceSplit.lean) |
| C5.1 共同權重 | 保留可行集合和後繼關係即可保留所有延續。兩條歷史約束做交集，同一組權重須滿足全部前綴。另含空步、零力刪除、補集與半開遮罩。 | [feasible_merge、maskTest_complement](Bellman/Calibration/WeightStates.lean) |
| C6.1 累積輪廓 | 可積向量力在有序實線參數的部分原子、正向差、同角共同分數與跨原點補弧。獨立分數另有範數和界。 | [partialProfile_forward、circular_force_complement](Bellman/Calibration/OrderedCuts.lean) |
| C6.2 圓弧 | 任意中心與半徑向量，半窗寬介於 0 和 π/2，證弧弦距最大值、雙弧四端點上界與最大值存在。 | [placed_sagitta_max、placed_two_arc_bound](Bellman/Triangle/PlacedArc.lean) |
| C6.3 正規化 | 在共同代表誤差與分配條件下，所有真前綴共用同一縮放係數。證質量與積分同步縮放及一致收斂。 | [normalized_mesh_prefix](Bellman/Triangle/RescaleGrid.lean) |
| C6.4 聯合分布 | 連續區間路徑的最早支撐時刻可測。實線延拓保留 Lipschitz 界和像。開閉尾積分僅可能在至多可數時刻不同。由聯合分布的旋轉與邊指標邊際等於方向測度乘計數測度，導出連續測試函數積分公式。 | [first_contact、tail_endpoints、extend_interval](Bellman/Triangle/FirstContact.lean)、[source_law、select_contacts](Bellman/Triangle/JointLaw.lean) |
| C6.4 等號 | 對 1-Lipschitz 且長度 L 的逃逸路徑、合法聯合分配及單位尾力界，長度等於二倍面積乘方向質量，當且僅當方向支撐和幾乎處處取等且尾力幾乎處處等於速度。 | [joint_equality](Bellman/Triangle/JointEquality.lean) |
| C7 駐點 | 任意有界閉窗內，非恆定一次三角式駐點有限，異係數兩式的相等事件有限。恆定窗單獨處理。 | [finite_sinusoid_ties、finite_phase_check](Bellman/Certification/Stationary.lean) |
| C8 內接逼近 | 端點固定、網格趨零，含重複節點。節點像、凸包、方向支撐誤差及最小支撐值收斂。長度不增另需分割單調及原曲線可求長。 | [inscribed_score_tendsto](Bellman/Analysis/Inscribed.lean) |
| C1 森林相似 | 平移、單位複數旋轉及正尺度 c 作用下，法向同步旋轉並放大 c 倍，二倍面積為 c² 倍，D 與 E 均為 c 倍。同時變換集合時 m 為 c² 倍。 | [similar_K、similar_m_image、similar_E](Bellman/Triangle/ForestSimilarity.lean) |
| C6.3 有限格 | 給定單射單位代表、正質量格、支撐保持、可測指派與共同誤差，按格取平均並將方向測度推前及正規化，導出完整 Certified 結論。 | [grid_certificate、mesh_grid_certificate](Bellman/Triangle/GridCertificate.lean) |
| C7 混合弧 | 有限非空的閉線段與任意閉參數圓弧之聯集。三向支撐和每點取有限組一次三角式之一。全角逃逸等價於檢查兩端、非恆定駐點及異式交點上的真實支撐和。 | [mixed_forms](Bellman/Certification/Mixed.lean)、[envelope_min_event](Bellman/Certification/Envelope.lean)、[mixed_escape](Bellman/Certification/MixedEscape.lean) |
| C1、直角座標 | 舊式 U、V 經複共軛得到舊稿的順時針算子。同步換森林、路線、平移與旋轉保留放置關係，保持曲線長度。另證移動森林與反向移動路線、舊支撐分數及下確界的換算。 | [old_operators、simultaneous_coordinates、conjugate_length](Bellman/Specialization/Coordinates.lean)、[score_transfer、old_optimality](Bellman/Specialization/Transfer.lean) |
| C2 最優序列 | 任意可求長曲線可經連續、單調、滿射的累積長度分解，保留長度，包括零長。森林法向差趨零時，從任意原最優者序列正規化後抽出一致收斂子列，極限乘回 E 仍最優。 | [arc_parameter](Bellman/Analysis/ArcParameter.lean)、[optimal_subsequence](Bellman/Triangle/OptimalLimit.lean) |
| C2 薄端 | 在取最小值之前固定同一法向標籤，對正規化路線得 √2 乘角差的界。零角的原支撐式逐方向等於寬度式。 | [angle_cost_bound、zero_cost](Bellman/Specialization/UniformCost.lean) |
| C3、C4 鏈序 | 從真走訪投影至四點，分別推出兩側鏈的時間界。兩個已訪見證之間避開未訪見證的弧也已訪，補敘述同理。 | [chain_time_of_sublist、chain_time_left_of_sublist](Bellman/Geometry/ChainTimes.lean)、[witness_arc](Bellman/Triangle/ClosedMarks.lean) |
| C4.1 法向窗 | 從嚴格代表方向推出弱支撐角序，對相容閉窗構造跨界支撐，端點即兩塊的末點及首點。共同頂點的短槽仍支撐該點，兩面只交在一點時，開槽內唯一。 | [weak_window_order、angular_split](Bellman/Triangle/AngularSplit.lean)、[adjacent_face、open_cone](Bellman/Triangle/AdjacentFace.lean) |
| C4.1 接縫與時序 | 允許兩份週期端點，起端採出邊側，末端採入邊側。掃描在全部後續插入前固定。整塊前後綴精確對應，任意弱時序保留。同角固定端點無逆序時，自由標記可單調分配。 | [coherent_closed_marks](Bellman/Triangle/ClosedMarks.lean)、[cyclic_whole_block_prefix、expanded_time_sorted、monotone_endpoint_choice](Bellman/Triangle/MarkProjection.lean) |
| C5、C5.1 | 有限原子加權積分等於直接求和。真位移才需前綴界，虛擬零步不受限制。整數二進位碼在固定長度內單射，取遮罩和補集的較小值只會合併互補對。平衡時二者的力範數相同。 | [atomic_integral](Bellman/Calibration/AtomicIntegral.lean)、[true_step_work](Bellman/Analysis/ExactLength.lean)、[canonicalBits_eq、canonicalBits_force](Bellman/Calibration/MaskCode.lean) |
| C6 幾何與積分 | 由真極點最短序構造原點和切口，對每個前綴給出同一循環上的未訪塊、實際分界支撐或週期端點。三類來源共用旋轉測度。開弧力與兩端原子按實際份額計算，接縫重合只計一次。 | [source_chord、source_chord_at](Bellman/Triangle/SourceChord.lean)、[profile_load](Bellman/Triangle/Pushforward.lean)、[angular_tail](Bellman/Triangle/ProfileChord.lean) |
| C6 弦界推下界 | 對每條最短正面積走訪先固定一套非負分配和原點，再量化所有真前綴及包住真切口的集合。由聯合來源的平衡與做功推到全曲線下界。 | [profile_work](Bellman/Triangle/ProfileWork.lean)、[ProfileCertificate、profile_lower](Bellman/Triangle/ProfileCertificate.lean) |
| C6.1 固定編號 | 任何頂點字可映到同一旋轉後的區塊，過濾保留間隔，固定原編號時直接證兩端的位元差或補集，包含空尾段落在兩份接縫的情形。 | [TraceBlock.masks、TraceBlock.force](Bellman/Triangle/TraceMask.lean)、[TraceBlock.fixed_mask](Bellman/Triangle/FixedMask.lean)、[gap_mask](Bellman/Calibration/GapCuts.lean) |
| C6.1 連續包絡 | 合併空隙的值域是對應細空隙的聯集。同一空隙內仍獨立量化兩個切點。非負同向份額可合成一段，獨立份額須涵蓋全部子集角點。 | [same_ray_share、merged_envelope、envelope_chord](Bellman/Calibration/CutEnvelope.lean)、[independent_pair_bound](Bellman/Calibration/Independent.lean) |
| C6.3 近似與極限 | 依三個真支撐集合細分共同網格，刪除零質量格。保護指定有限正原子，其他方向不混入，原子分配不變。各頂點誤差範數和及任意子集誤差不超過周長乘總質量乘網格誤差。共同縮放後的有限證書質量下界趨向目標，含零測度。 | [exists_protected_finite_witness](Bellman/Triangle/ProtectedCertificate.lean)、[mesh_total](Bellman/Triangle/MeshTotal.lean)、[Certified.finite_limit、grid_limit_lower](Bellman/Triangle/GridLimit.lean) |
| C6.3 任意切口 | 正質量單點至多可數，有限截斷的剩餘原子質量任意小。去除保護點後對所有圓窗取得共同小窗界。對由連續符號函數及至多兩個邊界點指定的弧，證明跨界只能發生在端點附近。 | [finite_atomic_tail](Bellman/Triangle/AtomTail.lean)、[protected_windows、two_window_cut_error](Bellman/Triangle/WindowTail.lean)、[uniform_circle_cuts](Bellman/Triangle/CircleCuts.lean) |
| C6.4 取等 | 離散界允許一般常數 C，單獨處理零步及零界。連續情形證有限區間族的絕對連續估計，以支撐時刻機率核建立真實聯合分配，修補零測集後證取等充要條件。 | [discrete_sharp](Bellman/Calibration/DiscreteSharp.lean)、[arc_absolute_continuity](Bellman/Analysis/Absolute.lean)、[contactPlan_equality](Bellman/Triangle/ContactPlan.lean) |
| C7 根盒 | 任意參數類型、正對角加權，從導數行和與中心殘差證盒內唯一根。同一映射在共同凸域的收縮可識別兩根。 | [weighted_existsUnique、weighted_eq_of_roots](Bellman/Certification/WeightedBox.lean) |
| C8 插值 | 任意有限節點列的連續折線長度恰為所有弦長之和，含相鄰重複點與空步。 | [polygon_length](Bellman/Analysis/ExactLength.lean) |


## 依賴與逐項驗證

本次 Lean 稽核涵蓋 135 個專案模組與 1142 項定理宣告，含私有及自動產生項目。完整公理回執見 [axioms.log](receipts/axioms.log)。

### [Bellman.Analysis.Absolute](Bellman/Analysis/Absolute.lean)

直接匯入 Bellman.Triangle.OptimalLimit, Bellman.Triangle.ArcWork。

- PASS `Bellman.Analysis.arc_absolute_continuity`

### [Bellman.Analysis.ArcParameter](Bellman/Analysis/ArcParameter.lean)

直接匯入 Bellman.Analysis.Reparam, Bellman.Triangle.FirstContact。

- PASS `Bellman.Analysis.arc_parameter`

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

直接匯入 Bellman.Calibration.AtomicIntegral, Bellman.Triangle.FixedMask, Bellman.Analysis.Absolute, Bellman.Triangle.MeshTotal, Bellman.Triangle.AdjacentFace, Bellman.Triangle.CircleCuts, Bellman.Analysis.ExactLength, Bellman.Calibration.MaskCode, Bellman.Calibration.CutEnvelope, Bellman.Triangle.ProfileCertificate, Bellman.Triangle.MarkProjection, Bellman.Triangle.ProtectedCertificate, Bellman.Triangle.WindowTail, Bellman.Triangle.GridLimit, Bellman.Triangle.TraceMask, Bellman.Triangle.Pushforward, Bellman.Calibration.Independent, Bellman.Geometry.ChainTimes, Bellman.Calibration.GapCuts, Bellman.Calibration.DiscreteSharp, Bellman.Triangle.ProtectedFinite, Bellman.Triangle.AtomTail, Bellman.Triangle.SourceChord, Bellman.Triangle.ContactPlan, Bellman.Triangle.GridExistence, Bellman.Certification.WeightedBox, Bellman.Triangle.GridCertificate, Bellman.Triangle.ForestSimilarity, Bellman.Certification.MixedEscape, Bellman.Certification.Stationary, Bellman.Triangle.JointEquality, Bellman.Analysis.Inscribed, Bellman.Triangle.PlacedArc, Bellman.Triangle.Coherent, Bellman.Geometry.Interleave, Bellman.Geometry.FaceSplit, Bellman.Calibration.WeightStates, Bellman.Calibration.OrderedCuts, Bellman.Triangle.FirstContact, Bellman.Triangle.RescaleGrid, Bellman.Triangle.ContactLength, Bellman.Triangle.ArcWork, Bellman.Calibration.FTC, Bellman.Triangle.Speed, Bellman.Triangle.Adaptive, Bellman.Triangle.Grid, Bellman.Triangle.Simultaneous, Bellman.Analysis.Polygon, Bellman.Triangle.Existence, Bellman.Triangle.Contour, Bellman.Triangle.Atomic, Bellman.Triangle.Mesh, Bellman.Triangle.Sagitta, Bellman.Certification.Finite, Bellman.Certification.Phases, Bellman.Geometry.Traversal, Bellman.Geometry.Counting, Bellman.Geometry.Markers, Bellman.Geometry.WeakAngles, Bellman.Geometry.Refinement, Bellman.Geometry.Contacts, Bellman.Geometry.Transitions, Bellman.Geometry.EdgeBlocks。

- PASS `Bellman.General.Forest.unified`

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

### [Bellman.Geometry.Interleave](Bellman/Geometry/Interleave.lean)

直接匯入 Mathlib.Data.List.Sort。

- PASS `Bellman.Geometry.interleave`
- PASS `Bellman.Geometry.nodup_of_projections`

### [Bellman.Geometry.Markers](Bellman/Geometry/Markers.lean)

直接匯入 Bellman.SO2.MarkedChronology。

- PASS `Bellman.Geometry.expand_with_empty_blocks`
- PASS `Bellman.Geometry.expansion_times`
- PASS `Bellman.Geometry.flatMap_filter_nonempty`

### [Bellman.Geometry.Perturb](Bellman/Geometry/Perturb.lean)

直接匯入 Bellman.SO2.MarkedChronology。

- PASS `Bellman.Geometry.perturb_strict_contacts`
- PASS `Bellman.Geometry.strict_support_left`
- PASS `Bellman.Geometry.strict_support_neighborhood`
- PASS `Bellman.Geometry.strict_support_neighborhood._proof_1`

### [Bellman.Geometry.Refinement](Bellman/Geometry/Refinement.lean)

直接匯入 Mathlib.Data.Finset.Sort, Mathlib.Data.List.Sort。

- PASS `Bellman.Geometry.common_sorted_refinement`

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

### [Bellman.Triangle.AngularSplit](Bellman/Triangle/AngularSplit.lean)

直接匯入 Bellman.Triangle.Coherent, Bellman.Triangle.Adaptive。

- PASS `Bellman.General.angular_split`
- PASS `Bellman.General.weak_window_order`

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
- PASS `Bellman.General.prefix_angle`
- PASS `Bellman.General.restore_seam`

### [Bellman.Triangle.ProfileWork](Bellman/Triangle/ProfileWork.lean)

直接匯入 Bellman.Triangle.Pushforward, Bellman.Triangle.TraceMask, Bellman.Triangle.Certified。

- PASS `Bellman.General.Forest.profile_work`
- PASS `Bellman.General.full_generators`
- PASS `Bellman.General.list_work_integral`

### [Bellman.Triangle.ProtectedCertificate](Bellman/Triangle/ProtectedCertificate.lean)

直接匯入 Bellman.Triangle.ProtectedFinite。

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
- PASS `Bellman.General.edge_origin`
- PASS `Bellman.General.liftAngle._proof_1`
- PASS `Bellman.General.liftAngle._proof_2`
- PASS `Bellman.General.liftAngle_spec`

### [Bellman.Triangle.Speed](Bellman/Triangle/Speed.lean)

直接匯入 Bellman.Calibration.Velocity, Bellman.SO2.Model, Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus, Mathlib.Data.ENNReal.BigOperators。

- PASS `Bellman.General.speed_of_length`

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

