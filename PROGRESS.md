# 共用理論增量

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
