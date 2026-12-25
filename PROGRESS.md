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
