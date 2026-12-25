# C1–C8 修訂與獨立複審

本輪以交接稿的共用數學結果為範圍。直角題的符號及式 (3.1)–(3.11) 保留，末節補全任意非退化三角形的換算和統一判準。原稿與本輪成果可依 [交接記錄](HANDOFF.md) 的來源摘要區分。[修訂 PDF](manuscript/C1-C8-revised.pdf) 和 [TeX](manuscript/C1-C8-revised.tex) 取代先前有歧義的文字，教學版以相同更正解讀。

## 最重要的反例

取森林頂點 (0,0)、(−1,0)、(0,−1) 與旋轉 1 上的單位點質量。走訪 A=(1,0)、B=(0,0)、C=(0,1)，三力分別為 (1,0)、(−1,−1)、(0,1)。真尾力 (−1,0) 與 (0,1) 均長 1。舊版只問支撐邊是否橫跨兩塊，可能把 AC 的分界換成 AB，額外得到長 √2 的弦。此例反駁對同一分配的雙向等價。舊版用較強條件推下界的單向充分性仍成立。

新版 [Located](Bellman/Triangle/ProfileChord.lean) 要求開週期內前塊的所有支撐角不晚於切口，後塊則不早於切口。分界與接縫的同角份額按實際分配處理。先由幾何找到這種切口，再證每個合格切口的輪廓值必為前塊合力。因此 [directed_iff](Bellman/Triangle/Directed.lean) 對同一分配給出雙向結論。[fixed_envelope](Bellman/Triangle/GapEnvelope.lean) 另給涵蓋所有真切口的充分檢查，容許外包多驗。這兩個結論不可互換。

## 逐項處置

| 原審問題 | 修訂後的證據及適用條件 |
|---|---|
| C1 平面緊凸包、姿態與嚴格內部 | `compact_plane_hull`、`matrix_placements`、`placement_interior`。兩種姿態用逆旋轉換算，未加入鏡射。 |
| C2 時序、零長與極限 | `length_strict_partitions`、`ordered_normalization`、`ordered_optimal_subsequence` 保留時間順序。指定端點值由 `glue_endpoint` 要求非底限制濾子與分支極限。 |
| C2 變動法向與薄端 | `matched_stability`、`circle_lower_bound`、`angle_cost_chord`、`closed_strip_limit`、`threshold_error`。角域含零，正參數連續性限原域。條帶常數以最優值定義，沒有用外部曲線辨識。 |
| C3 首次到達、閉弦 | `first_extreme_traversal` 另給首次到達子列。`disjoint_nonadjacent` 排除非鄰閉弦交點。ABAC 例說明舊去重次序不能作首次見證。 |
| C4 左右鏈、法向錐及同角 | `horizontal_chains`、`adjacent_normal_cone`、`supporting_face_segment`、`ordered_transition`、`same_angle_transition`。共同邊順向用零窗，反向繞行展開一圈。 |
| C4.1 首塊、插入與共同細化 | `initial_scan` 保留同一尾序並允許兩種起始取向。`two_table_scan` 和 `insertion_barrier` 分別處理相容交織、弱時間推論。共角自由標記按非遞減端點分配。 |
| C4.2 退化 | `degenerate_hull`、`degenerate_curve` 直接對曲線證命中、得分和直徑界。單補段限正長線段，單點也可用 `inflate`。 |
| C5、C5.1 共用分配 | `circle_measures`、`extend_circle`、`split_atom`、`profile_identity`、`assigned_tail_work`。同一校準覆蓋整次走訪。刪掉零位移步的檢驗不表示其尾力為零。記憶化需保留共同可行集合及後續轉移。 |
| C6、C6.1 有向切口、原點與遮罩 | 見上節。`source_chord_fixed` 在量化真前綴之前固定按接縫排序的邊界。`split_origin`、`split_rebase` 允許任意頂點塊中間及同角各自分割，舊編號保持。跨界取補並變號。同隙端點獨立。 |
| C6.2 差集 | `envelope_difference` 明列凸包差集等式，與端點界及雙圓弧弓高估計配合。 |
| C6.3 無窮原子與小窗 | `all_atoms_grid` 保留全部原子時其餘部分為有限像。`no_finite_support_all_atoms` 排除無窮正原子全部保留且總支撐有限。`finite_protection` 可保護指定有限集並控制尾質量。非單點窗才有每源唯一固定支撐，切換單點沿用真分割。 |
| C6.3 力誤差與任意切口 | `AngularMesh.contacts`、`AngularMesh.unique_support`、`moving_arc_windows`、`two_splitCut_error` 保留三源共同代表、實際積分及跨界估計。規範化共同縮放質量。 |
| C6.4 零步、向量測度及取等 | `virtual_discrete_sharp` 給雙向取等，僅對正界非零步除法。`timeLoad`、`joint_work`、`timeLoad_tails_ae`、`joint_work_length` 分開處理做功等號與取等推論。 |
| C7 分窗及線弧 | `finite_windows`、`window_closed_support`、`weights_sum`、`arc_support_cases`。混合線弧直接以 `mixed_escape` 檢查有限事件上的真值。 |
| C7 根盒 | 非空閉盒的直接自映射與收縮可用 `RootBox`。加權中心殘差是充分條件。盒子重疊不保證同根。 |
| C8 原時刻及支撐估計 | `timed_uniform`、`timed_length`、`compact_perturbation`、`timed_score`。節點可非等距及重複。任意方向 u 的誤差界帶有 ‖u‖ 因子。 |
| A–E | `Forest.unified` 保留上界的正分母、下界的共同校準與精確匹配條件。全參數解不在本輪範圍。 |

## 獨立複審

四個未參與本輪撰證的 AI 審閱者分別從原稿、教學稿與形式型別核對，檢查範圍部分交疊。複審中再補首塊雙向掃描、指定接縫的排序見證、塊內重設原點，並收緊 C2、C6.3、C8 的文字。這是專案內的獨立審查，尚無外部人類同儕簽核。

- [模型、極限、直角相容、原曲線及統一結論](review/analysis.md)
- [有限幾何、法向序與標記](review/geometry.md)
- [方向測度、尾力及輪廓切口](review/cuts.md)
- [近似、時間測度、全角與根盒](review/integrals.md)

[精確示例測試](test_revision.py) 用有理數及整數重現舊反例與邊界情形，見[執行結果](receipts/examples.txt)。一般命題的證明在 Lean。跨章定理及完整依賴見 [REVIEW.md](REVIEW.md) 和 [定理表](C1_C8_THEOREM_MAP.md)。
