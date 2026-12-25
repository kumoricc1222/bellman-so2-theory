# C1、C2、直角薄端、C8 與統一判準的獨立複審

**本次審查範圍內的數學結論通過。** 對照原稿及教學版，前次標出的緊凸包、分割定義、圓周常數、保序極限、薄端估計、非等距插值及 Hausdorff 誤差均已有證明。A–E 保留原競爭者與校準量詞。最短者存在不以找到校準為前提。要用指定候選給出精確最優值，仍須核對該實例的得分和下界證書。

本次直接閱讀 `manuscript/C1-C8-revised.tex`、`C18/spec/Bellman_SO2_Formal_Proof_ZH_C1-C8.tex`、`C18/teaching-17.txt` 第 1–4、17 頁、`C18/AGENTS.md` 及前次 `output/SO2-review/model.md`、`output/SO2-review/certification.md`，並逐項核對宣告及證明。以下 Lean 檔名相對於 `Bellman/`。這是靜態語義審查，建置與公理稽核另計。C3–C7 在此只審查 A–E 所用的介面。

## C1　模型、嚴格消元與尺度

| 義務 | 宣告與判定 |
|---|---|
| 任意非退化三角形，式 (3.1) | `Triangle/Basic.lean` 的 `orient` 僅在負行列式時交換兩個名稱，保留頂點集合。`sides`、`projections`、`balance`、`independent` 給三個外法向的邊長、同邊等值、對頂點嚴格較低、平衡及行列式。`closed` 以重心座標證閉半平面的反向包含，`inside` 取嚴格式。`Triangle/Diameter.lean` 的 `normal_values`、`sum_normals` 給三個支撐值及其和 $R$。無邊長互異或角型限制。 |
| 曲線、分割與時間反向 | `SO2/Model.lean` 的 `Curve` 為全體連續映射，`Rectifiable` 要求延伸非負實數長度有限。`Analysis/StrictPartitions.lean` 的 `length_strict_partitions` 將任一單調有限前段補齊兩端並略去重複時刻，反向直接用變差上界。嚴格性只要求於所讀的有限段，終點後可常值延伸。`reverse_curve` 同時保證逐時反向、等長及像集相同。 |
| 緊集與凸包 | `Analysis/CompactHull.lean` 的 `compact_plane_hull` 用仿射獨立表示及實維數二，將凸包寫成至多三點的有限個緊像之聯集，包括空集情形。`SO2/Model.lean` 的 `support_attained` 及 `SO2/Triangle.lean` 的 `support_convexHull_eq` 對非空緊集給最大點及凸包支撐等式。前次只見有限集版的缺口已補。 |
| 正旋轉與原始逃逸 | `SO2/Rotations.lean` 的 `rotationMatrix_mem_SO`、`exists_rotationMatrix_of_SO` 及 `matrixAct_rotationMatrix` 雙向對應實矩陣與單位複數。`Analysis/StrictPartitions.lean` 的 `matrix_placements`、`placement_interior` 把一般森林的原始擺放與開內部對齊。`Triangle/Escape.lean` 的 `moving` 以逆旋轉換到固定森林；`escapes` 直接否定嚴格容納。 |
| 式 (3.2)–(3.5) | `balanced_span_iff` 對任意平衡三向量證明實係數張成等價於前兩個行列式非零。`solve`、`eliminate` 各扣總差額三分之一。`fit` 的逐面證明以支撐最大點保留嚴格性，`criterion` 取否定得到含等號的逃逸界。`support_diff`、`support_cont`、`transform`、`minimum`、`nonneg` 與 `hull` 處理方向連續、變換、最小值、非負及凸包。 |
| 直角族與座標 | `Specialization/RightTriangle.lean` 的 `normals`、`rotate`、`old_cost`、`compatible` 和 `Specialization/Transfer.lean` 的 `right_inside`、`passive_coordinates`、`score_transfer`、`value_infimum` 恢復兩股、法向、姿態、得分和原問題。森林旋轉為 $q$ 時，路線旋轉為 $\bar q$，所以 $n=qN$。代入 $U=-b+ai,V=-a-bi,N=b+ai$ 得 $UN=-1,VN=-i,bU+aV+1=0$。`Specialization/Coordinates.lean` 的 `old_operators`、`simultaneous_coordinates`、`conjugate_length` 同步共軛兩集合並保長。 |
| 兩種縮放 | `Triangle/ForestSimilarity.lean` 的 `similar_R`、`similar_D`、`similar_E` 給森林放大 $H>0$ 後三量分別乘 $H^2,H,H$。`scale_to_threshold_one` 在固定森林將曲線除以 $R$，得分門檻改為一，長度也除以 $R$。兩套換算一致。 |

## C2　存在、穩定性與端點

- **長度與緊性通過。** `Analysis/Variation.lean` 的 `initial_add`、`lsc_length`、`continuous_initial` 以有限弦和的下半連續性及兩段長度和不變證累積弧長連續。`Analysis/Reparam.lean` 的 `initial_dist`、`represent` 與 `Analysis/ArcParameter.lean` 的 `arc_parameter` 給連續單調且滿射到 $[0,L]$ 的弧長時鐘及 $P\circ s=\gamma$。平段的兩端距離為零，零長曲線仍適用。`Analysis/Compact.lean` 的 `normalized_bounded`、`normalized_length`、`compact_normalized` 給半徑 $1/2$、長度上界一及一致拓撲緊性。
- **式 (3.6) 通過。** `Triangle/Maximum.lean` 的 `maximum` 在非空緊集取最大。`Triangle/Scale.lean` 的 `bounded`、`feasible` 確保逃逸長度集有下界且非空。`Triangle/Optimization.lean` 的 `homogeneous_bound` 包括長度零，`Triangle/Existence.lean` 的 `unit_score`、`existence`、`sharp_normalized` 給 $m\le\ell D$、$D>0$、$E=R/D$、最短者與最大者長度一。`Analysis/CircleBound.lean` 的 `unitCircumference_length`、`unitCircumference_support`、`circle_score`、`circle_lower_bound` 另以半徑 $1/(2\pi)$ 的整圈證得 $D\ge\operatorname{perimeter}/(2\pi)$。圓心在原點的曲線無須本身中時刻過原點，`unit_score` 已容許平移重參數化。
- **法向配對通過。** `Analysis/MatchedNormals.lean` 的 `matched_phi`、`matched_score`、`matched_stability` 對任意 `Equiv.Perm (Fin 3)` 給同一個上界 $\frac12\sum_j\|w_j-w'_{\sigma(j)}\|$。先用置換重排第二組，再用半徑界，兩次取極值時分別代入雙方極值點。無須假設兩森林相似。
- **保序極限通過。** `Analysis/OrderedOptimal.lean` 的 `ordered_normalization` 輸出 $s(t)=\ell(\gamma|_{[0,t]})/E$、連續單調滿射及 $E v(s(t))=\gamma(t)-p$。`ordered_optimal_subsequence` 同時給嚴格遞增子列、正規化及還原尺度後的一致收斂和極限最優性。`any_maximizer_limit` 對已知收斂的最大者列再取子列並用極限唯一性。其輸入是固定順序下法向差趨零，連續頂點族可由 `continuous_discrepancy` 取得；`orient_continuous_family` 以非零行列式的局部定號處理原頂點順序。
- **分支接合通過。** `continuous_D`、`continuous_E` 允許任意拓撲參數空間。`glue` 給沿參數集的限制極限，`glue_endpoint` 另要求 `NeBot (𝓝[S] x)` 和指定公式趨於 $L$ 才得 $L=E(F(x))$。單獨改動去心區間外的端點賦值不改變該限制極限。根、端點賦值與形狀的辨識仍由實例負責。

## 直角閉角域與式 (3.7)

複核修訂稿已明定 $0\le\theta\le\pi/4$。`Specialization/AngleChord.lean` 的 `angle_parameters` 在此域恢復兩個非負平方根。`chord_identity`、`angle_cost_chord` 證得原稿的 $2\sqrt2\sin(|t-u|/2)$ 界。另可直接核算加權法向

$$
x(t)=\sin t\,U_t=\tfrac12(e^{2it}-1),\qquad
y(t)=\cos t\,V_t=-1-x(t).
$$

兩個差向量的長度均為 $|\sin(t-u)|$。乘同一單位方向保長，各自的支撐誤差至多該長度的一半，第三項不變。故 `angle_cost_sine` 的較強常數正確。`Specialization/ThinConstants.lean` 的 `closed_angle_minimum`、`closed_angle_maximum`、`closed_score_sine`、`angleScore_sine` 把同一界傳給 $m,D$，包含零端。`Specialization/ClosedAngle.lean` 的 `angleScore_lipschitz` 也直接提供原定 $\sqrt2$ 常數。

| 義務 | 核對結果 |
|---|---|
| 最小寬度 | `zero_cost`、`oldScore_zero` 給 $m_0=w$。`Specialization/Width.lean` 的 `maximum_width`、`width_ratio`、`strip` 給 $\zeta=1/D_0$ 並取得寬度至少一的最短者。`width_circle_bound` 得 $D_0\ge1/\pi$。 |
| 顯式常數 | `angle_circle_bound` 及 `reciprocal_bound` 用兩分母各至少 $1/(2\pi)$ 推得倒數差至多 $4\pi^2\sqrt2\,\theta$。`arcsin_sqrt_bound`、`arcsin_sqrt_asymptotic` 使用 $\arcsin\sqrt z\le(\pi/2)\sqrt z$。`threshold_error`、`threshold_asymptotic` 給 $\lvert R-\sqrt z\rvert\le z\sqrt z$，也可由 $1-\sqrt{1-z}=z/(1+\sqrt{1-z})$ 直接核對。 |
| 正側極限及長度誤差 | `Specialization/Limit.lean` 的 `near_zero` 保證 `estimate` 所需的 $2\sqrt z\le D_0/2$ 最終成立。`limit`、`asymptotic` 分別證 $E(z)/\sqrt{z(1-z)}\to\zeta$ 及 $E(z)-\zeta\sqrt z=O(z)$。`value_continuousOn` 限於 $(0,1/2]$，不宣稱域外補零後在右端雙側連續。 |
| 最大者極限 | `closed_strip_limit` 對任何一致收斂的閉角域最大者列，允許無限多個零項或全部為零，給極限屬 $\mathcal W$、寬度 $D_0$、長度一。最後一項由 `width_ratio` 及 $D_0>0$ 推出。 |

原稿所提具體帶狀曲線及其數值已在修訂稿中列為外部辨識，符合 `C18/AGENTS.md` 的排除範圍。薄端沒有假設退化三角形仍具正面積。

## C8　原時間插值與任意曲線

1. **非等距及重複時刻通過。** `Analysis/TimedPolygon.lean` 的 `fraction` 依原時刻截斷分段比例，`timed_node`、`timed_cell` 保證原節點及胞內凸組合。重複時刻的差向量為零。`timed_uniform` 的 $\delta$ 先於所有網格和時間量化，`timed_length`、`timed_length_le` 分別給弦和等式及不增長。前次反例 $\gamma(t)=t,\ t_i=(i/N)^2$ 在新定義下逐胞恰為原直線。教學版的連續模記號未單獨命名；在每胞把兩端至 $\gamma(t)$ 的距離各界以 $\omega(\delta)$，再用 `timed_cell` 及閉球凸性即得該式。形式化採等效的一致誤差敘述。
2. **Hausdorff 界通過。** `Analysis/CompactDistance.lean` 的 `compact_nearest`、`compact_perturbation` 對非空緊集由最近點給凸包距離至多 $\epsilon$、任意 $u$ 的支撐差至多 $\|u\|\epsilon$、得分差至多周長乘 $\epsilon$。複核修訂稿已補範數因子，這一因子有必要，例如兩單點 $0,\epsilon e_1$ 沿 $2e_1$ 的支撐差為 $2\epsilon$。`timed_score` 適用於整條插值曲線，`Analysis/Inscribed.lean` 的 `inscribed_score_tendsto` 另給節點集合的序列極限。
3. **式 (3.11) 通過，採直接反證。** `Triangle/Lower.lean` 的 `full` 指凸包含三個不共線點，`shortest` 要求無重複、恰列所有真極點且在所有排列中最短。`reduce` 先換成同凸包的最短走訪。`inflate` 保留原節點並補兩個方向，代價至多 $4\delta$，可同時處理點與線段。`all_curves` 對假想違反量 $d>0$ 取 $\delta=d/[2(4+M\,\mathrm{perimeter})]$，合併逼近與補段誤差即得 $d\le d/2$。只在 `lower` 對逃逸者使用門檻。修訂稿已明定 $M\ge0$。
4. **退化與只知逃逸折線界通過。** `Triangle/Diameter.lean` 的 `strict_dist`、`maximal_pair`、`pair`、`segment_score` 給長度 $d$ 的線段得分 $Rd/d_T$。`Geometry/DegenerateCurve.lean` 的 `degenerate_curve` 由原曲線兩個有序命中時刻同時得到線段凸包、逃逸等價於 $d\ge d_T$ 及長度至少 $d$，包含常值。`Triangle/Global.lean` 的 `from_escaping_chains` 採正縮放節點的表述。節點與連線有相同凸包，`Analysis/ExactLength.lean` 的 `polygon_length` 給弦和。正得分取 $c=R/m$，可放大或縮小；零得分直接用長度非負。

## 末節 A–E

`Common.lean` 的 `Bellman.General.Forest.unified` 合併五項，`Forest.hull` 使通篇曲線像集與凸包的得分可互換。

| 項 | 判定 |
|---|---|
| A | `escape_curve` 對所有連續曲線成立，含等號。 |
| B | `existence` 同時給 $D>0$、$E=R/D$ 和可求長逃逸最短者。 |
| C | `candidate`、`upper` 對任意正得分可求長候選成立。候選縮放前無須已逃逸，也無須具校準。 |
| D | `Triangle/Certified.lean` 的 `CalibrationAt` 逐條量化正面積凸包的最短走訪。`Certified` 先選一個有限非負測度與一套可測支撐分配，再量化所有真前綴。前綴力等於負尾力，範數相同。`Triangle/CircleAllocation.lean` 的 `circle_measures`、`extend_circle` 證實圓上分配能合法延拓至複平面，保持質量與力積分。`certified_bound`、`dual` 給 $RM\le E$，測度質量只計一次。 |
| E | `global_optimality` 與 `optimal` 在 C、D 條件下給雙側界；比值相等時，明確輸出 $R\eta/m_T(K_\eta)$ 可求長、逃逸、長度恰為 $E=RM$，並與每一可求長逃逸者比較。`Specialization/Transfer.lean` 的 `old_optimality` 給直角原座標對應式。 |

**適用邊界。** 以上固定手性。沒有加入競爭者有限段、單純、凸、可微或形狀對稱假設。D、E 不保證每個森林已找到達界證書。任何用更大切口集合或外包驗證的充分條件，均不在 `unified` 的必要輸入中。
