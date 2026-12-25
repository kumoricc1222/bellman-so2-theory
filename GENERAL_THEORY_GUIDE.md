# 一般三角形理論使用指南

本包提供 SO(2) 共用理論。適用範圍見 [OPEN.md](OPEN.md)，實際定理名稱與依賴見 [定理表](C1_C8_THEOREM_MAP.md)。

## 載入及模型

```lean
import Bellman.Common
open Bellman.General Bellman.SO2 Set

#check orient
#check Forest.escape_curve
#check Forest.existence
#check Forest.finite_check
#check Forest.upper
#check Forest.all_curves
#check Forest.dual
#check Forest.global_optimality
#check Forest.unified
```

資料型別 Forest 的 A、B、C 是複數，ccw 是 det (B-A) (C-A) > 0。輸入次序任意時以 orient 和非共線證明取得同一頂點集合的正向排列。R 是兩倍面積，u、v、w 已含邊長，順序對應 CA、AB、BC。旋轉參數 q 滿足 ‖q‖ = 1，乘法同時作用於三個向量。模型只允許保向旋轉與平移。

Curve 是單位區間到複平面的連續映射。length 是擴充非負實數，使用實數比值前須給 Rectifiable。T.escapes (range γ) 表示沒有任何姿態能將整條曲線嚴格藏入森林。用 T.escape_curve γ 轉成凸包最小支撐和至少 T.R。對非空緊集可用 T.hull 消去凸包。

## 上界與全角檢查

給定 η、可求長性 hr 和正分母 hp，T.upper η hr hp 給出 T.R 乘長度與最小支撐和之比。若有至少兩個相異點的有限集合 S，用 T.finite_check 把逃逸充要條件化為 T.schedule S 上的逐點不等式。對混合弧段可用角窗端點或相位定理，仍須證明全圓覆蓋及每窗的實際勝出部件。

## 下界的三種輸入

1. 直接給出 T.FiniteBound M，在每條正面積凸包的最短真頂點走訪證明 M m ≤ 長度。T.all_curves 以 M ≥ 0 推到任意可求長曲線，內接折線不必逃逸。
2. 使用 T.AtomicAt 或 T.CalibrationAt。後者對每條合格走訪選一個有限非負方向測度 μ 及可測分配 a。μ 幾乎處處位於單位圓，總質量至少 M。每個方向的三類力分別按非負、總和一的比例給真支撐節點。所有真前綴使用相同 μ、a，積分合力範數須同時至多一。質量只計一次。並列可拆分。對所有 q 的分配條件也須在零測方向補齊。
3. 用 T.contour_certificate 可從已標號的環序、兩端刪除走訪、真支撐配置及所列全部區塊的積分弦界得到 T.Certified。可用較大的區塊集合，須證涵蓋所需的每一個區塊。有限遮罩單獨無法證明連續窗內弦界。

## 最優性

```lean
example (T : Forest) (M : ℝ) (hm : 0 ≤ M) (hc : T.CalibrationAt M)
    (η : Curve) (hr : Rectifiable η) (hp : 0 < T.m (range η))
    (he : M = (length η).toReal / T.m (range η)) :
    T.E = T.R * M :=
  ((T.global_optimality hm hc η hr hp).2 he).1
```

同一結論的其餘分量給出放大比例 T.R / T.m (range η)、縮放後的逃逸、長度等式及對所有可求長逃逸者的比較。沒有 hc 時，仍可獨立使用 T.existence。直角相容性與薄端需另匯入 Bellman.Specialization.Revision。

## 連續切口與有限近似

給定正面積最短走訪 xs，可由 `source_chord` 取原點，或以 `source_chord_at` 指定非嚴格支撐接縫。若直接使用 `T.ProfileCertificate M xs`，須先提交共同的方向測度、非負可測分配和原點，再對所有真前綴以及符合 `Located`、`TraceBlock` 的切口驗弦長。以 `T.profile_lower` 得全域下界。`Located` 包含有向分隔。`T.directed_iff` 對同一測度和分配給出真尾力測試的雙向等價。核對外包時用 `T.fixed_envelope` 固定邊界後編號，為各隙指定含全部真切點的集合，按規範遮罩核對集合間距離，兩個切口即使同隙也須各自取遍。

`T.angular_grid` 在三源事件上分窗。`T.all_atoms_grid` 可保留全部原子，若正原子無窮則總支撐不能有限。有限支撐由 `Certified.finite_limit` 產生。需要保留明確原子時用 `exists_protected_finite_witness`，原子質量隨全體共同縮放，分配係數不變。若只具逼近證書，用 `grid_limit_lower`，容許各走訪用不同的逼近序列。

`Bellman.Analysis.arc_parameter` 給長度區間上的單位 Lipschitz 表示及實線延拓。`T.joint_work` 給出時間向量測度、變差上界和做功等號。對並列接觸時刻可給條件機率核並用 `contactPlan_equality`。它的雙向版本要求已知逃逸及尾力單位界。只從幾乎處處取等計算長度可用 `contact_length`，全角可行性須另驗。

## 全角與多參數

折線用 `T.finite_windows` 取切換方向與短角窗，或直接用 `T.finite_check`。`Bellman.Certification.mixed_escape` 適用於有限個閉線段及閉參數弧的非空聯集。它將全角門檻化為有限事件上的真支撐值。已有自映射與收縮證明時直接使用 `RootBox`，中心殘差只是一種充分檢查。指定參數纖維的加權根盒使用 `weighted_existsUnique`，兩個根在共同凸域上滿足同一收縮條件時使用 `weighted_eq_of_roots`。


## 重播

解壓到可寫目錄，安裝 Git、Python 3.9 以上、elan 與工具鏈指定版本。在工程根目錄執行 `bash verify_common.sh` 或 `python -X utf8 verify_common.py`。首次取得鎖定依賴及快取需要網路或預備好的 Lake 套件。腳本核對版本、來源摘要、分支隔離、共用入口、特化及公理。僅檢查原始碼可加 `--source-only`。`--full` 另核對 coverage.json 各章的定理與稽核回執。有 open 項目則回傳 2。`python -X utf8 test_verifier.py` 在暫存副本檢查正常輸入與 14 個反例。另跑 `python -X utf8 test_revision.py` 可重現方向切口與時序的反例。
