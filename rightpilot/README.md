# 直角三角形 SO(2) 精確解的形式化

## 目前已完成的精確區間

[solution_from_prefix](../Bellman/RightPilot/Arc24/ExactLow.lean) 在 $e_{23}\le z\le 1/2$ 同時給出精確最優值、一條最短曲線與對任意連續可求長逃逸曲線的下界。取 $e_{25}$ 為四線一弧與三段 Z 在 $[0.237,0.238]$ 的唯一等長點，$0.2377<e_{25}<0.238$。在 $e_{25}$ 兩種構造都最優，最優值函數在此不可微。[五線一弧與四線一弧的接合點 $c$](Continue25.md) 是 $(213/1000,1707/8000)$ 內使末端力的模等於 1 的唯一根。[精確夾界](../Bellman/RightPilot/Arc24/Bracket.lean) 為 $0.2130149<c<0.21301505$。[S24 五線一弧](Arc24.md) 已在 $[0.207,c]$ 證明全方向逃逸和精確路徑長，其中 $[e_{23},c]$ 已有匹配的全域下界。在 $c$ 與 S25 等長並同為最優。[三原子分支的接合](Arc23.md) 把前綴力達到單位長的零點識別為五次式的唯一指定根，$0.20726964769546<e_{23}<0.20726964769547$。$0<z<e_{23}$ 仍缺完整解。

在三線段分支內部，證明於 $z_{\rm event}$ 改用另一套權重，路徑公式不變。[權重零點](../Bellman/SO2/S26/WeightEvent.lean) 由嚴格單調性唯一決定，滿足

$$
0.24055292425199 < z_{\rm event} < 0.24055292425202.
$$

| 閉區間 | 根與構造 | 已證定理 |
|---|---|---|
| $[c,e_{25}]$ | [三元根的連續選取](../Bellman/RightPilot/Arc25/GlobalContinuity.lean)，[四線一弧](Arc25.md) | Continue25.Contact.optimal_arc |
| $[e_{25},1/4]$ | [唯一標量根](../Bellman/SO2/S26/Parameters.lean)，[三線段](../Bellman/SO2/S26/ZPath.lean) | Arc25.exact_zigzag |
| $[1/4,e_{27}]$ | [根的唯一性](../Bellman/SO2/S27/RootEndpoints.lean)，[七線二弧](../Bellman/SO2/S27/Candidate.lean) | exact27 |
| $[e_{27},e_{28}]$ | [扇區唯一根](../Bellman/SO2/S28/Branch.lean)，[五線二弧](../Bellman/SO2/S28/Geometry.lean) | exact28 |
| $[e_{28},1/2]$ | [三次式的隔離根](../Bellman/SO2/S29/Parameters.lean)，三線段 | exact29 |

界點 $e_{27}$ 是 [slotResidual 的唯一根](../Bellman/SO2/S28/SlotEvent.lean)，介於 0.3103 和 0.3104。各支定理包含兩個端點，故交界處兩個長度公式都等於同一實數值。段數按構造計，允許退化。選路函數於交界取左支，使用非計算性實數和唯一根選取，不提供可執行數值求解器或所有取等者分類。

尚未證完 $0<z<e_{23}$。[後續工作與實測工時](Assessment.md) · [公開發表評估](Publication.md) · [獨立語義審閱](Review.md)

## 三線段分支如何跨過權重零點

在 $6/25\leq z\leq z_{\rm event}$，[BandCover](../Bellman/RightPilot/BandCover.lean) 證明 15 個閉區間覆蓋全段，並以 150 組有理權重消去十類非模板走訪。每個區間用兩端根隔離及單調性控制內部，再對整個區間檢查各組前綴。原始提案可用 [bands.py](bands.py) 對歷史檔案重建比對。Lean 直接核對倉庫中的有理數、遮罩和覆蓋，不依賴提案程式或浮點輸出。

模板的 [Projection](../Bellman/RightPilot/Projection.lean) 把實際時間切點投影到十一個共用標記。同一頂點的所有標記一起到達。[Tied](../Bellman/RightPilot/Tied.lean) 處理法向相同時的切向排序。[moving_edge](../Bellman/RightPilot/Edge.lean) 由模板自動構造移動支撐邊與十五個標記，包含兩端角度的重合情形。

[solve_of_weights](../Bellman/RightPilot/Edge.lean) 把全域解歸約到兩段角度的 [ValidWeights](../Bellman/RightPilot/Weights.lean)。每個角度都須存在一組非負權重，滿足兩個分割條件、總質量下界和 39 個前綴的範數上界。

1. 小角 $0\leq\sigma\leq 1/100$ 已由 [small_valid](../Bellman/RightPilot/SmallAngle.lean) 證明。26 個遮罩共用寬區間，5 個由座標估計處理。其餘 8 個只需 4 個代表，零角處分別證恆等式或上界，再用 5 個參數區間乘 2 個角度區間證平方範數的導數為負。
2. 大角 $1/100\leq\sigma\leq 513/1000$ 已由 [large_exists](../Bellman/RightPilot/LargeCoverage.lean) 證明。[199 個閉矩形](large/README.md) 各自驗證全部 39 個遮罩，Lean 也檢查相鄰矩形覆蓋。角度上限由 [theta_cap](../Bellman/RightPilot/Traversal.lean) 證明。

[exact_below_event](../Bellman/RightPilot/Slab.lean) 將兩種權重代入真實走訪的下界定理，與三線段路徑的可行性及精確長度接合。在權重零點以上沿用 [upper_solution](../Bellman/RightPilot/Upper.lean)。

## 加入第七組森林後的精確區間

在 $119/500\le z\le6/25$，已證 [質量上界](../Bellman/RightPilot/RefinedMass.lean) $2.0966$ 以及隨長直角邊變化的更緊上界。[根的單調性](../Bellman/RightPilot/ExtensionDeriv.lean) 已延伸到 $2377/10000$。單獨的根界無法確定該處的最優分支。

[Refined.contacts](../Bellman/RightPilot/RefinedContacts.lean) 把實際走訪送入有 907 個狀態的順序驗證器。把 22 個歷史標記嵌入 25 個位置，保留同時接觸及補標記。可另用 [refined.py](refined.py) 與歷史檔案比對。Lean 直接驗證狀態轉移、初態和覆蓋。

[Refined.certified](../Bellman/RightPilot/RefinedFixed.lean) 將 12 組固定森林分別切成 1、1、1、1、1、1、8、1、1、1、7、14 個參數區間。每組有同一套權重控制該區間全部切口。[提案程式](fixed.py) 只負責找到可用的權重，Lean 重新核對平方根、方向、支撐質量及每個前綴。

剩餘一組使用移動法向。[小角證明](../Bellman/RightPilot/RefinedSmall.lean) 處理零角等號，並以 40 個參數盒乘 4 個角度盒控制四個代表的導數。[大角證明](../Bellman/RightPilot/RefinedLargeCoverage.lean) 的 199 條帶合計 212 個矩形，每個矩形驗證 39 個遮罩。兩者都包含 $\sigma=1/100$。[exact_refined](../Bellman/RightPilot/RefinedFull.lean) 消去了 [solve_of_certificates](../Bellman/RightPilot/RefinedSolution.lean) 的全部數值假設。

## 四線一弧分支目前的結論

[S25 證明與待辦](Arc25.md) 已核對 141 個根盒、140 處接縫和連續選根。第三直段有向長度的唯一零點 $z_0$ 滿足 $0.1709<z_0<0.171$。從這個零點到 $0.238$ 已給出四線一弧的可行路徑與精確長度。它和三段 Z 在 $[0.237,0.238]$ 內恰有一個等長點，位於 $(0.2377,0.238)$。圓弧組已核對 57 個前綴遮罩與 102 對切口，並證明符合指定支撐與區塊條件的有限鏈下界。[共用區間總定理](../Bellman/RightPilot/Arc25/ExactShared.lean) 已把這個下界和其餘組的固定權重、移動權重接到任意可求長曲線，從而證明 $[0.237,0.238]$ 上的最優值正是兩個長度的較小值。[下段證明](Continue25.md) 接合 25 個固定窗、90 個角度矩形和四組直接校準，將精確解延至 $c$。

## 全域接合與 S29

斜邊固定為 1，短直角邊為 $\sqrt z$，長直角邊為 $\sqrt{1-z}$。允許任意平移及正旋轉，碰邊算逃逸。競爭者為所有連續可求長曲線，無段數限制。三角形頂點、內部及矩陣作用的對照見 [escapesAt_iff_matrix_triangle](../Bellman/SO2/S29/Solution.lean)。

在 $0<z\le 1/2$ 上，[Bridge](../Bellman/RightPilot/Bridge.lean) 證明舊擴充非負實數下確界有實現者，取實數值後恰等於共用理論的 `Specialization.value`。取實數時先排除無窮。這項存在及等價定理適用於整個參數域。

取 $e_{28}$ 為 $512z^3-128z^2-23z-1$ 在 $[3/8,2/5]$ 內的[唯一根](../Bellman/SO2/S29/Parameters.lean)。[exact29](../Bellman/RightPilot/Exact.lean) 給出

$$
 e_{28}\le z\le 1/2\quad\Longrightarrow\quad L(z)=\frac{3\sqrt z}{\sqrt{1+8z}}.
$$

[S29.zPath](../Bellman/SO2/S29/ZPath.lean) 是顯式三段最短逃逸路徑。`Solves` 同時記錄可求長、逃逸、正長度、實數值、實際長度和對所有可求長競爭者的下界。斜邊 1 的等腰直角端點由 `isosceles_endpoint` 給出 $3/\sqrt{10}$。這是直角族的一個端點。

## 重現方式

沿用倉庫鎖定的 Lean 4.19.0 及 mathlib，在倉庫根目錄執行。首次使用須先取得依賴。

```sh
lake exe cache get
python -X utf8 rightpilot/verify.py
python -X utf8 rightpilot/verify.py --upper
python -X utf8 rightpilot/verify.py --s26
```

程式檢查共用層來源、檢查歷史資料、逐項對照生成的 Lean 宣告、建置並以 [Audit.lean](Audit.lean) 核對匯入的 Bellman 定理公理依賴。接受 propext、Classical.choice、Quot.sound。保存本次[摘要](pilot.json)，重跑日誌在 `.lake/rightpilot/`。定理數包含私有宣告與數值比較，不宜當作數學進度。

[上段稽核](AuditUpper.lean) 以第二個 Python 命令執行，包含試作、三個舊入口及新增結果。[重建輸入與摘要](rebuild.json) · [上段回執](upper.json) · [主要定理公理](upper-axioms.txt)。兩次稽核有重疊，數量不可相加。

第三個 Python 命令加入大角證書重建比對、S26 閉區間總定理、S25 根、上界、長度比較、共用區間及末端力零點以上完整下界的[公理檢查](AuditS26.lean)。[回執](s26.json) · [主要定理公理](s26-axioms.txt) · [S26 證書試作](gate/README.md)。三次稽核的涵蓋範圍重疊。

為減少重複遍歷，第三個命令先對主結論分別執行 `#print axioms`，再以 Lean 的 `CollectAxioms` 共享已訪集合檢查全部指定宣告，最後清空狀態獨立檢查每一條匯入的 Bellman 定理。回執中的 `NAMED_UNION` 為指定宣告的聯集。若需逐條印出各自的公理，執行 `python -X utf8 rightpilot/verify.py --s26 --detail`，詳表存於 `.lake/rightpilot/s26-detail.log`。

歷史來源為 Bellman_SO2_Lean_Complete.zip，SHA-256 為 `8c9389edf66bd30281f7a0167f1fc607cd82784f9337f5b8c3d5ca6f6d6650f2`。共用理論以 [95aa927](https://github.com/kumoricc1222/bellman-so2-theory/commit/95aa927ee860dc05b947ec756b371069482395a6) 為基線。共用理論的驗收指令與分支實例分離。
