# 直角三角形 SO(2) 精確解的形式化

## 第一個可獨立查驗的結果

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
```

程式檢查共用層來源、檢查歷史資料、逐項對照生成的 Lean 宣告、建置並以 [Audit.lean](Audit.lean) 核對匯入的 Bellman 定理公理依賴。接受 propext、Classical.choice、Quot.sound。保存本次[摘要](pilot.json)，重跑日誌在 `.lake/rightpilot/`。定理數包含私有宣告與數值比較，不宜當作數學進度。

[S26 證書試作](gate/README.md) 另列涵蓋範圍。尚未由試作取得 $[6/25,z_{\mathrm{event}}]$ 的全域下界。整個直角族仍待完成。

歷史來源為 Bellman_SO2_Lean_Complete.zip，SHA-256 為 `8c9389edf66bd30281f7a0167f1fc607cd82784f9337f5b8c3d5ca6f6d6650f2`。共用理論以 [95aa927](https://github.com/kumoricc1222/bellman-so2-theory/commit/95aa927ee860dc05b947ec756b371069482395a6) 為基線。共用理論的驗收指令與分支實例分離。
