# S26 大角矩形證書

本目錄產生 `Bellman.RightPilot.LargeCoverage` 的 Lean 證明。核心結論為
`Bellman.RightPilot.Large.large_exists`。其範圍為
`6/25 ≤ z ≤ zEvent` 與 `1/100 ≤ σ ≤ 513/1000`，結論為存在滿足
`ValidWeights z σ w` 的權重。此範圍以外的情形由其他分支處理。

## 輸入與算術

來源為 `rightpilot/gate/input.json`，SHA-256 為
`82f823a732f15cbb1c194f238668a66977f82a3ca7837f579cb4a3c3f9eb8cff`。
生成器檢查摘要，將 199 個共用 z 區間的 σ 條帶分成 20 個模組。
相鄰 σ 端點共同向下取至 10^-14 網格，首尾保持 1/100 與 513/1000。
每一條帶的平方根界以有理數表示，三角函數界由
`Bellman.SO2.CisInterval` 的已證定理提供。權重來自輸入資料。

`LargeInterval` 證明區間多項式與複數列向量相符，並將平方和界轉為範數界。
`LargeBox` 證明區間包含實際變數。`LargeValid` 接合權重條件、質量界與
`aePrefixForce`。各條帶以 `decide +kernel` 驗證 39 個遮罩的有理平方和界
及權重不等式。模組內與模組間的分割定理證明整段覆蓋。
生成器本身不構成數學證明，接受依據為 Lean 核心檢查。

## 重播

在 `bellman-so2-theory` 執行以下命令。

```powershell
python -X utf8 rightpilot/large/generate.py --all --check
$env:LEAN_NUM_THREADS = "1"
lake build Bellman.RightPilot.LargeCoverage
```

如需分批記錄時間、退出碼及輸入摘要，可執行
`./rightpilot/large/replay.ps1`。以 `-Start 50 -Stop 90` 可重播指定批次。
批次日誌保存在 `rightpilot/large/logs`。重播前須確保共用 Lean 依賴與來源版本一致。
