# S26 自適應邊證書試作

輸入 input.json 是歷史 adaptive_edge_z_global_certificate.json 的逐位元組副本。
SHA-256 82f823a732f15cbb1c194f238668a66977f82a3ca7837f579cb4a3c3f9eb8cff。

在倉庫根目錄執行：

    python rightpilot/gate/check.py
    python rightpilot/gate/generate.py --check
    lake env lean Bellman/RightPilot/GateBounds.lean
    lake env lean Bellman/RightPilot/GateGeometry.lean

check.py 用有理數核對所存盒的連續覆蓋、符號、質量和七組負控制。
也核對 512 個給定排列的前綴聯集和 39 個遮罩。未證明排列清單完備。
GateBounds.lean 核對 570 小角盒和 199 大角矩形所存的有理界，
包括權重非負、質量等式、導數及範數上界的數值條件。
GateGeometry.lean 從第一大角矩形的權重、z ≥ 6/25、z ≤ 1 和單位方向，
推導 S26 aeSource 標籤 0 的平方範數小於 1。此單一標籤並非全部前綴。

整合驗收執行 `python -X utf8 rightpilot/verify.py --upper`。
[Adaptive.lean](../../Bellman/RightPilot/Adaptive.lean) 把大角單項界接到真實遮罩 1。
小角擾動的質量增量為 σ/2，乘兩直角邊長的乘積後得到候選長度的額外餘裕。
分割在權重事件點恰取等。已證含 128 的切口推論與有條件的有限走訪下界。
尚須把每個幾何向量及其導數與所存區間界接合，核對所有前綴、
正權重、弱等號與 sigma=0 的接觸，並證明實際走訪具備所需接觸及次序。
目前覆蓋與摘要檢查由 Python 執行，界的數值比較由 Lean 核對。
不能以本試作宣稱 S26 全域幾何不等式已經形式化。
