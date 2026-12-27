# Bellman 逃逸問題的 SO(2) 共用理論

**直角族**　SO(2) 模型在 $e_{23}\le z\le 1/2$ 已有 [Lean 精確解](Bellman/RightPilot/Arc24/ExactLow.lean)。左端是[前綴力達到單位長的唯一根](Bellman/RightPilot/Arc23/Junction.lean)，$0.20726964769546<e_{23}<0.20726964769547$。[五線一弧](rightpilot/Arc24.md) 與四線一弧的[接合點 $c$](rightpilot/Continue25.md) 是 $(0.213,0.213375)$ 內唯一的末端力零點。[已驗證區間、重現方法與尚待完成的工作](rightpilot/README.md)。直角實例單獨建置，以下是共用層的範圍。

共用層以 Lean 4 形式化任意非退化三角形的固定手性逃逸問題。允許平移及旋轉，碰邊即逃逸。競爭者為所有連續可求長曲線，包含自交與無窮多段。範圍包括直角相容性和薄端極限，排除具體候選與全參數分類。

**核驗結果**　168 個模組、1338 項定理宣告通過 Lean 核驗。宣告含私有與自動產生項目。18 組[原稿對照](REVIEW.md)涵蓋 C1～C8、直角特化及統一結論。

[修訂稿 PDF](manuscript/C1-C8-revised.pdf) · [修訂原始碼](manuscript/C1-C8-revised.tex) · [修訂及四份複審](REVISION.md) · [接手說明](HANDOFF.md)

## 主要定理

[Forest.unified](Bellman/Common.lean) 由嚴格容納的幾何定義推得支撐判準、最短者存在及最優值公式。若每條正面積凸包的最短頂點走訪都能找到一套測度和支撐分配，同時控制該走訪的所有真前綴，就得到全曲線下界。候選上界與這個下界相等時得到全域最優性。

- [本輪補證](PROGRESS.md) 與 [適用範圍及實例義務](OPEN.md)
- [章節、Lean 名稱與依賴](C1_C8_THEOREM_MAP.md)
- [形式化稽核](FORMALIZATION_AUDIT.md) 與 [使用指南](GENERAL_THEORY_GUIDE.md)

## 重現

使用 Git、Python 3.9 以上與 Elan。首次建置需要下載鎖定的 Lean 4.19.0 和 mathlib 相依套件。在倉庫根目錄執行下列命令。

```sh
python -X utf8 verify_common.py --full
python -X utf8 test_verifier.py
python -X utf8 test_revision.py
```

`--source-only` 僅檢查來源和鎖檔。預設模式另建置共用與特化入口，核對實際匯入與公理。`--full` 另核對分章登記與定理名單，遇到開放項目會回傳 2。原稿與 Lean 型別的語義對照須依[核對紀錄](REVIEW.md)審閱。
