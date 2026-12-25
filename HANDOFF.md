# Bellman SO(2) 理論交接

## 任務界線

只核對固定手性、任意非退化三角形的共用理論，含直角相容及薄端。旋轉和平移皆允許，碰邊即逃逸，競爭者為所有連續可求長曲線。一般森林的 R 為二倍面積。直角族以斜邊 1、0 < z ≤ 1/2 正規化。請勿把這份結果當作 O(2) 或全參數路形分類。

## 版本與來源

- [GitHub 私人倉庫](https://github.com/kumoricc1222/bellman-so2-theory)，分支 `main`，前次審稿基線 `b21cffa453785e190ee493203caae433d0662ae1`。
- 原交接 ZIP 的 SHA-256 為 `5481f9686f5fde1fa9c9f65b08c68e4b0d497a2b70b08473e8a673f97a6c34e4`。原 TeX 的 SHA-256 為 `ef95374c6388b21eaa739d5dddf6d5a648dd75cd6e8a0a851357892ff28fecf4`。教學稿只取第 1–17 頁的共用理論。
- 主入口 `Bellman/Common.lean` 的 `Forest.unified`，直角與薄端入口 `Bellman/Specialization/Revision.lean`，稽核入口 `Bellman/Verify.lean`。修訂稿在 `manuscript/C1-C8-revised.tex`。以該稿及本版本 Lean 型別為準，保留原稿作歷史對照。

## 容易誤用的結論

1. 下界的量詞是每條合格最短走訪各有一套分配，該分配同時控制所有真前綴。零位移的虛擬步不強制加界。下界與可行上界匹配才能宣告特定值最優。
2. C6 用 `Located` 的 `Separates` 排除另一側邊。先看 `Forest.directed_iff`，再看固定邊界與遮罩的 `Forest.fixed_envelope`。包絡須證涵蓋，離散遮罩本身不決定連續力。
3. 無窮正原子若全部逐點保留，總支撐無法有限。有限近似只逐次保護有限集，縮放會同步調整所有質量。
4. C7 根盒中心殘差只是充分條件。C8 非均勻分割要按原時刻插值。端點公式、分支根和最優形狀須獨立證明。

## 重現

在倉庫根目錄使用 Git、Python 3.9 以上及 Elan。Lean 4.19.0 與 mathlib 的版本由工具鏈和 Lake 鎖檔指定。首次建置預留套件和編譯快取空間。

```sh
python -X utf8 verify_common.py --source-only
python -X utf8 verify_common.py --full
python -X utf8 test_verifier.py
python -X utf8 test_revision.py
```

驗收前不可將舊版 `receipts/axioms.log` 當作新版本回執。改型別後檢查 `coverage.json`、`#print axioms` 與來源摘要，重跑完整核驗及受影響的語義審查。核驗器只接受標準公理 `propext`、`Classical.choice`、`Quot.sound`。自然語言與形式命題的對應仍需數學審閱。

## 本輪驗收與閱讀順序

1. 先看 [修訂稿](manuscript/C1-C8-revised.pdf)、[逐條修訂及四份複審](REVISION.md)，再以 [REVIEW.md](REVIEW.md) 查章節、[定理表](C1_C8_THEOREM_MAP.md) 查完整名稱與依賴。審稿為四位未撰寫本次證明的 AI 審閱者所做的專案內靜態數學核對。
2. 同一台電腦的兩個建置目錄均已通過完整核驗，涵蓋 168 個匯入模組、1,338 項定理宣告和 18 組章節對照。輸入與輸出比對見 [重建回執](receipts/rebuild.txt)。本輪重建受改動影響的部分，沿用未變更模組和鎖定的套件快取。詳見[稽核](FORMALIZATION_AUDIT.md)。
3. [舊反例及邊界回歸](receipts/examples.txt) 與 [驗收器負控制](receipts/negative.txt) 可獨立重跑。若只需重編論文，在可寫的輸出目錄以 XeLaTeX 對 TeX 檔執行兩遍，使用支援繁體中文的指定字型。
4. 共同下界已證為條件定理。方向分配、輪廓切口及全曲線歸約的關係見 `Forest.directed_iff`、`Forest.fixed_envelope` 與 `Forest.unified`。給定具體森林後仍需對各合格走訪提供成立的共同證書和匹配上界，詳見 [適用範圍](OPEN.md)。只處理分割時可直接用 `Certified`。若自選 `AtomicAt` 的逐項整份訪點格式，須另把正質量三元項編號並檢查每一項的接觸。
5. 需要引用精確版本時執行 `git rev-parse HEAD`，再以 `git ls-remote origin refs/heads/main` 比對。要在另一個平台再次驗證，從該提交建新副本，依上方四個指令重播。
