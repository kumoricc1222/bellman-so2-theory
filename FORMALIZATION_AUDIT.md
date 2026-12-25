# SO(2) 共用理論核驗紀錄

本次檢查 **168 個模組、1338 項定理宣告**。宣告數包括自動生成和私有項目，不能換算為章節完成率。詳見[分章核對](REVIEW.md)及[範圍限制](OPEN.md)。數學增量見[本輪補證](PROGRESS.md)。

- Lean 4.19.0，mathlib 鎖定版本及九個外部套件 Git HEAD 均經核對。本機沿用外部依賴快取。
- 以 `python -X utf8 verify_common.py --full` 依序執行來源檢查、共用入口、直角特化及 Lean 環境公理遍歷。建置和章節登記檢查均通過，退出碼 0。工作目錄與獨立重建目錄使用同一來源清單，後者從沒有 Bellman 產物開始，分批編譯並於每輪增量更新。外部套件共用。
- `python -X utf8 test_verifier.py` 在暫存副本測試正常輸入和 14 個反例，詳見[負控制](receipts/negative.txt)。另見[重建比對](receipts/rebuild.txt)。
- 一般入口為 `Bellman.Common`，特化入口為 `Bellman.Specialization.Revision`。驗收表含 298 個相異定理。實際載入的專案模組與來源匯入閉包一致。公理僅允許 `propext`、`Classical.choice`、`Quot.sound`。逐列集合是累積上界。
- [核驗輸入清單](SOURCE_SHA256SUMS) 的 SHA-256 為 `a0b01d44c859fd4d2604577995a68399ea313ae2a3d02ff60deeee48d34afa7b`。
- [Lean 回執](receipts/axioms.log) 的 SHA-256 為 `5f14498e686105fad583cdf6185c1a286ca719505b3d23ae4795bb108d106562`。

本輪額外核對修訂前反例，見[逐項修訂](REVISION.md)、[示例回執](receipts/examples.txt)和[交接檔](HANDOFF.md)。
