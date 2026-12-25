# SO(2) 共用理論核驗紀錄

本次檢查 **135 個模組、1142 項定理宣告**。宣告數包括自動生成和私有項目，不能換算為章節完成率。詳見[分章核對](REVIEW.md)及[範圍限制](OPEN.md)。數學增量見[本輪補證](PROGRESS.md)。

- Lean 4.19.0，mathlib 鎖定版本及九個外部套件 Git HEAD 均經核對。本機沿用外部依賴快取。
- 以 `python -X utf8 verify_common.py --full` 依序執行來源檢查、共用入口、直角特化及 Lean 環境公理遍歷。建置和章節登記檢查均通過，退出碼 0。工作目錄與獨立重建目錄使用同一來源清單，後者從沒有 Bellman 產物開始，分批編譯並於每輪增量更新。外部套件共用。
- `python -X utf8 test_verifier.py` 在暫存副本測試正常輸入和 13 個反例，詳見[負控制](receipts/negative.txt)。另見[重建比對](receipts/rebuild.txt)。
- 一般入口為 `Bellman.Common`，特化入口為 `Bellman.Specialization.UniformCost`。實際載入的專案模組與來源匯入閉包一致。公理僅允許 `propext`、`Classical.choice`、`Quot.sound`。逐列集合是累積上界。
- [核驗輸入清單](SOURCE_SHA256SUMS) 的 SHA-256 為 `62ad9384d0923b340c119966428b62e9a1abe1976efa5f5c0280d05c90c17c9d`。
- [Lean 回執](receipts/axioms.log) 的 SHA-256 為 `a4f58fd74619ab142e54d5dbaeae8f54a7405b9fe0f1242eb95e6442c8b68b0a`。

以下保留接手版本的歷史紀錄，指向舊版檔案的摘要只適用於該版本。

<details>
<summary>歷史版本的稽核與未完成項目（80 個模組）</summary>

<!-- baseline -->

# Bellman SO(2) 共用形式化稽核

2026-12-18 臺北。**已交付的 Lean 證明通過檢查，C1～C8 完整驗收未通過。** [逐章對照](C1_C8_THEOREM_MAP.md) 與 [未閉義務](OPEN.md) 合併界定本版範圍。

## 輸入與環境

- Bellman_C1-C8_Codex_Handoff.zip 的 SHA-256 為 5481F9686F5FDE1FA9C9F65B08C68E4B0D497A2B70B08473E8A673F97A6C34E4。包內 SHA256SUMS 的 SHA-256 為 03B6658904F2183B718F11663AB6712BCDDCA7897C9022956E1CA858BBD64B17。740 項比對無差異。
- 主規格 TeX 的 SHA-256 為 EF95374C6388B21EAA739D5DDDF6D5A648DD75CD6E8A0A851357892FF28FECF4。教學 PDF 的 SHA-256 為 B4F7F552330DB78D07C616DF382EA1A1BC77A91037B02D7C73269378F0CE6087。
- Lean 4.19.0，Windows x86_64，mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b。lake-manifest.json 的 SHA-256 為 546C61274BA3431A374106D8F6062AF8A168F12C7ECDDBBF00DB6168A7223017。已逐一比對鎖檔中九個 Git HEAD。共用既有外部依賴及其快取，沒有執行 lake update。未對每個外部依賴的工作樹及二進位快取進行獨立供應鏈驗證。
- 歷史工程另存，工作副本提取無分支的匯入閉包。獨立目錄以原始碼分批重建 Bellman 模組，後續新增模組增量建置。壓縮包不含 .lake、舊入口或特定分支。舊 SO2 中部分一般工具與直角模型共檔，主定理的 Forest 僅有正行列式條件，不依賴 Specialization。

## 建置及公理

在交付目錄執行 `python -X utf8 verify_common.py`，依序核對來源、版本與依賴，執行下列命令。Windows 直接執行 Python，Bash 包裝入口未獨立跨平台重播。

```text
lake build Bellman.Common
lake build Bellman.Specialization.Limit
lake env lean -j2 Bellman/Verify.lean
```

建置成功。核心環境讀到 80 個 Bellman 模組、704 個定理宣告，含沿用、私有及自動生成項目。此數目不代表原稿命題數。receipts/axioms.log 的 SHA-256 為 d321cdbb0e642b11082b925d64c437f569fb8ceea1f63370a97f051b20f675bb。回執包含主要定理逐項 #print axioms 及對全部本地定理的依賴掃描。Lean.CollectAxioms 使用共享遍歷狀態，逐列 subset-of 是累積上界，僅允許 propext、Classical.choice、Quot.sound。原始碼掃描拒絕空缺、未證公理及指定繞過方式，並比對實際載入模組與來源匯入閉包。建置仍有未用參數、冗餘 tactic 等 linter 警告。

## 數學判定

- **A、B**　從原始嚴格容納的否定推導逃逸，等號算成功。由長度、有界變差重參數化、緊性、最大化與縮放取得 E = R/D 及最短曲線。未假設最優者唯一。
- **C、D、E**　上界要求正分母。下界是條件定理，對每條正面積凸包最短走訪先選同一套測度和分配，再對全部真前綴檢查。從齊次下界推及所有連續可求長競爭者，允許自交、零段及無窮段。比值相等時給出最優縮放。未求解任何具體形狀。
- **替代證法與退化**　法向以複數表示，依 CA、AB、BC 排列。三個嚴格鬆弛量用共同均值解出。有限集的全角檢查直接在並列事件找最小值。單點及線段有獨立支撐值，任意曲線下界使用補段與極限。接觸並列允許分配，同角順序需相容。C6 的連續做功以原來源空間積分，contact_length 的分布條件需另證。
- **驗收保留**　未發現足以據此宣告原稿錯誤的反例。未完成所有附屬引理及兩稿逐段語義比對，不把有限弦檢查推成任意連續包絡。詳見 OPEN.md。

</details>
