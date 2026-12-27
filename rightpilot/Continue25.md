# S25 四線一弧的最優性與末端力零點

[solution_from_contact](../Bellman/RightPilot/Continue25/ExactContact.lean) 給出 $c\le z\le1/2$ 的最短曲線與精確長度，採斜邊 1、固定手性、碰邊逃逸。下端 $c$ 由 [threshold_spec](../Bellman/RightPilot/Continue25/ContactEvent.lean) 選定，為末端力條件在 $(213/1000,1707/8000)$ 的唯一零點。下文說明如何認證這個根，並把下界延至 $z=c$。

## 精確值與任意競爭者

在 $[c,e_{25}]$，以 [selected](../Bellman/RightPilot/Arc25/Joined.lean) 指定的連續三元根 $(p,q,r)$ 取 $P=p+iq$，末角 $s=\operatorname{endAngle}(z,r)$。設 $a=\sqrt{1-z}$、$b=\sqrt z$。由 [長度配對公式](../Bellman/RightPilot/Arc25/Length.lean)，四線一弧的長度為

$$
 L_A=abM, \qquad M=\lambda+\nu+(r-s)/a.
$$

[solves](../Bellman/RightPilot/Continue25/Reduction.lean) 以路徑的可求長性、逃逸性及長度等式為前提，並由三類證書推出任意連續可求長競爭者的下界。[ExactContact](../Bellman/RightPilot/Continue25/ExactContact.lean) 和 [ExactEdge](../Bellman/RightPilot/Continue25/ExactEdge.lean) 以所選根的已證上界補齊這些前提。對平坦情形用第 4 組的整窗上界得到 $abM\le1$。其餘情形使用 [通用歸約](../Bellman/RightPilot/RefinedSolution.lean) 的多邊形、支撐、切口及極限步驟。沒有對競爭者施加段數或單純性條件。從 $0.237$ 起接回先前的 [交界證明](Arc25.md)。

## 三類下界如何覆蓋

- [前八組](../Bellman/RightPilot/Continue25/Fixed.lean) 共有 25 個閉窗。第 6 組使用其中 12 個。相鄰窗共享邊界。
- [第 8 至 11 組](../Bellman/RightPilot/Continue25/Direct.lean) 使用共同標記及連續力。對每個實際切口處理其方向和反向、秩序與可能同窗的位置，再把向量長度界傳到任意網格。這裡沿用 47 個投影和 130 對匹配切口。角度節點 $7/100$ 的適用域由 [window21](../Bellman/RightPilot/Arc25/Window21.lean) 證明。
- [移動組](../Bellman/RightPilot/Continue25/SweepSums.lean) 使用 90 個矩形覆蓋 $[0.21,0.237]\times[0,0.513]$，每個矩形檢查 39 個遮罩。質量界直接與前三項有理權重的和比較。[矩形的閉覆蓋](../Bellman/RightPilot/Continue25/SweepPartition.lean) 包含所有分界線。[有理分割樹](../Bellman/RightPilot/Continue25/SweepTree.lean) 把每次切分的兩側都交給子樹，每一葉再檢查實際矩形的四個端點不等式。

[55 盒割線估計](../Bellman/RightPilot/Continue25/MassSlope.lean) 證明 $M$ 在 $[0.21,0.237]$ 上嚴格遞減。[40 個有理點](../Bellman/RightPilot/Continue25/Samples.lean) 都重新核對窄盒的根及其與所選三元根的同一性。[覆蓋證明](../Bellman/RightPilot/Continue25/Caps.lean) 在每個實際使用的參數上找出不大於它的取樣點。這一批取樣從 $1707/8000$ 開始。其左側另外使用 [213/1000 的窄盒](../Bellman/RightPilot/Continue25/ContactPoint.lean) 和 [最左各窗的比較](../Bellman/RightPilot/Continue25/ContactGates.lean)。因此共核驗 41 個取樣點，沒有假設另一分支的價格同樣適用於 $M(0.21)$。

## 為何要改寫端點條件

[原分量估計](../Bellman/RightPilot/Continue25/Profiles.lean) 在 $[0.221,0.238]$ 已夠強。再向下時，分別包住兩個座標再平方相加會損失單位方向的等式。設 $H=\sqrt{1-z\cos^2 r}$、$D=\sqrt{p^2+q^2}$。由 $H^2-a^2\cos^2r=\sin^2r$，令

$$
 U=\frac ba-\frac{\sin r}{a(a\cos r+H)}.
$$

端點向量為 $(p/D,q/D)+\sin r\,(U,-1)$。其模平方減 1 為

$$
 \frac{\sin r}{D}\left[2(pU-q)+D\sin r\,(U^2+1)\right].
$$

[代數恆等式與符號](../Bellman/RightPilot/Continue25/Terminal.lean) 和 [向外區間驗算](../Bellman/RightPilot/Continue25/TerminalBox.lean) 分開處理。最靠左的 $[0.213375,0.213525]$ 使用 [縮小的根盒](../Bellman/RightPilot/Continue25/Edge91.lean)，再由 [EdgeProfile](../Bellman/RightPilot/Continue25/EdgeProfile.lean) 驗證兩條輪廓在全部角度上都留在單位盤。

## 末端力何時取等

記方括號中的量為 $F(z)$，其中 $p,q,r$ 一律取同一個選定根。考慮 $I=[213/1000,1707/8000]$。[ContactEquality](../Bellman/RightPilot/Continue25/ContactEquality.lean) 證明在這段區間 $D>0$、$\sin r>0$，因此末端向量在單位盤內或邊界上恰好對應 $F(z)\le0$。在 $z=c$，向量的模恰等於 1。

[ContactSlope](../Bellman/RightPilot/Continue25/ContactSlope.lean) 以原三元根方程的殘差 $f_0,f_1,f_2$，對
$$
 F-\tfrac{11}{100}f_0+f_1+\tfrac{34}{25}f_2
$$
作割線估計。在根上此量就是 $F$。在盒 90、91 各自證明嚴格遞減，再於 $8521/40000$ 接合。[連續性與介值定理](../Bellman/RightPilot/Continue25/ContactIVT.lean) 配合兩端相反的嚴格符號給唯一零點 $c$。於 $I$ 內，$F(z)\le0$ 當且僅當 $c\le z$。較小參數使這套末端力條件失效，單憑這點無法斷定四線一弧在該處是否仍最優。

## 重現與範圍

在倉庫根目錄執行 `python -X utf8 rightpilot/verify.py --s26`。生成器檢查凍結資料與 Lean 原始檔一致，Lean 核驗實數命題及公理依賴。接受條件不依賴生成器中的浮點數或歷史回執。[核驗摘要](s26.json) 和 [具名定理的依賴紀錄](s26-axioms.txt) 隨倉庫保存。

首次建置涉及多個大型 Lean 模組。記憶體有限時可將 `LEAN_NUM_THREADS` 設為 1，並依次建置資料批次。可選的 Windows 分批命令為 `./rightpilot/continue25_large/build_checks.ps1 -Start 0 -End 8`。每批十個矩形，日誌和輸入摘要位於 `.lake/rightpilot/continue25_large/`。來源 `arc_continuation_global_2026-10-21.json` 的 SHA-256 為 `bd08aff17f1fdf2008fc9429d890fd21c87ef84c9e13173b199a04f71657f693`。日常重播只需倉庫內的凍結輸入。

這項結論不分類所有等號者。[S24](Arc24.md) 已在指定角度盒內選定唯一連續根，並證明新增直段消失恰好對應這個零點。五線一弧的全方向可行性已證至 $0.207$，[匹配下界](../Bellman/RightPilot/Arc24/ExactLow.lean) 已證至 $e_{23}$。
