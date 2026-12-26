# S25 四線一弧的根、可行上界與等長點

## 已核對的命題

模型為斜邊 1、固定手性、允許平移與正旋轉、碰邊即逃逸。以下區間各有不同用途。

| $z$ 的區間 | Lean 結論 |
|---|---|
| $[0.1709,0.238]$ | [branch_existsUnique](../Bellman/RightPilot/Arc25/Joined.lean) 在指定父盒聯集內給出唯一的 $(p,q,r)$。[selected_continuous](../Bellman/RightPilot/Arc25/GlobalContinuity.lean) 及同檔的 arcLength_continuous 證明選根與長度公式連續。 |
| $[0.1709,0.238]$ | [unique_onset 和 leg3_sign](../Bellman/RightPilot/Arc25/Phase.lean) 確定第三直段有向長度的唯一零點 $z_0$，並給出兩側嚴格符號。 |
| $[z_0,0.238]$ | [arc_from_onset](../Bellman/RightPilot/Arc25/Phase.lean) 給出可求長的逃逸曲線 arcPath，並證明其物理長度恰為 $L_A=ab(\lambda+\nu+(r-s)/a)$。 |
| $[0.2,0.238]$ | [shorter_upper](../Bellman/RightPilot/Arc25/Minimum.lean) 取此曲線和三段 Z 中較短的一條，得到 $\mathrm{value}(z)\le\min(L_A,L_Z)$。兩者等長時選四線一弧。 |
| $[0.237,0.238]$ | [selected_profiles](../Bellman/RightPilot/Arc25/SharedProfiles.lean) 驗證兩條累積力輪廓的單位盤界和權重非負，selected_window 給 $0\le s<7/100<r$。[arc_lower_secant](../Bellman/RightPilot/Arc25/ArcSlope.lean) 給 $L_A$ 的割線下界。 |
| $[0.2377,0.238]$ | [unique_crossing](../Bellman/RightPilot/Arc25/Event.lean) 證明兩個長度公式在開區間內恰有一個等長點，[shared_crossing](../Bellman/RightPilot/Arc25/SharedEvent.lean) 將兩側嚴格次序及唯一性擴至 $[0.237,0.238]$。 |

以上唯一根只在指定根盒內選取。零點滿足 $0.1709<z_0<0.171$，此處尚未證明它與 S24 另一構造的零點相同。上界加上 [solves_of_min_lower](../Bellman/RightPilot/Arc25/Minimum.lean) 還需要對所有可求長逃逸曲線證明共同下界，才能判定最短路徑。

## 座標、接觸與全方向可行性

- 在原稿基底 $N=(b,a)$、$X_0=(a,-b)$ 下以 $R=ab$ 為長度單位。[physical](../Bellman/RightPilot/Arc25/Curve.lean) 將複數座標 $w$ 映至 $R(b+ia)\overline w$。這個基底反轉方向，把正旋轉共軛成另一正旋轉。允許的放置仍為 SO(2) 與平移。[angles](../Bellman/RightPilot/Arc25/Witness.lean) 在物理平面逐一核對兩條直角邊的法向。
- [Coordinates](../Bellman/RightPilot/Arc25/Coordinates.lean) 從正平方根和反正切選取 $0\le s\le r$。路徑由 $0,P,B$ 接到圓弧起點，按參數遞減走到終點，再直達 $D$。[path_length](../Bellman/RightPilot/Arc25/Curve.lean) 計算總變差。[len_eq_mass](../Bellman/RightPilot/Arc25/Length.lean) 用駐點與接觸條件證明長度等式，允許第三段為零。
- 在弧窗 $[s,r]$ 上，三個見證點 $D,C+\rho n_\delta,P$ 的加權支撐和恆等於 1。其餘角度只用 $0,P,B,D$。同一組三個見證點的支撐和是 $A\cos\delta+B\sin\delta$。每個角窗短於 $\pi$，兩端下界 1 即推出全窗下界 1。端點與分段見 [all_angles](../Bellman/RightPilot/Arc25/Harmonic.lean)。
- 角度 $r$ 附近用 [tangent_score](../Bellman/RightPilot/Arc25/Tangent.lean) 保留等號，精確化為 $\cos x+a\ell_3\sin x$。可直接從 $r$ 接到 $7/5$，或先接到 $13/50$ 再換見證點。核驗器接受其中任一已證方案。
- [geometry_sound](../Bellman/RightPilot/Arc25/GeometryBox.lean) 由四個輸入區間計算座標及直段投影。[Geo.sound](../Bellman/RightPilot/Arc25/MarginCheck.lean) 和 [Cell.upper](../Bellman/RightPilot/Arc25/Cell.lean) 檢查分母、平方根、角度範圍、第四段符號與全部支撐端點。141 個父盒均以 Lean 核心驗算。

## 根的存在、辨識與連續性

[scalar_iff](../Bellman/RightPilot/Arc25/System.lean) 將三個根方程等價改寫為僅含基本運算、平方根與 $r$ 的正弦餘弦的殘差，消去終端反正切。[SlopeBox](../Bellman/RightPilot/Arc25/SlopeBox.lean) 及 [SlopeTrig](../Bellman/RightPilot/Arc25/SlopeTrig.lean) 包住兩點之間的割線係數。[root_criterion](../Bellman/RightPilot/Arc25/RootCriterion.lean) 將逐列收縮、中心漂移和逐軸包含條件轉為每個參數的盒內唯一根。

[RootCheck](../Bellman/RightPilot/Arc25/RootCheck.lean) 對每盒計算三次。第一次固定參數，計算根座標變化的三維割線矩陣。第二次固定根盒中心，估計參數從中點移到任意位置時的殘差變化。第三次包住兩個中點上的殘差。預條件矩陣為輸入有理數，核對行列式非零、誤差矩陣各列絕對值和不超過 $9/10$，再逐軸核對像落回閉盒。分母、平方根和三角函數的可用範圍均由 [Evaluator](../Bellman/RightPilot/Arc25/Evaluator.lean) 檢查。

歷史前三個根盒的初版試算未通過逐軸包含。生成器保留這三盒的有理中心，將三個座標半徑乘 $6/5$ 再向外取整。其餘根盒保留原始邊界再向外取整。所有幾何核對和根證明都使用同一批新盒。

[Joining](../Bellman/RightPilot/Arc25/Joining.lean) 在兩盒的參數交集及根座標包絡上核對收縮界。兩個根共用同一參數，故距離至多為自身的 $9/10$。140 處接縫逐一驗證，非相鄰盒則由嚴格分離的投影排除。每盒的根圖形在緊緻座標盒中閉合，結合唯一性與有限閉集上的接合得到連續性。這裡沒有假設解析延拓。

## 第三直段的過零點

直接在根盒上估計第三直段有向長度 $g$，在零點附近會跨過零。為了證明單調性，令 $F_0,F_1,F_2$ 為 [scalarF](../Bellman/RightPilot/Arc25/System.lean) 三個殘差，改估計

$$
g+0.23F_0-0.51F_1-0.49F_2.
$$

在根上修正項恆為零。[ThirdSpeed](../Bellman/RightPilot/Arc25/ThirdSpeed.lean) 結合已驗證的根座標變化界，以割線直接估計這個式子。[InitialGrowth](../Bellman/RightPilot/Arc25/InitialGrowth.lean) 逐一接合前 13 盒，證明 $0.1709\le x<y\le0.174025$ 時，$g(y)-g(x)\ge y-x$。[ThirdPoints](../Bellman/RightPilot/Arc25/ThirdPoints.lean) 在首盒內另驗兩個窄根盒，得到 $g(0.1709)<0<g(0.171)$。[StrictTail](../Bellman/RightPilot/Arc25/StrictTail.lean) 給出 $0.174$ 至 $0.238$ 的嚴格正性。連續性與這些界一起保證唯一零點，並使四線一弧路徑在零長段端點也成立。

## 兩個可行長度的比較

[EndpointBounds](../Bellman/RightPilot/Arc25/EndpointBounds.lean) 在第 140 盒內另驗兩個半徑 $10^{-7}$ 的小盒。用 $\sin s\le s\le\tan s$ 夾住弧長中的角度項，權重保留真實的正弦和餘弦。[ZCompare](../Bellman/RightPilot/Arc25/ZCompare.lean) 以嚴格單調的標量方程夾住 Z 根。結果為

$$
L_A(0.2377)<0.89273<L_Z(0.2377),\qquad
L_Z(0.238)<0.8929<L_A(0.238).
$$

[RootSlope](../Bellman/RightPilot/Arc25/RootSlope.lean) 給同胞兩根的逐軸變化上界 $(1,2,17/5)|\Delta z|$。[Advance](../Bellman/RightPilot/Arc25/Advance.lean) 先把 $s$ 換成 $\sin s$ 並證此公式割線至少 $43/100$。[AngleError](../Bellman/RightPilot/Arc25/AngleError.lean) 核對修正項的割線絕對值至多 $1/50$，所以 $L_A$ 的割線至少 $41/100$。[ZSlope](../Bellman/RightPilot/Arc25/ZSlope.lean) 先以根的支撐直線證明固定參數的標量最小性，再固定舊根比較兩個參數，給 $L_Z$ 的割線上界 $2/5$。[ZShared](../Bellman/RightPilot/Arc25/ZShared.lean) 用較寬的標量根盒把割線界擴到 $[0.237,0.238]$。因此在這個共同驗證區間內，長度差每增加一單位參數至少增加 $1/100$。此論證未重現歷史文件的高精度隔離區間或導數常數。

[Corner](../Bellman/RightPilot/Arc25/Corner.lean) 用左右割線證明 $\min(L_A,L_Z)$ 在等長點不可微。若最優值在此點等於這個共同長度，則最優值函數也不可微。後一命題保留該點取等的假設。

## 圓弧組的有限鏈下界

以下結果適用於 $0.237\le z\le0.238$。設 $m$ 為物理平面中所有方向支撐代價的下界。對滿足指定走訪條件的有限鏈，[physical_block_lower](../Bellman/RightPilot/Arc25/PhysicalBlock.lean) 給出

$$
\left(\lambda+\nu+\frac{r-s}{a}\right)m\ \le\ \sum_{j=0}^{N-1}\|p_{j+1}-p_j\|.
$$

其中 $p_j=\operatorname{physical}(z,x_j)$。所需條件是每一層網格都能選取索引在 $0$ 至 $N$ 的支撐點，且每個時刻已完成的來源符合下述區塊條件。不同層可以使用不同索引。支撐最大值允許並列。

- [SupportWitness](../Bellman/RightPilot/Arc25/SupportWitness.lean) 將物理支撐界換成規範座標下的 $m/(ab)$。[Atoms](../Bellman/RightPilot/Arc25/Atoms.lean) 把共同支撐邊的正實作用力分給 T、F，對兩個端點投影取較小值仍可控制總功。
- [WindowForces](../Bellman/RightPilot/Arc25/WindowForces.lean) 用每胞弦長作權重，三個移動源的前綴和恰為對應輪廓的端點差。取 $\gamma=7/100$ 作公共節點。固定源在 `TAdpoWBvqJkMertCUysHhF` 的第 1、9、10、14、17、22 個標記，三對移動窗在第 1、2、6、7、15、16 個標記之後。[Trace](../Bellman/RightPilot/Arc25/Trace.lean) 和 [CyclicPrefix](../Bellman/RightPilot/Arc25/CyclicPrefix.lean) 逐項消去中間端點，控制任意網格精度的累積力。
- [GapMasks](../Bellman/RightPilot/Arc25/GapMasks.lean) 核對 57 個非平凡遮罩及 102 對切口，其中 45 對至少有一端在起點或終點。對 $0\le i\le j\le22$，接受條件恰為 $i=0$、$j=22$、$i=j$、$1\le i\le j\le6$ 或 $15\le i\le j\le21$。[Chords](../Bellman/RightPilot/Arc25/Chords.lean) 證每對切口的弦長至多 1。同一空隙內可有兩個不同切點，證明使用直徑界。
- [OrderMasks](../Bellman/RightPilot/Arc25/OrderMasks.lean) 的有限狀態轉移檢查循環相鄰性、19 標記的先後條件、允許的較大遮罩集，並記錄有無離開第一組。成功走訪的非平凡前綴都在上述 57 個遮罩中。[OrderWitness](../Bellman/RightPilot/Arc25/OrderWitness.lean) 為每個遮罩給出成功走訪的見證。這兩個方向均由 Lean 核對。
- [CyclicTime](../Bellman/RightPilot/Arc25/CyclicTime.lean) 證明對循環端點刪除的弱時間序，每個時刻的已訪點形成一段排名區間或其補集。[Chronology](../Bellman/RightPilot/Arc25/Chronology.lean) 讓固定標記和移動源共用這對切口。[MarkedBlocks](../Bellman/RightPilot/Arc25/MarkedBlocks.lean) 將具有合格遮罩的排名切口轉成來源區塊。[MeshLimit](../Bellman/RightPilot/Arc25/MeshLimit.lean) 取網格極限。

## 共同下界的未閉義務

仍須把幾何走訪完整分派到各組，處理其他有限組和移動模板，再把共同下界傳到任意可求長曲線。更小參數還需處理 S24 接合與後續各分支。尚未證明 $z_0$ 至 $0.237$ 的整段嚴格長度比較。

## 來源重建

一般核驗只使用倉庫內的 Lean 證書。若有歷史來源，可用下列命令比對向外取整至 $10^{-14}$ 的輸入盒。

```sh
python -X utf8 rightpilot/arc25.py /path/to/arc_branch_resume_certificate_2026-10-20.json
```

原始 JSON 的 SHA-256 為 `655b9da995018129f6f3962d3983de6f591821f6d0fab11a6b935c650c114228`。歷史證書的收縮結果和狀態文字未被當作公理。

若另有歷史研究目錄，執行 `python -B rightpilot/arc25_masks.py --history /path/to/research` 可比對四個來源檔的 SHA-256，重建 1,024 個母序和 8,192 個細序，按歷史規則分成 6,144 與 2,048 序，核對後一組的 57 個遮罩。一般 Lean 核驗不需要這些外部檔案。
