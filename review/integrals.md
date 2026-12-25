# C6.3、C6.4 與 C7 修訂後獨立審稿

**判定：修訂後的共用命題成立。** 先前審稿指出的連通角窗、同一見證的實際力、時間向量測度與圓弧端點已有直接證明。可數無窮個正原子的保留方式經修訂後與有限支撐的要求相容。以下區分 Lean 直接輸出的量詞、可由數個定理接合的推論及具體證書仍須驗證的條件。

核對主稿 `C18/spec/Bellman_SO2_Formal_Proof_ZH_C1-C8.tex` 第 215–233、281–299、341–358 行，教學稿 `C18/teaching-17.txt` 第 708–872 行，交接規格 `C18/AGENTS.md` 第 142–164 行，以及前次審稿 `output/SO2-review/integrals.md`、`output/SO2-review/certification.md`。修訂稿為 `manuscript/C1-C8-revised.tex`，下列 Lean 路徑相對於 `Bellman/`。本次逐項讀取修訂工作樹的宣告與證明，未另行編譯，建置及公理檢查以同版驗收回執為準。

固定任一非退化三角形及正旋轉 $q$，令 $R=2\Delta$、$w_j\in\{u,v,w\}$、$g_j(q)=qw_j$、$p=\sum_j\lVert w_j\rVert$、$\Lambda=\mu(S^1)$。原直角尺度下 $R=ab$，$p=1+a+b$。三源共用有限非負方向測度 $\mu$，在 Lean 中以幾乎處處落於單位圓的複平面測度表示。`Triangle/CircleAllocation.lean` 的 `circle_measures`、`extend_circle` 處理圓上的輸入及圓外延拓。聯合測度的來源邊際是 $\mu\otimes\mathrm{count}_{\mathrm{Fin}\,3}$，聯合質量為 $3\Lambda$，做功式中的森林質量仍為 $\Lambda$。

## C6.3　有限方向近似

### 1. 幾何分窗及支撐

- `Triangle/AngularGrid.lean` 的 `sameWindow`、`sameWindow.cut`、`sameWindow.between`、`window_width` 以主幅角 $(-\pi,\pi]$ 上的雙向弱比較分窗。每一切點獨立成胞，兩個同胞角之間仍在同胞。任何 $\delta>0$ 都能把指定有限切點集加密到同窗角差嚴格小於 $\delta$。主幅角接縫本身可成為分界，不會以跨縫弦距小取代角寬。
- `Triangle/AngularRepresentatives.lean` 的 `angular_grid` 對非空有限節點集 $S$、有限保護集 $A$ 給同一可測有限像代表映射 $f$，固定 $A$ 且外點不映入 $A$。`AngularMesh.connected` 給每個代表在主幅角圖中的原像為順序連通集。`window_preserves`、`window_contacts` 用投影差的介值定理排除跨越三源事件的情形，正反兩向皆成立。
- `Triangle/ArcWindow.lean` 的 `AngularMesh.contacts`、`AngularMesh.unique_support` 分別給同胞的支撐集合相等，以及含兩個相異單位方向的胞內各源唯一支撐。後者的唯一性指幾何點，重複到訪同點可有不同索引。以 $S=\{0,1,i\}$、法向 $-1$ 為例，$0,i$ 同時支撐，單點事件允許分割。**修訂稿第 284 行已覆核**，唯一性限於非單點窗，切換單點沿用合法分割，零質量胞略去。

### 2. 原子、正權重及同一套分配

- 原稿若要求有限和同時保留每個正原子，即有反例 $\mu=\sum_{n\ge1}2^{-n}\delta_{\exp(i/n)}$。它的質量為一，但任何保留所有位置及正質量的測度都有無窮支撐。`Triangle/AtomicMesh.lean` 的 `no_finite_support_all_atoms` 證明一般障礙，正比例縮放也無法消除它。
- `all_atoms_grid` 逐一固定所有正原子，保留單點原像、質量與任意係數的胞平均，只在原子集補集上有有限像。若原子稠密，扣除原子後的集合可以不連通，此時角窗按原角區間理解，無原子部分在被扣除點的質量為零。`finite_protection` 則能擴張任意預先指定的有限正原子集，使遺漏原子總質量小於任意正容差。逐次以前一保護集為輸入、取趨零的容差，即得修訂稿所述遞增集。這是迭代推論。
- `Triangle/ProtectedCertificate.lean` 的 `exists_protected_finite_witness` 要求 $\mu\ne0$、保護點皆有正質量、原可測分配逐源非負且和一、只給真接觸正權重，並對同一走訪的全部真前綴有單位界。證明以 `prune_grid` 略去零質量胞，以 `Triangle/GridCertificate.lean` 的 `cellAverage`、`gridLift_integral` 在正質量胞共用一次窗質量及同一代表方向。胞平均是證明所用構造，公開見證直接輸出合法性、保護點分割及下列逐頂點等式。

令 $e=p\Lambda\delta$、$c=(1+e)^{-1}$，$\nu=c f_\#\mu$。以 $W_i$ 表原力，$\widetilde W_i$ 表原分配配上代表方向所得的力，$W'_i$ 表新分配對 $\nu$ 的實際力。`protected_finite_witness` 與 `exists_protected_finite_witness` 對同一 $f,\nu,a'$ 給出

$$
\nu(S^1)=c\Lambda,\qquad W'_i=c\widetilde W_i,\qquad
\sum_i\lVert W_i-\widetilde W_i\rVert\le e.
$$

保護點 $q$ 滿足 $\nu\{q\}=c\mu\{q\}$ 及 $a'(q)=a(q)$。`Triangle/MeshTotal.lean` 的 `mesh_total` 與 `Triangle/Mesh.lean` 的 `mesh_prefix` 使用三源分配各自和一，故上界不再乘頂點數或三。對任意索引子集，縮放前的合力誤差至多 $e$，原合力範數至多一時，縮放後的實際誤差至多 $2e$。已訪力與嚴格尾力因平衡互為負值，故所有真前綴同時成立。上界 $e$ 不可直接當成縮放後的總頂點力誤差。

### 3. 窗內切口及極限

- `small_windows`、`Triangle/WindowTail.lean` 的 `protected_windows` 對緊集中的所有中心同時選半徑。一般有限測度先移除有限保護集，餘原子質量與無原子小窗質量可同時控制。`Triangle/CutApprox.lean` 的 `crossing_cell` 對同一胞 $I$ 內兩個任意截取部分，在兩向量範數均至多 $D$ 時給 $2D\mu(I)$，不要求截取部分質量相同。
- `moving_circle_cuts`、`arc_sign`、`moving_arc_windows` 先對任意 $\varepsilon>0$ 選有限保護集 $F$ 及 $d>0$。對每個 $0<\delta\le d$ 和每個固定 $F$、在圓上移動弦距小於 $\delta$ 的可測圓映射 $f$，**同時**對所有圓窗 $I$ 及所有源乘數 $w$ 有

$$
\left\lVert\int_I qw\,d\mu-\int_I qw\,d(f_\#\mu)\right\rVert
\le 2\lVert w\rVert\varepsilon+\lVert w\rVert\Lambda\delta.
$$

此處比較未縮放的推前，第一項控制跨端點，第二項控制向量移動。將 $F$ 併入所需的有限保護集即可與上面的同一網格接合。`angleDistance_rotate` 把法向窗拉回共同旋轉圓，半寬從 $0$ 至 $\pi$，跨縫適用。開閉端可選，重合端點在集合積分中只計一次。`splitCut_error`、`two_splitCut_error` 對原、近似兩側使用相同比例的凸組合，保留同一誤差界，未許可任意換掉受保護原子的比例。

- `Triangle/GridLimit.lean` 的 `Certified.finite_limit` 含零測度，以空支撐處理該情形。它給有限證書的保證質量 $m_k\to M$，不保證某個有限證書正好達到 $M$。`grid_limit_lower` 在 $M\ge0$ 且每條合格最短走訪各有這種序列時推出 $RM\le E(T)$。序列可以隨走訪改變，保護集的控制另由前述見證提供。

## C6.4　離散取等與弧長做功

1. **真實分配與離散等號。** `Triangle/DiscreteWork.lean` 的 `assigned_tail_work`、`finite_tail_work` 從合法分配積分得 $\Phi_T$ 可積、總力零及 $\int\Phi_T\,d\mu=\sum_jQ_j\cdot d_j$，其中 $Q_j$ 只加嚴格較晚的到訪。`Calibration/DiscreteSharp.lean` 的 `discrete_sharp` 利用積分及逐項非負鬆弛。取 $m=m_T(K)$，給定 $C\ge0$ 且非零步滿足 $\lVert Q_j\rVert\le C$，`virtual_discrete_sharp` 給 $m\Lambda=C\sum_j\lVert d_j\rVert$ 當且僅當 $\Phi_T=m$ 在 $\mu$ 幾乎處處成立，且 $C>0$ 時每個非零步有 $Q_j=C d_j/\lVert d_j\rVert$。虛擬零步只在代數證明內置零，不限制真尾力。$C=0$ 不作除法。`sharp_strict_step` 的嚴格界迫使零步，前提是已取等且 $C>0$。
2. **弧長與微分。** `Analysis/ArcParameter.lean` 的 `arc_parameter`、`Triangle/FirstContact.lean` 的 `extend_interval` 分別處理任意連續可求長曲線及既有區間弧長參數。全實線上的 1-Lipschitz 表示可由區間端點延拓取得。`Analysis/Absolute.lean` 的 `arc_absolute_continuity`、`Calibration/FTC.lean` 的 `lipschitz_displacement`、`Triangle/ArcWork.lean` 的 `arc_speed` 給絕對連續、位移積分式，並由 $[0,L]$ 上總變差恰為 $L$ 推得速率幾乎處處為一。單靠 Lipschitz 界只保證速率至多一。$L=0$ 的速度敘述對零測區間成立。
3. **可測接觸與分割。** `first_contact`、`Triangle/JointLaw.lean` 的 `select_contacts` 在每個方向取最早支撐時刻。`Triangle/ContactPlan.lean` 的 `contactPlan_marginal` 允許 Markov kernel 把同一原子分配到多個時刻並保留來源邊際。合法接觸仍須對聯合測度幾乎處處成立。角度及時刻在零測例外上可分別改成單位旋轉及截入 $[0,L]$。
4. **時間向量測度及總變差。** `Triangle/TimeMeasure.lean` 的 `timeLoad` 用向量密度測度沿 $\tau$ 推前，型別即可數可加的 `VectorMeasure ℝ ℂ`。`timeLoad_apply`、`timeLoad_balance`、`timeLoad_tail` 給 $W(B)=\int_{\tau^{-1}B}v\,d\pi$、$W([0,L])=0$ 及嚴格尾和閉尾各自的指示函數積分。`timeLoad_variation`、`source_time_data` 對每個有限兩兩不交 Borel 族給 $\sum_i\lVert W(B_i)\rVert\le\int\lVert v\rVert\,d\pi=p\Lambda$，故取分割上確界亦受控。此處是變差上界，抵銷可使不等式嚴格。
5. **式 (3.9)。** `tail_endpoints`、`timeLoad_tails_ae` 證明開閉尾差異至多發生在可數多個時刻，對 $ds$ 零測。`Triangle/ArcCandidate.lean` 的 `timeLoad_integrable` 證尾向量本身可積。`arc_work` 先證截面及乘積可積，透過 `Calibration/Tail.lean` 的 `tail_work_fubini` 交換積分，平衡消去初值。`joint_work` 再用真接觸及來源邊際得到

$$
\int\Phi_T\,d\mu=\int_{(0,L]} W((s,L])\cdot P'(s)\,ds .
$$

此式對任意合法聯合分配及 1-Lipschitz 的 $P$ 成立，不需事先證明逃逸、尾力界、取等或有限段性。

6. **候選長度與可行性。** `joint_work_length` 將上述做功式、總變差 $L$、$\Phi_T=R$ 在 $\mu$ 幾乎處處及 $W((s,L])=P'(s)$ 在弧長幾乎處處合併，得 $L=R\Lambda$。支撐常數亦可取規範值一。`joint_equality`、`contactPlan_equality` 的反向另需逃逸及幾乎處處單位尾力上界。`arc_candidate_upper` 要求另證 $m_T(P([0,L]))\ge R$，才給同像可求長逃逸者、$E(T)\le L$ 及除以 $R$ 後的長度和得分界。僅由測度幾乎處處取等推不出所有方向可行。

## C7　全角檢驗與參數盒

### 1. 折線及式 (3.10)

- `Triangle/Scale.lean` 的 `candidate`、`upper`、`scale_score` 對可求長且 $m>0$ 的候選給縮放因子 $R/m$、得分 $R$ 與 $E(T)\le R\ell/m$。零得分不能套此式。
- `Certification/Events.lean` 的 `event_minimum` 與 `Certification/Finite.lean` 的 `tie_mem`、`finite_schedule`、`finite_check` 將三組加權旋轉法向的成對投影並列收進有限事件超集。只有單位方向須核對。直接的事件等價判準要求至少兩個相異節點，重複節點生成的零向量不是旋轉。
- `Certification/FiniteWindows.lean` 的 `window_closed_support`、`finite_windows` 對非空有限節點集構造包含三組事件角的有限集 $E$。每個 $t\in[-\pi,\pi]$ 均有端點在 $E$、含 $t$ 且寬小於 $\pi$ 的閉窗，三個固定支撐點在整窗實現 $\Phi_T$。內窗由介值論證固定，閉端由連續性補上，接縫兩端均覆蓋。這個量詞給有限覆蓋，未輸出排序陣列。$t$ 本身是切點時允許零寬窗。
- `Certification/Angular.lean` 的 `harmonic`、`interpolate`、`weights` 與 `Certification/ArcCases.lean` 的 `weights_sum` 給正寬短窗上的正弦插值式，兩權重非負且和為 $\cos(t-(l+r)/2)/\cos((r-l)/2)\ge1$。`SO2/Harmonic.lean` 的 `harmonic_lower` 對任意非負門檻成立，零寬窗直接核端點。`angular_escape` 以同一組見證的兩端下界覆蓋整圓，不能把兩端不同支撐點的達標值直接插值。

### 2. 圓弧與混合部件

- `arc_support_cases`、`arc_endpoints` 對 $l\le r$、單位查詢 $q$、閉弧 $o+v e^{it}$ 給完整二分。若某個 $t\in[l,r]$ 滿足 $v e^{it}=\lVert v\rVert q$，支撐值是 $q\cdot o+\lVert v\rVert$。否則取兩端投影較大者，因反徑向的內部駐點只達全圓最低投影。以複數等式處理週期，含跨縫、單點弧及零半徑。非單位法向須按長度調整。
- `Certification/Phases.lean` 的 `winner`、`phase_escape` 要求指定部件在相位上確實勝出，且實際得分的公式覆蓋全圓。`Certification/Stationary.lean` 的 `finite_phase_check`、`finite_phaseCandidates`、`constant_phase_check` 分別給閉窗判準、非常值時的有限性及常值窗的單一比較。例 $2-\cos t$ 在 $\pm\pi/3$ 等於 $3/2$，在 $0$ 只有一，說明有常數項時不能省略內部駐點。
- `Certification/Mixed.lean` 的 `union_forms`、`mixed_forms` 對非空有限閉線段及閉弧聯集，從真支撐點所屬部件得到逐角實現的有限公式族。`Certification/Envelope.lean` 的 `envelope_min_event` 取最左全域極小點，排除無交點的常值窗內部。`Certification/MixedEscape.lean` 的 `mixed_escape` 因而只須在端點、不同公式交點及非常值駐點檢驗**實際得分**。備選公式可有冗餘，沒有把每個備選部件當成勝出者，也不宣稱已算出特定候選的事件角。

### 3. 多參數根盒及接合

- `Certification/Roots.lean` 的 `RootBox.existsUnique` 在完備空間上使用非空閉盒、單射加法預條件、逐參數自映射及收縮率 $0\le k<1$。Banach 定理給每個已覆蓋參數的盒內唯一根。參數型別任意，固定可逆矩陣足以滿足單射條件。盒子、中心或預條件隨參數變動時可逐纖維使用。
- `Certification/WeightedBox.lean` 的 `mem_weightedBox`、`weighted_opNorm`、`weighted_existsUnique` 用有限維正權重 $d_i$，盒為 $\lvert x_i-c_i\rvert\le rd_i$，$r\ge0$。需證 $T_p(x)=x-BF(p,x)$ 的導數 $L$ 在盒內逐列滿足 $\sum_j|L_{ij}|d_j\le k d_i$，並驗加權中心殘差不超過 $(1-k)r$。經對角共軛及凸集上的導數界得收縮，再由中心估計推自映射。此殘差界只是一個充分條件。例 $T(x)=(x^2+3)/4$ 在 $[-1,1]$ 自映且收縮率 $1/2$，中心殘差卻是 $3/4$，可用一般入口。
- `common_contraction`、`weighted_eq_of_roots` 只要求同參數、同映射在含兩根的集合有共同收縮，導數版取共同凸域，不須在凸包重證自映射或存在。單有盒交集不夠，例如 $x^2-1$ 在 $[-2,0]$、$[0,2]$ 各有相異唯一根。
- `cover_roots` 的量詞是每一被覆蓋參數至少有一個合適盒，唯一性限定於該盒。`Triangle/Existence.lean` 的 `continuous_E`、`glue` 要求森林三頂點隨參數連續，並已證分支公式在指定集合上等於最優值，才推出沿該集合趨於交界點的全域值。根盒有序、完整參數覆蓋、分支達界及同根辨識仍要逐實例給證據，沒有由浮點提案推出這些事實。
