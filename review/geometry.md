# C3 至 C4.2　修訂版獨立幾何審稿

**判定**　C3 的首次抵達、C4 的左右鏈與法向錐、C4.1 的指定弧選邊、C4.2 的全曲線退化分類均已有實質證明。未發現會使這些幾何歸約或後續條件下界無效的反例。新增的 `CyclicEndRemoval.initial_scan` 對同一套後續掃描同時容許首塊正讀與逆讀。固定標記表時可先去掉空塊。要涵蓋之後所有細化，則保留每一真頂點並先固定掃描方向。

本次靜態審閱比對 `C18/spec/Bellman_SO2_Formal_Proof_ZH_C1-C8.tex` 第 134–211 行、`C18/teaching-17.txt` 第 218–369、874–883 行、`C18/AGENTS.md` 第 86–105 行、`output/SO2-review/geometry.md` 及工作樹的 `manuscript/C1-C8-revised.tex` 同段。原稿 SHA-256 為 `ef95374c6388b21eaa739d5dddf6d5a648dd75cd6e8a0a851357892ff28fecf4`，修訂稿為 `52498f9bec0824b1613c5bf8b80e64ab88b9fc6feb68f83bece1cbb598a13b01`。審查對象包含尚未提交的新檔，不能以舊提交的建置回執替代。未在本輪重建工程。下列 Lean 路徑均相對於 `Bellman/`，定理按所在檔的命名空間簡寫。

## C3　從有限折線到兩端刪除

| 義務 | 判定與型別 |
|---|---|
| 極點、首次與捷徑，稿 134–137 | **符合**。`Geometry/FirstArrival.lean` 的 `first_extreme_traversal` 對任意 `xs : List ℂ` 輸出 `first` 和 `best`。前者為不重複子列，恰含全部極點，按原列 `idxOf` 嚴格遞增，首次索引確能讀回該點。凸包相同，且 `chainLength best ≤ chainLength first ≤ chainLength xs`。後者為前者的排列，對全部排列最短，端點自由。`extreme_chord_hit` 排除在一條非零弦內首次遇到極點，零弦兩端已等於該點。折線影像與節點同凸包由各節點在影像上、各弦在凸包中推出，可搭配 `Analysis/Polygon.lean` 的 `polygon_node`、`polygon_cell` 及 `Analysis/ExactLength.lean` 的 `polygon_length`。這是節點序加線段引理的表述，沒有另對連續時間取下確界。 |
| 首次與原歸約的區別 | **舊說明已可更正**。三個不共線點的 `[A,B,A,C]`，首次序為 `[A,B,C]`。`SO2/ExtremeTraversal.lean` 的 `exists_shortest_extreme_traversal` 仍用 `dedup` 的末次子列 `[B,A,C]`。`Triangle/Lower.lean` 的 `Forest.reduce` 只需要其同凸包及最短性。引用首次見證應指向新定理，不能把舊選法稱為首次。 |
| 反轉、交錯弦與閉邊不交，稿 139–144 | **符合**。`SO2/Crossing.lean` 的 `exists_shorter_of_crossing` 要求兩個 `Wbtw` 和 `¬ Wbtw ℝ a x c`，反轉中段後得嚴格改善。`SO2/ExtremeChords.lean` 的 `extreme_chord_crosses_opposite_sides` 從嚴格異側推出所需條件。`alternating_interior_crossing` 從逆時針子列 `[a,c,b,d]` 得兩個 `Sbtw`。`Geometry/Bridges.lean` 的 `disjoint_nonadjacent` 在不重複、極點及全排列最短性下直接排除兩條非鄰閉邊的一切接觸。 |
| 後綴、循環區塊及投影，稿 144–149 | **符合**。`shortest_extreme_remainder_one_side` 容許任意先行子列，後綴首邊以外的剩餘頂點嚴格同側。`SO2/FiniteBoundary.lean` 的 `exists_oriented_boundary` 和 `SO2/GeometricBoundaryOrder.lean` 的 `cyclic_endRemoval_of_shortest` 由幾何和最短性構造 `CyclicEndRemoval`。`Triangle/Chord.lean` 的 `EndRemoval.drop_factor` 對任一刪除數輸出連續餘段，已訪者是它的循環補段。`CyclicEndRemoval.restrict` 允許刪去首點，投影全空須用空字分案。`shortest_boundary_route` 本身沒有輸出全排列最短性，若要同一見證，先取 `first_extreme_traversal` 的 `best`，再對它用上述兩條幾何引理。 |
| 計數，稿 146–148 | **符合**。`Geometry/Counting.lean` 的 `distinctEndOrders_length`、`distinctEndOrders_nodup`、`distinctEndOrders_sound`、`distinctEndOrders_complete` 覆蓋長度、無重複、可靠性和窮盡性。固定首點後剩 $k-1=n+1$ 點，故有 $2^{k-2}$ 種。$k=2$ 時末點只選一次。此數量不表示每一序都最短。 |

## C4　任意頂點序與兩端刪除序的界線

| 義務 | 判定與型別 |
|---|---|
| 正寬、間隙和三點，稿 153–159，教 274–302 | **符合**。`Triangle/ProfileWork.lean` 的 `full_generators`、`Geometry/Traversal.lean` 的 `width_of_det` 和 `interleaved_of_width` 由非共線性排除同一點兼屬兩個相反極值集合。`SO2/SupportOrder.lean` 的 `exists_interleaved_supports` 使用方向圓連通性，得到單位 $n$ 和 $i<j<k$ 的最大、最小、最大投影。無最短或兩端刪除前提。`Geometry/SupportFrame.lean` 的 `support_gap` 在有限集合、已知一個嚴格較低點及模長上界 $D$ 下，給出可取到的正間隙 $g$ 和 $g-2D\Vert u-n\Vert$ 下界。對 $-n$ 同用一次即可。間隙取遍有限頂點，若取遍整個凸包的非最大點，差值下確界通常為零。 |
| 整個支撐面、旋轉及反走，教 301–308 | **符合**。`Geometry/Bridges.lean` 的 `supporting_face_segment` 在緊凸集、非零法向及相異同面極點下給整個面恰為閉線段。`support_frame` 取單位複數 $q$ 使 $qn=i$，按需要反轉整條走訪並互換兩端，保有按時序的三點子列、右端在先、支撐、長度與任意森林的分數。若輸入最短，輸出也對全排列最短。沒有反射森林。 |
| 左右鏈，教 309–316 | **符合，限真頂點**。`cut_at_vertex` 同時改變有向邊界及刪除見證的切點，不改走訪。`Geometry/HorizontalChains.lean` 的 `top_successor` 使逆時針序從右上 $F$ 起即接左上 $T$。`horizontal_chains` 要求 `CyclicEndRemoval`、非遞減真時間及 $F\prec M\prec T$。對任一支撐真頂點 $P$，若 $u_x>0$，則 $P=F,M$ 之一或有子序 $F,T,M,P$，並且 $\tau(P)\le\tau(M)$。若 $u_x<0$，則 $P=T,M$ 之一或有子序 $F,T,P,M$，並且 $\tau(P)\ge\tau(M)$。底部 $M$ 不需唯一。對不指定支撐方向的整條鏈，直接用 `Triangle/ClosedMarks.lean` 的 `witness_arc` 排除已訪與未訪交錯。水平分量為零不給單側結論，邊內部沒有頂點訪時。 |
| 法向錐、角窗及循環，稿 161，教 324–329 | **符合**。`Geometry/NormalCone.lean` 的 `adjacent_normal_cone` 只要求 `OrientedBoundary (a :: v :: b :: rest)`，取前鄰、當前、後鄰為起始三點。輸出兩條有向外法線的角 $l<r$ 且 $r-l<\pi$。對每個單位 $u$，整個凸包在 $v$ 受支撐，分別等價於兩個相鄰內積非正、存在 $t\in[l,r]$ 使 $\mathrm{cis}(t)=u$。開窗給 `StrictSupportOn`，兩端給相鄰頂點並列。結合 `supporting_face_segment` 得整條邊。`SO2/MarkedBoundary.lean` 的 `sort_vertices_at_cut` 和 `Triangle/AngularSplit.lean` 的 `weak_window_order` 以嚴格代表角排序並排除弱接觸逆序，後者用開週期，接縫兩份需另依下節處理。 |

## C4.1　同角、共同細化與適應性選邊

| 義務 | 判定與型別 |
|---|---|
| 兩個端點位置、分力與做功，稿 182–190 | **符合**。以切向 $Jn$ 的投影區分前後端。`Geometry/Contacts.lean` 的 `separate_face_contacts` 用兩側傾角區分端點，`Triangle/ClosedMarks.lean` 的 `coherent_closed_marks` 允許閉週期，接縫下端只收 $+1$，上端只收 $-1$。傾角只用於構造排序見證。`Geometry/FaceSplit.lean` 的 `compact_face_endpoints`、`compact_face_force_split` 將面內接觸改為兩個非負份額，保存總力及做功。分給兩端需兩個欄位，仍應按新分配驗尾力。 |
| 真走訪、整塊、零步與投影，稿 193–195 | **符合修訂稿所加前提**。`CyclicEndRemoval.uniform_scan` 對每個頂點保留一塊，含空塊。`Triangle/MarkProjection.lean` 的 `whole_block_prefix`、`cyclic_whole_block_prefix` 將每個真切口分為完成塊及剩餘塊，後者在標記無重複時給排列等式。`expanded_time_sorted`、`SO2/MarkedChronology.lean` 的 `chronological_mark_times` 保留非遞減時間，同點位移為零。無標記頂點可以使不同真切口對應同一字首。原稿若解成任意走訪會錯，正方形循環 $A,B,C,D$ 各一字，走 $A,C,B,D$ 第二步已違規。 |
| 首個有標記塊的兩種起讀方式，稿 193，教 356 | **符合**。`Geometry/InitialScan.lean` 的 `Bellman.SO2.CyclicEndRemoval.initial_scan` 以真走訪 `v :: rest` 為輸入，先選一套對應 `rest` 的 `scan`，再量化所有標記塊 `b`。當展開循環非空，`b v` 或 `(b v).reverse` 接上完全相同的 `(scan b).flatten` 都是合法的兩端刪除序。該尾序與過濾可交換，首塊則用 `List.filter_reverse` 即得逆讀的交換式。對固定表若先遇空塊，以 `CyclicEndRemoval.restrict` 留下有標記頂點，再用 `Geometry/Markers.lean` 的 `flatMap_filter_nonempty` 辨認原標記循環，便可對首個非空塊套此定理。全空時直接得空字。若未來可能在空塊加字，應對未投影真序預選掃描，保留所有空塊，不能把固定表的選擇自由擴大到任意粗序。 |
| 同角相容性與兩表，稿 190、198 | **符合，須共用資料**。`monotone_endpoint_choice` 和 `endpoint_choice_compatible` 給出固定字不出現後端先於前端的充要條件。原稿「任一」若逐字任選，可讓兩個自由字先後落在後端、前端而衝突。修訂稿已改非遞減。`Geometry/Bridges.lean` 的 `two_table_scan` 以共用字母表、線性有序鍵、兩表無重複、共同投影相等、掃描與過濾可交換為前提。鍵可取提升角和端點側的字典序，支撐頂點由共用 `point` 固定。它保證合併表及兩個掃描投影，幾何合法性另用 `coherent_closed_marks`。同端的 `[a,b]` 和 `[b,a]` 無共同保序細化。 |
| 插入與嚴弱時間，稿 201–208 | **符合**。抽象層先有 `∃ scan, ∀ b`，幾何層的 `coherent_closed_marks` 先固定最短走訪、非嚴格支撐接縫、標記到頂點的映射，再有 `∃ scan, ∀ marks ang side`。各次插入後刪新字回到同一粗序。新字可將所選支撐點編入標記資料，不得更改共用字的見證。`insertion_barrier` 需有實現且兩字在場，全部合法序的嚴格先後才給真時間弱不等式。反方向由 `idxOf_lt_of_mark_time_lt` 保留真嚴格時間。 |
| 指定弧與同向退化，稿 165–167、210–211 | **符合修訂稿**。`Geometry/OrderedTransition.lean` 的 `ordered_transition` 對指定逆時針弧及任意布林狀態，從未訪到已訪，輸出弧上相鄰的跨界兩點及閉窗內共同支撐角。只需存在一條，未聲稱唯一。`forward_face_arc` 和 `same_angle_transition` 對同向異點按切向先後分零寬與整圈。以逆時針單位正方形 $A=(0,0),B=(1,0),C=(1,1),D=(0,1)$ 為例，只訪 $A$，沿 $B,C,D,A$ 的跨界邊是 $DA$，法向向左。雖然 $A,B$ 都支撐向下，該弧不能縮成向下的零寬窗。另由 `witness_arc` 處理同狀態兩見證，由 `same_vertex_slot` 處理同一點且寬小於 $\pi$ 的閉槽。 |

## C4.2　點、線段與任意連續曲線

**符合一般尺度**。`Triangle/Diameter.lean` 的 `Forest.diameter` 取三邊長最大值，`longest`、`dist_le` 證其達到且支配閉三角形所有點對。`strict_dist` 只需一點在內部、另一點在閉三角形，即得嚴格小於直徑。`maximal_pair`、`pair`、`segment_score`、`point` 給出 $m_T(S)=R\,d/d_T$ 及 $m_T(\{p\})=0$，其中 $R=2\Delta$。原稿的 $Rd$ 限於直徑為一。

`Geometry/DegenerateCurve.lean` 的 `degenerate_hull` 從非空緊生成集取直徑點對。`degenerate_curve` 對每條 `Curve` 只假設其凸包不含非共線三點，便以同一對有序命中時刻給出整個凸包、直徑、分數、逃逸當且僅當 $d\ge d_T$ 及長度至少 $d$。允許兩點重合及無窮長，長度不等式在 `ℝ≥0∞` 中成立。原稿附單段取極限只適用於正長線段。`Triangle/Lower.lean` 的 `inflate` 改以兩個獨立方向加入節點，保留舊節點且增長至多 $4\delta$，故連單點也可傳遞。這一步不保證任何額外的一般位置限制。
