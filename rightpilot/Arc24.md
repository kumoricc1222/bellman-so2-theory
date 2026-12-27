# S24 的選根、候選路徑與事件

本頁採斜邊為 1 的固定手性 SO(2) 模型。令 $a=\sqrt{1-z}$、$b=\sqrt z$、$t=b/a$，實際尺度為 $R=ab$。角度以弧度計。以下在 $[0.207,c]$ 給出可行路徑及最優值上界，並在接合點 $c$ 證明最優。區間內其他參數的全域最優下界仍待證。

## 接合選根

令 $u_\delta=(\cos\delta,-\sin\delta)$、$J(x,y)=(-y,x)$，
$U=(-\cos\chi,-\sin\chi)$，$s=\operatorname{endAngle}(z,r)\in[0,r]$。
其中 $H=\sqrt{1-z\cos^2r}$、$\sin s=bH-ab\cos r$、$\cos s=aH+z\cos r$。
力方程為 $\|W\|=\|V\|=1$，其中

$$
W=U+(I+tJ)(u_r-u_s),\qquad
V=u_r-\lambda(z,ab)-\nu(a,b).
$$

$\nu=\sin\chi/b$，$\lambda=\cos s-t(\sin r-\sin s)+\cos\chi-a\nu$。
[Left](../Bellman/RightPilot/Arc24/Left/Root.lean) 與
[Band](../Bellman/RightPilot/Arc24/Band.lean) 分別在
$[0.207,0.21]$、$[0.21,1707/8000]$ 的母盒選根。
左母盒的 $(\chi,r)$ 範圍為
$[0.289758296,0.302742874]\times[0.164614236,0.171278296]$，
右母盒為 $[0.296,0.3145]\times[0.158,0.168]$。
[Joined](../Bellman/RightPilot/Arc24/Joined.lean) 用共同端點的小盒與母盒唯一性接合兩根支，得到閉區間上的連續選根。唯一性限於各指定盒。

[Checker](../Bellman/RightPilot/Arc24/Checker.lean) 以 $10^{-14}$ 格距向外核算座標割線、參數割線與中心殘差。第三式 $e=0$ 的區間為單點零。驗收要求預條件矩陣可逆、半徑非負、各行收縮界至多 $9/10$，並滿足自映射不等式。[Controls](../Bellman/RightPilot/Arc24/Controls.lean) 檢查錯誤輸入遭拒。

[Contact](../Bellman/RightPilot/Arc24/Contact.lean)、[ContactBounds](../Bellman/RightPilot/Arc24/ContactBounds.lean) 與 [Junction](../Bellman/RightPilot/Arc24/Junction.lean) 核對 S25 末端力接觸點 $c$ 的入射角及起弧角。兩條根支在這裡選取相同的方向。

## 長度與實際路徑

寫 $P=vU$、$Q=P+hW$、$B=Q+\ell V$，並由接觸方程得到 $C=C_0+vC_1$、$D=(0,d_0+vd_1)$。[Linear](../Bellman/RightPilot/Arc24/Linear.lean)、
[Atomic](../Bellman/RightPilot/Arc24/Atomic.lean) 和 [Physical](../Bellman/RightPilot/Arc24/Physical.lean) 核對線性消去與原始接觸式的雙向關係。令 $n=-Ju_r$、$\rho=1/a$。以 $Q=Z_0+\ell Z_1$ 消去後，$hD_{\rm den}=N$，其中

$$
D_{\rm den}=[U,W](Z_1+V)\cdot n-[Z_1,W]C_1\cdot n,
$$
$$
N=[U,Z_0]V\cdot n+[U,Z_1](\rho+C_0\cdot n)+[Z_0,Z_1](C_1-U)\cdot n.
$$

$[x,y]$ 為二維行列式。[Secants](../Bellman/RightPilot/Arc24/Secants.lean) 和
[Signs](../Bellman/RightPilot/Arc24/Signs.lean) 對右母盒核驗分母正及分子嚴格遞減；左側見
[Left/Signs](../Bellman/RightPilot/Arc24/Left/Signs.lean)。
[PointChecks](../Bellman/RightPilot/Arc24/PointChecks.lean) 的兩個小盒給出右側精確夾界
$0.2130149<c<0.21301505$，寬 $1.5\times10^{-7}$。
$h>0\iff z<c$、$h=0\iff z=c$、$h<0\iff z>c$。
負長度延拓不作為實際路徑。左段 [Left/Original](../Bellman/RightPilot/Arc24/Left/Original.lean) 保證原始解的 $h>0$。

在兩個根之間取力方程的割線行 $A,B'$ 和分子 $N$ 的割線行 $G_N$。欄序為 $z,\chi,r$。兩個殘差的差均為零，故

$$
(A\times B')_z\,\Delta N=((A\times B')\cdot G_N)\,\Delta z.
$$

兩個係數分別嚴格為正及嚴格為負。這只需要 $N$ 的單調性。[JoinedContact](../Bellman/RightPilot/Arc24/JoinedContact.lean) 給出原四元組 $((v,h,\ell),d)$ 的唯一性和 $h$ 符號的三個等價式。

在 $[0.207,c]$，[Candidate](../Bellman/RightPilot/Arc24/Candidate.lean) 和
[Path](../Bellman/RightPilot/Arc24/Path.lean) 組成五段直線
$0P,PQ,QB,B\to\operatorname{arc}(r),\operatorname{arc}(s)\to D$，
以及以 $C$ 為中心、半徑 $\rho$ 的弧。物理半徑為 $R\rho$，總長為 $R\,\mathrm{len}$，其中

$$
\mathrm{len}=\|P\|+\|Q-P\|+\|B-Q\|+
\|\operatorname{arc}(r)-B\|+\rho(r-s)+\|D-\operatorname{arc}(s)\|.
$$

[Straight](../Bellman/RightPilot/Arc24/Straight.lean) 結合左 4 個與右 8 個子盒，核驗其餘四段為正。[Pairing](../Bellman/RightPilot/Arc24/Pairing.lean) 推出五個直段的規範長度和為 $\lambda+\nu$，故

$$
L_B=ab\left(\lambda+\nu+\frac{r-s}{a}\right).
$$

[AtThreshold](../Bellman/RightPilot/Arc24/AtThreshold.lean) 核對 $c$ 處 $P=Q$ 及兩個參數化的長度相等。[Upper](../Bellman/RightPilot/Arc24/Upper.lean) 給出全方向逃逸、長度上界，並在 $c$ 證明候選路徑最優。

## 全方向覆蓋

[Coordinates](../Bellman/RightPilot/Arc24/Coordinates.lean) 將座標接到精確殘差與長度公式。
分數定義為 $b\,u_\delta\cdot(X-H)+a\,n_\delta\cdot(Y-H)$，
其中 $n_\delta=-Ju_\delta$，點積採實平面座標。
[Angular](../Bellman/RightPilot/Arc24/Angular.lean) 在 4+8 子盒以
**Centered.bound_sound** 核驗 12 個分數下界，直接使用原分數公式，沒有殘差校正項。
下表每列的兩個 $(X,Y,H)$ 均滿足 **score z δ X Y H ≥ 1**。

| $\delta$ | 第一組 | 第二組 |
| --- | --- | --- |
| $-21/20$ | $(0,D,B)$ | $(0,D,P)$ |
| $-21/100$ | $(0,D,P)$ | $(D,D,P)$ |
| $13/50$ | $(D,B,P)$ | $(D,B,0)$ |
| $7/5$ | $(D,B,0)$ | $(B,Q,0)$ |
| $74/25$ | $(B,Q,D)$ | $(Q,0,D)$ |
| $39/10$ | $(Q,0,D)$ | $(0,0,B)$ |

[Harmonic](../Bellman/RightPilot/Arc24/Harmonic.lean) 用調和插值連接這些見證、接觸點與弧上各點，得到所有方向的覆蓋。這裡包含接觸端點與退化的零長度段。

## 左側事件與尚待證明的下界

[PrefixEvent](../Bellman/RightPilot/Arc24/PrefixEvent.lean) 對
$G(z)=\|p_*(z)\|^2-1$ 證明嚴格遞減，且在
$(0.207269,0.207270)$ 有唯一零點 $e_{23}$。
此處 $p_*=u_r-\lambda(b^2,ab)$ 使用接合後的選根。
[PrefixPoints](../Bellman/RightPilot/Arc24/PrefixPoints.lean) 核驗兩端異號；
在接合域上，$\|p_*\|\le1\iff e_{23}\le z$。
[NormalDisk](../Bellman/RightPilot/Arc24/NormalDisk.lean) 與
[OtherDisk](../Bellman/RightPilot/Arc24/OtherDisk.lean) 給出分段累積力的單位盤界。
[SplitPairing](../Bellman/RightPilot/Arc24/SplitPairing.lean) 證明分開接觸點的抽象配對等式。若位移為 $kg$、$k\ge0$、$\|g\|=1$ 且 $p_*\cdot g=\|p_*\|$，則長度差的代數式為 $k(1-\|p_*\|)$，前提是其餘各段的有向功與目標符合配對等式。

這些結果尚未給出對任意可求長競爭曲線的匹配下界。$e_{23}$ 是指定力的單位模事件，$c$ 是接觸事件，兩者的全域換相意義仍須另證。候選上界本身無法推出整段全域最優。

## 固定權重與移動支撐邊

在 $[0.21,c]$，用 $s\ge\sin s$ 得到規範長度的上界

$$
\frac{L_B}{ab}\le\lambda+\nu+\frac{r-\sin s}{a}\le\frac{424807}{200000}.
$$

[MassTerm](../Bellman/RightPilot/Arc24/MassTerm.lean) 驗收中間式在右母盒的嚴格遞減性。[MassPoint](../Bellman/RightPilot/Arc24/MassPoint.lean) 在接點 $0.21$ 減去兩個力殘差的有理線性組合再取中心界。選根處兩項修正都為零。這裡的判定不需要質量本身的導數界。

[Gates](../Bellman/RightPilot/Arc24/Gates.lean) 由此沿用八組固定權重及 90 個移動矩形，覆蓋 $0\le\sigma\le0.513$。在 $[0.21,c]$，要用此法完成任意可求長曲線的下界，尚須證明第 8 至 11 組的 DirectAt。solves_of_direct 的假設明列這四組。$[e_{23},0.21)$ 另需低端資料。

## 核驗

在子倉根目錄執行

~~~powershell
$env:LEAN_NUM_THREADS=1
lake build Bellman.RightPilot.Arc24.Bracket Bellman.RightPilot.Arc24.Controls Bellman.RightPilot.Arc24.Gates
lake build Bellman.RightPilot.Arc24.PrefixEvent Bellman.RightPilot.Arc24.NormalDisk Bellman.RightPilot.Arc24.OtherDisk Bellman.RightPilot.Arc24.SplitPairing
python -X utf8 rightpilot/verify.py --s26
~~~

原稿 S24.md 的 SHA-256 為 5943f2f6e24c1eedaea58c792686944ffe01890dbce26235faa7d8d34cc31be4。歷史數值括區與浮點探索不作為 Lean 驗收輸入。
