# S23 三原子分支的端點與接觸方程

固定手性 SO(2)，斜邊為 1，$a=\sqrt{1-z}, b=\sqrt z$。規範座標的距離乘 $ab$ 得實際長度。此頁給出局部力平衡、根選擇和接觸幾何。全域最優解的已證範圍見 [S24](Arc24.md)。

## 消元與驗根

設 $d=\sqrt{A^2+B^2}$，$A=2ab(1-2z)(1-4z)$，$B=1-6z+20z^2-16z^3$。
[Reflection](../Bellman/RightPilot/Arc23/Reflection.lean) 從 $u_r=(B,-A)/d$ 出發，依次關於垂直於 $(b,a),(a,b),(a,-b)$ 的直線反射，得到 $p,u_2,w$。三次力跳共用兩個正權重。代數化簡給出

$$
d\lambda=-2(8z^2-8z+1),\qquad d\nu=a(2-8z),\qquad
d\,w\cdot(-b,a)=bW,\quad W=32z^3-64z^2+36z-5.
$$

[Bridge](../Bellman/RightPilot/Arc23/Bridge.lean) 把 $E=d\sqrt{1-z\nu^2}$、$U=d C_s$ 化為單變數根式，$C_s$ 為末端切向的水平分量。對 $k=B$ 與 $k=B+2(1-z)W$ 分別使用

$$
Q_k=\sqrt{1-z}\sqrt{d^2-U^2}-\sqrt z\,(U-k).
$$

兩式依次等於 $a^2d\mu$、$a^2dD_N$，其中 $D_N=2w\cdot(-b,a)+\mu$。由於 $a^2d>0$，可以直接比較符號。

[Eliminants](../Bellman/RightPilot/Arc23/Eliminants.lean) 在 $[0.2072,0.20727]$ 給出有理包絡，特別是 $k\le B<U$。先比較

$$
G_k=(1-z)(d^2-U^2)-z(U-k)^2.
$$

[Gap](../Bellman/RightPilot/Arc23/Gap.lean) 把 $G_k$ 寫成 $4z(1-z)^2(F+H E)$。兩種情形都有 $H>0,F<0$。乘上正的共軛因子 $HE-F$ 後，只留下正因子與以下兩式，依次對應 $\mu$ 和 $D_N$。

$$
P_{23}=15-134z+400z^2-576z^3+416z^4-128z^5,
$$
$$
P_{22}=512z^4-1200z^3+980z^2-325z+35.
$$

[Events](../Bellman/RightPilot/Arc23/Events.lean) 改用 $1/4-z$ 展開，除常數項外各係數皆正。因此每式在 $z\le1/4$ 嚴格遞減，且各有唯一零點。用有理端點直接代入得到

$$
0.20724201573709<e_{22}<0.20724201573712,\qquad
0.20726964769546<e_{23}<0.20726964769547.
$$

[Signals](../Bellman/RightPilot/Arc23/Signals.lean) 用 $P_{23}\ge0$ 和 $U>B$ 證出 $d^2-U^2>0$。在 $[0.2072,e_{23}]$，兩個 $Q_k$ 與對應多項式同號，包含等號。這樣不需要假設根式函數本身單調，也不會把平方引入的其他解帶進活動區間。

## 與 S24 接合

[Junction](../Bellman/RightPilot/Arc23/Junction.lean) 從已證全域解的左端點 Arc24.Prefix.event 反推。此處 S24 兩條單位力方程和前綴等號同時成立。[PrefixData](../Bellman/RightPilot/Arc23/PrefixData.lean) 把它們譯成三個正跳躍，[Reverse](../Bellman/RightPilot/Arc23/Reverse.lean) 以反射唯一性辨識 $u_r,\lambda,\nu,w$。

[PrefixAngle](../Bellman/RightPilot/Arc23/PrefixAngle.lean) 直接由原分支驗出 $C_s=\cos s$ 及 $a\sin s=b(\cos s-\cos r)$。因此 $G_B=0$，五次式的唯一性給出 Arc24.Prefix.event $=e_{23}$。這一步不預設舊事件位於新根的任何一側。

[Angles](../Bellman/RightPilot/Arc23/Angles.lean) 在此點識別 $r=\arctan(-(u_r)_y/(u_r)_x)$ 和 $s=\arctan(S/C_s)$，使用角度所在的象限排除其他週期。solves_at_event 給出物理最優值

$$
ab\bigl(\lambda+\nu+\mu+(r-s)/a\bigr),\quad \mu=0.
$$

取等路徑為已經驗證的 S24 路徑，並保留任意可求長逃逸曲線的下界。

## 幾何效果與範圍

[Active](../Bellman/RightPilot/Arc23/Active.lean) 給出 $N_0=w+\mu(-b,a)$ 的精確判準。在 $0.2072\le z\le e_{23}$ 有

$$
\|N_0\|^2-1=\mu D_N,\qquad \|N_0\|\le1\iff e_{22}\le z.
$$

在活動區間兩端恰好取等，中間嚴格小於 1。[Sector](../Bellman/RightPilot/Arc23/Sector.lean) 給出 $C_s>(u_r)_x>0.97$、$0<S<1/4$、$\kappa>0$、$\mu a-2S<0$，並排除第一段為零。

[EndGeometry](../Bellman/RightPilot/Arc23/EndGeometry.lean) 從新接觸和末段相切求得 $P,C,D$ 的唯一位置，驗證切向位移與長度。[Contacts](../Bellman/RightPilot/Arc23/Contacts.lean) 把另外三條接觸等式轉成三元線性系統，給出行列式非零時的唯一解，並核對起弧相切。

[Determinant](../Bellman/RightPilot/Arc23/Determinant.lean) 將三個單位向量及起弧法向各乘 $d$。設 $M$ 為原三元系統的係數矩陣，得到

$$
d^4\det M=-2a^2b(4z-1)(8z^2-8z+1)^2(-d^2).
$$

在 $[0.2072,0.20727]$，$d>0$、$4z<1$，而 $-2(8z^2-8z+1)=d\lambda>0$，故行列式不為零。這項結論對整段同時成立。

還需驗證剩餘各段長度與轉向、全旋轉逃逸、精確總長，以及三原子分配下每一合法順序的下界。這些根和局部接觸等式沒有給出 $e_{22}\le z<e_{23}$ 的全域最優性，也沒有證明左右兩支路徑逐點相同。

## 重現

在子倉執行下列命令。原稿 S23.md 的 SHA-256 為 3af088630a9d68086832950124091a2259c4b2439e5f7acfdbbe41efeac4f363。

~~~sh
lake build Bellman.RightPilot.Arc23.Angles Bellman.RightPilot.Arc23.Sector Bellman.RightPilot.Arc23.Determinant
python -X utf8 rightpilot/verify.py --s26
~~~
