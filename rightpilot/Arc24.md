# S24 的選根和新增線段的消失條件

本頁使用斜邊為一、固定手性的 SO(2) 模型。最優解定理仍為
[solution_from_contact](../Bellman/RightPilot/Continue25/ExactContact.lean)，範圍是 $c\le z\le 1/2$。
以下結論識別 S24 的力方程、線性接觸解和退化事件。$z<c$ 的全域最優性仍待證明。

## 一個盒子上的唯一連續根

令 $I=[21/100,1707/8000]$，角度用弧度。令 $a=\sqrt{1-z}$，$b=\sqrt z$，
$t=b/a$，$u_\delta=(\cos\delta,-\sin\delta)$，$J(x,y)=(-y,x)$。
令 $H=\sqrt{1-z\cos^2 r}$，$\sin s=bH-ab\cos r$，$\cos s=aH+z\cos r$。
角度 $s$ 使用 S25 的 $s\in[0,r]$ 選擇。取

$$
U=(-\cos\chi,-\sin\chi),\quad W=U+(I_2+tJ)(u_r-u_s),\quad
V=u_r-\lambda(z,ab)-\nu(a,b),
$$

其中 $\nu=\sin\chi/b$，$\lambda=\cos s-t(\sin r-\sin s)+\cos\chi-a\nu$。
對每個 $z\in I$，兩個殘差 $\|W\|^2-1,\|V\|^2-1$ 在

$$
(\chi,r)\in[0.296,0.3145]\times[0.158,0.168]
$$

有且僅有一組共同零點。[Branch](../Bellman/RightPilot/Arc24/Branch.lean) 的
`Band.pair_iff` 直接給出雙向命題，`Band.continuous` 給出選根的連續性。唯一性限於上列角度盒。

[Band](../Bellman/RightPilot/Arc24/Band.lean) 只保存整數格端點及有理預條件矩陣。
[Checker](../Bellman/RightPilot/Arc24/Checker.lean) 用格距 $10^{-14}$ 的向外區間核算座標割線、參數割線和中心殘差。
加上的第三式為 $e=0$，其區間只有零。驗收同時要求預條件矩陣可逆、非負半徑、每一行的收縮界至多 $9/10$，以及每個座標滿足自映射不等式。
[Controls](../Bellman/RightPilot/Arc24/Controls.lean) 驗證奇異矩陣、漏掉第三式及顛倒端點均會遭拒。

## 力的臨界點和線段消失是同一事件

[Continue25](Continue25.md) 的 $c\in(213/1000,1707/8000)$ 由末端力的模等於一選定。
在 $c$ 令 $(p,q,r)$ 為 S25 已選定的根。[Contact](../Bellman/RightPilot/Arc24/Contact.lean)
核實 $\chi=\arccos(-p/\sqrt{p^2+q^2})$ 和 $r$ 解 S24 方程。
[ContactBounds](../Bellman/RightPilot/Arc24/ContactBounds.lean) 核實
$\chi\in[0.30,0.313]$，$r\in[0.1591,0.1627]$。
由盒內唯一性，[Junction](../Bellman/RightPilot/Arc24/Junction.lean) 識別出同一根。

寫 $P=vU$，$Q=P+hW$，$B=Q+\ell V$，$\rho=1/a$，$n=-Ju_r$。
兩個原子接觸方程給 $Q=Z_0+\ell Z_1$，末端切線的消去給 $C=C_0+vC_1$。
精確座標見 [Atomic](../Bellman/RightPilot/Arc24/Atomic.lean) 和
[Center](../Bellman/RightPilot/Arc24/Center.lean)。對起端切線 $(B-C)\cdot n=\rho$，
[Linear](../Bellman/RightPilot/Arc24/Linear.lean) 證得 $hD=N$，其中 $[x,y]$ 表示二維行列式，

$$
D=[U,W]\,(Z_1+V)\cdot n-[Z_1,W]C_1\cdot n,
$$

$$
N=[U,Z_0] V\cdot n+[U,Z_1]\,(\rho+C_0\cdot n)+[Z_0,Z_1]\,(C_1-U)\cdot n.
$$

[Secants](../Bellman/RightPilot/Arc24/Secants.lean) 同時取兩個力方程和 $N$ 的三元割線。
令 $A,B'$ 為前兩行，$G$ 為第三行，欄序為 $z,\chi,r$。
在兩個根之間，前兩個殘差的差均為零，因此

$$
(A\times B')_z\,\Delta N=((A\times B')\cdot G)\,\Delta z.
$$

[Signs](../Bellman/RightPilot/Arc24/Signs.lean) 在整個盒子上證明左係數嚴格為正、右係數嚴格為負，並核實 $D>0$ 和 $[U,W]>0$。
由此得到 $N$ 在根支上嚴格遞減。此處不需要 $h$ 的導數界。

[Configuration](../Bellman/RightPilot/Arc24/Configuration.lean) 將 S25 的實際點代回 S24 的線性系統，得到 $v,\ell>0$、$h=0$。
[Event](../Bellman/RightPilot/Arc24/Event.lean) 證明每個 $z\in I$ 有唯一的三元有向長度解，且

$$
h>0\iff z<c,\qquad h=0\iff z=c,\qquad h<0\iff c<z.
$$

[Unit](../Bellman/RightPilot/Arc24/Unit.lean) 證明三個方向均為單位向量。[Physical](../Bellman/RightPilot/Arc24/Physical.lean) 將原始四個接觸方程與消去後的系統及末端座標作雙向核對。[Original](../Bellman/RightPilot/Arc24/Original.lean) 的 `original_unique` 和 `original_sign` 直接對原始四元組 $((v,h,\ell),d)$ 給出唯一性與上述三個等價式。

整個推導沒有把 $z>c$ 的負長度延拓視為實際路徑。仍須檢查活動側的其餘段長、弧與全方向支撐，證明長度及任意可求長競爭者的匹配下界，並延向 $21/100$ 以下的事件。單憑上述消失條件不能判定最優解的型態必定在 $c$ 改變。

## 更窄的精確夾界

[PointChecks](../Bellman/RightPilot/Arc24/PointChecks.lean) 在兩個有理參數各自驗證一個小盒。每個小盒有自己的存在性證明，並由母盒的唯一性確定與原選根相同。左點的 $N$ 嚴格為正，右點嚴格為負。[Bracket](../Bellman/RightPilot/Arc24/Bracket.lean) 因而得到

$$
0.2130149 < c < 0.21301505.
$$

這個有理開區間寬度為 $1.5\times 10^{-7}$。歷史資料中更細的十四位小數區間未在此認證。

## 核驗

在子倉根目錄執行以下命令。

```powershell
$env:LEAN_NUM_THREADS=1
lake build Bellman.RightPilot.Arc24.Bracket Bellman.RightPilot.Arc24.Controls
python -X utf8 rightpilot/verify.py --s26
```

原稿 S24.md 的 SHA-256 為 `5943f2f6e24c1eedaea58c792686944ffe01890dbce26235faa7d8d34cc31be4`。定理重播只使用倉庫中的 Lean 原始檔及其固定依賴。歷史數值事件括區和探索用浮點微分均不作為驗收輸入。
