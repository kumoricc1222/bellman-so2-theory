# S25 四線一弧的條件式上界

## 已核對的命題

[Atlas.covers](../Bellman/RightPilot/Arc25/Atlas.lean) 對 $0.1709\le z\le0.238$ 保證至少一個父盒的參數投影包含 $z$。[Atlas.upper](../Bellman/RightPilot/Arc25/Atlas.lean) 另有明確前提。對任一已列的父盒，若 $(z,p,q,r)$ 屬於該盒、符合 [Root](../Bellman/RightPilot/Arc25/Upper.lean) 的三個實方程，而且第三直段有向長度非負，則指定曲線可求長、對所有平移及正旋轉逃逸，且其長度精確為

$$
ab\left(\lambda+\nu+\frac{r-s}{a}\right).
$$

這兩個命題合起來仍需證明每個參數的盒內有相應的根。投影範圍包含轉相外的測試區間，並未主張全段皆由同一支最優。

## 座標、接觸與全方向可行性

- 在原稿基底 $N=(b,a)$、$X_0=(a,-b)$ 下以 $R=ab$ 為長度單位。[physical](../Bellman/RightPilot/Arc25/Curve.lean) 將複數座標 $w$ 映至 $R(b+ia)\overline w$。這個基底反轉方向，把正旋轉共軛成另一正旋轉。允許的放置仍為 SO(2) 與平移。[angles](../Bellman/RightPilot/Arc25/Witness.lean) 在物理平面逐一核對兩條直角邊的法向。
- [Coordinates](../Bellman/RightPilot/Arc25/Coordinates.lean) 從正平方根和反正切選取 $0\le s\le r$。路徑由 $0,P,B$ 接到圓弧起點，按參數遞減走到終點，再直達 $D$。[path_length](../Bellman/RightPilot/Arc25/Curve.lean) 計算總變差。[len_eq_mass](../Bellman/RightPilot/Arc25/Length.lean) 用駐點與接觸條件證明長度等式，允許第三段為零。
- 在弧窗 $[s,r]$ 上，三個見證點 $D,C+\rho n_\delta,P$ 的加權支撐和恆等於 1。其餘角度只用 $0,P,B,D$。同一組三個見證點的支撐和是 $A\cos\delta+B\sin\delta$。每個角窗短於 $\pi$，兩端下界 1 即推出全窗下界 1。端點與分段見 [all_angles](../Bellman/RightPilot/Arc25/Harmonic.lean)。
- 角度 $r$ 附近用 [tangent_score](../Bellman/RightPilot/Arc25/Tangent.lean) 保留等號，精確化為 $\cos x+a\ell_3\sin x$。可直接從 $r$ 接到 $7/5$，或先接到 $13/50$ 再換見證點。核驗器接受其中任一已證方案。
- [geometry_sound](../Bellman/RightPilot/Arc25/GeometryBox.lean) 由四個輸入區間計算座標及直段投影。[Geo.sound](../Bellman/RightPilot/Arc25/MarginCheck.lean) 和 [Cell.upper](../Bellman/RightPilot/Arc25/Cell.lean) 檢查分母、平方根、角度範圍、第四段符號與全部支撐端點。141 個父盒均以 Lean 核心驗算。

## 根與下界仍待完成

[scalar_iff](../Bellman/RightPilot/Arc25/System.lean) 將三個根方程等價改寫為僅含基本運算、平方根與 $r$ 的正弦餘弦的殘差，消去終端反正切。[SlopeBox](../Bellman/RightPilot/Arc25/SlopeBox.lean) 及 [SlopeTrig](../Bellman/RightPilot/Arc25/SlopeTrig.lean) 包住兩點之間的割線係數。[root_criterion](../Bellman/RightPilot/Arc25/RootCriterion.lean) 將逐列收縮、中心漂移和逐軸包含條件轉為每個參數的盒內唯一根。具體數值條件尚待與三元殘差接合。

仍須核驗父盒之間的同根識別、第三段過零、兩條候選的長度差及真正等長點。下界需處理連續支撐源和其餘走訪，再回到所有可求長曲線。

## 來源重建

一般核驗只使用倉庫內的 Lean 證書。若有歷史來源，可用下列命令比對向外取整至 $10^{-14}$ 的輸入盒。

```sh
python -X utf8 rightpilot/arc25.py /path/to/arc_branch_resume_certificate_2026-10-20.json
```

原始 JSON 的 SHA-256 為 `655b9da995018129f6f3962d3983de6f591821f6d0fab11a6b935c650c114228`。歷史證書的收縮結果和狀態文字未被當作公理。
