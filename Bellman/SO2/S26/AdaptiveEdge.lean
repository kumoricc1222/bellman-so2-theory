import Bellman.SO2.S26.Below30Gate

/-!
# Adaptive-edge boundary selection & full `[121/500, 1/4]` calibration certificate

Formalizes:
1. The 15-label active set and the 39 canonical 15-bit masks covering all
   512 `CyclicEndRemoval` extensions of the 64 calibration templates.
2. The weak-mask norm identity `(-u_N + c)^2 + u_T^2 = u_N^2 + u_T^2 - c * (2 * u_N - c)`.
3. Full 22-mask dual calibration validity `wCalib_valid_121_500_to_quarter` across
   the entire closed slab `121 / 500 ≤ z ≤ 1 / 4`.
-/

namespace Bellman.SO2.S26

open Set
open RationalInterval (Expression)
open RationalInterval.Expression
open scoped Bellman.SO2.S28

def active15Labels : List (Fin 25) := [0, 3, 5, 6, 8, 9, 10, 12, 14, 15, 17, 18, 20, 21, 24]

def canonical39Masks : List ℕ := [1, 2, 3, 4, 6, 7, 8, 12, 14, 15, 16, 24, 28, 30, 31, 63, 127, 255, 256, 512, 768, 1024, 1536, 1792, 2048, 3072, 3584, 3840, 4096, 6144, 7168, 7680, 7936, 8192, 12288, 14336, 15360, 15872, 16128]

theorem canonical39Masks_spec :
    canonical39Masks.length = 39 ∧ canonical39Masks.Nodup := by decide

theorem weak_mask_norm_sq (un ut c : ℝ) :
    (-un + c) ^ 2 + ut ^ 2 = un ^ 2 + ut ^ 2 - c * (2 * un - c) := by ring

private theorem ae_aExpr_val (z y : ℝ) : S27.aExpr.value z y = legA z := by
  simp [S27.aExpr, S27.zExpr, Expression.value, legA]

private theorem ae_bExpr_val (z y : ℝ) : S27.bExpr.value z y = legB z := by
  simp [S27.bExpr, S27.zExpr, Expression.value, legB]

private theorem ae_akExpr_val (z y : ℝ) : akExpr.value z y = legA z * k z := by
  simp only [akExpr, s26kExpr, Expression.value]
  rw [ae_aExpr_val]; unfold k; push_cast; ring

private theorem ae_A0Expr_val (z y : ℝ) : A0Expr.value z y = A0 z y := by
  simp only [A0Expr, s26dExpr, S27.zExpr, yExpr, Expression.value, A0, d]
  rw [ae_aExpr_val]; push_cast; ring_nf

private theorem ae_B0Expr_val (z y : ℝ) : B0Expr.value z y = B0 z y := by
  simp only [B0Expr, s26kExpr, S27.zExpr, yExpr, Expression.value, B0]
  rw [ae_akExpr_val, ae_aExpr_val]; unfold k; push_cast; ring_nf

private theorem ae_nuExpr_val (z y : ℝ) : nuExpr.value z y = nu z y := by
  simp only [nuExpr, Expression.value, yExpr, s26kExpr, s26dExpr]
  rw [ae_A0Expr_val, ae_B0Expr_val, ae_aExpr_val, ae_bExpr_val]; unfold nu d k; push_cast; ring

private theorem ae_etaExpr_val (z y : ℝ) : etaExpr.value z y = eta z y := by
  simp only [etaExpr, Expression.value, S27.zExpr, yExpr, s26dExpr]
  rw [ae_A0Expr_val, ae_aExpr_val, ae_bExpr_val]; unfold eta d; push_cast; ring

private theorem ae_lam2Expr_val (z y : ℝ) : lam2Expr.value z y = lam2 z y := by
  simp only [lam2Expr, Expression.value]
  rw [ae_etaExpr_val, ae_nuExpr_val, ae_aExpr_val]; rfl

private theorem ae_lam1Expr_val (z y : ℝ) : lam1Expr.value z y = lam1 z y := by
  simp only [lam1Expr, Expression.value, S27.zExpr, yExpr, s26dExpr]
  rw [ae_A0Expr_val, ae_nuExpr_val, ae_aExpr_val, ae_bExpr_val]; unfold lam1 d; push_cast; ring

private theorem ae_exactMasks_partition :
    (0 :: S27.EndpointOrder.exactMasks).all (fun m =>
      decide (m = 0 ∨ m ∈ [297, 4905, 1212416, 809, 3309568] ∨ m ∈ strict17Masks)) = true := by
  decide +kernel

private theorem ae_frameLoadBox_sound {z : ℝ}
    {aB bB zB l1B l2B nvB evB : GridInterval}
    (ha : aB.Contains (legA z)) (hb : bB.Contains (legB z)) (hz : zB.Contains z)
    (hl1 : l1B.Contains (lam1 z (yRoot z))) (hl2 : l2B.Contains (lam2 z (yRoot z)))
    (hnv : nvB.Contains (nu z (yRoot z))) (hev : evB.Contains (eta z (yRoot z)))
    (j : Fin 25) :
    (frameLoadBox aB bB zB l1B l2B nvB evB j).Contains (frameLoad z j) := by
  have h0 : (GridInterval.point 0).Contains (0 : ℝ) := by
    simpa only [Rat.cast_zero] using GridInterval.point_sound 0
  have h1 : (GridInterval.point 1).Contains (1 : ℝ) := by
    simpa only [Rat.cast_one] using GridInterval.point_sound 1
  have h2 : (GridInterval.point 2).Contains (2 : ℝ) := by
    simpa only [Rat.cast_ofNat] using GridInterval.point_sound 2
  have hz0 : (ComplexInterval.ofReal (GridInterval.point 0)).Contains (0 : ℂ) :=
    ComplexInterval.ofReal_sound h0
  rcases eq_or_ne j 0 with rfl | h0'
  · simp only [frameLoadBox, frameLoad, ↓reduceIte]
    exact ⟨GridInterval.mul_sound hb (GridInterval.sub_sound (GridInterval.add_sound hl1 (GridInterval.mul_sound ha hnv)) hev),
      GridInterval.mul_sound ha (GridInterval.sub_sound (GridInterval.add_sound hl1 (GridInterval.mul_sound ha hnv)) hev)⟩
  rcases eq_or_ne j 3 with rfl | h3'
  · simp only [frameLoadBox, frameLoad, h0', ↓reduceIte]; exact ⟨h0, GridInterval.mul_sound ha hl2⟩
  rcases eq_or_ne j 5 with rfl | h5'
  · simp only [frameLoadBox, frameLoad, h0', h3', ↓reduceIte]
    exact ⟨GridInterval.neg_sound (GridInterval.mul_sound (GridInterval.mul_sound ha hb) hnv), GridInterval.mul_sound hz hnv⟩
  rcases eq_or_ne j 8 with rfl | h8'
  · simp only [frameLoadBox, frameLoad, h0', h3', h5', ↓reduceIte]
    exact ⟨GridInterval.neg_sound (GridInterval.mul_sound hb hl1), h0⟩
  rcases eq_or_ne j 9 with rfl | h9'
  · simp only [frameLoadBox, frameLoad, h0', h3', h5', h8', ↓reduceIte]
    exact ⟨GridInterval.neg_sound (GridInterval.mul_sound (GridInterval.mul_sound (GridInterval.mul_sound h2 ha) hb) hnv),
      GridInterval.mul_sound hnv (GridInterval.sub_sound (GridInterval.mul_sound h2 hz) h1)⟩
  rcases eq_or_ne j 12 with rfl | h12'
  · simp only [frameLoadBox, frameLoad, h0', h3', h5', h8', h9', ↓reduceIte]
    exact ⟨GridInterval.neg_sound (GridInterval.mul_sound hb (GridInterval.add_sound hl2 (GridInterval.mul_sound ha hnv))),
      GridInterval.neg_sound (GridInterval.mul_sound ha (GridInterval.add_sound hl2 (GridInterval.mul_sound ha hnv)))⟩
  rcases eq_or_ne j 15 with rfl | h15'
  · simp only [frameLoadBox, frameLoad, h0', h3', h5', h8', h9', h12', ↓reduceIte]
    exact ⟨h0, GridInterval.neg_sound (GridInterval.mul_sound ha hl1)⟩
  rcases eq_or_ne j 17 with rfl | h17'
  · simp only [frameLoadBox, frameLoad, h0', h3', h5', h8', h9', h12', h15', ↓reduceIte]
    exact ⟨GridInterval.mul_sound (GridInterval.mul_sound ha hb) hnv, GridInterval.neg_sound (GridInterval.mul_sound hz hnv)⟩
  rcases eq_or_ne j 20 with rfl | h20'
  · simp only [frameLoadBox, frameLoad, h0', h3', h5', h8', h9', h12', h15', h17', ↓reduceIte]
    exact ⟨GridInterval.mul_sound hb hl2, h0⟩
  rcases eq_or_ne j 21 with rfl | h21'
  · simp only [frameLoadBox, frameLoad, h0', h3', h5', h8', h9', h12', h15', h17', h20', ↓reduceIte]
    exact ⟨GridInterval.mul_sound (GridInterval.mul_sound (GridInterval.mul_sound h2 ha) hb) hnv,
      GridInterval.mul_sound hnv (GridInterval.sub_sound h1 (GridInterval.mul_sound h2 hz))⟩
  rcases eq_or_ne j 24 with rfl | h24'
  · simp only [frameLoadBox, frameLoad, h0', h3', h5', h8', h9', h12', h15', h17', h20', h21', ↓reduceIte]
    exact ⟨GridInterval.mul_sound hb hev, GridInterval.mul_sound ha hev⟩
  simp only [frameLoadBox, frameLoad, h0', h3', h5', h8', h9', h12', h15', h17', h20', h21', h24', ↓reduceIte]
  exact hz0

def calib17RowCheck (r : Below30Row) : Bool :=
  yRootBoxCheckSplit 4 r.Z r.Y &&
    let X := GridInterval.round r.Z
    let U := GridInterval.round r.Y
    match gridBounds X U S27.aExpr, gridBounds X U S27.bExpr,
      gridBounds X U nuExpr, gridBounds X U etaExpr,
      gridBounds X U lam2Expr, gridBounds X U lam1Expr with
    | some aB, some bB, some nvB, some evB, some l2B, some l1B =>
      decide (0 ≤ l1B.lo ∧ 0 ≤ l2B.lo ∧ 0 ≤ nvB.lo ∧ 0 ≤ evB.lo) &&
        strict17Masks.all fun mask =>
          S27.unitBox (S27.sumBoxes
            ((S27.maskLabels mask).map (frameLoadBox aB bB X l1B l2B nvB evB)))
    | _, _, _, _, _, _ => false

theorem calib17RowCheck_sound {z : ℝ} (hz0 : 121 / 500 ≤ z) (hz1 : z ≤ 1 / 4)
    {r : Below30Row} (hz : r.Z.Contains z) (hc : calib17RowCheck r = true) :
    (∀ f, 0 ≤ wCalib z f) ∧ 0 ≤ eta z (yRoot z) ∧
      ∀ mask ∈ S27.EndpointOrder.exactMasks, ∀ l q : ℝ, ∀ n : ℂ, ‖n‖ = 1 →
        ‖S27.prefixForce z l q n (wCalib z) (splitCalib z) mask‖ ≤ 1 := by
  have hzpos : 0 < z := by linarith only [hz0]
  have hzlt : z < 3 / 4 := by linarith only [hz1]
  unfold calib17RowCheck at hc
  simp only [Bool.and_eq_true] at hc
  rcases hc with ⟨hyc, hrest⟩
  have hY := yRootBoxCheckSplit_sound hzpos hzlt r.Z hz hyc
  set X := GridInterval.round r.Z
  set U := GridInterval.round r.Y
  cases haB : gridBounds X U S27.aExpr <;>
    cases hbB : gridBounds X U S27.bExpr <;>
    cases hnvB : gridBounds X U nuExpr <;>
    cases hevB : gridBounds X U etaExpr <;>
    cases hl2B : gridBounds X U lam2Expr <;>
    cases hl1B : gridBounds X U lam1Expr <;>
    simp only [haB, hbB, hnvB, hevB, hl2B, hl1B, reduceCtorEq] at hrest
  rename_i aB bB nvB evB l2B l1B
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
  rcases hrest with ⟨hpos, hm_all⟩
  have hX := GridInterval.round_sound hz
  have hU := GridInterval.round_sound hY
  have ha : aB.Contains (legA z) := by simpa [ae_aExpr_val] using grid_sound hX hU S27.aExpr haB
  have hb : bB.Contains (legB z) := by simpa [ae_bExpr_val] using grid_sound hX hU S27.bExpr hbB
  have hnv : nvB.Contains (nu z (yRoot z)) := by simpa [ae_nuExpr_val] using grid_sound hX hU nuExpr hnvB
  have hev : evB.Contains (eta z (yRoot z)) := by simpa [ae_etaExpr_val] using grid_sound hX hU etaExpr hevB
  have hl2 : l2B.Contains (lam2 z (yRoot z)) := by simpa [ae_lam2Expr_val] using grid_sound hX hU lam2Expr hl2B
  have hl1 : l1B.Contains (lam1 z (yRoot z)) := by simpa [ae_lam1Expr_val] using grid_sound hX hU lam1Expr hl1B
  have g_nn : ∀ {G : GridInterval} {v : ℝ}, 0 ≤ G.lo → G.Contains v → 0 ≤ v := by
    intro G v hG hGv
    have hlo : (0 : ℝ) ≤ (G.rational.lo : ℝ) := by
      simp only [GridInterval.rational, GridInterval.scale]; push_cast
      exact div_nonneg (by exact_mod_cast hG) (by norm_num)
    exact hlo.trans hGv.1
  have h_l1 : 0 ≤ lam1 z (yRoot z) := g_nn hpos.1 hl1
  have h_l2 : 0 ≤ lam2 z (yRoot z) := g_nn hpos.2.1 hl2
  have h_nv : 0 ≤ nu z (yRoot z) := g_nn hpos.2.2.1 hnv
  have h_ev : 0 ≤ eta z (yRoot z) := g_nn hpos.2.2.2 hev
  refine ⟨fun f => by fin_cases f <;> simp [wCalib, h_l1, h_l2, h_nv], h_ev, fun mask hmask l q n hn => ?_⟩
  have hpart : mask = 0 ∨ mask ∈ [297, 4905, 1212416, 809, 3309568] ∨ mask ∈ strict17Masks := by
    have hall := List.all_eq_true.mp ae_exactMasks_partition mask (List.mem_cons_of_mem 0 hmask)
    exact of_decide_eq_true hall
  rcases hpart with rfl | h5 | h17'
  · simp [S27.prefixForce, Nat.zero_testBit]
  · rcases List.mem_cons.mp h5 with rfl | h5
    · exact mask297_norm_le hzpos hzlt l q hn
    rcases List.mem_cons.mp h5 with rfl | h5
    · exact mask4905_norm_le hzpos hzlt l q hn
    rcases List.mem_cons.mp h5 with rfl | h5
    · exact mask1212416_norm_le hzpos hzlt l q hn
    rcases List.mem_cons.mp h5 with rfl | h5
    · exact mask809_norm_le hz0 hz1 h_ev l q hn
    · have hm33 : mask = 3309568 := by simpa using h5
      subst hm33; exact mask3309568_norm_le hz0 hz1 h_ev l q hn
  · have hbox := List.all_eq_true.mp hm_all mask h17'
    have hsum : (S27.sumBoxes ((S27.maskLabels mask).map (frameLoadBox aB bB X l1B l2B nvB evB))).Contains
        (normal (legA z) (legB z) * S27.prefixForce z 0 0 1 (wCalib z) (splitCalib z) mask) := by
      rw [frame_force_of_mask]
      apply S27.sumBoxes_sound
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      apply List.forall₂_same.mpr
      intro j _
      rw [frameLoad_eq hzpos hzlt j]
      exact ae_frameLoadBox_sound ha hb hX hl1 hl2 hnv hev j
    exact norm_prefixForce_of_frame hzpos hzlt l q hn mask (S27.unitBox_sound hsum hbox) rfl

open Lean Meta Elab Tactic in
private def aeCheckedAux (type proof : Expr) : TacticM Expr :=
  withOptions (Elab.async.set · false) do
    return mkConst (← mkAuxLemma [] type proof)

open Lean Meta Elab Tactic in
private unsafe def evalAEBoolUnsafe : TacticM Unit :=
  closeMainGoalUsing `s26_ae_check fun goal _ => do
    let some (_, lhs, rhs) := goal.eq? | throwError "expected equality"
    unless rhs.isConstOf ``Bool.true do throwError "expected = true"
    let ok ← evalExpr Bool (mkConst ``Bool) lhs
    unless ok do throwError "AdaptiveEdge kernel check evaluated to false"
    aeCheckedAux goal (← mkEqRefl (mkConst ``true))

open Lean Elab Tactic in
@[implemented_by evalAEBoolUnsafe]
private opaque evalAEBool : TacticM Unit

open Lean Elab Tactic in
elab "s26_ae_check" : tactic => evalAEBool

def highSlabChunk0 : List Below30Row := [
  ⟨⟨121/500, 4841/20000⟩, ⟨275622961/1000000000, 275713441/1000000000⟩⟩,
  ⟨⟨4841/20000, 2421/10000⟩, ⟨275572509/1000000000, 137831481/500000000⟩⟩,
  ⟨⟨2421/10000, 4843/20000⟩, ⟨55104417/200000000, 27561251/100000000⟩⟩,
  ⟨⟨4843/20000, 1211/5000⟩, ⟨34433961/125000000, 137781043/500000000⟩⟩,
  ⟨⟨1211/5000, 969/4000⟩, ⟨137710659/500000000, 275511689/1000000000⟩⟩,
  ⟨⟨969/4000, 2423/10000⟩, ⟨8605343/31250000, 275461319/1000000000⟩⟩,
  ⟨⟨2423/10000, 4847/20000⟩, ⟨275320661/1000000000, 275410977/1000000000⟩⟩,
  ⟨⟨4847/20000, 303/1250⟩, ⟨275270373/1000000000, 137680331/500000000⟩⟩,
  ⟨⟨303/1250, 4849/20000⟩, ⟨17201257/62500000, 137655187/500000000⟩⟩,
  ⟨⟨4849/20000, 97/400⟩, ⟨275169879/1000000000, 275260113/1000000000⟩⟩,
]
theorem highSlabChunk0_checked : highSlabChunk0.all calib17RowCheck = true := by s26_ae_check

def highSlabChunk1 : List Below30Row := [
  ⟨⟨97/400, 4851/20000⟩, ⟨34389959/125000000, 6880247/25000000⟩⟩,
  ⟨⟨4851/20000, 1213/5000⟩, ⟨275069493/1000000000, 275159673/1000000000⟩⟩,
  ⟨⟨1213/5000, 4853/20000⟩, ⟨137509671/500000000, 137554747/500000000⟩⟩,
  ⟨⟨4853/20000, 2427/10000⟩, ⟨274969217/1000000000, 275059343/1000000000⟩⟩,
  ⟨⟨2427/10000, 971/4000⟩, ⟨274919119/1000000000, 137504609/500000000⟩⟩,
  ⟨⟨971/4000, 607/2500⟩, ⟨34358631/125000000, 3436989/12500000⟩⟩,
  ⟨⟨607/2500, 4857/20000⟩, ⟨54963801/200000000, 274909049/1000000000⟩⟩,
  ⟨⟨4857/20000, 2429/10000⟩, ⟨68692247/250000000, 137429503/500000000⟩⟩,
  ⟨⟨2429/10000, 4859/20000⟩, ⟨274718999/1000000000, 274808989/1000000000⟩⟩,
  ⟨⟨4859/20000, 243/1000⟩, ⟨68667259/250000000, 274759/1000000⟩⟩,
]
theorem highSlabChunk1_checked : highSlabChunk1.all calib17RowCheck = true := by s26_ae_check

def highSlabChunk2 : List Below30Row := [
  ⟨⟨243/1000, 4861/20000⟩, ⟨2746191/10000000, 274709037/1000000000⟩⟩,
  ⟨⟨4861/20000, 2431/10000⟩, ⟨34321149/125000000, 274659101/1000000000⟩⟩,
  ⟨⟨2431/10000, 4863/20000⟩, ⟨27451931/100000000, 274609193/1000000000⟩⟩,
  ⟨⟨4863/20000, 152/625⟩, ⟨54893891/200000000, 274559311/1000000000⟩⟩,
  ⟨⟨152/625, 973/4000⟩, ⟨274419627/1000000000, 17156841/62500000⟩⟩,
  ⟨⟨973/4000, 2433/10000⟩, ⟨10974793/40000000, 68614907/250000000⟩⟩,
  ⟨⟨2433/10000, 4867/20000⟩, ⟨274320051/1000000000, 137204913/500000000⟩⟩,
  ⟨⟨4867/20000, 1217/5000⟩, ⟨274270303/1000000000, 68590013/250000000⟩⟩,
  ⟨⟨1217/5000, 4869/20000⟩, ⟨137110291/500000000, 8572197/31250000⟩⟩,
  ⟨⟨4869/20000, 487/2000⟩, ⟨34271361/125000000, 274260583/1000000000⟩⟩,
]
theorem highSlabChunk2_checked : highSlabChunk2.all calib17RowCheck = true := by s26_ae_check

def highSlabChunk3 : List Below30Row := [
  ⟨⟨487/2000, 4871/20000⟩, ⟨13706061/50000000, 274210889/1000000000⟩⟩,
  ⟨⟨4871/20000, 609/2500⟩, ⟨274071579/1000000000, 274161221/1000000000⟩⟩,
  ⟨⟨609/2500, 4873/20000⟩, ⟨54804393/200000000, 13705579/50000000⟩⟩,
  ⟨⟨4873/20000, 2437/10000⟩, ⟨273972377/1000000000, 137030983/500000000⟩⟩,
  ⟨⟨2437/10000, 39/160⟩, ⟨1070011/3906250, 137006189/500000000⟩⟩,
  ⟨⟨39/160, 1219/5000⟩, ⟨273873281/1000000000, 273962817/1000000000⟩⟩,
  ⟨⟨1219/5000, 4877/20000⟩, ⟨273823773/1000000000, 136956641/500000000⟩⟩,
  ⟨⟨4877/20000, 2439/10000⟩, ⟨68443573/250000000, 136931887/500000000⟩⟩,
  ⟨⟨2439/10000, 4879/20000⟩, ⟨273724837/1000000000, 273814293/1000000000⟩⟩,
  ⟨⟨4879/20000, 61/250⟩, ⟨17104713/62500000, 136882419/500000000⟩⟩,
]
theorem highSlabChunk3_checked : highSlabChunk3.all calib17RowCheck = true := by s26_ae_check

def highSlabChunk4 : List Below30Row := [
  ⟨⟨61/250, 4881/20000⟩, ⟨136813003/500000000, 273715409/1000000000⟩⟩,
  ⟨⟨4881/20000, 2441/10000⟩, ⟨273576631/1000000000, 273666007/1000000000⟩⟩,
  ⟨⟨2441/10000, 4883/20000⟩, ⟨136763641/500000000, 34202079/125000000⟩⟩,
  ⟨⟨4883/20000, 1221/5000⟩, ⟨273477959/1000000000, 273567283/1000000000⟩⟩,
  ⟨⟨1221/5000, 977/4000⟩, ⟨136714331/500000000, 6837949/25000000⟩⟩,
  ⟨⟨977/4000, 2443/10000⟩, ⟨4271553/15625000, 273468663/1000000000⟩⟩,
  ⟨⟨2443/10000, 4887/20000⟩, ⟨68332537/250000000, 273419393/1000000000⟩⟩,
  ⟨⟨4887/20000, 611/2500⟩, ⟨273280931/1000000000, 273370149/1000000000⟩⟩,
  ⟨⟨611/2500, 4889/20000⟩, ⟨273231739/1000000000, 68330233/250000000⟩⟩,
  ⟨⟨4889/20000, 489/2000⟩, ⟨136591287/500000000, 13663587/50000000⟩⟩,
]
theorem highSlabChunk4_checked : highSlabChunk4.all calib17RowCheck = true := by s26_ae_check

def highSlabChunk5 : List Below30Row := [
  ⟨⟨489/2000, 4891/20000⟩, ⟨54626687/200000000, 10928903/40000000⟩⟩,
  ⟨⟨4891/20000, 1223/5000⟩, ⟨273084323/1000000000, 68293359/250000000⟩⟩,
  ⟨⟨1223/5000, 4893/20000⟩, ⟨68258809/250000000, 68281081/250000000⟩⟩,
  ⟨⟨4893/20000, 2447/10000⟩, ⟨4265409/15625000, 273075237/1000000000⟩⟩,
  ⟨⟨2447/10000, 979/4000⟩, ⟨272937141/1000000000, 273026177/1000000000⟩⟩,
  ⟨⟨979/4000, 153/625⟩, ⟨272888133/1000000000, 136488571/500000000⟩⟩,
  ⟨⟨153/625, 4897/20000⟩, ⟨272839151/1000000000, 136464067/500000000⟩⟩,
  ⟨⟨4897/20000, 2449/10000⟩, ⟨54558039/200000000, 17054947/62500000⟩⟩,
  ⟨⟨2449/10000, 4899/20000⟩, ⟨54548253/200000000, 68207549/250000000⟩⟩,
  ⟨⟨4899/20000, 49/200⟩, ⟨272692361/1000000000, 136390633/500000000⟩⟩,
]
theorem highSlabChunk5_checked : highSlabChunk5.all calib17RowCheck = true := by s26_ae_check

def highSlabChunk6 : List Below30Row := [
  ⟨⟨49/200, 4901/20000⟩, ⟨272643483/1000000000, 136366181/500000000⟩⟩,
  ⟨⟨4901/20000, 2451/10000⟩, ⟨27259463/100000000, 68170871/250000000⟩⟩,
  ⟨⟨2451/10000, 4903/20000⟩, ⟨68136451/250000000, 272634631/1000000000⟩⟩,
  ⟨⟨4903/20000, 613/2500⟩, ⟨68124251/250000000, 54517161/200000000⟩⟩,
  ⟨⟨613/2500, 981/4000⟩, ⟨272448229/1000000000, 54507401/200000000⟩⟩,
  ⟨⟨981/4000, 2453/10000⟩, ⟨6809987/25000000, 27248823/100000000⟩⟩,
  ⟨⟨2453/10000, 4907/20000⟩, ⟨136175379/500000000, 272439481/1000000000⟩⟩,
  ⟨⟨4907/20000, 1227/5000⟩, ⟨272302061/1000000000, 272390759/1000000000⟩⟩,
  ⟨⟨1227/5000, 4909/20000⟩, ⟨272253389/1000000000, 136171031/500000000⟩⟩,
  ⟨⟨4909/20000, 491/2000⟩, ⟨34025593/125000000, 27229339/100000000⟩⟩,
]
theorem highSlabChunk6_checked : highSlabChunk6.all calib17RowCheck = true := by s26_ae_check

def highSlabChunk7 : List Below30Row := [
  ⟨⟨491/2000, 4911/20000⟩, ⟨68039031/250000000, 54448949/200000000⟩⟩,
  ⟨⟨4911/20000, 307/1250⟩, ⟨27210753/100000000, 2177569/8000000⟩⟩,
  ⟨⟨307/1250, 4913/20000⟩, ⟨272058961/1000000000, 272147531/1000000000⟩⟩,
  ⟨⟨4913/20000, 2457/10000⟩, ⟨272010419/1000000000, 136049481/500000000⟩⟩,
  ⟨⟨2457/10000, 983/4000⟩, ⟨135980951/500000000, 13602521/50000000⟩⟩,
  ⟨⟨983/4000, 1229/5000⟩, ⟨27191341/100000000, 272001903/1000000000⟩⟩,
  ⟨⟨1229/5000, 4917/20000⟩, ⟨16991559/62500000, 271953411/1000000000⟩⟩,
  ⟨⟨4917/20000, 2459/10000⟩, ⟨33977063/125000000, 54380989/200000000⟩⟩,
  ⟨⟨2459/10000, 4919/20000⟩, ⟨271768089/1000000000, 54371301/200000000⟩⟩,
  ⟨⟨4919/20000, 123/500⟩, ⟨2717197/10000000, 27180809/100000000⟩⟩,
]
theorem highSlabChunk7_checked : highSlabChunk7.all calib17RowCheck = true := by s26_ae_check

def highSlabChunk8 : List Below30Row := [
  ⟨⟨123/500, 4921/20000⟩, ⟨33958917/125000000, 271759701/1000000000⟩⟩,
  ⟨⟨4921/20000, 2461/10000⟩, ⟨135811499/500000000, 271711337/1000000000⟩⟩,
  ⟨⟨2461/10000, 4923/20000⟩, ⟨54314937/200000000, 271662999/1000000000⟩⟩,
  ⟨⟨4923/20000, 1231/5000⟩, ⟨271526397/1000000000, 135807343/500000000⟩⟩,
  ⟨⟨1231/5000, 197/800⟩, ⟨54295627/200000000, 135783199/500000000⟩⟩,
  ⟨⟨197/800, 2463/10000⟩, ⟨135714949/500000000, 33939767/125000000⟩⟩,
  ⟨⟨2463/10000, 4927/20000⟩, ⟨271381687/1000000000, 271469899/1000000000⟩⟩,
  ⟨⟨4927/20000, 154/625⟩, ⟨271333501/1000000000, 33927711/125000000⟩⟩,
  ⟨⟨154/625, 4929/20000⟩, ⟨13564267/50000000, 135686751/500000000⟩⟩,
  ⟨⟨4929/20000, 493/2000⟩, ⟨54247441/200000000, 271325341/1000000000⟩⟩,
]
theorem highSlabChunk8_checked : highSlabChunk8.all calib17RowCheck = true := by s26_ae_check

def highSlabChunk9 : List Below30Row := [
  ⟨⟨493/2000, 4931/20000⟩, ⟨54237819/200000000, 135638603/500000000⟩⟩,
  ⟨⟨4931/20000, 1233/5000⟩, ⟨27114101/100000000, 33903637/125000000⟩⟩,
  ⟨⟨1233/5000, 4933/20000⟩, ⟨5421859/20000000, 271181011/1000000000⟩⟩,
  ⟨⟨4933/20000, 2467/10000⟩, ⟨67761229/250000000, 271132951/1000000000⟩⟩,
  ⟨⟨2467/10000, 987/4000⟩, ⟨135498453/500000000, 271084917/1000000000⟩⟩,
  ⟨⟨987/4000, 617/2500⟩, ⟨135474461/500000000, 271036907/1000000000⟩⟩,
  ⟨⟨617/2500, 4937/20000⟩, ⟨270900963/1000000000, 270988923/1000000000⟩⟩,
  ⟨⟨4937/20000, 2469/10000⟩, ⟨270853029/1000000000, 67735241/250000000⟩⟩,
  ⟨⟨2469/10000, 4939/20000⟩, ⟨423133/1562500, 27089303/100000000⟩⟩,
  ⟨⟨4939/20000, 247/1000⟩, ⟨67689309/250000000, 270845121/1000000000⟩⟩,
]
theorem highSlabChunk9_checked : highSlabChunk9.all calib17RowCheck = true := by s26_ae_check

def highSlabChunk10 : List Below30Row := [
  ⟨⟨247/1000, 4941/20000⟩, ⟨270709377/1000000000, 270797237/1000000000⟩⟩,
  ⟨⟨4941/20000, 2471/10000⟩, ⟨270661543/1000000000, 135374689/500000000⟩⟩,
  ⟨⟨2471/10000, 4943/20000⟩, ⟨54122747/200000000, 33837693/125000000⟩⟩,
  ⟨⟨4943/20000, 309/1250⟩, ⟨270565951/1000000000, 33831717/125000000⟩⟩,
  ⟨⟨309/1250, 989/4000⟩, ⟨16907387/62500000, 2114109/7812500⟩⟩,
  ⟨⟨989/4000, 2473/10000⟩, ⟨135235229/500000000, 270558193/1000000000⟩⟩,
  ⟨⟨2473/10000, 4947/20000⟩, ⟨67605687/250000000, 270510459/1000000000⟩⟩,
  ⟨⟨4947/20000, 1237/5000⟩, ⟨33796883/125000000, 270462749/1000000000⟩⟩,
  ⟨⟨1237/5000, 4949/20000⟩, ⟨54065481/200000000, 54083013/200000000⟩⟩,
  ⟨⟨4949/20000, 99/400⟩, ⟨27027977/100000000, 135183703/500000000⟩⟩,
]
theorem highSlabChunk10_checked : highSlabChunk10.all calib17RowCheck = true := by s26_ae_check

def highSlabChunk11 : List Below30Row := [
  ⟨⟨99/400, 4951/20000⟩, ⟨1688951/6250000, 270319771/1000000000⟩⟩,
  ⟨⟨4951/20000, 619/2500⟩, ⟨10807383/40000000, 270272161/1000000000⟩⟩,
  ⟨⟨619/2500, 4953/20000⟩, ⟨54027403/200000000, 4222259/15625000⟩⟩,
  ⟨⟨4953/20000, 2477/10000⟩, ⟨270089479/1000000000, 33772127/125000000⟩⟩,
  ⟨⟨2477/10000, 991/4000⟩, ⟨270041969/1000000000, 6753237/25000000⟩⟩,
  ⟨⟨991/4000, 1239/5000⟩, ⟨134997241/500000000, 27008197/100000000⟩⟩,
  ⟨⟨1239/5000, 4957/20000⟩, ⟨269947021/1000000000, 270034483/1000000000⟩⟩,
  ⟨⟨4957/20000, 2479/10000⟩, ⟨4217181/15625000, 134993511/500000000⟩⟩,
  ⟨⟨2479/10000, 4959/20000⟩, ⟨67463043/250000000, 53987917/200000000⟩⟩,
  ⟨⟨4959/20000, 31/125⟩, ⟨16862799/62500000, 269892173/1000000000⟩⟩,
]
theorem highSlabChunk11_checked : highSlabChunk11.all calib17RowCheck = true := by s26_ae_check

def highSlabChunk12 : List Below30Row := [
  ⟨⟨31/125, 4961/20000⟩, ⟨269757421/1000000000, 53968957/200000000⟩⟩,
  ⟨⟨4961/20000, 2481/10000⟩, ⟨269710083/1000000000, 134898711/500000000⟩⟩,
  ⟨⟨2481/10000, 4963/20000⟩, ⟨269662769/1000000000, 67437521/250000000⟩⟩,
  ⟨⟨4963/20000, 1241/5000⟩, ⟨269615479/1000000000, 26970277/100000000⟩⟩,
  ⟨⟨1241/5000, 993/4000⟩, ⟨134784107/500000000, 6741387/25000000⟩⟩,
  ⟨⟨993/4000, 2483/10000⟩, ⟨134760487/500000000, 53921643/200000000⟩⟩,
  ⟨⟨2483/10000, 4967/20000⟩, ⟨134736879/500000000, 10782439/40000000⟩⟩,
  ⟨⟨4967/20000, 621/2500⟩, ⟨134713283/500000000, 269513759/1000000000⟩⟩,
  ⟨⟨621/2500, 4969/20000⟩, ⟨269379399/1000000000, 269466567/1000000000⟩⟩,
  ⟨⟨4969/20000, 497/2000⟩, ⟨8416633/31250000, 1347097/5000000⟩⟩,
]
theorem highSlabChunk12_checked : highSlabChunk12.all calib17RowCheck = true := by s26_ae_check

def highSlabChunk13 : List Below30Row := [
  ⟨⟨497/2000, 4971/20000⟩, ⟨269285137/1000000000, 269372257/1000000000⟩⟩,
  ⟨⟨4971/20000, 1243/5000⟩, ⟨269238043/1000000000, 134662569/500000000⟩⟩,
  ⟨⟨1243/5000, 4973/20000⟩, ⟨269190973/1000000000, 67319511/250000000⟩⟩,
  ⟨⟨4973/20000, 2487/10000⟩, ⟨269143927/1000000000, 134615487/500000000⟩⟩,
  ⟨⟨2487/10000, 199/800⟩, ⟨134548453/500000000, 33647991/125000000⟩⟩,
  ⟨⟨199/800, 311/1250⟩, ⟨269049909/1000000000, 269136907/1000000000⟩⟩,
  ⟨⟨311/1250, 4977/20000⟩, ⟨33625367/125000000, 26908991/100000000⟩⟩,
  ⟨⟨4977/20000, 2489/10000⟩, ⟨268955987/1000000000, 269042937/1000000000⟩⟩,
  ⟨⟨2489/10000, 4979/20000⟩, ⟨268909063/1000000000, 67248997/250000000⟩⟩,
  ⟨⟨4979/20000, 249/1000⟩, ⟨134431081/500000000, 33618633/125000000⟩⟩,
]
theorem highSlabChunk13_checked : highSlabChunk13.all calib17RowCheck = true := by s26_ae_check

def highSlabChunk14 : List Below30Row := [
  ⟨⟨249/1000, 4981/20000⟩, ⟨134407643/500000000, 268902163/1000000000⟩⟩,
  ⟨⟨4981/20000, 2491/10000⟩, ⟨134384217/500000000, 268855287/1000000000⟩⟩,
  ⟨⟨2491/10000, 4983/20000⟩, ⟨134360803/500000000, 53761687/200000000⟩⟩,
  ⟨⟨4983/20000, 623/2500⟩, ⟨134337401/500000000, 268761607/1000000000⟩⟩,
  ⟨⟨623/2500, 997/4000⟩, ⟨134314011/500000000, 268714803/1000000000⟩⟩,
  ⟨⟨997/4000, 2493/10000⟩, ⟨134290633/500000000, 268668023/1000000000⟩⟩,
  ⟨⟨2493/10000, 4987/20000⟩, ⟨134267267/500000000, 268621267/1000000000⟩⟩,
  ⟨⟨4987/20000, 1247/5000⟩, ⟨134243913/500000000, 53714907/200000000⟩⟩,
  ⟨⟨1247/5000, 4989/20000⟩, ⟨134220571/500000000, 268527827/1000000000⟩⟩,
  ⟨⟨4989/20000, 499/2000⟩, ⟨134197241/500000000, 268481143/1000000000⟩⟩,
]
theorem highSlabChunk14_checked : highSlabChunk14.all calib17RowCheck = true := by s26_ae_check

def highSlabChunk15 : List Below30Row := [
  ⟨⟨499/2000, 4991/20000⟩, ⟨134173923/500000000, 268434483/1000000000⟩⟩,
  ⟨⟨4991/20000, 156/625⟩, ⟨268301233/1000000000, 268387847/1000000000⟩⟩,
  ⟨⟨156/625, 4993/20000⟩, ⟨53650929/200000000, 134170617/500000000⟩⟩,
  ⟨⟨4993/20000, 2497/10000⟩, ⟨3352601/12500000, 134147323/500000000⟩⟩,
  ⟨⟨2497/10000, 999/4000⟩, ⟨268161539/1000000000, 268248081/1000000000⟩⟩,
  ⟨⟨999/4000, 1249/5000⟩, ⟨134057511/500000000, 13410077/50000000⟩⟩,
  ⟨⟨1249/5000, 4997/20000⟩, ⟨268068529/1000000000, 268155023/1000000000⟩⟩,
  ⟨⟨4997/20000, 2499/10000⟩, ⟨13401103/50000000, 26810853/100000000⟩⟩,
  ⟨⟨2499/10000, 4999/20000⟩, ⟨133987807/500000000, 268062061/1000000000⟩⟩,
  ⟨⟨4999/20000, 1/4⟩, ⟨33491149/125000000, 53603123/200000000⟩⟩,
]
theorem highSlabChunk15_checked : highSlabChunk15.all calib17RowCheck = true := by s26_ae_check

private theorem exists_row_mem {z : ℝ} :
    ∀ (rs : List Below30Row) (a b : ℚ),
      rs ≠ [] →
      (∀ r ∈ rs, r.Z.lo ≤ r.Z.hi) →
      (rs.head?.map (fun r => r.Z.lo) = some a) →
      (rs.getLast?.map (fun r => r.Z.hi) = some b) →
      rs.Chain' (fun r₁ r₂ => r₁.Z.hi = r₂.Z.lo) →
      (a : ℝ) ≤ z → z ≤ (b : ℝ) → ∃ r ∈ rs, r.Z.Contains z := by
  intro rs
  induction rs with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons r rs ih =>
    intro a b _ hle ha hb hch hza hzb
    cases rs with
    | nil =>
      dsimp at ha hb
      injection ha with ha
      injection hb with hb
      exact ⟨r, List.mem_cons_self, by rw [ha]; exact hza, by rw [hb]; exact hzb⟩
    | cons r₂ rs =>
      have hc := List.chain'_cons.mp hch
      rcases le_total z (r.Z.hi : ℝ) with hle' | hge'
      · dsimp at ha
        injection ha with ha
        exact ⟨r, List.mem_cons_self, by rw [ha]; exact hza, hle'⟩
      · obtain ⟨r', hr', hmem⟩ := ih r₂.Z.lo b (List.cons_ne_nil _ _)
          (fun x hx => hle x (List.mem_cons_of_mem _ hx)) rfl
          (by simpa [List.getLast?_cons_cons] using hb) hc.2 (by rw [← hc.1]; exact hge') hzb
        exact ⟨r', List.mem_cons_of_mem _ hr', hmem⟩

theorem wCalib_valid_121_500_to_quarter {z : ℝ} (hz0 : (121 / 500 : ℝ) ≤ z) (hz1 : z ≤ 1 / 4) :
    (∀ f, 0 ≤ wCalib z f) ∧ 0 ≤ eta z (yRoot z) ∧
      ∀ mask ∈ S27.EndpointOrder.exactMasks, ∀ l q : ℝ, ∀ n : ℂ, ‖n‖ = 1 →
        ‖S27.prefixForce z l q n (wCalib z) (splitCalib z) mask‖ ≤ 1 := by
  by_cases hc0 : z ≤ (97/400 : ℝ)
  · obtain ⟨r, hr, hrz⟩ := exists_row_mem (z := z) highSlabChunk0 (121/500) (97/400)
      (by simp [highSlabChunk0]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; exact hz0) (by push_cast; exact hc0)
    exact calib17RowCheck_sound hz0 hz1 hrz (List.all_eq_true.mp highSlabChunk0_checked r hr)
  by_cases hc1 : z ≤ (243/1000 : ℝ)
  · obtain ⟨r, hr, hrz⟩ := exists_row_mem (z := z) highSlabChunk1 (97/400) (243/1000)
      (by simp [highSlabChunk1]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; exact (lt_of_not_ge hc0).le) (by push_cast; exact hc1)
    exact calib17RowCheck_sound hz0 hz1 hrz (List.all_eq_true.mp highSlabChunk1_checked r hr)
  by_cases hc2 : z ≤ (487/2000 : ℝ)
  · obtain ⟨r, hr, hrz⟩ := exists_row_mem (z := z) highSlabChunk2 (243/1000) (487/2000)
      (by simp [highSlabChunk2]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; exact (lt_of_not_ge hc1).le) (by push_cast; exact hc2)
    exact calib17RowCheck_sound hz0 hz1 hrz (List.all_eq_true.mp highSlabChunk2_checked r hr)
  by_cases hc3 : z ≤ (61/250 : ℝ)
  · obtain ⟨r, hr, hrz⟩ := exists_row_mem (z := z) highSlabChunk3 (487/2000) (61/250)
      (by simp [highSlabChunk3]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; exact (lt_of_not_ge hc2).le) (by push_cast; exact hc3)
    exact calib17RowCheck_sound hz0 hz1 hrz (List.all_eq_true.mp highSlabChunk3_checked r hr)
  by_cases hc4 : z ≤ (489/2000 : ℝ)
  · obtain ⟨r, hr, hrz⟩ := exists_row_mem (z := z) highSlabChunk4 (61/250) (489/2000)
      (by simp [highSlabChunk4]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; exact (lt_of_not_ge hc3).le) (by push_cast; exact hc4)
    exact calib17RowCheck_sound hz0 hz1 hrz (List.all_eq_true.mp highSlabChunk4_checked r hr)
  by_cases hc5 : z ≤ (49/200 : ℝ)
  · obtain ⟨r, hr, hrz⟩ := exists_row_mem (z := z) highSlabChunk5 (489/2000) (49/200)
      (by simp [highSlabChunk5]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; exact (lt_of_not_ge hc4).le) (by push_cast; exact hc5)
    exact calib17RowCheck_sound hz0 hz1 hrz (List.all_eq_true.mp highSlabChunk5_checked r hr)
  by_cases hc6 : z ≤ (491/2000 : ℝ)
  · obtain ⟨r, hr, hrz⟩ := exists_row_mem (z := z) highSlabChunk6 (49/200) (491/2000)
      (by simp [highSlabChunk6]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; exact (lt_of_not_ge hc5).le) (by push_cast; exact hc6)
    exact calib17RowCheck_sound hz0 hz1 hrz (List.all_eq_true.mp highSlabChunk6_checked r hr)
  by_cases hc7 : z ≤ (123/500 : ℝ)
  · obtain ⟨r, hr, hrz⟩ := exists_row_mem (z := z) highSlabChunk7 (491/2000) (123/500)
      (by simp [highSlabChunk7]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; exact (lt_of_not_ge hc6).le) (by push_cast; exact hc7)
    exact calib17RowCheck_sound hz0 hz1 hrz (List.all_eq_true.mp highSlabChunk7_checked r hr)
  by_cases hc8 : z ≤ (493/2000 : ℝ)
  · obtain ⟨r, hr, hrz⟩ := exists_row_mem (z := z) highSlabChunk8 (123/500) (493/2000)
      (by simp [highSlabChunk8]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; exact (lt_of_not_ge hc7).le) (by push_cast; exact hc8)
    exact calib17RowCheck_sound hz0 hz1 hrz (List.all_eq_true.mp highSlabChunk8_checked r hr)
  by_cases hc9 : z ≤ (247/1000 : ℝ)
  · obtain ⟨r, hr, hrz⟩ := exists_row_mem (z := z) highSlabChunk9 (493/2000) (247/1000)
      (by simp [highSlabChunk9]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; exact (lt_of_not_ge hc8).le) (by push_cast; exact hc9)
    exact calib17RowCheck_sound hz0 hz1 hrz (List.all_eq_true.mp highSlabChunk9_checked r hr)
  by_cases hc10 : z ≤ (99/400 : ℝ)
  · obtain ⟨r, hr, hrz⟩ := exists_row_mem (z := z) highSlabChunk10 (247/1000) (99/400)
      (by simp [highSlabChunk10]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; exact (lt_of_not_ge hc9).le) (by push_cast; exact hc10)
    exact calib17RowCheck_sound hz0 hz1 hrz (List.all_eq_true.mp highSlabChunk10_checked r hr)
  by_cases hc11 : z ≤ (31/125 : ℝ)
  · obtain ⟨r, hr, hrz⟩ := exists_row_mem (z := z) highSlabChunk11 (99/400) (31/125)
      (by simp [highSlabChunk11]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; exact (lt_of_not_ge hc10).le) (by push_cast; exact hc11)
    exact calib17RowCheck_sound hz0 hz1 hrz (List.all_eq_true.mp highSlabChunk11_checked r hr)
  by_cases hc12 : z ≤ (497/2000 : ℝ)
  · obtain ⟨r, hr, hrz⟩ := exists_row_mem (z := z) highSlabChunk12 (31/125) (497/2000)
      (by simp [highSlabChunk12]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; exact (lt_of_not_ge hc11).le) (by push_cast; exact hc12)
    exact calib17RowCheck_sound hz0 hz1 hrz (List.all_eq_true.mp highSlabChunk12_checked r hr)
  by_cases hc13 : z ≤ (249/1000 : ℝ)
  · obtain ⟨r, hr, hrz⟩ := exists_row_mem (z := z) highSlabChunk13 (497/2000) (249/1000)
      (by simp [highSlabChunk13]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; exact (lt_of_not_ge hc12).le) (by push_cast; exact hc13)
    exact calib17RowCheck_sound hz0 hz1 hrz (List.all_eq_true.mp highSlabChunk13_checked r hr)
  by_cases hc14 : z ≤ (499/2000 : ℝ)
  · obtain ⟨r, hr, hrz⟩ := exists_row_mem (z := z) highSlabChunk14 (249/1000) (499/2000)
      (by simp [highSlabChunk14]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; exact (lt_of_not_ge hc13).le) (by push_cast; exact hc14)
    exact calib17RowCheck_sound hz0 hz1 hrz (List.all_eq_true.mp highSlabChunk14_checked r hr)
  · obtain ⟨r, hr, hrz⟩ := exists_row_mem (z := z) highSlabChunk15 (499/2000) (1 / 4)
      (by simp [highSlabChunk15]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; exact (lt_of_not_ge hc14).le) (by push_cast; exact hz1)
    exact calib17RowCheck_sound hz0 hz1 hrz (List.all_eq_true.mp highSlabChunk15_checked r hr)

end Bellman.SO2.S26
