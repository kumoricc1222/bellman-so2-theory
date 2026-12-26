import Bellman.RightPilot.Arc25.Secant
import Bellman.SO2.GridInterval

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25

structure SlopeBox (ι : Type) where
  val : GridInterval
  slope : ι → GridInterval

namespace SlopeBox
variable {ι : Type} [Fintype ι]

def Encloses (b : SlopeBox ι) (x y : ι → ℝ) (u v : ℝ) : Prop :=
  b.val.Contains u ∧ b.val.Contains v ∧
    ∃ d, Secant x y d u v ∧ ∀ i, (b.slope i).Contains (d i)

private def zero : GridInterval := ⟨0,0⟩
private def one : GridInterval := ⟨GridInterval.scale, GridInterval.scale⟩

private theorem zero_sound : zero.Contains 0 := by
  norm_num [zero, GridInterval.Contains, GridInterval.rational, RationalInterval.Contains]
private theorem one_sound : one.Contains 1 := by
  norm_num [one, GridInterval.Contains, GridInterval.rational, RationalInterval.Contains,
    GridInterval.scale]

def var [DecidableEq ι] (j : ι) (B : GridInterval) : SlopeBox ι :=
  ⟨B, fun i => if i = j then one else zero⟩
def const (B : GridInterval) : SlopeBox ι := ⟨B, fun _ => zero⟩
def add (a b : SlopeBox ι) : SlopeBox ι :=
  ⟨a.val.add b.val, fun i => (a.slope i).add (b.slope i)⟩
def neg (a : SlopeBox ι) : SlopeBox ι :=
  ⟨zero.sub a.val, fun i => zero.sub (a.slope i)⟩
def sub (a b : SlopeBox ι) : SlopeBox ι :=
  ⟨a.val.sub b.val, fun i => (a.slope i).sub (b.slope i)⟩
def mul (a b : SlopeBox ι) : SlopeBox ι :=
  ⟨a.val.mul b.val, fun i => ((a.slope i).mul b.val).add (a.val.mul (b.slope i))⟩
def inv (a : SlopeBox ι) : SlopeBox ι :=
  ⟨a.val.inv, fun i => (zero.sub (a.slope i)).mul (a.val.inv.mul a.val.inv)⟩
def sqrt (a : SlopeBox ι) : SlopeBox ι :=
  ⟨a.val.sqrt, fun i => (a.slope i).mul ((a.val.sqrt.add a.val.sqrt).inv)⟩

variable {x y : ι → ℝ} {u v p q : ℝ} {a b : SlopeBox ι}

theorem var_sound [DecidableEq ι] (j : ι) (B : GridInterval)
    (hu : B.Contains (x j)) (hv : B.Contains (y j)) :
    (var j B).Encloses x y (x j) (y j) := by
  refine ⟨hu,hv,_,secant_var j,?_⟩
  intro i
  by_cases h : i = j
  · simpa [var,h] using one_sound
  · simpa [var,h] using zero_sound

theorem const_sound (B : GridInterval) (hu : B.Contains u) :
    (const B).Encloses x y u u :=
  ⟨hu,hu,_,secant_const u,fun _ => zero_sound⟩

theorem add_sound (h : a.Encloses x y u v) (g : b.Encloses x y p q) :
    (add a b).Encloses x y (u+p) (v+q) := by
  obtain ⟨hu,hv,d,hd,hD⟩ := h
  obtain ⟨hp,hq,e,he,hE⟩ := g
  exact ⟨GridInterval.add_sound hu hp, GridInterval.add_sound hv hq, _,
    hd.add he, fun i => GridInterval.add_sound (hD i) (hE i)⟩

theorem neg_sound (h : a.Encloses x y u v) : (neg a).Encloses x y (-u) (-v) := by
  obtain ⟨hu,hv,d,hd,hD⟩ := h
  refine ⟨?_,?_,_,hd.neg,?_⟩
  · simpa [neg] using GridInterval.sub_sound zero_sound hu
  · simpa [neg] using GridInterval.sub_sound zero_sound hv
  · intro i
    simpa [neg] using GridInterval.sub_sound zero_sound (hD i)

theorem sub_sound (h : a.Encloses x y u v) (g : b.Encloses x y p q) :
    (sub a b).Encloses x y (u-p) (v-q) := by
  obtain ⟨hu,hv,d,hd,hD⟩ := h
  obtain ⟨hp,hq,e,he,hE⟩ := g
  exact ⟨GridInterval.sub_sound hu hp, GridInterval.sub_sound hv hq, _,
    hd.sub he, fun i => GridInterval.sub_sound (hD i) (hE i)⟩

theorem mul_sound (h : a.Encloses x y u v) (g : b.Encloses x y p q) :
    (mul a b).Encloses x y (u*p) (v*q) := by
  obtain ⟨hu,hv,d,hd,hD⟩ := h
  obtain ⟨hp,hq,e,he,hE⟩ := g
  exact ⟨GridInterval.mul_sound hu hp, GridInterval.mul_sound hv hq, _,
    hd.mul he, fun i => GridInterval.add_sound (GridInterval.mul_sound (hD i) hp)
      (GridInterval.mul_sound hv (hE i))⟩

theorem inv_sound (h : a.Encloses x y u v) (hlo : 0 < a.val.lo)
    (hu : 0 < u) (hv : 0 < v) : (inv a).Encloses x y u⁻¹ v⁻¹ := by
  obtain ⟨hU,hV,d,hd,hD⟩ := h
  refine ⟨GridInterval.inv_sound hU hlo, GridInterval.inv_sound hV hlo, _, hd.inv hu hv, ?_⟩
  intro i
  have hn : zero.sub (a.slope i) |>.Contains (-d i) := by
    simpa using GridInterval.sub_sound zero_sound (hD i)
  simpa [inv, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using
    GridInterval.mul_sound hn (GridInterval.mul_sound (GridInterval.inv_sound hU hlo)
      (GridInterval.inv_sound hV hlo))

theorem sqrt_sound (h : a.Encloses x y u v)
    (hc : GridInterval.sqrtCheck a.val a.val.sqrt = true)
    (hp : 0 < (a.val.sqrt.add a.val.sqrt).lo)
    (hu : 0 < u) (hv : 0 < v) :
    (sqrt a).Encloses x y (Real.sqrt u) (Real.sqrt v) := by
  obtain ⟨hU,hV,d,hd,hD⟩ := h
  have hU' := GridInterval.sqrt_sound hU hc
  have hV' := GridInterval.sqrt_sound hV hc
  refine ⟨hU',hV',_,hd.sqrt hu hv,?_⟩
  intro i
  simpa [sqrt, div_eq_mul_inv] using GridInterval.mul_sound (hD i)
    (GridInterval.inv_sound (GridInterval.add_sound hU' hV') hp)

end SlopeBox
end Bellman.RightPilot.Arc25
