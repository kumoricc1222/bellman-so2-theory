import Bellman.Calibration.GapCuts
import Bellman.Calibration.Independent

open Set
noncomputable section
namespace Bellman.Calibration

/-- Contributions on a single ray fill exactly the segment from zero
to the full sum. The interpolation parameter is the mass-weighted share. -/
theorem same_ray_share {ι : Type*} (I : Finset ι) (w s : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∀ i ∈ I, s i ∈ Icc (0:ℝ) 1) (v : ℂ) :
    ∃ t ∈ Icc (0:ℝ) 1, (∑ i ∈ I, s i • (w i • v)) = t • (∑ i ∈ I, w i • v) := by
  let a := ∑ i ∈ I, s i * w i
  let b := ∑ i ∈ I, w i
  have ha : 0 ≤ a := Finset.sum_nonneg fun i hi => mul_nonneg (hs i hi).1 (hw i hi)
  have hab : a ≤ b := Finset.sum_le_sum fun i hi =>
    mul_le_of_le_one_left (hw i hi) (hs i hi).2
  simp only [smul_smul,← Finset.sum_smul]
  change ∃ t ∈ Icc (0:ℝ) 1, a • v = (t*b) • v
  rcases (ha.trans hab).eq_or_lt with e|h
  · have h0 := ha.antisymm (hab.trans e.ge)
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [← h0,zero_mul]⟩
  · exact ⟨a/b,⟨div_nonneg ha h.le,(div_le_one h).mpr hab⟩,by rw [div_mul_cancel₀ _ h.ne']⟩

/-- The profile at an actual cut includes both its diffuse component and
the prefix of a fixed list of jumps. The rank alone is never used as its value. -/
def cutValue {α C : Type*} (labels : List α) (f : α → ℂ)
    (rank : C → ℕ) (diffuse : C → ℂ) (c : C) :=
  diffuse c + ((labels.take (rank c)).map f).sum

theorem cutValue_erase {α C : Type*} (labels : List α) (f : α → ℂ)
    (rank : C → ℕ) (diffuse : C → ℂ) (keep : α → Bool)
    (zero : ∀ x ∈ labels, keep x = false → f x = 0) (c : C) :
    cutValue (labels.filter keep) f (cutRank keep labels ∘ rank) diffuse c =
      cutValue labels f rank diffuse c := by
  unfold cutValue
  rw [Function.comp_apply,cut_force_filter keep f labels _ zero]

/-- All fine slots, including positions of zero jumps, are retained in a
coarsened envelope. A slot containing the origin need not be a singleton. -/
theorem merged_envelope {C : Type*} (rank : C → ℕ) (value : C → ℂ)
    (collapse : ℕ → ℕ) (j : ℕ) :
    value '' {c | collapse (rank c) = j} =
      ⋃ i : ℕ, ⋃ (_ : collapse i = j), value '' {c | rank c = i} := by
  ext z
  simp only [mem_image,mem_setOf_eq,mem_iUnion]
  constructor
  · rintro ⟨c,h,rfl⟩
    exact ⟨rank c,h,c,rfl,rfl⟩
  · rintro ⟨i,h,c,rfl,rfl⟩
    exact ⟨c,h,rfl⟩

/-- Checking an enclosing collection of gap pairs suffices. Both cuts
are quantified independently even when their ranked gaps coincide. -/
theorem envelope_chord {C ι : Type*} (value : C → ℂ) (slot : C → ι)
    (allowed : C → C → Prop) (test : ι → ι → Prop) (box : ι → Set ℂ)
    (cover : ∀ c, value c ∈ box (slot c))
    (pairs : ∀ x y, allowed x y → test (slot x) (slot y))
    (bound : ∀ i j, test i j → ∀ a ∈ box i, ∀ b ∈ box j, ‖b-a‖ ≤ 1) :
    ∀ x y, allowed x y → ‖value y - value x‖ ≤ 1 :=
  fun x y h => bound _ _ (pairs x y h) _ (cover x) _ (cover y)

end Bellman.Calibration
