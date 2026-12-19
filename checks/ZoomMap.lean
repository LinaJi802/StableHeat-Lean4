import checks.ConditionalTwin
import StableHeat.Levy.Dilation

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

/-- Affine parabolic coordinates for an interval beginning at S. -/
structure Zoom (a : ℝ) where
  S : ℝ
  h : ℝ
  ξ : ℝ
  ha : a ∈ Ioo (1:ℝ) 2
  hS : 0 ≤ S
  hh : 0 < h

namespace Zoom
variable (D : Zoom a)

def clock (t : ℝ) := D.S + D.h*t
def elapsed (t : ℝ) := (t-D.S)/D.h
def place (x : ℝ) := D.ξ + √D.h*x
def offset (x : ℝ) := (x-D.ξ)/√D.h
def jumpUnit := D.h^(3/(2*a))
def jump (z : ℝ) := D.jumpUnit*z
def big : Mark → Mark := Prod.map D.clock (Prod.map D.place D.jump)
def small : Mark → Mark :=
  Prod.map D.elapsed (Prod.map D.offset (fun z => z/D.jumpUnit))

lemma root_pos : 0 < √D.h := sqrt_pos_of_pos D.hh
lemma jump_pos : 0 < D.jumpUnit := rpow_pos_of_pos D.hh _
lemma cclock : Continuous D.clock := by unfold clock; fun_prop
lemma celapsed : Continuous D.elapsed := by unfold elapsed; fun_prop
lemma cplace : Continuous D.place := by unfold place; fun_prop
lemma coffset : Continuous D.offset := by unfold offset; fun_prop
lemma cjump : Continuous D.jump := by unfold jump; fun_prop
lemma mbig : Measurable D.big :=
  D.cclock.measurable.prodMap (D.cplace.measurable.prodMap D.cjump.measurable)
lemma msmall : Measurable D.small :=
  D.celapsed.measurable.prodMap
    (D.coffset.measurable.prodMap (measurable_id'.div_const D.jumpUnit))

lemma mono : StrictMono D.clock :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h D.hh) _
lemma mono_inv : StrictMono D.elapsed :=
  fun _ _ h => div_lt_div_of_pos_right (sub_lt_sub_right h _) D.hh
@[simp] lemma clock_zero : D.clock 0 = D.S := by simp [clock]
@[simp] lemma clock_one : D.clock 1 = D.S+D.h := by simp [clock]
@[simp] lemma elapsed_S : D.elapsed D.S = 0 := by simp [elapsed]
@[simp] lemma clock_elapsed (t) : D.clock (D.elapsed t) = t := by
  rw [clock,elapsed,mul_div_cancel₀ _ D.hh.ne',add_sub_cancel]
@[simp] lemma elapsed_clock (t) : D.elapsed (D.clock t) = t := by
  rw [elapsed,clock,add_sub_cancel_left,mul_div_cancel_left₀ _ D.hh.ne']
@[simp] lemma offset_place (x) : D.offset (D.place x) = x := by
  rw [offset,place,add_sub_cancel_left,mul_div_cancel_left₀ _ D.root_pos.ne']
@[simp] lemma place_offset (x) : D.place (D.offset x) = x := by
  rw [place,offset,mul_div_cancel₀ _ D.root_pos.ne',add_sub_cancel]

@[simp] lemma small_big (p) : D.small (D.big p) = p := by
  obtain ⟨t,x,z⟩ := p
  simp [big,small,jump,D.jump_pos.ne']
@[simp] lemma big_small (p) : D.big (D.small p) = p := by
  obtain ⟨t,x,z⟩ := p
  simp [big,small,jump,mul_div_cancel₀ _ D.jump_pos.ne']

lemma clock_nn (ht : 0 ≤ t) : 0 ≤ D.clock t := add_nonneg D.hS (mul_nonneg D.hh.le ht)
lemma after_iff (t) : D.S < D.clock t ↔ 0 < t := by
  simpa using (D.mono.lt_iff_lt (a := 0) (b := t))

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.small_big
#print axioms StableHeat.Restart.Zoom.big_small
#print axioms StableHeat.Restart.Zoom.after_iff

