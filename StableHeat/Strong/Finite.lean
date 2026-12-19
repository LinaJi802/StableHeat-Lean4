import StableHeat.Strong.Block

/-! Strong convergence for finite sums of predictable smoothing blocks. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}


open scoped Classical

def portion {Ω : Type*} (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) (j k : ℕ) (X : Path Ω)
    (w : Ω) (z : ℝ × ℝ) :=
  if index ha μ j z.1 < k then panel (forecast ha μ j X) w z else 0

def region (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) (j k : ℕ) :=
  {t | index ha μ j t = k}

lemma region_meas (ha : a ∈ Ioo (1:ℝ) 2) (μ j k) : MeasurableSet (region ha μ j k) :=
  (mindex ha μ j) (measurableSet_singleton k)

lemma portion_succ {Ω : Type*} (ha : a ∈ Ioo (1:ℝ) 2) (μ j k) (X : Path Ω) (w) :
    portion ha μ j (k+1) X w = portion ha μ j k X w +
      block (moment k) (region ha μ j k) (X (moment k) w) := by
  funext z
  dsimp only [portion,Pi.add_apply,block,panel]
  by_cases h : index ha μ j z.1 = k
  · by_cases ht : 0 < z.1
    · have he := (scheduled ha μ j ht).1
      rw [Clock.past,h] at he
      simp [region,h,he,forecast,sample,ht,Clock.past]
    · have he := not_lt.mpr ((not_lt.mp ht).trans (moment_nn k))
      simp [region,h,he,forecast,sample,ht,M]
  have he : (index ha μ j z.1 < k+1) ↔ index ha μ j z.1 < k := by omega
  simp [region,h,he]

namespace Run
variable (R : Run a μ d)
include R

lemma strong_block (T : ℝ) (hs : 0 ≤ s) (hD : MeasurableSet D) :
    Strong (base a) (strip T)
      (fun n ω => block s D (Cut.state a (d n) μ s ω)) (fun w => block s D (R.X s w)) := by
  refine ⟨fun n => block_meas (Cut.mstate a (d n) μ measurable_const measurable_fst)
      measurable_snd _ hD,block_meas ((R.meas hs).comp measurable_fst) measurable_snd _ hD,
    fun _ => ae_of_all _ fun _ => block_int _ _ hD _,
    ae_of_all _ fun _ => block_int _ _ hD _,?_⟩
  filter_upwards [R.packed hs,R.tracks s hs] with w hc ht
  let f := fun ν => delta (strip T) (block s D ν) (block s D (R.X s w))
  have hz : f (R.X s w) = 0 := delta_self _ _
  have hl := seq_transfer hc ht (f := f) (fun Z hZ => by rw [hz]; exact block_cont T s hD hZ)
  rw [hz] at hl
  exact hl

lemma strong_portion (T : ℝ) (j k : ℕ) :
    Strong (base a) (strip T)
      (fun n => portion R.ha μ j k (Cut.state a (d n) μ)) (portion R.ha μ j k R.X) := by
  induction k with
  | zero =>
    have hz {Ω : Type} (X : Path Ω) : portion R.ha μ j 0 X = fun _ _ => 0 := by
      funext w z
      simp [portion]
    simp_rw [hz]
    exact ⟨fun _ => measurable_const,measurable_const,fun _ => ae_of_all _ fun _ =>
      integrable_zero _ _ _,ae_of_all _ fun _ => integrable_zero _ _ _,
      ae_of_all _ fun _ => by simp⟩
  | succ k ih =>
    have hh := ih.add (R.strong_block T (moment_nn k) (region_meas R.ha μ j k))
    have he {Ω : Type} (X : Path Ω) : portion R.ha μ j (k+1) X =
        fun w => portion R.ha μ j k X w + block (moment k) (region R.ha μ j k)
          (X (moment k) w) := funext (portion_succ _ _ _ _ X)
    simp_rw [he]
    exact hh

end Run
end StableHeat.Joint
