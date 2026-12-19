import checks.HaltPairReading

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Manuscript.Details (inf_lower inf_strict)
open ProbabilityTheory
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L h : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

def knot (s t : ℝ) (n l : ℕ) := s + tick (t-s) n l

@[simp] lemma knot_zero (s t n) : knot s t n 0 = s := by simp [knot]
@[simp] lemma knot_last (s t n) : knot s t n (n+1) = t := by simp [knot]
lemma knot_mono (ht : s ≤ t) (n) : Monotone (knot s t n) :=
  fun _ _ h => add_le_add_right (tick_mono (sub_nonneg.mpr ht) n h) _
lemma knot_le (ht : s ≤ t) (n l) : s ≤ knot s t n l :=
  (knot_zero ..).symm.trans_le (knot_mono ht n (Nat.zero_le l))

def rounded (τ : World → WithTop ℝ) (s t : ℝ) (n : ℕ) (w : World) : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℝ) s (fun l z =>
    if ↑(knot s t n l) < τ w then knot s t n (l+1) else z)

lemma rounded_zero : rounded τ s t n w 0 = s := rfl

lemma rounded_succ : rounded τ s t n w (l+1) =
    if ↑(knot s t n l) < τ w then knot s t n (l+1) else rounded τ s t n w l := rfl

lemma rounded_now (ht : s ≤ t) (h : ↑(knot s t n l) < τ w) :
    rounded τ s t n w l = knot s t n l := by
  cases l with
  | zero => simp [rounded_zero]
  | succ l =>
    rw [rounded_succ,ite_eq_left ((WithTop.coe_le_coe.mpr (knot_mono ht n (Nat.le_succ l))).trans_lt h)]

lemma rounded_near (ht : s ≤ t) (hs : ↑s ≤ τ w) (n l : ℕ) :
    rounded τ s t n w l ∈ Icc (haltTime τ (knot s t n l) w)
      (haltTime τ (knot s t n l) w + stride (t-s) n) := by
  induction l with
  | zero =>
    rw [rounded_zero,knot_zero,halt_of_le hs]
    exact ⟨le_rfl,le_add_of_nonneg_right (stride_nn (sub_nonneg.mpr ht) _)⟩
  | succ l ih =>
    have hh := knot_mono ht n (Nat.le_succ l)
    rw [rounded_succ]
    split
    next h =>
      refine ⟨halt_le ..,?_⟩
      have he : knot s t n (l+1) = knot s t n l + stride (t-s) n := by
        rw [knot,knot,tick_succ,add_assoc]
      rw [he] at hh
      rw [he]
      refine add_le_add_left ?_ _
      rw [← WithTop.coe_le_coe,halt_coe]
      exact le_min h.le (WithTop.coe_le_coe.mpr hh)
    next h =>
      rw [halt_of_ge (le_of_not_gt h) hh]
      exact ih

lemma rounded_tendsto (ht : s ≤ t) (hs : ↑s ≤ τ w) :
    Tendsto (fun n => rounded τ s t n w (n+1)) atTop (𝓝[≥] (haltTime τ t w)) := by
  have hh (n : ℕ) : rounded τ s t n w (n+1) ∈
      Icc (haltTime τ t w) (haltTime τ t w + stride (t-s) n) := by
    simpa only [knot_last] using rounded_near ht hs n (n+1)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (hh n).1⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => (hh n).1) (fun n => (hh n).2)
  simpa only [add_zero] using (stride_lim (t-s)).const_add (haltTime τ t w)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.rounded_now
#print axioms StableHeat.Cut.Concentration.rounded_near
#print axioms StableHeat.Cut.Concentration.rounded_tendsto

