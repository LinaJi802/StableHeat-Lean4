import checks.PairExitTime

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

lemma shift_paced {R : ℝ} {Y : ℝ → ℝ} {S : Finset ℝ}
    (hs : 0 ≤ s) (ht : s ≤ t) (hy : Paced t R Y S) :
    Paced (t-s) R (fun r => Y (s+r)) (S.image (fun r => r - s)) := by
  obtain ⟨C,hC,A,hA,hi⟩ := hy
  refine ⟨C,hC,fun r => A (s+r),?_,?_⟩
  · have hh := (abs_nonneg _).trans (hi 0 s le_rfl hs ht).1
    dsimp only
    rw [show s + (t-s) = t by ring,add_zero]
    linarith only [hh,hA]
  intro r q hr hq hT
  have hj := hi (s+r) (s+q) (add_nonneg hs hr) (by linarith) (by linarith)
  refine ⟨hj.1,fun he => ?_⟩
  rw [← add_sub_add_left_eq_sub q r s]
  refine hj.2 fun p hp h => he (p-s) (Finset.mem_image_of_mem _ hp) ?_
  obtain ⟨hp₁,hp₂⟩ := h
  exact ⟨by linarith only [hp₁],by linarith only [hp₂]⟩

lemma shift_disjoint {S S' : Finset ℝ} (h : Disjoint S S') (s : ℝ) :
    Disjoint (S.image (fun r => r - s)) (S'.image (fun r => r - s)) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hy
  exact Finset.disjoint_left.mp h hz ((sub_left_inj.mp he) ▸ hq)

def shiftedBracket (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (s t K : ℝ)
    (n : ℕ) (w : World) : ℝ :=
  ∑ j ∈ Finset.range (n+1), errorAt a d u v f g K (s+tick (t-s) n j) (s+tick (t-s) n (j+1)) w

lemma shift_eq (a d u v f g s t K n w) : shiftedBracket a d u v f g s t K n w =
    crossSum (t-s) K (fun r => track a d u f w (s+r)) (fun r => track a d v g w (s+r)) n := by
  simp only [shiftedBracket,crossSum,errorAt,shake]

lemma shift_meas (a d u v) (hf : Mask f L) (hg : Mask g L) (s t K n) :
    Measurable (shiftedBracket a d u v f g s t K n) :=
  by
  unfold shiftedBracket
  refine Finset.measurable_fun_sum (Finset.range (n+1)) fun j _ => ?_
  unfold errorAt
  exact (mshake a d u hf.reg.bb K (s+tick (t-s) n j) (s+tick (t-s) n (j+1))).mul
      (mshake a d v hg.reg.bb K (s+tick (t-s) n j) (s+tick (t-s) n (j+1)))

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.shift_paced
#print axioms StableHeat.Cut.Concentration.shift_disjoint
#print axioms StableHeat.Cut.Concentration.shift_meas

