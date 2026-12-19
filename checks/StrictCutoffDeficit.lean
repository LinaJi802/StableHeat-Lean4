import checks.CutoffDriftIdentity

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Function
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}


variable {B : ℝ}


variable {J n : ℕ}
local notation "p₀" => StableHeat.p

open Poisson (κ κ_nn κ_mono)
lemma cumulant_strict {u v : ℝ} (hu : 0 ≤ u) (h : u < v) : κ u < κ v := by
  have hp := sub_pos.mpr h
  have he : 0 < exp (-(v-u)) - 1 + (v-u) := by
    linarith only [add_one_lt_exp (neg_ne_zero.mpr hp.ne')]
  have hm := mul_pos (exp_pos (-u)) he
  have hn := mul_nonneg hp.le (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hu)))
  have hs : exp (-u)*exp (-(v-u)) = exp (-v) := by rw [← exp_add]; congr 1; ring
  unfold κ
  linarith only [hm,hn,hs]

theorem strict_ψ {v : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hv : 0 < v) :
    ψ a d v < v^a := by
  let F := fun z => κ (v*z)
  let G := fun z => κ (v*max (z-d) 0)
  have hf : Integrable F (nu a) := SPDE.Ito.κ_int ha hv.le
  have hg : Integrable G (nu a) := (ψ_bounds ha hd hv.le).1
  have hs : ∀ᵐ z ∂nu a, G z < F z := by
    filter_upwards [ae_pos a] with z hz
    exact cumulant_strict (mul_nonneg hv.le (le_max_right _ _))
      (mul_lt_mul_of_pos_left (max_lt (sub_lt_self _ hd) hz) hv)
  have hi : (∫ z, F z ∂nu a) = v^a := laplace ha hv.le
  have hm := (integral_pos_iff_support_of_nonneg (f := F) (fun _ => κ_nn _) hf).mp
    (hi.symm ▸ rpow_pos_of_pos hv a)
  rw [← hi]
  change (∫ z, G z ∂nu a) < _
  rw [← sub_pos,← integral_sub' hf hg]
  refine (integral_pos_iff_support_of_nonneg_ae (f := F-G)
    (hs.mono fun _ h => sub_nonneg.mpr h.le) (hf.sub hg)).mpr
    (hm.trans_le (measure_mono_ae ?_))
  filter_upwards [hs] with z hz _
  exact (sub_pos.mpr hz).ne'

end StableHeat.Cut

#print axioms StableHeat.Cut.cumulant_strict
#print axioms StableHeat.Cut.strict_ψ

