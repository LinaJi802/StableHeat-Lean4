import checks.FinalObservation
import checks.LogGenerator

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime} {U : GaussianSpace}
open scoped BoundedContinuousFunction
variable {F G : ℝ →ᵇ ℝ}

lemma profile_continuous (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (ht : 0 < T)
    (hg : Data g) : Continuous (wScaled a ε g T) := by
  have H : Input a (pulse a ε) g := ⟨ha,(pulse_pos _ he).le,hg⟩
  have hc : Continuous (fun z => B a (pulse a ε) g T (√T*z)) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact (H.B_cont (pulse_pos _ he) ht _).comp (f := fun y => (T,√T*y)) (by fun_prop)
  unfold wScaled wz
  exact continuous_const.mul ((by fun_prop : Continuous (fun z =>
    T^p a * exp (z^2/2) * pulse a ε)).mul hc)

open Classical in
def profileVector (a ε t : ℝ) (g : ℝ → ℝ) : GaussianSpace :=
  if h : MemLp (wScaled a ε g t) 2 m then h.toLp _ else 0

lemma profile_ae (M : Model a) (he : ε ∈ Ioc (0:ℝ) 1) (hs : ε ≤ s) (hg : Data g) :
    ⇑(profileVector a ε s g) =ᵐ[m] wScaled a ε g s := by
  obtain ⟨_,_,hh⟩ := M.gaussian_norm
  obtain ⟨h,_⟩ := hh _ he _ hs _ hg
  rw [profileVector,dite_eq_left h]
  exact h.coeFn_toLp

theorem profile_bound (M : Model a) :
    ∃ C > 0, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ s ≥ ε, ∀ g, Data g → ‖profileVector a ε s g‖ ≤ C := by
  obtain ⟨C,hC,hh⟩ := M.gaussian_norm
  refine ⟨C,hC,?_⟩
  intro ε he s hs g hg
  obtain ⟨h,hb⟩ := hh _ he _ hs _ hg
  rw [profileVector,dite_eq_left h]
  exact hb

end StableHeat.Gap

#print axioms StableHeat.Gap.profile_continuous
#print axioms StableHeat.Gap.profile_ae
#print axioms StableHeat.Gap.profile_bound

