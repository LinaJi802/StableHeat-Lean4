import checks.MeasurableExit

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

variable {U U₀ V V₀ : Track Ω} {E M : Fee Ω} {q : Ω × Mark}

variable {k : ℝ} {Z Z' : Ω → ℝ → ℝ}

variable {w : Ω} {f g : ℝ → ℝ}
local notation "θ" => age k t
local notation "λ₁" => fun x => t+k-age k t x
local notation "D₀" => withinSpan (θ u) τ R

variable {e e' : ℝ → ℝ}
local notation "I₀" => charge ρ D J
local notation "E₁" => prodOffset V Y₀ E D
local notation "J₁" => productMark V Y₀ 0 J
local notation "I₁" => charge ρ E₁ J₁
variable {b l : ℝ} {j : ℝ → ℝ}
open Classical
variable {event : Ω → Prop} {j₀ : Ω → ℝ → ℝ}


variable {τₙ : ℕ → Ω → ℝ}
local notation "P₀" => discountedPi event C u σ j₀ Z
local notation "Pₙ" => fun n => discountedPi event C u (τₙ n) j₀ Z
variable (h : ∀ n : ℕ, Falling Q ℱ k t u l (discountedPi event C u (τₙ n) j₀ Z))
    (he : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, τₙ n w = σ w)
    (ht : ∀ᵐ w ∂Q, ∀ n, τₙ n w ≤ σ w)
include h he

set_option maxHeartbeats 500000 in
lemma exit_known (hs : s ∈ Icc u l) : KnownAt Q ℱ (θ s) (P₀ s) :=
  KnownAt.exhaust (fun n => (h n).known s hs)
    (he.mono fun _ h' => h'.mono fun _ hh => same_cut hh)

lemma exit_int (hs : s ∈ Icc u l) : Integrable (P₀ s) Q := by
  have bh (n : ℕ) : Budget Q (Pₙ n s) (∫ w, P₀ u w ∂Q) := by
    refine ⟨Eventually.of_forall (fun _ => discount_nn ..),(h n).int _ hs,?_⟩
    have hl := (h n).order _ _ le_rfl hs.1 hs.2 _ MeasurableSet.univ
    rw [setIntegral_univ,setIntegral_univ] at hl
    refine hl.trans_eq (integral_congr_ae (Eventually.of_forall fun w => ?_))
    simp only [discount_initial]
  exact (fatou_cap bh (exit_known h he hs).read
    (Eventually.of_forall (fun _ => discount_nn ..))
    (he.mono fun _ h' => h'.mono fun _ hh => (same_cut hh).ge)).int

include ht in
theorem Falling.exhaust : Falling Q ℱ k t u l P₀ := by
  refine ⟨fun _ _ _ => discount_nn ..,fun _ hs => exit_known h he hs,fun _ hs => exit_int h he hs,?_⟩
  intro s r hs hr hu A hA
  have hi := exit_int h he (s := s) ⟨hs, hr.trans hu⟩
  have hj := exit_int h he (s := r) ⟨hs.trans hr, hu⟩
  have bh (n : ℕ) : Budget (Q.restrict A) (fun w => P₀ s w + (Pₙ n r w - Pₙ n s w))
      (∫ w in A, P₀ s w ∂Q) := by
    have h₁ := ((h n).int r ⟨hs.trans hr,hu⟩).integrableOn (s := A)
    have h₂ := ((h n).int s ⟨hs,hr.trans hu⟩).integrableOn (s := A)
    refine ⟨ae_restrict_of_ae (ht.mono (fun w hw => splice_nn (hw n) hr)),
      hi.integrableOn.add (h₁.sub h₂),?_⟩
    rw [integral_add (g := fun w => Pₙ n r w - Pₙ n s w) hi.integrableOn (h₁.sub h₂),integral_sub h₁ h₂]
    exact add_le_of_nonpos_right (sub_nonpos.mpr ((h n).order _ _ hs hr hu _ hA))
  refine (fatou_cap bh hj.integrableOn.aemeasurable
    (Eventually.of_forall (fun _ => discount_nn ..)) (ae_restrict_of_ae ?_)).le
  filter_upwards [he] with w hw
  filter_upwards [hw] with n hn
  rw [same_cut hn,same_cut hn,add_sub_cancel]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.exit_known
#print axioms StableHeat.Growth.Sampling.Quadratic.exit_int
#print axioms StableHeat.Growth.Sampling.Quadratic.Falling.exhaust

