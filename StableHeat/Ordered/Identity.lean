import StableHeat.Ordered.Arrays

/-! Conditional drift formula for regularized powers of the Laplace gap. All observations inside a time integral use predictable densities. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}


def score (δ b : ℝ) (F G : SpaceTime) (X Y : Path Ω) (t : ℝ) (ω : Ω) :=
  tilt δ b (difference (X t ω) (Y t ω) (F t)) (eval (Y t ω) (G t))
def current (δ b : ℝ) (F G : SpaceTime) (u v : Density Ω) (w : Ω × ℝ) :=
  tilt δ b (spread (F w.2) (u w.2 w.1) (v w.2 w.1)) (pair (v w.2 w.1) (G w.2))
def cost (a b δ : ℝ) (F : SpaceTime) (u v : Density Ω) (w : Ω × ℝ) :=
  intensityAt a b δ (F w.2) (u w.2 w.1) (v w.2 w.1)
def bonus (a b δ : ℝ) (F G : SpaceTime) (u v : Density Ω) (w : Ω × ℝ) :=
  premium a b δ (F w.2) (G w.2) (u w.2 w.1) (v w.2 w.1)
def velocity (a b δ : ℝ) (F G : SpaceTime) (u v : Density Ω) (w : Ω × ℝ) :=
  -(current δ b F G u v w * (cost a b δ F u v w + bonus a b δ F G u v w))

def Balance (P : Measure Ω) (s t : ℝ) (U : ℝ → Ω → ℝ) (D : Ω × ℝ → ℝ) :=
  Increment P s t D ((∫ ω, U t ω ∂P) - ∫ ω, U s ω ∂P)

def Absorbs (a T : ℝ) (V : SpaceTime) : Prop :=
  Measurable (Function.uncurry V) ∧ ∃ F, Flow F (react a F) ∧ ∀ r ∈ Icc (0:ℝ) T, V r = F (T-r)

variable {F G V₁ W₁ : SpaceTime}
lemma Absorbs.data (hf : Absorbs a T V₁) (ht : t ∈ Icc 0 T) : Data (V₁ t) := by
  obtain ⟨_,F,hF,he⟩ := hf
  rw [he _ ht]; exact flow_data hF _

lemma Absorbs.bound (hf : Absorbs a T V₁) :
    ∃ B ≥ 0, ∀ r ∈ Icc 0 T, ∀ y, V₁ r y ≤ B := by
  obtain ⟨_,F,hF,he⟩ := hf
  obtain ⟨B,hB,hb⟩ := hF.base.bound
  exact ⟨B,hB,fun r hr y => by rw [he _ hr]; exact (le_abs_self _).trans (hb _ _)⟩

omit [IsProbabilityMeasure P] in
lemma merge {Q : Measure Ω} [IsFiniteMeasure Q]
    {D : Ω × ℝ → ℝ} {J : Ito.Point Ω → ℝ} {U : ℝ → Ω → ℝ}
    {E : Ω × ℝ → ℝ}
    (hi : Integrable D (clock Q s t)) (hj : Integrable J (Ito.marks Q a s t))
    (he : (∫ w, D w ∂clock Q s t)+(∫ z, J z ∂Ito.marks Q a s t) =
      (∫ ω, U t ω ∂Q) - ∫ ω, U s ω ∂Q)
    (eq : ∀ᵐ w ∂clock Q s t, Integrable (fun z => J (w,z)) (volume.prod (nu a)) →
      D w + (∫ z, J (w,z) ∂volume.prod (nu a)) = E w) :
    Balance Q s t U E := by
  unfold Ito.marks at he hj
  rw [integral_prod _ hj] at he
  refine Increment.congr (f := D + (fun w => ∫ z, J (w,z) ∂volume.prod (nu a)))
    ⟨hi.add hj.integral_prod_left,(integral_add' hi hj.integral_prod_left).trans he⟩ ?_ rfl
  filter_upwards [eq,hj.prod_right_ae] with w hw hjw
  exact hw hjw

lemma pull_dir (f : Jet.Test Jet.Tri) (x j) :
    (Jet.pull f).dir x j = f.dir (Jet.apart x) (Jet.apart j) := rfl

namespace Twin

omit [IsProbabilityMeasure P] in
lemma quote_eq (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (ht : t ≤ 1) (δ b F G) :
    ∀ᵐ w ∂clock P s t,
      current δ b F G u u' w = score δ b F G X Y w.2 w.1 := by
  filter_upwards [(H.high.shrink ht).slices hs,(H.low.shrink ht).slices hs] with w hu hv
  simp only [current,score,difference,spread,hu.eval,hv.eval]

lemma balance (H : Twin N μ η X Y u u') (hV : Absorbs a T V₁) (hW : Absorbs a T W₁)
    (hw : ∀ r ∈ Icc s t, V₁ r ≤ W₁ r)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hT : t ≤ T) (hA : MeasurableSet[ℱ s] A)
    (hb : Mode b) (hd : 0 < δ) :
    Balance (P.restrict A) s t (score δ b V₁ W₁ X Y) (velocity a b δ V₁ W₁ u u') := by
  obtain ⟨_,F,hF,eF⟩ := hV
  obtain ⟨_,G,hG,eG⟩ := hW
  have hl := H.law hF hG hs hst ht hT hA hb hd
  have hi := hl.drift
  have hj := hl.jumps
  have he := hl.identity.symm
  simp only [plan,Ito.sample,Jet.pull_rem,read_dens,read_jump] at hj
  simp only [plan,Ito.sample,pull_dir,read_dens] at hi
  have hval (r) (hr : r ∈ Icc (0:ℝ) T) (ω) :
      (Jet.pull (test δ b)).val
        (Ito.endpoint (Ito.turn T (left F)) (Ito.turn T (right F G)) X Y r ω) =
          score δ b V₁ W₁ X Y r ω := by
    rw [score,eF r hr,eG r hr]
    simp only [Jet.pull,read_end,test_val]; rfl
  simp only [plan,Ito.sample,hval t ⟨hs.trans hst,hT⟩,hval s ⟨hs,hst.trans hT⟩,Jet.pull_rem,
    pull_dir,read_dens,read_jump] at he
  refine merge hi hj he ?_
  filter_upwards [ae_mono (clock_le Measure.restrict_le_self)
    (H.scene hs ht),clock_time (P.restrict A) s t] with w hv hr
  intro hiw
  have hh := Icc_subset_Icc hs hT (Ioc_subset_Icc_self hr)
  have hw' := hw w.2 (Ioc_subset_Icc_self hr)
  rw [eF _ hh,eG _ hh] at hw'
  simp only [velocity,current,cost,bonus,eF _ hh,eG _ hh]
  exact hv.generator H.ha (flow_data hF _) (flow_data hG _) hw' hb hd hiw

end Twin
end StableHeat.Growth

