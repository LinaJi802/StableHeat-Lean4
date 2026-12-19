import checks.IntensityVersion

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q Q' : Measure Ω} 
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω}
  {M : Ω → Measure Mark} {D₀ : Set Mark} {K F : Ω × Mark → ℝ≥0∞}
  {B : ℝ≥0∞} {A : Set Ω} {Z : ℝ → Ω → ℝ≥0∞} {n j : ℕ}
open Joint
variable {ρ β W : Ω × Mark → ℝ≥0∞}

def markSpan (s t : ℝ) : Set Mark := {p | p.1 ∈ Ioc s t}

lemma markSpan_meas (s t) : MeasurableSet (markSpan s t) := measurable_fst measurableSet_Ioc

lemma windows_grow (a t) : Monotone (Poisson.window a 0 t) :=
  fun _ _ h _ hp => ⟨monotone_spanningSets (intensity a) h hp.1,hp.2⟩

lemma windows_union (a t) : ⋃ n, Poisson.window a 0 t n = markSpan 0 t := by
  ext p
  simp only [mem_iUnion,Poisson.window,mem_inter_iff,markSpan,mem_ofPred_eq]
  exact ⟨fun ⟨_,_,h⟩ => h,fun h =>
    (eventually_mem_spanningSets (intensity a) p).exists.imp fun _ he => ⟨he,h⟩⟩

omit m in
lemma full_tally (a t : ℝ) (K : Ω × Mark → ℝ≥0∞) (M : Ω → Measure Mark) :
    tally M (markSpan 0 t) K = fun w => ⨆ n, tally M (Poisson.window a 0 t n) K w := by
  funext w
  unfold tally
  rw [← setLIntegral_iUnion_of_directed _ (windows_grow a t).directed_le,windows_union]

lemma Reader.full (RR : Reader a P ℱ M) (ht : 0 ≤ t) (hK : MarkTest ℱ K) :
    Measurable[ℱ t] (tally M (markSpan 0 t) K) := by
  rw [full_tally a]
  have hm (n) := RR.adapted ht (window_box a 0 t n) hK
  let _ := ℱ t
  exact Measurable.iSup hm

lemma Reader.total (RR : Reader a P ℱ M) (ht : 0 ≤ t) (hK : MarkTest ℱ K) (Q : Measure Ω) :
    (∫⁻ w, tally M (markSpan 0 t) K w ∂Q) =
      ⨆ n, ∫⁻ w, tally M (Poisson.window a 0 t n) K w ∂Q := by
  rw [full_tally a]
  exact lintegral_iSup (fun n => (RR.adapted ht (window_box a 0 t n) hK).mono (ℱ.le t) le_rfl)
    (fun _ _ hij _ => lintegral_mono_set (windows_grow a t hij))

theorem Balance.full (C₀ : Balance N Q t ρ) (hK : MarkTest ℱ K) :
    (∫⁻ w, tally N.N (markSpan 0 t) K w ∂Q) =
      ∫⁻ w, tally (fun _ => intensity a) (markSpan 0 t) (ρ * K) w ∂Q := by
  rw [(count_reader N).total C₀.time hK,
    (intensity_reader N).total C₀.time (K := ρ * K) (C₀.meas.mul hK)]
  exact iSup_congr fun n => C₀.swap _ (window_box a 0 t n) _ hK

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.full_tally
#print axioms StableHeat.Growth.Sampling.Reader.full
#print axioms StableHeat.Growth.Sampling.Balance.full

