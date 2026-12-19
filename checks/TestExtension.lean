import checks.ProbeLimits
import StableHeat.Integrals.Existence

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
variable {j : Side} {Q : Measure Record} {Z : Ω → Record}
open Joint Paper
variable {f g : ℝ → ℝ}
variable {k : ℕ} {n : ℕ → ℕ} {L : ℝ}

variable [IsProbabilityMeasure P]

theorem all_tests (H : ProcessOn P ℱ μ X u T) (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ t)
    (hu : t ≤ T) (hh : ∀ k i, LocalIntegral N 0 t
      (source a u (probe k i) 0 t) (output X (probe k i) 0 t)) (hf : Test f) :
    LocalIntegral N 0 t (source a u f 0 t) (output X f 0 t) := by
  obtain ⟨k,n,he,hl⟩ := probe_limit hf
  refine LocalIntegral.dominated (D := fun i => source a u (probe k (n i)) 0 t)
    (Z := fun i => output X (probe k (n i)) 0 t) ht (fun _ => hh _ _)
    (H.finite ha le_rfl hu hf) ?_ ?_ ?_
  · filter_upwards [finite_constant H ha hu k] with w hw
    exact ⟨_,hw,fun i => ae_of_all _ fun p => source_le u _ _ _ w p (probe_bound k (n i)).1⟩
  · exact ae_of_all _ fun w => ae_of_all _ fun p => source_limit he u a 0 t w p
  exact H.cadlag.mono fun _ hw => output_probe_limit hw t he hl

theorem earlier_endpoint {F : Poisson.Field Ω} {W : Ω → ℝ}
    (h : LocalIntegral N s T F W) (hs : 0 ≤ s) (ht : s ≤ t) (hu : t ≤ T)
    (hf : Known ℱ F) (hz : ∀ w p, p.1 ∉ Ioc s t → F w p = 0) :
    LocalIntegral N s t F W := by
  obtain ⟨Y,hy,_,_⟩ := hf.compensated N hs ht (h.field.finite.mono fun w hw =>
    (smallLarge_int (h.field.at_mark w)).mpr hw) hz
  exact hy.toLocal.congr ((hy.toLocal.extend hu).unique h (ht.trans hu))

def sampleTime (T : ℝ) (q : ℚ) : ℝ := min T (max q 0)

lemma sample_le (T q) : sampleTime T q ≤ T := min_le_left _ _

lemma sample_nn (hT : 0 ≤ T) (q) : 0 ≤ sampleTime T q :=
  le_min hT (le_max_right _ _)

lemma sample_limit (ht : 0 ≤ t) (hu : t ≤ T) :
    ∃ q : ℕ → ℚ, (∀ n, t ≤ sampleTime T (q n)) ∧
      Tendsto (fun n => sampleTime T (q n)) atTop (𝓝 t) := by
  choose q hq hh using fun n => exists_rat_btwn (lt_add_of_pos_right t (mesh_pos n))
  have hl n : t ≤ sampleTime T (q n) := le_min hu ((hq n).le.trans (le_max_left _ _))
  have hv := (tendsto_nhds_of_tendsto_nhdsWithin mesh_limit).const_add t
  rw [add_zero] at hv
  refine ⟨q,hl,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv hl ?_⟩
  intro n
  exact (min_le_right _ _).trans (max_le (hh n).le (ht.trans (hq n).le |>.trans (hh n).le))

end StableHeat.Restart

#print axioms StableHeat.Restart.all_tests
#print axioms StableHeat.Restart.earlier_endpoint
#print axioms StableHeat.Restart.sample_limit

