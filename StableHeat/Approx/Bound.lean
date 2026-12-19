import StableHeat.Approx.Complete

/-! Stochastic L¹ control on the original, uncompleted configuration space. -/
noncomputable section
namespace StableHeat.Cloud
open Real Set MeasureTheory Filter Topology Function Poisson
open scoped ENNReal
variable {a s t : ℝ} {F G : Poisson.Field World} {b : Prop}

lemma project_int (a) {f : World → ℝ} (hm : Measurable f) :
    (∫ ω, f (project a ω) ∂(base a).completion) = ∫ ω, f ω ∂base a := by
  simpa [project] using completion_integral (base a) hm MeasurableSet.univ

theorem Aware.estimate (h : Aware a F) (hm : Known (flow a) F)
    (hs : 0 ≤ s) (ht : s ≤ t) (hu : ∀ ω p, p.1 ∉ Ioc s t → F ω p = 0)
    {ε : ℝ} (he : 0 < ε) :
    (∫ ω, |centered a F ω| ∂base a) ≤
      4*ε + 2*(1+ε⁻¹)*(∫ q, toll (F q.1 q.2) ∂coins a) := by
  have hi := (h.stochastic hm hs ht hu (b := False) (fun e => e.elim)).L1 he
  have hc : Measurable (fun ω => Poisson.action (intensity a) (F ω)) :=
    (toll_cont.measurable.comp h.meas).stronglyMeasurable.integral_prod_right'.measurable
  have hu' : (∫ q, toll (F q.1 q.2) ∂coins a) =
      ∫ ω, Poisson.action (intensity a) (F ω) ∂base a := integral_prod _ (toll_int h.int)
  have hy : Measurable (fun ω => |centered a F ω|) :=
    continuous_abs.measurable.comp h.centered_meas
  rw [hu',← project_int a hy,← project_int a hc]
  exact hi

lemma Aware.estimate_sub (h : Aware a F) (k : Aware a G)
    (hm : Known (flow a) F) (hk : Known (flow a) G)
    (hs : 0 ≤ s) (ht : s ≤ t) (hu : ∀ ω p, p.1 ∉ Ioc s t → F ω p = 0)
    (hv : ∀ ω p, p.1 ∉ Ioc s t → G ω p = 0)
    {ε : ℝ} (he : 0 < ε) :
    (∫ ω, |centered a F ω - centered a G ω| ∂base a) ≤
      4*ε + 2*(1+ε⁻¹)*(∫ q, toll (F q.1 q.2-G q.1 q.2) ∂coins a) := by
  have hw : Known (flow a) (fun ω p => F ω p-G ω p) := by
    let _ := predict (flow a)
    exact (show Measurable (uncurry F) from hm).sub hk
  exact (integral_congr_ae ((h.centered_sub k).mono fun _ hh => congrArg abs hh.symm)).trans_le
    ((h.sub k).estimate hw hs ht (fun ω p hp => by simp [hu _ _ hp,hv _ _ hp]) he)

end StableHeat.Cloud
