import checks.CompletionByDistance

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s r t T x y v B C L : ℝ} {N : Noise a P ℱ} {f : StableHeat.Mark → ℝ}
  {F G H : Poisson.Field Ω} {X U V W Y Z : Ω → ℝ} {A D : Set Ω} {b : Prop}
  {I : ℝ → Ω → ℝ}
variable [IsProbabilityMeasure P]
variable {ε : ℝ} {D₀ : ℕ → Poisson.Field Ω} {I₀ U₀ : ℕ → Ω → ℝ}

theorem complete_integral (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hm : Known ℱ F) (hi : MemLp (uncurry F) 2 (P.prod (StableHeat.intensity a)))
    (hu : ∀ w p, p.1 ∉ Ioc s t → F w p = 0) :
    ∃ Y : Lp ℝ 2 P, LocalIntegral N s t F Y ∧ ‖Y‖ = ‖hi.toLp _‖ := by
  obtain ⟨D₀,I₀,U₀,hh⟩ := simple_sequence N hs ht hm hi hu
  choose h he using hh
  let Z (n) := (elementary_memLp (h n)).toLp (I₀ n)
  obtain ⟨Y,hy,hn⟩ := complete_image (Y := Z) he (fun n => elementary_norm (h n))
    (fun n k => elementary_distance (h n) (h k))
  have hj : TendstoInMeasure P I₀ atTop Y :=
    (tendstoInMeasure_of_tendsto_Lp hy).congr_left (fun n => (elementary_memLp (h n)).coeFn_toLp)
  obtain ⟨k,hk,hk'⟩ := hj.exists_seq_tendsto_ae
  have hd := fast_charge hm hi (fun n => (h n).plan) he
  exact ⟨Y,⟨⟨hm.meas,(cost_of_square hm hi).finite.prod_right_ae⟩,
    D₀ ∘ k,I₀ ∘ k,U₀ ∘ k,fun n => h (k n),charge_subsequence hd k hk,hk'⟩,hn⟩

theorem local_isometry (hx : LocalIntegral N s t F X) (hs : 0 ≤ s) (ht : s ≤ t)
    (hm : Known ℱ F) (hi : MemLp (uncurry F) 2 (P.prod (StableHeat.intensity a)))
    (hu : ∀ w p, p.1 ∉ Ioc s t → F w p = 0) :
    MemLp X 2 P ∧
      (∫ w, X w ^ 2 ∂P) = ∫ q, squareField F q ∂P.prod (StableHeat.intensity a) := by
  obtain ⟨Y,hy,hn⟩ := complete_integral N hs ht hm hi hu
  have he := hy.unique hx ht
  have hu' := (Lp.memLp Y).ae_eq he
  refine ⟨hu',?_⟩
  change _ = ∫ q, uncurry F q ^ 2 ∂P.prod (StableHeat.intensity a)
  rw [← norm_square hu',← norm_square hi,← hn,← MemLp.toLp_congr (Lp.memLp Y) hu' he,
    Lp.toLp_coeFn]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.complete_integral
#print axioms Manuscript.Mesh.local_isometry

