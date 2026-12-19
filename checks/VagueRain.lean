import checks.VagueVector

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
open Counting
variable {p : StableHeat.Mark} {k : ℕ → ℕ} {n : ℕ} {c d : ℝ}
  {E : ℕ → ℝ} {φ : ℝ → ℝ} {j : ℤ × ℤ} {l : ℕ}

def looseBox (n : ℕ) : Set StableHeat.Mark :=
  Ioc 0 (n:ℝ) ×ˢ (Icc (-(n:ℝ)) n ×ˢ Ioi (step n))

lemma looseBox_finite (ha : a ∈ Ioo (1:ℝ) 2) (n) :
    StableHeat.intensity a (looseBox n) < ∞ := by
  have h := Cut.tail_int ha (step_pos n)
  have he := ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => zero_le_one)
  rw [ENNReal.ofReal_one,setLIntegral_one] at he
  rw [StableHeat.intensity,looseBox,Measure.prod_prod,Measure.prod_prod,Real.volume_Icc]
  exact ENNReal.mul_lt_top
    ((Measure.restrict_le_self _).trans_lt (Real.volume_Ioc.trans_lt ENNReal.ofReal_lt_top))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (he.symm.trans_lt ENNReal.ofReal_lt_top))

lemma looseBox_cover {K : Set StableHeat.Mark} (hc : IsCompact K) (hk : K ⊆ positiveSize) :
    ∃ n, ∀ p ∈ K, 0 < p.1 → p ∈ looseBox n := by
  rcases K.eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨p,hp,hl⟩ := hc.exists_isMinOn he (continuous_snd.comp continuous_snd).continuousOn
  obtain ⟨c,ht⟩ := hc.bddAbove_image continuous_fst.continuousOn
  obtain ⟨d,hx⟩ := (hc.image (continuous_fst.comp continuous_snd)).isBounded.exists_norm_le
  obtain ⟨n,hn,hc',hd⟩ := ((step_limit.eventually (gt_mem_nhds (show 0 < p.2.2 from hk hp))).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d)))).exists
  refine ⟨n,fun q hq hs => ⟨⟨hs,(ht (mem_image_of_mem _ hq)).trans hc'⟩,?_,hn.trans_le (hl hq)⟩⟩
  exact abs_le.mp ((Real.norm_eq_abs _).symm.trans_le ((hx _ (mem_image_of_mem _ hq)).trans hd))

theorem noise_finite (N : Noise a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ w ∂P, FiniteInside positiveSize (N.N w) := by
  have he (n) := count_finite N le_rfl (Nat.cast_nonneg n)
    (measurableSet_Ioc.prod (measurableSet_Icc.prod measurableSet_Ioi))
    (looseBox_finite ha n) (fun _ h => h.1)
  filter_upwards [N.support,ae_all_iff.mpr he] with w hw hf K hc hk
  obtain ⟨n,hn⟩ := looseBox_cover hc hk
  exact (measure_mono_ae (hw.mono fun p hp h => hn p h hp.1)).trans_lt (hf n)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.looseBox_finite
#print axioms Manuscript.Mesh.looseBox_cover
#print axioms Manuscript.Mesh.noise_finite

