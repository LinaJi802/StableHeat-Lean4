import StableHeat.Picard.Monotone
import StableHeat.Picard.Clock

/-! Insertion and the two exact compensators for the iterates. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud
open scoped ENNReal
variable {a d : ℝ} {μ : State} {V : Values}

def average (a : ℝ) (V : Values) (t x : ℝ) := ∫⁻ ω, V ω t x ∂base a
def Controlled (a : ℝ) (μ : State) (V : Values) :=
  ∀ t > 0, ∀ x, average a V t x ≤ heat μ t x

lemma Controlled.finite (h : Controlled a μ V) {t} (ht : 0 < t) (x) (hv : Borel V) :
    ∀ᵐ ω ∂base a, V ω t x ≠ ∞ :=
  (ae_lt_top (hv.comp measurable_id' measurable_const measurable_const)
    ((h t ht x).trans_lt ENNReal.ofReal_lt_top).ne).mono fun _ h => h.ne

lemma insertion_mean (hv : Borel V) (hb : Before a V)
    {f : ℝ → ℝ → ℝ → ℝ≥0∞ → ℝ≥0∞}
    (hf : Measurable (fun p : Mark × ℝ≥0∞ => f p.1.1 p.1.2.1 p.1.2.2 p.2)) :
    (∫⁻ ω, ∫⁻ p, f p.1 p.2.1 p.2.2 (V ω p.1 p.2.1) ∂N ω ∂base a) =
    ∫⁻ s in Ioi (0:ℝ), ∫⁻ y, ∫⁻ ω, ∫⁻ z, f s y z (V ω s y) ∂nu a ∂base a ∂volume ∂volume := by
  let G := fun (p : Mark) (ω : World) => f p.1 p.2.1 p.2.2 (V ω p.1 p.2.1)
  have hm : Measurable (Function.uncurry G) := hf.comp (measurable_fst.prodMk
    (hv.comp measurable_snd measurable_fst.fst measurable_fst.snd.fst))
  have he := campbell (intensity a) (F := fun ω p => G p ω) (hm.comp measurable_swap)
  have h (ω p) : G p (add (intensity a) ω p) = G p ω := by
    unfold G; rw [show V (add (intensity a) ω p) p.1 p.2.1 = _ from hb ω _ _ p le_rfl]
  simp_rw [h] at he
  refine he.trans ?_
  have hu : Measurable (fun p => ∫⁻ ω, G p ω ∂base a) := hm.lintegral_prod_right
  refine (lintegral_prod (μ := volume.restrict (Ioi (0:ℝ))) (ν := volume.prod (nu a))
      _ hu.aemeasurable).trans ?_
  refine lintegral_congr fun s => ?_
  have hh : Measurable (fun q : ℝ × ℝ => ∫⁻ ω, G (s,q) ω ∂base a) :=
    hu.comp (measurable_const.prodMk measurable_id')
  rw [lintegral_prod _ hh.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hg : Measurable (fun p : ℝ × World => G (s,y,p.1) p.2) :=
    hm.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  exact lintegral_lintegral_swap hg.aemeasurable

lemma source_mean (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hv : Borel V) (hb : Before a V)
    (hc : Controlled a μ V) {g : ℝ → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    (∫⁻ ω, ∫⁻ p, g p.1 p.2.1 * pay a d V ω p ∂N ω ∂base a) =
    ∫⁻ s in Ioi (0:ℝ), ∫⁻ y, g s y*(ENNReal.ofReal (kill a d)*average a V s y) ∂volume ∂volume := by
  refine (insertion_mean hv hb (f := fun s y z u => g s y*jump a d z u)
    ((hg.comp (measurable_fst.fst.prodMk measurable_fst.snd.fst)).mul
      (mjump _ _ measurable_fst.snd.snd measurable_snd))).trans ?_
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  refine lintegral_congr fun y => ?_
  have hi : Measurable (fun ω => V ω s y) := hv.comp measurable_id' measurable_const measurable_const
  rw [average,← lintegral_const_mul _ hi,
    ← lintegral_const_mul _ (show Measurable (fun ω => ENNReal.ofReal (kill a d)*V ω s y) from measurable_const.mul hi)]
  refine lintegral_congr_ae ?_
  filter_upwards [hc.finite hs y hv] with ω hw
  rw [lintegral_const_mul _ (mjump a d measurable_id' measurable_const),jump_mean ha hd hw]

end StableHeat.Cut
