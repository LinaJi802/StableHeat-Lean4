import StableHeat.Geometric.Scaling

/-! Nonnegative loss rates. Taking the Lebesgue integral with values in
the extended half line keeps all integrals meaningful before finiteness
has been proved. -/
noncomputable section
namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory SPDE
open scoped ENNReal
variable {a : ℝ}

def rate (a : ℝ) (φ ψ b c : ℝ → ℝ) :=
  ∫⁻ z, ENNReal.ofReal (2*toll a φ ψ b c z) ∂spatial a
def H (E : Ground a) := rate a (F a) (G E)
def physical (E : Ground a) (h x : ℝ) :=
  rate a (kernel (p a) h x (F a)) (kernel (Lambda a+1/2) h x (G E))

variable {S : Type*} [MeasurableSpace S] {φ ψ b c : S → ℝ → ℝ} {z : S → ℝ × ℝ}

lemma mpair (hb : Measurable (Function.uncurry b)) (hφ : Measurable (Function.uncurry φ)) :
    Measurable (fun w => pair (b w) (φ w)) :=
  (hb.mul hφ).stronglyMeasurable.integral_prod_right'.measurable

lemma mhit (a) (hb : Measurable (Function.uncurry b)) (hφ : Measurable (Function.uncurry φ))
    (hz : Measurable z) : Measurable (fun w => hit a (φ w) (b w) (z w)) :=
  ((hφ.comp (measurable_id'.prodMk hz.fst)).mul
    ((hb.comp (measurable_id'.prodMk hz.fst)).pow_const (1/a))).mul hz.snd

lemma mtoll (a) (hφ : Measurable (Function.uncurry φ)) (hψ : Measurable (Function.uncurry ψ))
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c)) (hz : Measurable z) :
    Measurable (fun w => toll a (φ w) (ψ w) (b w) (c w) (z w)) := by
  apply defect_meas (x := fun w => coords (φ w) (ψ w) (b w) (c w))
    (j := fun w => spike a (φ w) (ψ w) (b w) (c w) (z w))
  · apply Measurable.of_eval
    rintro ⟨i,k⟩
    cases i <;> cases k
    · exact mpair hb hφ
    · exact mpair hb hψ
    · exact mpair hc hφ
    · exact mpair hc hψ
  · apply Measurable.of_eval
    rintro ⟨i,k⟩
    cases i <;> cases k
    · exact mhit a hb hφ hz
    · exact mhit a hb hψ hz
    · exact mhit a hc hφ hz
    · exact mhit a hc hψ hz

lemma mrate (a) (hφ : Measurable (Function.uncurry φ)) (hψ : Measurable (Function.uncurry ψ))
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c)) :
    Measurable (fun w => rate a (φ w) (ψ w) (b w) (c w)) := by
  have hw {d : S → ℝ → ℝ} (hd : Measurable (Function.uncurry d)) :
      Measurable (Function.uncurry (fun w : S × ℝ × ℝ => d w.1)) :=
    hd.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (measurable_const.mul (mtoll a (hw hφ) (hw hψ) (hw hb) (hw hc)
    measurable_snd)).ennreal_ofReal.lintegral_prod_right'

lemma mconst {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry (fun _ : S => f)) := hf.comp measurable_snd

lemma mH (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c)) :
    Measurable (fun w => H E (b w) (c w)) := mrate a
  (mconst (spectral.1 a ha).smooth.continuous.measurable)
  (mconst (G_cont E).measurable) hb hc

lemma mkernel {f : ℝ → ℝ} (hf : Measurable f) (e : ℝ) {h x : S → ℝ}
    (hh : Measurable h) (hx : Measurable x) :
    Measurable (Function.uncurry (fun w => kernel e (h w) (x w) f)) :=
  ((hh.comp measurable_fst).pow_const (-e)).mul
    (hf.comp ((measurable_snd.sub (hx.comp measurable_fst)).div (hh.comp measurable_fst).sqrt))

lemma mphysical (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) {h x : S → ℝ}
    (hh : Measurable h) (hx : Measurable x)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c)) :
    Measurable (fun w => physical E (h w) (x w) (b w) (c w)) := mrate a
  (mkernel (spectral.1 a ha).smooth.continuous.measurable _ hh hx)
  (mkernel (G_cont E).measurable _ hh hx) hb hc

lemma mrescale (a : ℝ) {h x : S → ℝ} (hh : Measurable h) (hx : Measurable x)
    (hb : Measurable (Function.uncurry b)) :
    Measurable (Function.uncurry (fun w => rescale a (h w) (x w) (b w))) :=
  ((hh.comp measurable_fst).pow_const (-γ a)).mul
    (hb.comp (measurable_fst.prodMk ((hx.comp measurable_fst).add
      ((hh.comp measurable_fst).sqrt.mul measurable_snd))))

end StableHeat.Geometric
