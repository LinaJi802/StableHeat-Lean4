import StableHeat.Jump.Averages

/-! The physical jump fields and their joint measurability. -/
noncomputable section
namespace StableHeat.Jump
open Real Set Filter Topology MeasureTheory SPDE SPDE.Dynkin Bands

namespace Tune
variable (q : Tune)

def scalar (a h x : ℝ) (f g : ℝ → ℝ) (y : ℝ) :=
  |minus a h x f g y|^a * q.multiplier a (D h x f g) (A h x f g) (f y-g y)
def charge (a h x : ℝ) (f g : ℝ → ℝ) (p : ℝ × ℝ) :=
  q.localRem (D h x f g) (A h x f g) (minus a h x f g p.1) (plus a h x f g p.1) p.2
def S (a h x : ℝ) (f g : ℝ → ℝ) := ∫ y, q.scalar a h x f g y
def J (a h x : ℝ) (f g : ℝ → ℝ) :=
  ∫ p, q.charge a h x f g p ∂Geometric.spatial a
def Sₛ {Ω : Type*} (a h : ℝ) (u v : Density Ω) (w : Site Ω) :=
  q.S a h w.1 (localDensity u w) (localDensity v w)
def Jₛ {Ω : Type*} (a h : ℝ) (u v : Density Ω) (w : Site Ω) :=
  q.J a h w.1 (localDensity u w) (localDensity v w)
end Tune

variable {T : Type*} [MeasurableSpace T] {f g : T → ℝ → ℝ} {x h y b w e j : T → ℝ}

lemma mreach (hx : Measurable x) (hb : Measurable b) (he : Measurable e) :
    Measurable (fun t => reach (x t) (b t) (e t)) :=
  hb.add (Measurable.ite (measurableSet_lt measurable_const (hx.mul he))
    (continuous_abs.measurable.comp hx) measurable_const)

lemma mplus (a) (hh : Measurable h) (hx : Measurable x) (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) (hy : Measurable y) :
    Measurable (fun t => plus a (h t) (x t) (f t) (g t) (y t)) := by
  have he : Measurable (fun t => heatTest (h t) (x t) (y t)) := by
    unfold heatTest Heat.K; fun_prop
  exact he.mul (((hf.comp (measurable_id'.prodMk hy)).pow_const (1/a)).add
    ((hg.comp (measurable_id'.prodMk hy)).pow_const (1/a)))
lemma mminus (a) (hh : Measurable h) (hx : Measurable x) (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) (hy : Measurable y) :
    Measurable (fun t => minus a (h t) (x t) (f t) (g t) (y t)) := by
  have he : Measurable (fun t => heatTest (h t) (x t) (y t)) := by
    unfold heatTest Heat.K; fun_prop
  exact he.mul (((hf.comp (measurable_id'.prodMk hy)).pow_const (1/a)).sub
    ((hg.comp (measurable_id'.prodMk hy)).pow_const (1/a)))

lemma mlift {U : Type*} [MeasurableSpace U] (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry fun t : T × U => f t.1) :=
  hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

namespace Tune
variable (q : Tune)

lemma mφ (hx : Measurable x) (hb : Measurable b) :
    Measurable (fun s => q.φ (x s) (b s)) := by unfold φ N σ; fun_prop
lemma mrem (hx : Measurable x) (hb : Measurable b) (hy : Measurable y) (hw : Measurable w) :
    Measurable (fun s => q.rem (x s) (b s) (y s) (w s)) := by
  unfold rem φ grad nx ny N σ slope; fun_prop
lemma mmultiplier (a) (hx : Measurable x) (hb : Measurable b) (he : Measurable e) :
    Measurable (fun t => q.multiplier a (x t) (b t) (e t)) := by
  have hu : Measurable (fun t => q.σ (b t)) := by unfold σ; fun_prop
  exact (hu.pow_const (2:ℕ)).div ((mreach hx hu he).pow_const (1+a))

lemma mscalar (a) (hh : Measurable h) (hx : Measurable x) (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) (hy : Measurable y) :
    Measurable (fun t => q.scalar a (h t) (x t) (f t) (g t) (y t)) :=
  ((continuous_abs.measurable.comp (mminus a hh hx hf hg hy)).pow_const a).mul
    (q.mmultiplier a ((mav hf hx hh).sub (mav hg hx hh)) ((mav hf hx hh).add (mav hg hx hh))
      ((hf.sub hg).comp (measurable_id'.prodMk hy)))

lemma mcharge (a) (hh : Measurable h) (hx : Measurable x) (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) {z : T → ℝ × ℝ} (hz : Measurable z) :
    Measurable (fun t => q.charge a (h t) (x t) (f t) (g t) (z t)) := by
  have hd := (mav hf hx hh).sub (mav hg hx hh)
  have ha := (mav hf hx hh).add (mav hg hx hh)
  exact q.mrem hd ha (hd.add ((mminus a hh hx hf hg hz.fst).mul hz.snd))
    (ha.add ((mplus a hh hx hf hg hz.fst).mul hz.snd))

lemma mS (a) (hh : Measurable h) (hx : Measurable x) (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun t => q.S a (h t) (x t) (f t) (g t)) :=
  (q.mscalar a (hh.comp measurable_fst) (hx.comp measurable_fst) (mlift hf) (mlift hg)
    measurable_snd).stronglyMeasurable.integral_prod_right'.measurable

lemma mJ (a) (hh : Measurable h) (hx : Measurable x) (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun t => q.J a (h t) (x t) (f t) (g t)) :=
  (q.mcharge a (hh.comp measurable_fst) (hx.comp measurable_fst) (mlift hf) (mlift hg)
    measurable_snd).stronglyMeasurable.integral_prod_right'.measurable

end Tune
end StableHeat.Jump
