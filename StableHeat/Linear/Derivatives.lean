import StableHeat.Linear.Maximum
import StableHeat.Heat.Amplitude

/-! Classical derivatives of parabolically rescaled profiles. -/
noncomputable section
namespace StableHeat.Heat.ClassicalHeat
open Real Set Filter Topology
variable {s t : ℝ} {u v : SpaceTime} {b db f df ddf : ℝ → ℝ}

def add (h : ClassicalHeat s u) (k : ClassicalHeat s v) :
    ClassicalHeat s (fun t x => u t x + v t x) where
  X t x := h.X t x + k.X t x
  XX t x := h.XX t x + k.XX t x
  T t x := h.T t x + k.T t x
  cont := h.cont.add k.cont
  dx r hr x := (h.dx r hr x).add (k.dx r hr x)
  dxx r hr x := (h.dxx r hr x).add (k.dxx r hr x)
  dt r hr x := (h.dt r hr x).add (k.dt r hr x)

lemma residual_add (h : ClassicalHeat s u) (k : ClassicalHeat s v) (r x : ℝ) :
    (h.add k).residual r x = h.residual r x + k.residual r x := by
  simp only [residual,add]
  ring

lemma divSqrtTime (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s : ℝ => x / √s) (-(1/(2*t)) * (x/√t)) t := by
  have e : HasDerivAt (fun s : ℝ => √s) (1/(2*√t)) t := by
    simpa using hasDerivAt_sqrt ht.ne'
  apply ((hasDerivAt_const t x).div e (sqrt_pos_of_pos ht).ne').congr_deriv
  field_simp
  rw [sq_sqrt ht.le]
  ring

def profile (hb : Amplitude b db) (hf : ∀ x, HasDerivAt f (df x) x)
    (hg : ∀ x, HasDerivAt df (ddf x) x) :
    ClassicalHeat 1 (fun r x => b r * f (x/√r)) where
  X r x := b r * (df (x/√r) * (1/√r))
  XX r x := b r * ddf (x/√r) / r
  T r x := db r * f (x/√r) + b r * (df (x/√r) * (-(1/(2*r)) * (x/√r)))
  cont := by
    intro z hz
    have hp := zero_lt_one.trans_le (show 1 ≤ z.1 from hz.1)
    have e : ContinuousAt (fun z : ℝ × ℝ => z.2/√z.1) z :=
      continuousAt_snd.div continuousAt_fst.sqrt (sqrt_pos_of_pos hp).ne'
    exact (((hb.cont_b hp).comp continuousAt_fst).mul
      ((hf _).continuousAt.comp e)).continuousWithinAt
  dx r _ x := ((hf _).comp x ((hasDerivAt_id' x).div_const (√r))).const_mul _
  dxx r hr x := by
    have hp := zero_lt_one.trans hr
    apply ((((hg _).comp x ((hasDerivAt_id' x).div_const (√r))).mul_const (1/√r)).const_mul
      (b r)).congr_deriv
    field_simp
    rw [sq_sqrt hp.le]
    ring
  dt r hr x := (hb.diff _ (zero_lt_one.trans hr)).mul
    ((hf _).comp _ (divSqrtTime (zero_lt_one.trans hr) x))

lemma profile_residual (hb : Amplitude b db) (hf : ∀ x, HasDerivAt f (df x) x)
    (hg : ∀ x, HasDerivAt df (ddf x) x) (r x : ℝ) :
    (profile hb hf hg).residual r x =
      db r * f (x/√r) - b r / (2*r) * ((x/√r) * df (x/√r) + ddf (x/√r)) := by
  simp only [profile,residual]
  ring

end StableHeat.Heat.ClassicalHeat
