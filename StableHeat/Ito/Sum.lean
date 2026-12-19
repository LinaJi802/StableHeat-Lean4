import StableHeat.Ito.Valid

/-! Linear combinations of test families. The same parameters enter
the finite measure pairings and the common jump. -/
noncomputable section
namespace StableHeat.SPDE.Ito
open Real Set Filter Topology MeasureTheory Heat Dynkin
open Jet (Vec dot)
variable {ι Ω : Type*} [Fintype ι] {l : Vec ι} {f g d e : ι → Surface}
  {u v : Density Ω} {X Y : Path Ω}

def combo (l : Vec ι) (f : ι → Surface) : Surface := fun r y => ∑ i, l i * f i r y
lemma combo_nn (h : Family f d) (hl : 0 ≤ l) (r y) : 0 ≤ combo l f r y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hl i) (h.nn i _ _)

lemma combo_eval (l : Vec ι) (hf : ∀ i, Field (f i)) (r) (μ : State) :
    eval μ (combo l f r) = ∑ i, l i * eval μ (f i r) := by
  unfold combo eval
  rw [integral_finsetSum Finset.univ (fun i _ => ((hf i).bb r).integrable.const_mul (l i))]
  simp only [integral_const_mul]

lemma combo_pair (l : Vec ι) (hf : ∀ i, Field (f i)) (r) {b} (hb : Slice b) :
    pair b (combo l f r) = ∑ i, l i * pair b (f i r) := by
  have hi (i) : Integrable (fun y => b y * (l i * f i r y)) :=
    hb.integral (((hf i).bb r).scale _)
  simp only [pair,combo,Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  simp only [mul_left_comm (b _) (l _),integral_const_mul]

lemma dot_endpoint (l : Vec ι) (hf : ∀ i, Field (f i)) (hg : ∀ i, Field (g i))
    (X Y : Path Ω) (r ω) :
    dot l (endpoint f g X Y r ω) =
      eval (X r ω) (combo l f r) + eval (Y r ω) (combo l g r) := by
  rw [combo_eval _ hf,combo_eval _ hg]
  simp only [dot,endpoint,mul_add,Finset.sum_add_distrib]

lemma dot_values (l : Vec ι) (hf : ∀ i, Field (f i)) (hg : ∀ i, Field (g i))
    (r) {b c} (hb : Slice b) (hc : Slice c) :
    dot l (values f g r b c) =
      pair b (combo l f r) + pair c (combo l g r) := by
  rw [combo_pair _ hf _ hb,combo_pair _ hg _ hc]
  simp only [dot,values,mul_add,Finset.sum_add_distrib]

lemma dot_inc (l : Vec ι) (a) (f g : ι → Surface) (r b c y z) :
    dot l (increments a f g r b c y z) = amp a (combo l f r) (combo l g r) b c y * z := by
  simp only [dot,increments,combo,amp,← mul_assoc,Finset.sum_mul,mul_add,add_mul,
    Finset.sum_add_distrib]

lemma dot_meas (l : Vec ι) : Measurable (dot l) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

lemma dot_endpoint_obs (l : Vec ι) (hf : ∀ i, Field (f i)) (hg : ∀ i, Field (g i))
    (X Y : Path Ω) (r ω) :
    (Jet.expon l).val (endpoint f g X Y r ω) = obs (combo l f r) (combo l g r) (X r ω) (Y r ω) := by
  simp only [Jet.expon,obs,dot_endpoint l hf hg]

lemma exponential_marks (hl : 0 ≤ l) {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Family f d) (hg : Family g e) (r) {b c} (hb : Slice b) (hc : Slice c)
    (hi : Integrable (fun p : ℝ × ℝ => (Jet.expon l).rem (values f g r b c)
      (increments a f g r b c p.1 p.2)) (volume.prod (nu a))) :
    (Jet.expon l).dir (values f g r b c) (values d e r b c) +
    (∫ p : ℝ × ℝ, (Jet.expon l).rem (values f g r b c)
      (increments a f g r b c p.1 p.2) ∂volume.prod (nu a)) =
      force a (combo l f r) (combo l g r) (combo l d r) (combo l e r) b c := by
  rw [integral_prod _ hi]
  simp only [Jet.expon_rem,dot_inc,dot_values l hf.base hg.base r hb hc,integral_const_mul]
  have he (y) :
      (∫ z, Poisson.κ (amp a (combo l f r) (combo l g r) b c y * z) ∂nu a) =
        amp a (combo l f r) (combo l g r) b c y ^ a :=
    Levy.laplace ha (add_nonneg
      (mul_nonneg (combo_nn hf hl _ _) (root_nonneg _ (hb.nn _)))
      (mul_nonneg (combo_nn hg hl _ _) (root_nonneg _ (hc.nn _))))
  simp only [he,Jet.expon,dot_values l hf.base hg.base r hb hc,dot_values l hf.term hg.term r hb hc,
    force,Dynkin.weight,rate,Dynkin.energy]
  ring

end StableHeat.SPDE.Ito
