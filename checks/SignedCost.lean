import checks.AffineClaims

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}

lemma scale₁ (k d : ℝ) : d + (k-1)*d = k*d := by ring

lemma Claim.scale (h : Claim Q N W s t F J c) (k : ℝ) :
    Claim Q N W s t (fun w l r => k * F w l r) (fun q => k * J q) (k*c) := by
  simpa only [scale₁] using h.affine h (k-1)

lemma bill_add (hw : Weight ℱ Q s W)
    (hg : Integrable G (roll Q a u v)) (hh : Integrable H (roll Q a u v)) :
    bill Q a u v W (fun q => G q + H q) =
      bill Q a u v W G + bill Q a u v W H := by
  unfold bill
  simp_rw [mul_add]
  exact integral_add (hw.lift hg) (hw.lift hh)

lemma bill_sub (hw : Weight ℱ Q s W)
    (hg : Integrable G (roll Q a u v)) (hh : Integrable H (roll Q a u v)) :
    bill Q a u v W (fun q => G q - H q) =
      bill Q a u v W G - bill Q a u v W H := by
  unfold bill
  simp_rw [mul_sub]
  exact integral_sub (hw.lift hg) (hw.lift hh)

lemma bill_scale (Q : Measure Ω) (a u v : ℝ) (W : Ω → ℝ) (G : Fee Ω) (k : ℝ) :
    bill Q a u v W (fun q => k * G q) = k * bill Q a u v W G := by
  unfold bill
  simp_rw [show ∀ q : Ω × Mark, W q.1 * (k * G q) = k * (W q.1 * G q) from
    fun q => mul_left_comm _ _ _]
  exact integral_const_mul k _

omit m in
lemma impulse_scale (ρ : Ω × Mark → ℝ≥0∞) (J : Fee Ω) (k : ℝ) :
    impulse ρ (fun q => k * J q) = (fun q => k * impulse ρ J q) :=
  funext fun _ => mul_left_comm _ _ _

omit m in
lemma impulse_add (ρ : Ω × Mark → ℝ≥0∞) (J J' : Fee Ω) :
    impulse ρ (fun q => J q + J' q) = (fun q => impulse ρ J q + impulse ρ J' q) :=
  funext fun _ => mul_add _ _ _

omit m in
lemma impulse_sub (ρ : Ω × Mark → ℝ≥0∞) (J J' : Fee Ω) :
    impulse ρ (fun q => J q - J' q) = (fun q => impulse ρ J q - impulse ρ J' q) :=
  funext fun _ => mul_sub _ _ _

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Claim.scale
#print axioms StableHeat.Growth.Sampling.Quadratic.bill_add
#print axioms StableHeat.Growth.Sampling.Quadratic.bill_sub
#print axioms StableHeat.Growth.Sampling.Quadratic.bill_scale

