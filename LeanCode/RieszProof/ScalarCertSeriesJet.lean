import RieszProof.ScalarCertSeries
namespace Riesz10S3.ScalarSeries
open Hermite
noncomputable section

def arg (t : ℝ) := (5*t+7)/12
def step (n : ℕ) (y a t : ℝ) := a*rem n y (arg t)

private theorem step_deriv (n : ℕ) (y a : ℝ) :
    Derivative (step (n+1) y a) (step n (y+1) (a*y*(5/12))) := by
  intro t ht
  have harg : HasDerivAt arg (5/12) t := by
    unfold arg
    convert! (((hasDerivAt_id t).const_mul 5).add_const 7).div_const 12 using 1 <;> norm_num
  have h := ((rem_deriv n y (arg t) (by unfold arg; linarith)).comp t harg).const_mul a
  convert! h using 1
  unfold step
  ring

def residualJet (n : ℕ) (y : ℝ) : Jet :=
  let y₁ := y+1
  let y₂ := y₁+1
  let y₃ := y₂+1
  let a₁ := 1*y*(5/12)
  let a₂ := a₁*y₁*(5/12)
  let a₃ := a₂*y₂*(5/12)
  ⟨step (n+4) y 1, step (n+3) y₁ a₁, step (n+2) y₂ a₂, step (n+1) y₃ a₃,
   step n (y₃+1) (a₃*y₃*(5/12)), step_deriv (n+3) _ _, step_deriv (n+2) _ _,
   step_deriv (n+1) _ _, step_deriv n _ _⟩

theorem residual_error (n : ℕ) {y t : ℝ} (hy : 0 ≤ y) (ht : -7/5 ≤ t) (hu : t < 1) :
    0 ≤ error (residualJet n y) t := by
  refine error_nonneg_on (by norm_num : -(7:ℝ)/5 ≤ -1) _ (fun z hz hz' => ?_) ht hu
  dsimp only [residualJet,step]
  apply mul_nonneg (by positivity)
  exact rem_nonneg n (by linarith) (by unfold arg; linarith) (by unfold arg; linarith)

/-- Error in the four scalar contact data; linear in every function and its derivative. -/
def errorOp (t f a b da db : ℝ) :=
  f - (b + db*t + (da-db+3*(a-b+db))*t^2 + (da-db+2*(a-b+db))*t^3)

theorem error_eq_op (f : Jet) (t : ℝ) :
    error f t = errorOp t (f.val t) (f.val (-1)) (f.val 0) (f.d₁ (-1)) (f.d₁ 0) := by
  rw [Hermite.error_eq]
  unfold errorOp
  ring

end
end Riesz10S3.ScalarSeries
