import Subharmonic.OrdinaryPolynomial
import Mathlib.Data.Nat.Choose.Basic

/-! Exact degree-elevation identities for adjacent Bernstein control rows. -/
namespace Subharmonic.Control

def entry (n i : ℕ) : ℚ := Nat.fast_choose 45 i * Ordinary.control i (n+2)

def prev (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | i+1 => f i

def lift (a b : ℚ) (f : ℕ → ℚ) (i : ℕ) := a * f i + b * prev f i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows_checked (n : Fin 45) (i : Fin 47) :
    lift (n.val+3) (n.val+3) (entry (n+1)) i =
    lift (n.val+1) (n.val+3) (entry n) i := by
  revert i n
  decide +kernel

end Subharmonic.Control
