import RieszProof.MatchingCertPolynomial
import Certificates.CellEP2P2P2P2P2.Cert

/-! The Section 8 numerator before expansion. The Chebyshev tables, resolvent
shares and block columns below use the original harmonic certificate. -/

noncomputable section
namespace Riesz10S3.MatchingCert
open N10Cert.EP2P2P2P2P2 (cert)

inductive Formula
  | lit (q : ℚ)
  | var (i : Fin 3)
  | add (a b : Formula)
  | neg (a : Formula)
  | mul (a b : Formula)

namespace Formula

instance (n : Nat) : OfNat Formula n := ⟨lit n⟩
instance : Add Formula := ⟨add⟩
instance : Mul Formula := ⟨mul⟩
instance : Neg Formula := ⟨neg⟩
instance : Sub Formula := ⟨fun a b => a + -b⟩

def power (t : Formula) : Nat → Formula
  | 0 => 1
  | n + 1 => t * power t n

def eval (A : Arithmetic α) (vars : Fin 3 → α) : Formula → α
  | lit q => A.rat q
  | var i => vars i
  | add a b => A.add (eval A vars a) (eval A vars b)
  | neg a => A.neg (eval A vars a)
  | mul a b => A.mul (eval A vars a) (eval A vars b)

noncomputable def value (x : Fin 3 → ℝ) : Formula → ℝ
  | lit q => q
  | var i => x i
  | add a b => value x a + value x b
  | neg a => -value x a
  | mul a b => value x a * value x b

theorem eval_value {A : Arithmetic α} {f : α → ℝ} (h : Realizes A f) (x : Fin 3 → α) :
    ∀ p, f (eval A x p) = value (f ∘ x) p
  | lit q => h.rat q
  | var _ => rfl
  | add a b => (h.add _ _).trans (congrArg₂ (· + ·) (eval_value h x a) (eval_value h x b))
  | neg a => (h.neg _).trans (congrArg Neg.neg (eval_value h x a))
  | mul a b => (h.mul _ _).trans (congrArg₂ (· * ·) (eval_value h x a) (eval_value h x b))

/- Chebyshev and pole-free Legendre recurrences in the original coordinates. -/
def chebyshev (t : Formula) : Nat → Formula
  | 0 => 1
  | 1 => t
  | k + 2 => 2 * t * chebyshev t (k + 1) - chebyshev t k

def kernel (a b c : Formula) : Nat → Formula
  | 0 => 1
  | 1 => c - a * b
  | k + 2 =>
    let i : ℚ := k + 1
    lit ((2*i+1)/(i+1)) * (c-a*b) * kernel a b c (k+1) -
      lit (i/(i+1)) * (1-a*a) * (1-b*b) * kernel a b c k

def series (typ start : Nat) (t : Formula) (coeffs : List Int) : Formula :=
  let (lo, width) := cert.iv typ
  let x := lit (2 * cert.q0 / (width : ℚ)) * t + lit ((-2 * (lo : ℚ) - width) / width)
  (coeffs.zipIdx.map fun (c, i) => lit ((c : ℚ) / 2^40) * chebyshev x (start + i)).foldl (· + ·) 0

def eta : ℚ := 92624412 / 10^8
def mu : ℚ := 1573927 / 10^8
def beta : ℚ := 849950 / 10^8
def theta : ℚ := 88 / 100
def margin : ℚ := 62214615 / 137438953472

def lines : List (List Int) :=
  [[-364208,-296684,365259,856],[34,1372165,-771776,-688177],
   [19,198160,-1512038],[14,-22,-924823]]

/-- The margin term and the original marked slack and completed squares,
with the pole contribution eta*w(z)/8 deferred to `edgeNumerator`. -/
def common (z u v : Formula) : Formula :=
  let sl := series 1 1 u (cert.share 1 1) + series 1 1 v (cert.share 1 1) -
    lit (1621056903029 / 2^40)
  let init := lit (eta * margin / 40) + lit eta * sl
  ((cert.blocks[0]?.getD []).zipIdx).foldl (fun total (block, k) =>
    block.zipIdx.foldl (fun acc (col, i) =>
      let Bz := series 0 0 z (col[0]?.getD [])
      let Bu := series 1 0 u (col[1]?.getD [])
      let Bv := series 1 0 v (col[1]?.getD [])
      let Zk := power (1-z*z) k
      let Kzu := kernel z u v k
      let Kzv := kernel z v u k
      let Kuv := kernel u v z k
      let a : ℚ := (((lines[k]?.getD [])[i]?.getD 0 : ℤ) : ℚ) / 10^8
      let original := lit (1/4) * Zk * Bz * Bz + 2 * Kzu * Bz * Bu +
        2 * Kzv * Bz * Bv + 2 * Kuv * Bu * Bv
      let adjusted := lit a * (lit (1/4) * Zk * Bz + Kzu * Bu + Kzv * Bv) -
        lit (a*a/(16*eta)) * Zk
      acc + adjusted - lit eta * original) total) init

def denom (t : Formula) : Formula := (1-t) * (23-18*t)

/-- The polynomial part of q(t). -/
def potential (t : Formula) : Formula :=
  let x := 3 + 3*t
  let g := (t + lit (2/3)) * (t - lit (1/6))
  let m7 : ℚ := (15 + 30 * (7/2 : ℚ)^7) / 45
  lit (theta/300000-beta/5000) * (power x 7 - lit m7) +
    lit theta * g * g * (lit (1/62500) * power x 6 - lit (106/10000)) +
    lit mu * (2*t + lit (2/9))

def edgeNumerator (t : Formula) (marked : Bool) : Formula :=
  let g := (t + lit (2/3)) * (t - lit (1/6))
  let h := (23-18*t) * lit (1/2) * t
  let j := lit (54/5) * g * g
  denom t * potential t + lit (1-eta-12*mu) * h - lit (5*mu/12) * j +
    (if marked then lit (eta/2)*(23-18*t) else 0)

def sectionEightNumerator : Formula :=
  let z := var 0
  let u := var 1
  let v := var 2
  denom z * denom u * denom v * common z u v +
    lit (1/8)*edgeNumerator z true*denom u*denom v +
    lit (1/2)*edgeNumerator u false*denom z*denom v +
    lit (1/2)*edgeNumerator v false*denom z*denom u

end Formula
end Riesz10S3.MatchingCert
