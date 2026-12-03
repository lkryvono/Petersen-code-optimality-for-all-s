import RieszProof.CellCertFixedBinding

namespace Riesz10S3.CellCert
noncomputable section

def jensenWeights : List ColumnWeight :=
  [⟨0,5,3243⟩, ⟨0,6,16607⟩, ⟨0,7,8349⟩, ⟨0,8,-626⟩, ⟨1,5,5929⟩,
   ⟨1,6,6077⟩, ⟨1,7,-5374⟩, ⟨1,8,12917⟩, ⟨1,9,-1548⟩]

/-- The S2 columns use the original harmonic labeling. -/
def jensenRow : FixedRow := ⟨0, 1/5, 0, 0, 0, 0, 0, 0, 0, jensenWeights⟩

def jensenCost : Rat := jensenWeights.foldl (fun s w =>
  s + (((counts .S2).vertexCounts[w.rootClass]?.getD 0 : Nat) : Rat) *
    ((w.weight : Rat)/10^7)^2) 0

def jensenPrice (coeffs : List Int) (u t : ℝ) : ℝ :=
  let x := 3*(1+t)
  let delta := x^7-seventhMean
  let h := 1/(2*(1-t))-1/2
  let j := (54/5)*contactProduct t^2/denominator t
  let z := chebSeries u coeffs/(10^7*2^40)
  h + (1/5)*(delta/300000 + (x^6/62500-0.0106)*contactProduct t^2) -
    0.985328*(h+(-(margin .S2 : ℝ)+jensenCost)/45-2*z) -
    0.00246585*(12*h+5*j/12-(2*t+2/9)) - 0.14514336*delta/6^7

def jensenNumerator (coeffs : List Int) (u t : ℝ) : ℝ :=
  let x := 3*(1+t)
  let delta := x^7-seventhMean
  let d := denominator t
  let h := t*(23-18*t)/2
  let j := (54/5)*contactProduct t^2
  let z := chebSeries u coeffs/(10^7*2^40)
  h + (1/5)*(delta/300000 + (x^6/62500-0.0106)*contactProduct t^2)*d -
    0.985328*(h+((-(margin .S2 : ℝ)+jensenCost)/45-2*z)*d) -
    0.00246585*(12*h+5*j/12-(2*t+2/9)*d) - 0.14514336*delta/6^7*d

theorem jensenPrice_mul (coeffs : List Int) (u t : ℝ) (ht : t < 1) :
    jensenPrice coeffs u t * denominator t = jensenNumerator coeffs u t := by
  have hd : 0 < denominator t := mul_pos (sub_pos.mpr ht) (by linarith)
  have hh : (1/(2*(1-t))-1/2)*denominator t = t*(23-18*t)/2 := by
    unfold denominator
    field_simp [ne_of_gt (sub_pos.mpr ht)]
    ring
  have hj := div_mul_cancel₀ ((54/5 : ℝ)*contactProduct t^2) hd.ne'
  unfold jensenPrice jensenNumerator
  linear_combination (1-0.985328-12*0.00246585)*hh - (0.00246585*5/12)*hj

theorem jensen_bound {coeffs : List Int} {u t price scale : ℝ} (ht : t < 1)
    (hs : 0 < scale) {p : CAP.UniPos.PParams} {pp : Nat}
    (hpos : 0 < CAP.UniPos.pEvalG p pp u)
    (identity : CAP.UniPos.pEvalG p pp u =
      scale * (jensenNumerator coeffs u t - price * denominator t)) :
    price < jensenPrice coeffs u t := by
  rw [identity, ← jensenPrice_mul coeffs u t ht, ← sub_mul] at hpos
  have hd : 0 < denominator t := mul_pos (sub_pos.mpr ht) (by linarith)
  exact sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_right hpos hs.le) hd.le)

end
end Riesz10S3.CellCert
