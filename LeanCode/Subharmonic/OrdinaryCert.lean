import Subharmonic.OrdinaryData

namespace Subharmonic.Ordinary
open Subharmonic.Bernstein
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem check0 : cert0.check (residual 0 row0) = true := by decide +kernel
private theorem check1 : cert1.check (residual 1 row1) = true := by decide +kernel
private theorem check2 : cert2.check (residual 2 row2) = true := by decide +kernel
private theorem check3 : cert3.check (residual 3 row3) = true := by decide +kernel
private theorem check4 : cert4.check (residual 4 row4) = true := by decide +kernel
private theorem check5 : cert5.check (residual 5 row5) = true := by decide +kernel
private theorem check6 : cert6.check (residual 6 row6) = true := by decide +kernel
private theorem check7 : cert7.check (residual 7 row7) = true := by decide +kernel
private theorem check8 : cert8.check (residual 8 row8) = true := by decide +kernel
private theorem check9 : cert9.check (residual 9 row9) = true := by decide +kernel
private theorem check10 : cert10.check (residual 10 row10) = true := by decide +kernel
private theorem check11 : cert11.check (residual 11 row11) = true := by decide +kernel
private theorem check12 : cert12.check (residual 12 row12) = true := by decide +kernel
private theorem check13 : cert13.check (residual 13 row13) = true := by decide +kernel
private theorem check14 : cert14.check (residual 14 row14) = true := by decide +kernel
private theorem check15 : cert15.check (residual 15 row15) = true := by decide +kernel
private theorem check16 : cert16.check (residual 16 row16) = true := by decide +kernel
private theorem check17 : cert17.check (residual 17 row17) = true := by decide +kernel
private theorem check18 : cert18.check (residual 18 row18) = true := by decide +kernel
private theorem check19 : cert19.check (residual 19 row19) = true := by decide +kernel
private theorem check20 : cert20.check (residual 20 row20) = true := by decide +kernel
private theorem check21 : cert21.check (residual 21 row21) = true := by decide +kernel
private theorem check22 : cert22.check (residual 22 row22) = true := by decide +kernel
private theorem check23 : cert23.check (residual 23 row23) = true := by decide +kernel
private theorem check24 : cert24.check (residual 24 row24) = true := by decide +kernel
private theorem check25 : cert25.check (residual 25 row25) = true := by decide +kernel
private theorem check26 : cert26.check (residual 26 row26) = true := by decide +kernel
private theorem check27 : cert27.check (residual 27 row27) = true := by decide +kernel
private theorem check28 : cert28.check (residual 28 row28) = true := by decide +kernel
private theorem check29 : cert29.check (residual 29 row29) = true := by decide +kernel
private theorem check30 : cert30.check (residual 30 row30) = true := by decide +kernel
private theorem check31 : cert31.check (residual 31 row31) = true := by decide +kernel
private theorem check32 : cert32.check (residual 32 row32) = true := by decide +kernel
private theorem check33 : cert33.check (residual 33 row33) = true := by decide +kernel
private theorem check34 : cert34.check (residual 34 row34) = true := by decide +kernel
private theorem check35 : cert35.check (residual 35 row35) = true := by decide +kernel
private theorem check36 : cert36.check (residual 36 row36) = true := by decide +kernel
private theorem check37 : cert37.check (residual 37 row37) = true := by decide +kernel
private theorem check38 : cert38.check (residual 38 row38) = true := by decide +kernel
private theorem check39 : cert39.check (residual 39 row39) = true := by decide +kernel
private theorem check40 : cert40.check (residual 40 row40) = true := by decide +kernel
private theorem check41 : cert41.check (residual 41 row41) = true := by decide +kernel
private theorem check42 : cert42.check (residual 42 row42) = true := by decide +kernel
private theorem check43 : cert43.check (residual 43 row43) = true := by decide +kernel
private theorem check44 : cert44.check (residual 44 row44) = true := by decide +kernel
private theorem check45 : cert45.check (residual 45 row45) = true := by decide +kernel

theorem checked (i : Fin 46) : (cert i).check (residual i (row i)) = true := by
  fin_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45

def goodPrices (r : List ℤ) : Prop :=
  0 ≤ price r 3 ∧ 0 ≤ price r 4 ∧ 0 ≤ price r 5 ∧ 0 ≤ price r 6 ∧ 0 ≤ price r 18 ∧ 0 < gain r

instance (r : List ℤ) : Decidable (goodPrices r) := by unfold goodPrices; infer_instance

theorem prices_good (i : Fin 46) : goodPrices (row i) := by fin_cases i <;> decide +kernel

theorem residual_pos (i : Fin 46) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 3/4) :
    0 < eval (residual i (row i)) z := (cert i).sound (checked i) h0 h1

end Subharmonic.Ordinary
