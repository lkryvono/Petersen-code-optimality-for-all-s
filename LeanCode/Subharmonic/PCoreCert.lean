module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Section 5 of `pentagons.tex`. The three degree-eight Bernstein expansions
below certify the pairwise inequality for the entire Petersen cell. -/

@[expose] public section

namespace Subharmonic.PCore

/-- Harmonic pair potential in dot coordinates. -/
noncomputable def w (t : ℝ) : ℝ := 1 / (2 - 2 * t)

/-- The certified harmonic penalty per unordered pair. -/
noncomputable def u (t : ℝ) : ℝ :=
  (1/100) * ((t + 2/3)^2 * (t - 1/6)^2) - 1/(45*8200000)

/-- Terms of the scalar lower bound with no pole. The exact sixth
moment of a reference pair is 241/9216. -/
noncomputable def regular (t : ℝ) : ℝ :=
  1.65 * u t + 49/180 - 3.5774 * (((1+t)/2)^6 - 241/9216) -
    1.2128 * (t+1/9) - 0.3386 * ((1/3)*(4*t^2-1)+1/9)

noncomputable def cleared (t : ℝ) : ℝ :=
  (regular t - 1/2499) * (1-t)^2 + 4.10 * (t/2) * (1-t) - 1/4

private theorem left (t : ℝ) (hl : 0 ≤ t - (-39 / 50)) (hr : 0 ≤ (-21 / 200) - t) :
    0 ≤ cleared t := by
  let l := t - (-39 / 50)
  let r := (-21 / 200) - t
  have ident : cleared t =
      (640733772826684897707904 / 63583259498232668701171875) * l^0 * r^8 +
      (149536784922670090233696512 / 63583259498232668701171875) * l^1 * r^7 +
      (615354614946470565585273472 / 63583259498232668701171875) * l^2 * r^6 +
      (984603879231857362950492704 / 63583259498232668701171875) * l^3 * r^5 +
      (155454255627333673234387841 / 12716651899646533740234375) * l^4 * r^4 +
      (331931392052714142210976424 / 63583259498232668701171875) * l^5 * r^3 +
      (630387711955417575955442411 / 508666075985861349609375000) * l^6 * r^2 +
      (4780658149078514057164883 / 29921533881521255859375000) * l^7 * r^1 +
      (18424724039539950350586499 / 1914978168417360375000000000) * l^8 * r^0 := by
    simp only [cleared, regular, u, l, r]
    ring
  rw [ident]
  positivity

private theorem middle (t : ℝ) (hl : 0 ≤ t - (-21 / 200)) (hr : 0 ≤ (93 / 400) - t) :
    0 ≤ cleared t := by
  let l := t - (-21 / 200)
  let r := (93 / 400) - t
  have ident : cleared t =
      (18424724039539950350586499 / 7480383470380313964843750) * l^0 * r^8 +
      (34057813851983477188880866 / 3740191735190156982421875) * l^1 * r^7 +
      (2511963490097495746239407309 / 127166518996465337402343750) * l^2 * r^6 +
      (5848822705334160987149484703 / 127166518996465337402343750) * l^3 * r^5 +
      (15595730235062824883314290101 / 203466430394344539843750000) * l^4 * r^4 +
      (34836979854557767390922291767 / 508666075985861349609375000) * l^5 * r^3 +
      (62922241092984684312803583389 / 2034664303943445398437500000) * l^6 * r^2 +
      (14207793654410505347121526009 / 2034664303943445398437500000) * l^7 * r^1 +
      (23489783892399071044981187603 / 32554628863095126375000000000) * l^8 * r^0 := by
    simp only [cleared, regular, u, l, r]
    ring
  rw [ident]
  positivity

private theorem right (t : ℝ) (hl : 0 ≤ t - (93 / 400)) (hr : 0 ≤ (57 / 100) - t) :
    0 ≤ cleared t := by
  let l := t - (93 / 400)
  let r := (57 / 100) - t
  have ident : cleared t =
      (23489783892399071044981187603 / 32554628863095126375000000000) * l^0 * r^8 +
      (4640995118994282848929830797 / 1017332151971722699218750000) * l^1 * r^7 +
      (7110404294507776691992633121 / 508666075985861349609375000) * l^2 * r^6 +
      (2499320491071146321600590679 / 63583259498232668701171875) * l^3 * r^5 +
      (1274470143627450549494513021 / 12716651899646533740234375) * l^4 * r^4 +
      (10069075098337471406924892464 / 63583259498232668701171875) * l^5 * r^3 +
      (11585476218939808237036576 / 91224188663174560546875) * l^6 * r^2 +
      (2543414898716054488373426432 / 63583259498232668701171875) * l^7 * r^1 +
      (16211913836936509932851584 / 63583259498232668701171875) * l^8 * r^0 := by
    simp only [cleared, regular, u, l, r]
    ring
  rw [ident]
  positivity

/-- The section 5 pair inequality. The stronger rational cutoff leaves
a strict surplus after summing over the 45 pairs. -/
theorem pair_bound (t : ℝ) (hl : -39/50 ≤ t) (hr : t ≤ 57/100) :
    1/2499 ≤ 4.10 * (w t - 1/2) + regular t - (w t)^2 := by
  have hp : 0 ≤ cleared t := by
    by_cases h : t ≤ -21/200
    · exact left t (by linarith) (by linarith)
    · by_cases h' : t ≤ 93/400
      · exact middle t (by linarith) (by linarith)
      · exact right t (by linarith) (by linarith)
  have hd : (1-t)^2 > 0 := sq_pos_of_pos (by linarith)
  have ident : (4.10 * (w t - 1/2) + regular t - (w t)^2 - 1/2499) * (1-t)^2 = cleared t := by
    unfold w cleared
    rw [show 2-2*t = 2*(1-t) by ring]
    field_simp [show 1-t ≠ 0 by linarith]
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (ident.symm ▸ hp) hd)

end Subharmonic.PCore
