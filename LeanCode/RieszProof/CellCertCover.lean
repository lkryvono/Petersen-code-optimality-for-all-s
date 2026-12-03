import RieszProof.CellCertBindings
import RieszProof.MiddleCover
import Certificates.Theorem.Harmonic10

namespace Riesz10S3.CellCert

open S3N10 Finset

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def denominatorFor : Cell → Nat
  | .EC10 => 100
  | .EC4 => 100
  | .EC4C4 => 100
  | .EC4C4P2 => 100
  | .EC4P2 => 100
  | .EC4P2P2 => 100
  | .EC4P2P2P2 => 100
  | .EC4P3 => 100
  | .EC4P3P2 => 100
  | .EC4P3P3 => 100
  | .EC4P4 => 100
  | .EC4P4P2 => 100
  | .EC4P5 => 100
  | .EC4P6 => 100
  | .EC5 => 100
  | .EC5C4 => 100
  | .EC5P2 => 100
  | .EC5P2P2 => 100
  | .EC5P3 => 100
  | .EC5P3P2 => 100
  | .EC5P4 => 100
  | .EC5P5 => 100
  | .EC6 => 100
  | .EC6C4 => 100
  | .EC6P2 => 100
  | .EC6P2P2 => 100
  | .EC6P3 => 100
  | .EC6P4 => 100
  | .EC7 => 100
  | .EC7P2 => 100
  | .EC7P3 => 100
  | .EC8 => 100
  | .EC8P2 => 100
  | .EC9 => 100
  | .EP10 => 100
  | .EP2 => 100
  | .EP2P2 => 100
  | .EP2P2P2 => 100
  | .EP2P2P2P2 => 100
  | .EP2P2P2P2P2 => 100
  | .EP3 => 100
  | .EP3P2 => 100
  | .EP3P2P2 => 100
  | .EP3P2P2P2 => 100
  | .EP3P3 => 100
  | .EP3P3P2 => 100
  | .EP3P3P2P2 => 100
  | .EP3P3P3 => 100
  | .EP4 => 100
  | .EP4P2 => 100
  | .EP4P2P2 => 100
  | .EP4P2P2P2 => 100
  | .EP4P3 => 100
  | .EP4P3P2 => 100
  | .EP4P3P3 => 100
  | .EP4P4 => 100
  | .EP4P4P2 => 100
  | .EP5 => 100
  | .EP5P2 => 100
  | .EP5P2P2 => 100
  | .EP5P3 => 100
  | .EP5P3P2 => 100
  | .EP5P4 => 100
  | .EP5P5 => 100
  | .EP6 => 100
  | .EP6P2 => 100
  | .EP6P2P2 => 100
  | .EP6P3 => 100
  | .EP6P4 => 100
  | .EP7 => 100
  | .EP7P2 => 100
  | .EP7P3 => 100
  | .EP8 => 100
  | .EP8P2 => 100
  | .EP9 => 100
  | .K13 => 100
  | .P => 100
  | .Q => 100
  | .S0 => 1000
  | .S1 => 500
  | .S2 => 100
  | .X => 100

def intervalsFor : Cell → Nat → Nat → Int × Int
  | .EC10 => (ivE 0x40680500a0140280500a01602)
  | .EC4 => (ivE 0x140a0140a)
  | .EC4C4 => (ivE 0x140a0140a00140a0140a)
  | .EC4C4P2 => (ivE 0x40200140a0140a00140a0140a)
  | .EC4P2 => (ivE 0x40200140a0140a)
  | .EC4P2P2 => (ivE 0x10080040200140a0140a)
  | .EC4P2P2P2 => (ivE 0x4020010080040200140a0140a)
  | .EC4P3 => (ivE 0x20140200140a0140a)
  | .EC4P3P2 => (ivE 0x8040020140200140a0140a)
  | .EC4P3P3 => (ivE 0x4028040020140200140a0140a)
  | .EC4P4 => (ivE 0x100a0140200140a0140a)
  | .EC4P4P2 => (ivE 0x40200100a0140200140a0140a)
  | .EC4P5 => (ivE 0x80500a0140200140a0140a)
  | .EC4P6 => (ivE 0x40280500a0140200140a0140a)
  | .EC5 => (ivE 0x90500a01412)
  | .EC5C4 => (ivE 0xa0500a0500090500a01412)
  | .EC5P2 => (ivE 0x20100090500a01412)
  | .EC5P2P2 => (ivE 0x8040020100090500a01412)
  | .EC5P3 => (ivE 0x100a0100090500a01412)
  | .EC5P3P2 => (ivE 0x40200100a0100090500a01412)
  | .EC5P4 => (ivE 0x80500a0100090500a01412)
  | .EC5P5 => (ivE 0x40280500a0100090500a01412)
  | .EC6 => (ivE 0x44280500a01422)
  | .EC6C4 => (ivE 0x5028050280044280500a01422)
  | .EC6P2 => (ivE 0x10080044280500a01422)
  | .EC6P2P2 => (ivE 0x4020010080044280500a01422)
  | .EC6P3 => (ivE 0x8050080044280500a01422)
  | .EC6P4 => (ivE 0x4028050080044280500a01422)
  | .EC7 => (ivE 0x21140280500a01442)
  | .EC7P2 => (ivE 0x8040021140280500a01442)
  | .EC7P3 => (ivE 0x4028040021140280500a01442)
  | .EC8 => (ivE 0x104a0140280500a01482)
  | .EC8P2 => (ivE 0x40200104a0140280500a01482)
  | .EC9 => (ivE 0x81500a0140280500a01502)
  | .EP10 => (ivE 0x40280500a0140280500a01402)
  | .EP2 => (ivE 0x402)
  | .EP2P2 => (ivE 0x100800402)
  | .EP2P2P2 => (ivE 0x40200100800402)
  | .EP2P2P2P2 => (ivE 0x10080040200100800402)
  | .EP2P2P2P2P2 => (ivE 0x4020010080040200100800402)
  | .EP3 => (ivE 0x201402)
  | .EP3P2 => (ivE 0x80400201402)
  | .EP3P2P2 => (ivE 0x20100080400201402)
  | .EP3P2P2P2 => (ivE 0x8040020100080400201402)
  | .EP3P3 => (ivE 0x40280400201402)
  | .EP3P3P2 => (ivE 0x10080040280400201402)
  | .EP3P3P2P2 => (ivE 0x4020010080040280400201402)
  | .EP3P3P3 => (ivE 0x8050080040280400201402)
  | .EP4 => (ivE 0x100a01402)
  | .EP4P2 => (ivE 0x40200100a01402)
  | .EP4P2P2 => (ivE 0x10080040200100a01402)
  | .EP4P2P2P2 => (ivE 0x4020010080040200100a01402)
  | .EP4P3 => (ivE 0x20140200100a01402)
  | .EP4P3P2 => (ivE 0x8040020140200100a01402)
  | .EP4P3P3 => (ivE 0x4028040020140200100a01402)
  | .EP4P4 => (ivE 0x100a0140200100a01402)
  | .EP4P4P2 => (ivE 0x40200100a0140200100a01402)
  | .EP5 => (ivE 0x80500a01402)
  | .EP5P2 => (ivE 0x20100080500a01402)
  | .EP5P2P2 => (ivE 0x8040020100080500a01402)
  | .EP5P3 => (ivE 0x100a0100080500a01402)
  | .EP5P3P2 => (ivE 0x40200100a0100080500a01402)
  | .EP5P4 => (ivE 0x80500a0100080500a01402)
  | .EP5P5 => (ivE 0x40280500a0100080500a01402)
  | .EP6 => (ivE 0x40280500a01402)
  | .EP6P2 => (ivE 0x10080040280500a01402)
  | .EP6P2P2 => (ivE 0x4020010080040280500a01402)
  | .EP6P3 => (ivE 0x8050080040280500a01402)
  | .EP6P4 => (ivE 0x4028050080040280500a01402)
  | .EP7 => (ivE 0x20140280500a01402)
  | .EP7P2 => (ivE 0x8040020140280500a01402)
  | .EP7P3 => (ivE 0x4028040020140280500a01402)
  | .EP8 => (ivE 0x100a0140280500a01402)
  | .EP8P2 => (ivE 0x40200100a0140280500a01402)
  | .EP9 => (ivE 0x80500a0140280500a01402)
  | .K13 => ivK
  | .P => ivP
  | .Q => ivQ
  | .S0 => (ivS (-1000, -950) (-799, 570) (-1000, 570))
  | .S1 => (ivS (-475, -450) (-436, 285) (-475, 285))
  | .S2 => (ivS (-90, -86) (-90, 57) (-90, 57))
  | .X => ivX

theorem interval_fits (c : Cell) : fitsIv c.cert c.lab (denominatorFor c) (intervalsFor c) = true := by
  cases c <;> decide +kernel

theorem registered_bound (c : Cell) : CellBound c.cert c.lab := by
  cases c with
  | EC10 => exact N10Cert.EC10.bound
  | EC4 => exact N10Cert.EC4.bound
  | EC4C4 => exact N10Cert.EC4C4.bound
  | EC4C4P2 => exact N10Cert.EC4C4P2.bound
  | EC4P2 => exact N10Cert.EC4P2.bound
  | EC4P2P2 => exact N10Cert.EC4P2P2.bound
  | EC4P2P2P2 => exact N10Cert.EC4P2P2P2.bound
  | EC4P3 => exact N10Cert.EC4P3.bound
  | EC4P3P2 => exact N10Cert.EC4P3P2.bound
  | EC4P3P3 => exact N10Cert.EC4P3P3.bound
  | EC4P4 => exact N10Cert.EC4P4.bound
  | EC4P4P2 => exact N10Cert.EC4P4P2.bound
  | EC4P5 => exact N10Cert.EC4P5.bound
  | EC4P6 => exact N10Cert.EC4P6.bound
  | EC5 => exact N10Cert.EC5.bound
  | EC5C4 => exact N10Cert.EC5C4.bound
  | EC5P2 => exact N10Cert.EC5P2.bound
  | EC5P2P2 => exact N10Cert.EC5P2P2.bound
  | EC5P3 => exact N10Cert.EC5P3.bound
  | EC5P3P2 => exact N10Cert.EC5P3P2.bound
  | EC5P4 => exact N10Cert.EC5P4.bound
  | EC5P5 => exact N10Cert.EC5P5.bound
  | EC6 => exact N10Cert.EC6.bound
  | EC6C4 => exact N10Cert.EC6C4.bound
  | EC6P2 => exact N10Cert.EC6P2.bound
  | EC6P2P2 => exact N10Cert.EC6P2P2.bound
  | EC6P3 => exact N10Cert.EC6P3.bound
  | EC6P4 => exact N10Cert.EC6P4.bound
  | EC7 => exact N10Cert.EC7.bound
  | EC7P2 => exact N10Cert.EC7P2.bound
  | EC7P3 => exact N10Cert.EC7P3.bound
  | EC8 => exact N10Cert.EC8.bound
  | EC8P2 => exact N10Cert.EC8P2.bound
  | EC9 => exact N10Cert.EC9.bound
  | EP10 => exact N10Cert.EP10.bound
  | EP2 => exact N10Cert.EP2.bound
  | EP2P2 => exact N10Cert.EP2P2.bound
  | EP2P2P2 => exact N10Cert.EP2P2P2.bound
  | EP2P2P2P2 => exact N10Cert.EP2P2P2P2.bound
  | EP2P2P2P2P2 => exact N10Cert.EP2P2P2P2P2.bound
  | EP3 => exact N10Cert.EP3.bound
  | EP3P2 => exact N10Cert.EP3P2.bound
  | EP3P2P2 => exact N10Cert.EP3P2P2.bound
  | EP3P2P2P2 => exact N10Cert.EP3P2P2P2.bound
  | EP3P3 => exact N10Cert.EP3P3.bound
  | EP3P3P2 => exact N10Cert.EP3P3P2.bound
  | EP3P3P2P2 => exact N10Cert.EP3P3P2P2.bound
  | EP3P3P3 => exact N10Cert.EP3P3P3.bound
  | EP4 => exact N10Cert.EP4.bound
  | EP4P2 => exact N10Cert.EP4P2.bound
  | EP4P2P2 => exact N10Cert.EP4P2P2.bound
  | EP4P2P2P2 => exact N10Cert.EP4P2P2P2.bound
  | EP4P3 => exact N10Cert.EP4P3.bound
  | EP4P3P2 => exact N10Cert.EP4P3P2.bound
  | EP4P3P3 => exact N10Cert.EP4P3P3.bound
  | EP4P4 => exact N10Cert.EP4P4.bound
  | EP4P4P2 => exact N10Cert.EP4P4P2.bound
  | EP5 => exact N10Cert.EP5.bound
  | EP5P2 => exact N10Cert.EP5P2.bound
  | EP5P2P2 => exact N10Cert.EP5P2P2.bound
  | EP5P3 => exact N10Cert.EP5P3.bound
  | EP5P3P2 => exact N10Cert.EP5P3P2.bound
  | EP5P4 => exact N10Cert.EP5P4.bound
  | EP5P5 => exact N10Cert.EP5P5.bound
  | EP6 => exact N10Cert.EP6.bound
  | EP6P2 => exact N10Cert.EP6P2.bound
  | EP6P2P2 => exact N10Cert.EP6P2P2.bound
  | EP6P3 => exact N10Cert.EP6P3.bound
  | EP6P4 => exact N10Cert.EP6P4.bound
  | EP7 => exact N10Cert.EP7.bound
  | EP7P2 => exact N10Cert.EP7P2.bound
  | EP7P3 => exact N10Cert.EP7P3.bound
  | EP8 => exact N10Cert.EP8.bound
  | EP8P2 => exact N10Cert.EP8P2.bound
  | EP9 => exact N10Cert.EP9.bound
  | K13 => exact N10Cert.K13.bound
  | P => exact N10Cert.P.bound
  | Q => exact N10Cert.Q.bound
  | S0 => exact N10Cert.S0.bound
  | S1 => exact N10Cert.S1.bound
  | S2 => exact N10Cert.S2.bound
  | X => exact N10Cert.X.bound

theorem noncore_penalty (c : Cell) (hc : c ∈ noncore) : c.cert.pen = [] := by
  cases c <;> first | rfl | exact False.elim (by revert hc; decide +kernel)

theorem margin_of_inCell (c : Cell) (hc : c ∈ noncore) (x : Fin 10 → E4)
    (hx : ∀ i, ‖x i‖ = 1) (hin : InCell (denominatorFor c) (intervalsFor c) x) :
    (margin c : ℝ) ≤ energyE x - 45/2 := by
  have hb := registered_bound c x hx (inIv_of_inCell _ _ _ _ (interval_fits c) x hin)
  have hp := noncore_penalty c hc
  simp only [penR_zero _ hp, sub_zero] at hb
  rw [← energyE_eq_pot x hx] at hb
  have hm : (margin c : ℝ) = ((tripZ c.cert c.lab : Int) : ℝ)/(6*2^40)-45/2 := by
    unfold margin
    push_cast
    rw [(counts_bound c).1]
  rw [hm]
  linarith

theorem nonslab_subset_noncore {c : Cell} (hc : c ∈ nonslab) : c ∈ noncore :=
  (List.mem_filter.mp hc).1

theorem slab_registered {x : Fin 10 → E4} (h : Middle.InSlab x) :
    ∃ c ∈ noncore, InCell (denominatorFor c) (intervalsFor c) x := by
  rcases h with h | h | h
  · exact ⟨.S0, by decide +kernel, h⟩
  · exact ⟨.S1, by decide +kernel, h⟩
  · exact ⟨.S2, by decide +kernel, h⟩

theorem ordinary_registered {x : Fin 10 → E4} (h : Middle.InOrdinaryCell x) :
    ∃ c ∈ nonslab, InCell (denominatorFor c) (intervalsFor c) x := by
  rcases h with h | ⟨k, hk, h0, h5, h⟩ | h
  · exact ⟨.K13, by decide +kernel, h⟩
  · interval_cases k
    · exact absurd rfl h0
    · exact ⟨.EP2, by decide +kernel, h⟩
    · exact ⟨.EP3, by decide +kernel, h⟩
    · exact ⟨.EP4, by decide +kernel, h⟩
    · exact ⟨.EP2P2, by decide +kernel, h⟩
    · exact ⟨.EP5, by decide +kernel, h⟩
    · exact ⟨.EP3P2, by decide +kernel, h⟩
    · exact ⟨.EP6, by decide +kernel, h⟩
    · exact ⟨.EP4P2, by decide +kernel, h⟩
    · exact ⟨.EP3P3, by decide +kernel, h⟩
    · exact ⟨.EP2P2P2, by decide +kernel, h⟩
    · exact ⟨.EP7, by decide +kernel, h⟩
    · exact ⟨.EP5P2, by decide +kernel, h⟩
    · exact ⟨.EP4P3, by decide +kernel, h⟩
    · exact ⟨.EP3P2P2, by decide +kernel, h⟩
    · exact ⟨.EP8, by decide +kernel, h⟩
    · exact ⟨.EP6P2, by decide +kernel, h⟩
    · exact ⟨.EP5P3, by decide +kernel, h⟩
    · exact ⟨.EP4P4, by decide +kernel, h⟩
    · exact ⟨.EP4P2P2, by decide +kernel, h⟩
    · exact ⟨.EP3P3P2, by decide +kernel, h⟩
    · exact ⟨.EP2P2P2P2, by decide +kernel, h⟩
    · exact ⟨.EP9, by decide +kernel, h⟩
    · exact ⟨.EP7P2, by decide +kernel, h⟩
    · exact ⟨.EP6P3, by decide +kernel, h⟩
    · exact ⟨.EP5P4, by decide +kernel, h⟩
    · exact ⟨.EP5P2P2, by decide +kernel, h⟩
    · exact ⟨.EP4P3P2, by decide +kernel, h⟩
    · exact ⟨.EP3P3P3, by decide +kernel, h⟩
    · exact ⟨.EP3P2P2P2, by decide +kernel, h⟩
    · exact ⟨.EP10, by decide +kernel, h⟩
    · exact ⟨.EP8P2, by decide +kernel, h⟩
    · exact ⟨.EP7P3, by decide +kernel, h⟩
    · exact ⟨.EP6P4, by decide +kernel, h⟩
    · exact ⟨.EP6P2P2, by decide +kernel, h⟩
    · exact ⟨.EP5P5, by decide +kernel, h⟩
    · exact ⟨.EP5P3P2, by decide +kernel, h⟩
    · exact ⟨.EP4P4P2, by decide +kernel, h⟩
    · exact ⟨.EP4P3P3, by decide +kernel, h⟩
    · exact ⟨.EP4P2P2P2, by decide +kernel, h⟩
    · exact ⟨.EP3P3P2P2, by decide +kernel, h⟩
    · exact ⟨.EP2P2P2P2P2, by decide +kernel, h⟩
    · exact ⟨.EC4, by decide +kernel, h⟩
    · exact ⟨.EC4P2, by decide +kernel, h⟩
    · exact ⟨.EC4P3, by decide +kernel, h⟩
    · exact ⟨.EC4P4, by decide +kernel, h⟩
    · exact ⟨.EC4P2P2, by decide +kernel, h⟩
    · exact ⟨.EC4P5, by decide +kernel, h⟩
    · exact ⟨.EC4P3P2, by decide +kernel, h⟩
    · exact ⟨.EC4P6, by decide +kernel, h⟩
    · exact ⟨.EC4P4P2, by decide +kernel, h⟩
    · exact ⟨.EC4P3P3, by decide +kernel, h⟩
    · exact ⟨.EC4P2P2P2, by decide +kernel, h⟩
    · exact ⟨.EC5, by decide +kernel, h⟩
    · exact ⟨.EC5P2, by decide +kernel, h⟩
    · exact ⟨.EC5P3, by decide +kernel, h⟩
    · exact ⟨.EC5P4, by decide +kernel, h⟩
    · exact ⟨.EC5P2P2, by decide +kernel, h⟩
    · exact ⟨.EC5P5, by decide +kernel, h⟩
    · exact ⟨.EC5P3P2, by decide +kernel, h⟩
    · exact ⟨.EC6, by decide +kernel, h⟩
    · exact ⟨.EC6P2, by decide +kernel, h⟩
    · exact ⟨.EC6P3, by decide +kernel, h⟩
    · exact ⟨.EC6P4, by decide +kernel, h⟩
    · exact ⟨.EC6P2P2, by decide +kernel, h⟩
    · exact ⟨.EC7, by decide +kernel, h⟩
    · exact ⟨.EC7P2, by decide +kernel, h⟩
    · exact ⟨.EC7P3, by decide +kernel, h⟩
    · exact ⟨.EC8, by decide +kernel, h⟩
    · exact ⟨.EC8P2, by decide +kernel, h⟩
    · exact ⟨.EC4C4, by decide +kernel, h⟩
    · exact ⟨.EC4C4P2, by decide +kernel, h⟩
    · exact ⟨.EC9, by decide +kernel, h⟩
    · exact ⟨.EC5C4, by decide +kernel, h⟩
    · exact ⟨.EC10, by decide +kernel, h⟩
    · exact ⟨.EC6C4, by decide +kernel, h⟩
    · exact absurd rfl h5
  · exact ⟨.X, by decide +kernel, h⟩

theorem ordinary_margin {x : Fin 10 → E4} (hx : ∀ i, ‖x i‖ = 1)
    (h : Middle.InOrdinaryCell x) : ∃ c ∈ nonslab, (margin c : ℝ) ≤ energyE x - 45/2 := by
  obtain ⟨c, hc, hin⟩ := ordinary_registered h
  exact ⟨c, hc, margin_of_inCell c (nonslab_subset_noncore hc) x hx hin⟩

theorem noncore_margin {x : Fin 10 → E4} (hx : ∀ i, ‖x i‖ = 1)
    (h : Middle.InSlab x ∨ Middle.InOrdinaryCell x) :
    ∃ c ∈ noncore, (margin c : ℝ) ≤ energyE x - 45/2 := by
  rcases h with hs | ho
  · obtain ⟨c, hc, hin⟩ := slab_registered hs
    exact ⟨c, hc, margin_of_inCell c hc x hx hin⟩
  · obtain ⟨c, hc, hm⟩ := ordinary_margin hx ho
    exact ⟨c, nonslab_subset_noncore hc, hm⟩

end Riesz10S3.CellCert

#print axioms Riesz10S3.CellCert.noncore_margin
