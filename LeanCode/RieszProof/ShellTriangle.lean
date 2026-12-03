import RieszProof.ShellMarks
import RieszProof.MiddleShell

namespace Riesz10S3
open Finset Moments
private def orderedEdge (a b : Fin 10) : EdgeIndex := if a < b then ⟨a,b⟩ else ⟨b,a⟩

private theorem triangle_edges_distinct : ∀ a b c : Fin 10, a ≠ b → a ≠ c → b ≠ c →
    orderedEdge a b ≠ orderedEdge a c ∧ orderedEdge a b ≠ orderedEdge b c ∧
      orderedEdge a c ≠ orderedEdge b c := by decide +kernel

private theorem ordered_large {X : Cloud} {a b : Fin 10} (hne : a ≠ b)
    (hab : 0.479 ≤ inner ℝ (X a) (X b)) : orderedEdge a b ∈ shellLargePairs X := by
  by_cases h : a < b
  · rw [orderedEdge, if_pos h]
    exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_univ _, mem_Ioi.mpr h⟩, hab⟩
  · have hba : b < a := by omega
    rw [orderedEdge, if_neg h]
    exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_univ _, mem_Ioi.mpr hba⟩, (by simpa only [real_inner_comm (X a) (X b)] using hab)⟩

theorem no_three_large_triangle {X : Cloud} (hX : IsConfiguration X)
    (hR : harmonicGap X + 0.13*harmonicJ X < 0.058*frameDefect X + 0.156*centroidSq X)
    (a b c : Fin 10) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ab : 0.479 ≤ inner ℝ (X a) (X b)) (ac : 0.479 ≤ inner ℝ (X a) (X c))
    (bc : 0.479 ≤ inner ℝ (X b) (X c)) : False := by
  obtain ⟨h₁,h₂,h₃⟩ := triangle_edges_distinct a b c hab hac hbc
  have h : 2 < (shellLargePairs X).card := two_lt_card_iff.mpr
    ⟨_,_,_,ordered_large hab ab,ordered_large hac ac,ordered_large hbc bc,h₁,h₂,h₃⟩
  have hlt := fewer_than_three_large_pairs hX hR
  omega

theorem shell_count_042_of_failed_comparison {X : Cloud} (hX : IsConfiguration X)
    (hR : harmonicGap X + 0.13*harmonicJ X < 0.058*frameDefect X + 0.156*centroidSq X) :
    Middle.shellCount X 0.42 ≤ 10 :=
  Middle.shell_count_042 hX.1 (no_three_large_triangle hX hR)

end Riesz10S3

