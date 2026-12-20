import SigmaJetsWeights
import SigmaJetsSystem

/-! Antidiagonal convolution commutes with the weighted sum over buckets. -/

namespace SigmaJets
noncomputable section
open Filter Finset Module OAI.NumberTheory.Transcendence.Fields
open scoped Classical
variable {L : Type} [Field L] [CharZero L] {K : Subfield L} {I : Type} [Fintype I]
variable {z : I → L} {x y : L} {n m : ℕ}

open Nat
abbrev Duo := ℕ × ℕ
abbrev Grid := Σ _ : Duo,Duo × Duo

def turn (m : ℕ) (a : Grid) : Grid :=
  ⟨(m*a.2.1.1+a.2.2.1,m*a.2.1.2+a.2.2.2),(a.2.1.1,a.2.2.1),(a.2.1.2,a.2.2.2)⟩

def back (a : Grid) : Grid :=
  ⟨(a.2.1.1+a.2.2.1,a.2.1.2+a.2.2.2),(a.2.1.1,a.2.2.1),(a.2.1.2,a.2.2.2)⟩

omit [CharZero L] in
theorem reindex (h : 0 < m) (f g : ℕ → ℕ → L) :
    (∑ k ∈ buckets m n,∑ i ∈ antidiagonal k.1,∑ j ∈ antidiagonal k.2,f i.1 j.1*g i.2 j.2) =
    ∑ k ∈ antidiagonal n,(∑ i ∈ buckets m k.1,f i.1 i.2)*(∑ j ∈ buckets m k.2,g j.1 j.2) := by
  simp_rw [sum_mul_sum,←sum_product',sum_sigma']
  apply sum_nbij' (turn m) back
  · rintro ⟨⟨a,b⟩,⟨i,j⟩,⟨k,l⟩⟩ H
    simp only [mem_sigma,mem_product,HasAntidiagonal.mem_antidiagonal,bucket h] at H
    simp only [turn,mem_sigma,mem_product,HasAntidiagonal.mem_antidiagonal,bucket h]
    rw [←H.1,←H.2.1,←H.2.2]
    exact ⟨by ring,trivial,trivial⟩
  · rintro ⟨⟨a,b⟩,⟨i,j⟩,⟨k,l⟩⟩ H
    simp only [mem_sigma,mem_product,HasAntidiagonal.mem_antidiagonal,bucket h] at H
    simp only [back,mem_sigma,mem_product,HasAntidiagonal.mem_antidiagonal,bucket h]
    rw [←H.1,←H.2.1,←H.2.2]
    exact ⟨by ring,trivial,trivial⟩
  · rintro ⟨⟨a,b⟩,⟨i,j⟩,⟨k,l⟩⟩ H
    simp only [mem_sigma,mem_product,HasAntidiagonal.mem_antidiagonal,bucket h] at H
    simp only [back,turn,H.2.1,H.2.2]
  · rintro ⟨⟨a,b⟩,⟨i,j⟩,⟨k,l⟩⟩ H
    simp only [mem_sigma,mem_product,HasAntidiagonal.mem_antidiagonal,bucket h] at H
    simp only [back,turn,H.2.1,H.2.2]
  · intros
    rfl

#print axioms reindex
end
end SigmaJets
