import SigmaQuarticMarkCritical

/-! Uniform square sieve for varying squarefree integer polynomials, allowing reducible ones. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaPolyGraph (Small Separate cost Captures Critical Mark)
variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

def One (N d k h : ℕ) :=
  ∀ G : ℤ[X], good N G → Separate G (derivative G) → 0< G.natDegree → G.natDegree ≤ d →
    Small (N^k) G → ∀ t : ℕ, ∀ S : Finset ℕ,
    (∀ i ∈ S, t ≤ i ∧ i ≤ t+N ∧ 0 < i ∧ i ≤ N^2 ∧ Mark G N i) → S.card^h ≤ N

theorem one (d k h : ℕ) (ph : 0 < h) : ∃ L : ℕ, ∀ N ≥ L, One N d k h := by
  obtain ⟨T,v⟩ := SigmaSieve.sieve (SigmaPolyGraph.template d) (k+2) (2*h) (by positivity)
  refine ⟨max (max T (max 2 d)) (max ((cost d k*d)^(2*h)) (2^(2*h))),?_⟩
  intro N u G w g P l e t S s
  simp only [ge_iff_le,max_le_iff] at u
  obtain ⟨⟨a,n,m⟩,b,c⟩ := u
  rw [←card_filter_add_card_filter_not (fun i => Critical N i G)]
  apply SigmaProgression.add_small _ _ c
  · refine (Nat.pow_le_pow_left (critical_bound n m e g P l w (t:=t) ?_) _).trans b
    intro i k'
    obtain ⟨f,r⟩ := mem_filter.mp k'
    exact ⟨(s _ f).1,(s _ f).2.1,r⟩
  obtain ⟨o,x⟩ := SigmaPolyGraph.param_bounds d n e
  refine v N a (SigmaPolyGraph.params d G) o (fun j => (x j).trans (Nat.pow_le_pow_right
    (by omega) (by omega))) t _ ?_
  intro i w'
  obtain ⟨f,z⟩ := mem_filter.mp w'
  obtain ⟨a,b,p,y,q⟩ := s i f
  exact ⟨a,b,p,y.trans (Nat.pow_le_pow_right (by omega) (by omega)),SigmaPolyGraph.clean l q z⟩

#print axioms one
end
end SigmaQuarticMark
