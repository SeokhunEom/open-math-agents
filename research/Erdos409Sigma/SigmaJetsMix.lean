import SigmaJetsReindex

/-! A late Taylor variation starts with a prescribed derivative. -/

namespace SigmaJets
noncomputable section
open Filter Finset Module OAI.NumberTheory.Transcendence.Fields
open scoped Classical
variable {L : Type} [Field L] [CharZero L] {K : Subfield L} {I : Type} [Fintype I]
variable {z : I → L} {x y : L} {n m : ℕ}

def mix (G F : System K) (h : 0 < m) : System K where
  eval n x := ∑ i∈buckets m n,G.eval i.1 (F.eval i.2 x)
  start x := by rw [early h,sum_singleton,G.start,F.start]
  add n x y := by simp only [F.add,G.add,sum_add_distrib]
  scale n c x := by simp only [F.scale,G.scale,mul_sum]
  prod n x y := by
    simp only [F.prod,G.sum,G.prod]
    conv_lhs =>
      enter [2,k]
      rw [sum_comm]
    exact reindex h (fun a b => G.eval a (F.eval b x)) (fun a b => G.eval a (F.eval b y))

lemma first (D : Derivation K L L) (F : System K) (h : 0 < m) (t : n < m) (x : L) :
    (mix (flow D) F h).eval n x = F.eval n x := by
  simp [mix,early t,(flow D).start]

lemma shifted (D : Derivation K L L) (F : System K) (h : 0 < m) (t : n < m) (x : L) :
    (mix (flow D) F h).eval (m+n) x = D (F.eval n x)+F.eval (m+n) x := by
  simp [mix,late t,flow,part]

#print axioms mix
#print axioms first
#print axioms shifted
end
end SigmaJets
