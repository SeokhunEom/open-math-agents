import SigmaStateRulesLogarithmic

/-! An extra index supported on a short exceptional list still leaves room for breadth. -/

namespace SigmaCell
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaGenericPair (pair column atPoint evaluate)
variable {I J K H : Type} {B : ℕ → ℕ} {c : ℕ → J} {f : ℕ → I} {t : ℕ → K}
variable {a q r p x y : ℕ → ℕ} {d n m k : ℕ}

def Budget (u : Ultrafilter ℕ) (N B : ℕ → ℕ) (c : ℕ → J) :=
  ∃ (V : ℕ → Finset J) (k : ℕ),
    (∀ᶠ n in atTop,((V n).card*(B n)^23)^(k+1) ≤ n^k) ∧
    ∀ᶠ i in u,c i∈V (N i)

def Extra (u : Ultrafilter ℕ) (N B : ℕ → ℕ) (c : ℕ → J) (t : ℕ → K) :=
  ∃ E : ℕ → Finset K,Small u N c E ∧ ∀ᶠ i in u,t i∈E i ∧ (E i).card ≤ B (N i)^23

abbrev plus (c : ℕ → J) (t : ℕ → K) := fun i => (c i,t i)

def Rich (u : Ultrafilter ℕ) (N B : ℕ → ℕ) (c : ℕ → J) (f : ℕ → I) :=
  ∀ {K : Type} (t : ℕ → K),Extra u N B c t → ¬Small u N (plus c t) f

lemma Budget.rich (h : Budget u N B c) (b : Broad u N f) : Rich u N B c f := by
  intro K t e s
  obtain ⟨V,k,h,v⟩ := h
  obtain ⟨E,g,m⟩ := e
  obtain ⟨A,w,j⟩ := g (4*(k+1))
  obtain ⟨W,r,p⟩ := s (4*(k+1))
  let T := fun n y => (A n y).biUnion fun z => if z.card ≤ B n^23 then
    z.biUnion fun x => W n (y,x) else ∅
  have z : ∀ᶠ n in atTop,((V n).biUnion (T n)).card^(2*k+1+1) ≤ n^(2*k+1) := by
    filter_upwards [h,w,r] with n a d l
    let M := Nat.nthRoot (4*(k+1)) n
    have m : 4*(k+1)≠0 := by omega
    have u : ((V n).biUnion (T n)).card ≤ (V n).card*B n^23*M^2 := by
      rw [sq,show (V n).card*B n^23*(M*M)=(V n).card*(M*(B n^23*M)) by ring]
      apply card_biUnion_le_card_mul
      intro y _
      unfold T
      apply le_trans _ (Nat.mul_le_mul_right _ ((Nat.le_nthRoot_iff m).mpr (d y)))
      apply card_biUnion_le_card_mul
      intro z _
      split
      next u =>
        apply le_trans _ (Nat.mul_le_mul_right _ u)
        exact card_biUnion_le_card_mul _ _ _ (fun x _ => (Nat.le_nthRoot_iff m).mpr (l _))
      simp
    apply (Nat.pow_le_pow_left u _).trans
    rw [show 2*k+1+1=(k+1)*2 by omega,mul_pow,←pow_mul M,
      show 2*((k+1)*2)=4*(k+1) by omega,pow_mul,pow_succ n,Nat.mul_comm 2 k,pow_mul n k 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left a 2) ((Nat.le_nthRoot_iff m).mp le_rfl)
  obtain ⟨i,w,v,m,j,p⟩ := ((b _ _ z).and (v.and (m.and (j.and p)))).exists
  apply w
  refine mem_biUnion.mpr ⟨_,v,mem_biUnion.mpr ⟨_,j,?_⟩⟩
  simp only [m.2,↓reduceIte]
  exact mem_biUnion.mpr ⟨_,m.1,p⟩

#print axioms Budget.rich
end
end SigmaCell
