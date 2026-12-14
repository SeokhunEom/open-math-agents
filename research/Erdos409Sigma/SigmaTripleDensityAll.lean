import SigmaJacobianClosureAll

/-! A fixed polynomial in the three prime coordinates cannot vanish on a principal part of a rich sample. -/

namespace SigmaTripleDensity
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound
open SigmaSharedFrame SigmaLookup SigmaGenericPair SigmaDenominators SigmaBracketBound SigmaDense
open SigmaThreeMin (Step phi disc)
open Real (log)
open SigmaJacobianClosure
open SigmaSieve (Chain)
open MvPolynomial

variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {C k : ℕ}
variable {T : ℕ → Finset ℕ} {Q A R B : ℕ → ℕ → ℕ} {L : ℕ → ℕ}
variable {P : MvPolynomial (Bool ⊕ Unit) ℚ}

def value (P : MvPolynomial (Bool ⊕ Unit) ℚ) (q a r : ℕ) :=
  eval (SigmaJacobianClosure.triple (q:ℚ) a r) P

theorem avoid (l : Tendsto N u atTop) (cp : 0< C)
    (d : Sample u N q a) (h : ∀ᶠ i in u, Window C (N i) (q i) (a i) (r i) (b i))
    (n : P≠0) : ∀ᶠ i in u, value P (q i) (a i) (r i)≠0 := by
  let w := fun i => SigmaJacobianClosure.triple (q i:ℚ) (a i) (r i)
  have e : (fun j => liftQ u (fun i => w i j)) =
      SigmaJacobianClosure.triple (variableAt u q) (variableAt u a) (variableAt u r) := by
    funext j
    rcases j with (_|_)|_ <;> rfl
  have v := SigmaLookup.eval_transfer u w P
  rw [e] at v
  apply mk_ne_zero.mp (show liftQ u (fun i => eval (w i) P)≠0 from ?_)
  rw [←v]
  intro t
  exact n ((algebraicIndependent_iff_injective_aeval.mp
    (SigmaJacobianClosure.independent l cp d h)) (t.trans (map_zero _).symm))

theorem thin (p : 0< C) (n : P≠0) (d : SigmaDense.Unique T Q A) (e : SigmaDense.Unique T R B)
    (w : ∀ m,∀ i∈T m, Window C m (Q m i) (A m i) (R m i) (B m i))
    (v : ∀ m,∀ i∈T m,value P (Q m i) (A m i) (R m i)=0) (k : ℕ) :
    ∀ᶠ m in atTop,k*(T m).card< m := by
  by_contra y
  have g : ∃ᶠ m in atTop,m≤ k*(T m).card := by
    simpa only [Filter.Frequently,not_le] using y
  obtain ⟨u,l,_,f,h,z,_⟩ := SigmaDense.select p g d e w
  obtain ⟨i,hi,t⟩ := ((show ∀ᶠ i in u,i∈support T from f).and (avoid l p z h n)).exists
  exact t (v _ _ hi)

#print axioms avoid
#print axioms thin
end
end SigmaTripleDensity

/-! A uniform counting principle for arbitrary finite chains and sets of marked positions. -/

namespace SigmaTripleDensity
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound
open SigmaSharedFrame SigmaLookup SigmaGenericPair SigmaDenominators SigmaBracketBound SigmaDense
open SigmaThreeMin (Step phi disc)
open Real (log)
open SigmaJacobianClosure
open SigmaSieve (Chain)
open MvPolynomial

variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {C k : ℕ}
variable {T : ℕ → Finset ℕ} {Q A R B : ℕ → ℕ → ℕ} {L : ℕ → ℕ}
variable {P : MvPolynomial (Bool ⊕ Unit) ℚ}

abbrev Mark := ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop

def Limit (W : Mark) (k m : ℕ) :=
  ∀ (n : ℕ) (a q : ℕ → ℕ) (T : Finset ℕ), Chain m n a q →
    (∀ i∈T,W m n a q i) → k*T.card< m

theorem uniform {W : Mark} (k : ℕ)
    (small : ∀ (L : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) (T : ℕ → Finset ℕ),
      (∀ m,(T m).Nonempty → Chain m (L m) (A m) (Q m)) →
      (∀ m,∀ i∈T m,W m (L m) (A m) (Q m) i) →
      ∀ᶠ m in atTop,k*(T m).card< m) : ∀ᶠ m in atTop,Limit W k m := by
  have v (m : ℕ) : ∃ (n : ℕ) (a q : ℕ → ℕ) (T : Finset ℕ),
      (T.Nonempty → Chain m n a q) ∧ (∀ i∈T,W m n a q i) ∧
      (k*T.card< m → Limit W k m) := by
    by_cases e : Limit W k m
    · exact ⟨0,0,0,∅,by simp,by simp,fun _ => e⟩
    unfold Limit at e
    push Not at e
    obtain ⟨n,a,q,T,g,b,p⟩ := e
    exact ⟨n,a,q,T,fun _ => g,b,fun l => (l.not_ge p).elim⟩
  choose L A Q T h j e using v
  exact (small L A Q T h j).mono fun m => e m

def bounded (C : ℕ) : Mark := fun m n a q i =>
  i+1< n ∧ q i≤ C*m ∧ a i≤ C*m ∧ q (i+1)≤ C*m ∧ a (i+1)≤ C*m

def zeros (C : ℕ) (P : MvPolynomial (Bool ⊕ Unit) ℚ) : Mark := fun m n a q i =>
  bounded C m n a q i ∧ value P (q i) (a i) (q (i+1))=0

#print axioms uniform
end
end SigmaTripleDensity

/-! Uniform sublinear count for every fixed rational polynomial relation among three consecutive prime coordinates. -/

namespace SigmaTripleDensity
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound
open SigmaSharedFrame SigmaLookup SigmaGenericPair SigmaDenominators SigmaBracketBound SigmaDense
open SigmaThreeMin (Step phi disc)
open Real (log)
open SigmaJacobianClosure
open SigmaSieve (Chain)
open MvPolynomial

variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {C k : ℕ}
variable {T : ℕ → Finset ℕ} {Q A R B : ℕ → ℕ → ℕ} {L : ℕ → ℕ}
variable {P : MvPolynomial (Bool ⊕ Unit) ℚ}

lemma window {m n i : ℕ} (c : Chain m n a q) (h : bounded C m n a q i) :
    Window C m (q i) (a i) (q (i+1)) (a (i+1)) := by
  obtain ⟨l,v⟩ := h
  have e := (c.1 (i+1) l.le).2.2.2.2.1
  exact ⟨c.edge (by omega : i< n),⟨_,_,c.edge l⟩,
    fun u => by have := Nat.mod_eq_zero_of_dvd u;omega,v⟩

theorem sublinear (p : 0< C) (n : P≠0) (k : ℕ) :
    ∀ᶠ m in atTop,Limit (zeros C P) k m := by
  apply uniform k
  intro L A Q T h z
  have b (m) (i) (hi : i∈T m) := (z m i hi).1.1
  have uq : SigmaDense.Unique T Q A :=
    unique_chain h 0 (fun m i hi => by have := b m i hi;omega)
  have ur : SigmaDense.Unique T (fun m i => Q m (i+1)) (fun m i => A m (i+1)) :=
    unique_chain h 1 (fun m i hi => (b m i hi).le)
  exact thin p n uq ur (fun m i hi => window (h m ⟨i,hi⟩) (z m i hi).1)
    (fun m i hi => (z m i hi).2) k

theorem count (p : 0< C) (n : P≠0) (k : ℕ) :
    ∃ M,∀ m≥ M,∀ (L : ℕ) (a q : ℕ → ℕ) (T : Finset ℕ), Chain m L a q →
      (∀ i∈T,i+1< L ∧ q i≤ C*m ∧ a i≤ C*m ∧ q (i+1)≤ C*m ∧ a (i+1)≤ C*m) →
      (∀ i∈T,value P (q i) (a i) (q (i+1))=0) → k*T.card< m := by
  obtain ⟨M,h⟩ := eventually_atTop.1 (sublinear p n k)
  exact ⟨M,fun m hm L a q T g b w => h m hm L a q T g (fun i hi => ⟨b i hi,w i hi⟩)⟩

#print axioms window
#print axioms sublinear
#print axioms count
end
end SigmaTripleDensity
