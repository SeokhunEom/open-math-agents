import SigmaCoastAll
import SigmaInletAll
import SigmaShingleAll
import SigmaHeadlandAll

/-! An explicit asymptotic obstruction at every exponent below six for nonterminating unitary orbits. -/

/- A common polynomial representation implies independence on every shifted window. -/

namespace SigmaBeach
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical
open SigmaRange (Dash)
open SigmaMarsh (Sample)
open SigmaOrbit (boundedHeight)
open SigmaLookup (rate Base rate_top)
open SigmaDune (base)
open SigmaDenominators (regular)
open SigmaBracketBound (baseField)
open SigmaPoplar (axis axis_le axis_lower axis_mem)
open SigmaIris (current after)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u v : Ultrafilter ℕ} {V H K p m x q M π : ℕ → ℕ} {l : Tendsto V u atTop}
variable {ρ δ : ℝ}
open SigmaWalnut (Stock)
open SigmaChestnut (level value)
open Polynomial
open SigmaTables (constantField)
open SigmaCoast (Points Cross)
open scoped Topology

def PolynomialRange (ρ : ℝ) :=
  ∀ {u : Ultrafilter ℕ} {V q x : ℕ → ℕ} {l : Tendsto V u atTop},
    Stock l q → level V (N u q)<ρ → N u x∈base l q →
    (∀ᶠ i in u,0< x i ∧ x i≤ V i^7) →
    ∃ f : Polynomial (constantField l),aeval (N u q) f=N u x

theorem narrow : PolynomialRange (1+(1:ℝ)/2000000000) := by
  intro u V q x l s b h m
  obtain ⟨f,_,e⟩ := SigmaBank.polynomial s (by norm_num : (0:ℝ)<1/2000000000) b
    (k:=7) (by norm_num) h (SigmaGale.power_cap l (m.mono fun _ i => i.1)
      (m.mono fun _ i => i.2))
  exact ⟨f,e⟩

theorem independent (j₀ : PolynomialRange ρ) (w₀ : ρ≤2) (s : Sample u x V H K p) (r : Dash u V m)
    (a : ∀ᶠ i in u,V i≤ q i ∧ q i< V i^6) (b : level V (N u q)<ρ) :
    N u (fun i => x (p i+m i))∉base s.top q := by
  intro e
  have h : Stock s.top q := ⟨a.mono fun _ i => i.1,a.mono fun _ i => i.2,
    SigmaGale.broad_label (SigmaCove.broad s r) (SigmaGale.readable e)⟩
  apply SigmaCove.obstruction s r
  refine ⟨{N u q},Set.finite_singleton _,e,?_⟩
  intro j g z w
  have v : ∀ᶠ i in u,SigmaFrith.Possible (V i) (current x (p+m) j.val i)
      (after x (p+m) j.val i) := by
    filter_upwards [SigmaCove.possible s (r.add j.property s.top)] with i d
    simpa only [current,after,Pi.add_apply,add_assoc] using d
  have u₀ : ∀ᶠ i in u,0< current x (p+m) j.val i ∧ current x (p+m) j.val i≤ V i^7 := by
    filter_upwards [s.walk (r.add j.property s.top)] with i d
    refine ⟨lt_trans zero_lt_one (s.chain.gt _),?_⟩
    simpa only [current,Pi.add_apply,add_assoc] using d.2
  obtain ⟨f,k⟩ := SigmaShingle.forward_of h (b.trans_le w₀) v g (j₀ h b g u₀)
  rcases w with rfl|⟨t,rfl,k₀⟩
  · exact k
  exact f t k₀

#print axioms narrow
#print axioms independent

end
end SigmaBeach

/- Read a uniform logarithm bound after passing to a section of the scale projection. -/

namespace SigmaBeach
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical
open SigmaRange (Dash)
open SigmaMarsh (Sample)
open SigmaOrbit (boundedHeight)
open SigmaLookup (rate Base rate_top)
open SigmaDune (base)
open SigmaDenominators (regular)
open SigmaBracketBound (baseField)
open SigmaPoplar (axis axis_le axis_lower axis_mem)
open SigmaIris (current after)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u v : Ultrafilter ℕ} {V H K p m x q M π : ℕ → ℕ} {l : Tendsto V u atTop}
variable {ρ δ : ℝ}
open SigmaWalnut (Stock)
open SigmaChestnut (level value)
open Polynomial
open SigmaTables (constantField)
open SigmaCoast (Points Cross)
open scoped Topology

lemma read (l : Tendsto V u atTop)
    (b : ∀ᶠ i in u,V i≤ q i ∧ q i< V i^6 ∧ rate q i≤δ*rate V i) :
    level V (N u q) ≤ δ := by
  have m := SigmaDouble.nat_small (a:=q) (k:=6) l (b.mono fun _ e => e.2.1.le)
  have c := SigmaCape.price l m (b.mono fun _ h => h.1)
  apply le_of_tendsto (SigmaChestnut.limit (l:=l) c.small c.nz)
  filter_upwards [b,(rate_top l).eventually (eventually_gt_atTop 0),
    eventually_rep_mk u (fun i => (q i:ℚ))] with i h t o
  rw [SigmaChestnut.index,show (N u q).rep i=(q i:ℚ) from o,Rat.cast_natCast,div_le_iff₀ t]
  exact h.2.2

lemma raw (pr : PolynomialRange ρ) (u₀ : ρ≤2) (p₀ : δ<ρ) (s : Sample u x V H K p) (r : Dash u V m)
    (b : ∀ᶠ i in u,V i≤ q i ∧ q i< V i^6 ∧ rate q i≤δ*rate V i)
    (z : Bool → U u) (g : z true=N u (fun i => x (p i+m i))) (e : z false=N u q) :
    AlgebraicIndependent (baseField s.top) z := by
  let F := baseField s.top
  let E := axis s.top q
  let _ : Algebra F E := (inclusion (axis_lower s.top q)).toRingHom.toAlgebra
  have : IsScalarTower F E (U u) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have x₀ : AlgebraicIndependent F (fun _ : Unit => z false) :=
    algebraicIndependent_unique_type_iff.mpr (e.symm ▸ fun a => SigmaHaven.outside s.top (b.mono fun _ t => t.1) (mem_acl.mpr a))
  have y₀ : AlgebraicIndependent E (fun _ : Unit => z true) :=
    algebraicIndependent_unique_type_iff.mpr (g.symm ▸ fun a => independent pr u₀ s r (b.mono fun _ t => ⟨t.1,t.2.1⟩) ((read s.top b).trans_lt p₀)
      (axis_le s.top q (mem_acl.mpr a)))
  obtain ⟨P,d⟩ := derivation_of_independent x₀ (fun _ => (1 : U u))
  obtain ⟨D,k⟩ := derivation_of_independent y₀ (fun _ => (1 : U u))
  let Q := D.restrictScalars F
  have c : Q (z false)=0 := by
    rw [e]
    exact D.map_algebraMap ⟨_,axis_mem s.top q⟩
  have j : Q (z true)=1 := k ()
  have f : P (z false)=1 := d ()
  apply algebraicIndependent_iff_deriv.mpr
  intro v
  refine ⟨v false • P+(v true-v false*P (z true)) • Q,?_⟩
  intro i
  cases i <;> simp only [Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,c,j,f] <;> ring

#print axioms read
#print axioms raw

end
end SigmaBeach

/- A projected prime in the input curve reaches the full polynomial threshold. -/

namespace SigmaBeach
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical
open SigmaRange (Dash)
open SigmaMarsh (Sample)
open SigmaOrbit (boundedHeight)
open SigmaLookup (rate Base rate_top)
open SigmaDune (base)
open SigmaDenominators (regular)
open SigmaBracketBound (baseField)
open SigmaPoplar (axis axis_le axis_lower axis_mem)
open SigmaIris (current after)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u v : Ultrafilter ℕ} {V H K p m x q M π : ℕ → ℕ} {l : Tendsto V u atTop}
variable {ρ δ : ℝ}
open SigmaWalnut (Stock)
open SigmaChestnut (level value)
open Polynomial
open SigmaTables (constantField)
open SigmaCoast (Points Cross)
open scoped Topology

def Test (M m q : ℕ → ℕ) (δ : ℝ) (n i : ℕ) :=
  m i^n≤ M i ∧ M i≤ q i ∧ q i< M i^6 ∧ rate q i≤δ*rate M i

lemma pair_of (pr : PolynomialRange ρ) (w₀ : ρ≤2) (s : Sample u x V H K p) (t : Tendsto π v u) (e : V ∘ π=M)
    (r : Dash v M m) (p₀ : δ<ρ)
    (b : ∀ᶠ i in v,M i≤ q i ∧ q i< M i^6 ∧ rate q i≤δ*rate M i)
    (z : Bool → U v) (g : z true=N v (fun i => x (p (π i)+m i))) (a : z false=N v q) :
    AlgebraicIndependent (baseField (SigmaInlet.top s t e)) z := by
  let A (j : Bool) (i : ℕ) : ℚ := if j then (x (p (π i)+m i):ℚ) else (q i:ℚ)
  have eq : z=SigmaMyrtle.values v A := by
    funext j
    cases j
    · exact a
    exact g
  have w (n : ℕ) : ∀ᶠ i in v,Test M m q δ n i := (r n).and b
  have j : Sample (v.map π) x V H K p := (SigmaDahlia.project t).symm ▸ s
  rw [eq]
  refine SigmaMyrtle.descend (SigmaInlet.top s t e) (V:=V) (π:=π) (fun i => congrFun e i) w ?_
  intro f k c
  have y (n : ℕ) : ∀ᶠ i in v.map π,Test V (m ∘ f) (q ∘ f) δ n i := by
    filter_upwards [k,c n] with i b h₀
    have k₀ : M (f i)=V i := (congrFun e (f i)).symm.trans (congrArg V b)
    simpa only [Test,rate,k₀,Function.comp_apply] using h₀
  refine raw pr w₀ p₀ j (m:=m ∘ f) (q:=q ∘ f) (fun n => (y n).mono fun _ a => a.1)
    ((y 0).mono fun _ a => a.2) _ ?_ rfl
  change N (v.map π) (fun i => x (p (π (f i))+m (f i)))=_
  exact N_eq (k.mono fun _ h => by rw [h];rfl)

theorem barrier (pr : PolynomialRange ρ) (w₀ : ρ≤2) (s : Sample u x V H K p)
    (e : Cross u v V M π m) {L : Tendsto M v atTop}
    (h : ∀ᶠ i in v,M i≤ q i ∧ q i< M i^6)
    (i : N v q∈(axis L (fun i => x (p (π i)+m i))).acl) : ρ≤ level M (N v q) := by
  by_contra! b
  obtain ⟨δ,a,d⟩ := exists_between b
  have c := SigmaCape.price L (SigmaDouble.nat_small (a:=q) (k:=6) L (h.mono fun _ v => v.2.le))
    (h.mono fun _ v => v.1)
  have j := h.and (SigmaSkerry.below c a)
  let X := N v (fun i => x (p (π i)+m i))
  let z : Bool → U v := fun j => if j then X else N v q
  have k := pair_of pr w₀ s e.top e.equal e.tiny d (j.mono fun _ a =>
    ⟨a.1.1,a.1.2,a.2⟩) z rfl rfl
  have f := k.transcendental_adjoin (s:={true}) (i:=false) (by decide)
  rw [show z '' {true}={X} from Set.image_singleton] at f
  have g : Transcendental (adjoin (baseField L) {X}) (N v q) := by
    rw [IntermediateField.transcendental_adjoin_iff]
    exact f
  exact g (mem_acl.mp i)

#print axioms pair_of
#print axioms barrier

end
end SigmaBeach

/- A projected missed transition is at least the fifth power of the polynomial threshold. -/

namespace SigmaBeach
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical
open SigmaRange (Dash)
open SigmaMarsh (Sample)
open SigmaOrbit (boundedHeight)
open SigmaLookup (rate Base rate_top)
open SigmaDune (base)
open SigmaDenominators (regular)
open SigmaBracketBound (baseField)
open SigmaPoplar (axis axis_le axis_lower axis_mem)
open SigmaIris (current after)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u v : Ultrafilter ℕ} {V H K p m x q M π : ℕ → ℕ} {l : Tendsto V u atTop}
variable {ρ δ : ℝ}
open SigmaWalnut (Stock)
open SigmaChestnut (level value)
open Polynomial
open SigmaTables (constantField)
open SigmaCoast (Points Cross)
open scoped Topology
variable {a r y b : ℕ → ℕ} {d : ℕ}
open SigmaFrith (Rare)
open SigmaContact (source)
open SigmaCape (account)

lemma bounds (g : Points l x a q r) (e : ∀ᶠ i in u,x i=a i*(q i*r i)^2)
    (h : ∀ᶠ i in u,SigmaFrith.Split (V i) (a i) (q i) (r i) (y i) (b i)) :
    (∀ᶠ i in u,V i≤ a i ∧ a i< V i^6) ∧
    (∀ᶠ i in u,V i≤ q i ∧ q i< V i^6) ∧ (∀ᶠ i in u,V i≤ r i ∧ r i< V i^6) := by
  suffices k : ∀ᶠ i in u,(V i≤ a i ∧ a i< V i^6) ∧
      (V i≤ q i ∧ q i< V i^6) ∧ (V i≤ r i ∧ r i< V i^6) from
    ⟨k.mono fun _ j => j.1,k.mono fun _ j => j.2.1,k.mono fun _ j => j.2.2⟩
  filter_upwards [e,h,g.stock.range,g.stock.pos] with i j z t p
  rw [j] at t p
  refine ⟨⟨z.2.1.le,(Nat.le_of_dvd p (dvd_mul_right ..)).trans_lt t⟩,⟨z.1.low.le,?_⟩,z.1.lowq.le,?_⟩
  · exact (Nat.le_of_dvd p (dvd_mul_of_dvd_right
      (dvd_pow (dvd_mul_right ..) (by decide : 2≠0)) _)).trans_lt t
  · exact (Nat.le_of_dvd p (dvd_mul_of_dvd_right
      (dvd_pow (dvd_mul_left ..) (by decide : 2≠0)) _)).trans_lt t

theorem lower (w : PolynomialRange ρ) (h : ρ≤2) (s : Sample u x V H K p)
    (e : Cross u v V M π m) {L : Tendsto M v atTop}
    (g : Points L (fun i => x (p (π i)+m i)) a q r)
    (z : Rare v x M (fun i => p (π i)+m i) a q r y b) :
    5*ρ≤ level M (N v (fun i => x (p (π i)+m i))) := by
  obtain ⟨bi,bj,bk⟩ := bounds g z.input z.split
  rw [g.eq,account g.high.pa g.high.pq g.high.pr]
  linarith only [barrier w h s e bi g.ma,barrier w h s e bj g.mq,barrier w h s e bk g.mr]

theorem impossible (w : PolynomialRange (5/4)) (s : Sample u x V H K p)
    (dp : 0< d) (c : ∀ i,x (K i+V i+H i)^(2*d)≤ V i^(12*d-1)) : False := by
  obtain ⟨v,M,π,m,a,q,r,y,b,L,e,g,z,_⟩ := SigmaCoast.line s dp c
  linarith only [lower w (by norm_num) s e g z,g.size]

#print axioms bounds
#print axioms lower
#print axioms impossible

end
end SigmaBeach

/- A quantitative polynomial theorem suffices for the full sixth-power asymptotic obstruction. -/

namespace SigmaBeach
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical
open SigmaRange (Dash)
open SigmaMarsh (Sample)
open SigmaOrbit (boundedHeight)
open SigmaLookup (rate Base rate_top)
open SigmaDune (base)
open SigmaDenominators (regular)
open SigmaBracketBound (baseField)
open SigmaPoplar (axis axis_le axis_lower axis_mem)
open SigmaIris (current after)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u v : Ultrafilter ℕ} {V H K p m x q M π : ℕ → ℕ} {l : Tendsto V u atTop}
variable {ρ δ : ℝ}
open SigmaWalnut (Stock)
open SigmaChestnut (level value)
open Polynomial
open SigmaTables (constantField)
open SigmaCoast (Points Cross)
open scoped Topology
variable {a r y b : ℕ → ℕ} {d : ℕ}
open SigmaFrith (Rare)
open SigmaContact (source)
open SigmaCape (account)
open SigmaCondor (orbit Unitary)
open SigmaVojta.Orbit (Chain)

theorem escape (w : PolynomialRange (5/4)) (s : Chain x) (d : ℕ) (p : 0< d) :
    ∃ T : ℕ,∀ j≥ T,j^(6*d-1)< x j^d := by
  by_contra! g
  obtain ⟨u,M,H,K,p₀,b,c⟩ := SigmaShoal.sample s p g
  exact impossible w b p c

theorem sixth (w : PolynomialRange (5/4)) {n : ℕ} (h : 1< n) (u₀ : Unitary n) :
    (∃ i : ℕ,Squarefree (orbit n i)) ∨
    (∀ d : ℕ,0< d → ∃ T : ℕ,∀ j≥ T,j^(6*d-1)< orbit n j^d) := by
  apply or_iff_not_imp_left.mpr
  intro z
  push Not at z
  exact escape w (SigmaCondor.chain h u₀ z)

#print axioms escape
#print axioms sixth

end
end SigmaBeach

/- A nonterminating allowed orbit must eventually exceed every power of exponent strictly below six. -/

namespace SigmaCliff
noncomputable section
open Filter
open scoped Classical
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open SigmaVojta.Orbit (Chain)
open SigmaCondor (Admissible Unitary orbit)
variable {x : ℕ → ℕ} {n d : ℕ}

theorem polynomials : SigmaBeach.PolynomialRange (5/4) := by
  intro u V q a l g z i j
  exact SigmaHeadland.represent g z i j

theorem above (s : Chain x) (p : 0< d) :
    ∃ T : ℕ,∀ j≥ T,j^(6*d-1)< x j^d :=
  SigmaBeach.escape polynomials s d p

theorem sixth (h : 1< n) (w : Unitary n) :
    (∃ i : ℕ,Squarefree (orbit n i)) ∨
    (∀ d : ℕ,0< d → ∃ T : ℕ,∀ j≥ T,j^(6*d-1)< orbit n j^d) :=
  SigmaBeach.sixth polynomials h w

def Returns (x : ℕ → ℕ) := ∃ d : ℕ,0< d ∧ ∀ L : ℕ,∃ j≥ L,x j^d≤ j^(6*d-1)

theorem returns_iff (s : Admissible x) : Returns x ↔ ∃ i,Squarefree (x i) := by
  constructor
  · rintro ⟨d,k,c⟩
    by_contra! z
    obtain ⟨T,t⟩ := above (SigmaCondor.proper s fun i p => z i p.squarefree) k
    obtain ⟨j,g,b⟩ := c T
    exact (t j g).not_ge b
  intro t
  obtain ⟨i,g⟩ := SigmaCondor.prime s t
  refine ⟨1,one_pos,?_⟩
  intro L
  let j := max L (max i (x i))
  refine ⟨j,le_max_left _ _,?_⟩
  rw [SigmaCondor.fixed s g j ((le_max_left _ _).trans (le_max_right _ _)),pow_one]
  exact ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_self_pow (by decide) _)

theorem target_iff_returns :
    (∀ n : ℕ,1< n →
      (∀ i a b : ℕ,(fun m : ℕ => σ 1 m - 1)^[i] n=a*b → a.Coprime b →
        a%12∈({0,1,4,9} : Finset ℕ)) →
      ∃ i : ℕ,Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ↔
    (∀ x : ℕ → ℕ,1< x 0 → (∀ i,x (i+1)+1=σ 1 (x i)) →
      (∀ i a b : ℕ,x i=a*b → a.Coprime b → a%12∈({0,1,4,9} : Finset ℕ)) →
      ∃ d : ℕ,0< d ∧ ∀ L : ℕ,∃ j≥ L,x j^d≤ j^(6*d-1)) := by
  rw [SigmaCondor.criterion (P:=Returns) returns_iff]
  exact ⟨fun h x a c e => h x ⟨a,c,e⟩,fun h x t => h x t.1 t.2.1 t.2.2⟩

#print axioms polynomials
#print axioms above
#print axioms sixth
#print axioms returns_iff
#print axioms target_iff_returns

end
end SigmaCliff
