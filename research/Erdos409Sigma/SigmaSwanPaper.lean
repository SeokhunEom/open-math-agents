import SigmaPadUniversal

/-! Listed guards read all factors and sums throughout a run. -/

/-! Adding a unit coordinate homogenizes a product test without moving its first peak. -/

namespace SigmaSwan
noncomputable section
open Filter Finset SigmaProbes SigmaPeak
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}
variable {W : (Cube I → ℚ) → Prop} {X Y : I → ℚ} {t : ℕ}

def product {I R : Type} [CommRing R] (o a b r : I → R) :=
  tensor b r o - tensor a o o

lemma peak (u : First p (3*m) (coeff J b) j) (v : First p (3*m) (coeff J r) k)
    (s : 1 ≤ padicNorm p (coeff J b j)) (t : 1 ≤ padicNorm p (coeff J r k))
    (a : j≤ m) (d : k≤ m) (w : Test p (3*m) J o)
    (e : padicNorm p (form o (J 0))=1) :
    padicNorm p (form (tensor b r o) (cube J (j+k))) =
      padicNorm p (coeff J b j)*padicNorm p (coeff J r k) := by
  have g : padicNorm p (coeff J o 0)=1 := e
  have y : First p (3*m) (coeff J o) 0 :=
    ⟨Nat.zero_le _,fun i h => (w _ h).trans_eq g.symm,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  rw [eval]
  have i := zero_lt_one.trans_le s
  have l := zero_lt_one.trans_le t
  have h : j+k≤3*m := by omega
  have eq := u.atSum v i l h
  have b₀ := (u.mul v i l h).atSum y (eq.symm ▸ mul_pos i l)
    (zero_lt_one.trans_eq g.symm) (by omega)
  simpa only [Nat.add_zero,g,mul_one,eq] using b₀

#print axioms peak
end
end SigmaSwan

/-! One product identity propagates the precision test to both unit factors. -/

namespace SigmaSwan
noncomputable section
open Filter Finset SigmaProbes SigmaPeak
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}
variable {W : (Cube I → ℚ) → Prop} {X Y : I → ℚ} {t : ℕ}

theorem factors (v : Precision p m J B)
    (u : Test p m J o) (a₀ : Test p m J a)
    (o₀ : padicNorm p (form o (J 0))=1)
    (b₀ : padicNorm p (form b (J 0))=1) (r₀ : padicNorm p (form r (J 0))=1)
    (k₀ : Accurate p m J B (product o a b r)) :
    Test p m J b ∧ Test p m J r := by
  obtain ⟨j,h,f,s,d⟩ := v.first b₀
  obtain ⟨k,l,g,t,y⟩ := v.first r₀
  let C := padicNorm p (coeff J b j)
  let D := padicNorm p (coeff J r k)
  obtain ⟨w,z⟩ := v.test u
  obtain ⟨w₁,z₁⟩ := v.test a₀
  have c : C*D ≤ 1 := by
    by_contra! e
    have m₁ : j+k≤3*m := by omega
    have b₁ : Box p (tensor b r o) (B^3*(C*D)) := by
      rw [show B^3*(C*D)=(B*C)*(B*D)*B by ring]
      exact d.tri y w
    have e₁ : B*B*B ≤ B^3*(C*D) := by
      rw [show B*B*B=B^3 by ring]
      exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans v.pos) _) e.le
    have b₂ : Box p (tensor a o o) (B^3*(C*D)) := fun i => ((w₁.tri w w) i).trans e₁
    have a₁ := k₀ _ e (b₁.sub b₂) _ m₁
    rw [product,form_sub] at a₁
    have b₃ := (z₁.tri z z m₁).trans_lt e
    have b₄ := padicNorm.nonarchimedean.trans_lt (max_lt a₁ b₃)
    rw [sub_add_cancel,peak f g s t h l z o₀] at b₄
    exact lt_irrefl _ b₄
  have b₅ : C≤1 := (le_mul_of_one_le_right (zero_le_one.trans s) t).trans c
  have r₁ : D≤1 := (le_mul_of_one_le_left (zero_le_one.trans t) s).trans c
  exact ⟨fun i hi => (f.bound i (by omega)).trans b₅,fun i hi => (g.bound i (by omega)).trans r₁⟩

#print axioms factors
end
end SigmaSwan

/-! Read every row reached by summation and division into two units. -/

namespace SigmaSwan
noncomputable section
open Filter Finset SigmaProbes SigmaPeak
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}
variable {W : (Cube I → ℚ) → Prop} {X Y : I → ℚ} {t : ℕ}
open SigmaPad hiding Guard certify

def Guard (p : ℕ) (W : (Cube I → ℚ) → Prop) (X o a Y : I → ℚ) :=
  ∃ T : (I → ℚ) → Prop,T o ∧ T a ∧ T 0 ∧ (∀ e f,T e → T f → T (e+f)) ∧
    (∀ e,T e → padicNorm p (form e X-form e Y)<1) ∧
    ∀ x b r,T x → padicNorm p (form o X)=1 → padicNorm p (form b X)=1 →
      padicNorm p (form r X)=1 → W (product o x b r) → T b ∧ T r

theorem certify (h : Certificate p W X k ((p:ℚ)^t))
    (v : Box p (X-Y) (((p:ℚ)^(t+1))⁻¹))
    (c : Box p o ((p:ℚ)^k)) (d : Box p a ((p:ℚ)^k))
    (c₁ : padicNorm p (form o X)≤1) (d₁ : padicNorm p (form a X)≤1) :
    Guard p W X o a Y := by
  obtain ⟨m,J,s,g,start,acc⟩ := h.proof
  refine ⟨Test p m J,start o c c₁,start a d d₁,?_,fun _ _ u w => u.add w,?_,?_⟩
  · intro n _
    simp [coeff,form]
  · exact fun _ e => SigmaPad.compare (g.test e).1 v
  intro x b r u q₀ e t₀ z
  exact factors g (start o c c₁) u (by rwa [s]) (by rwa [s]) (by rwa [s]) (acc _ z)

#print axioms certify
end
end SigmaSwan

/-! Return a product guard to the original basis. -/

namespace SigmaSwan
noncomputable section
open Filter Finset SigmaProbes SigmaPeak
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}
variable {W : (Cube I → ℚ) → Prop} {X Y : I → ℚ} {t : ℕ}
open SigmaPad hiding Guard certify

omit [Fact p.Prime] in
lemma mapped (C : I → I → ℚ) (o a b r : I → ℚ) :
    combine (product o a b r) (third C)=
      product (combine o C) (combine a C) (combine b C) (combine r C) := by
  have sub (s t : Cube I → ℚ) :
      combine (s-t) (third C)=combine s (third C) - combine t (third C) :=
    funext fun _ => form_sub _ _ _
  simp only [product,sub,tri_map]

omit [Fact p.Prime] in
theorem Guard.back {C : I → I → ℚ}
    (h : Guard p (pushRows W (third C)) X (combine o C) (combine a C) Y) :
    Guard p W (evaluate C X) o a (evaluate C Y) := by
  obtain ⟨T,c,d,f,u,v,g⟩ := h
  refine ⟨fun e => T (combine e C),c,d,?_,?_,fun e y => ?_,?_⟩
  · have w : combine 0 C=0 := by ext; simp [combine,form]
    change T (combine 0 C)
    rwa [w]
  · intro e b j k
    rw [show combine (e+b) C=combine e C+combine b C from funext fun _ => form_add _ _ _]
    exact u _ _ j k
  · rw [←map_eval,←map_eval]
    exact v _ y
  intro x b r i s t₀ w z
  apply g (combine x C) (combine b C) (combine r C) i
  · rwa [map_eval]
  · rwa [map_eval]
  · rwa [map_eval]
  exact ⟨_,z,mapped _ _ _ _ _⟩

#print axioms mapped
#print axioms Guard.back
end
end SigmaSwan

/-! A single short label reads both factors of every admissible split throughout each path. -/

namespace SigmaSwan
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes
open SigmaProbes (lift sample form combine compose tables equation tensor)
open SigmaCoarse SigmaPeak
open SigmaShift (line row)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
variable {V : ℕ → (I → ℚ) → Prop} {m n : ℕ} {Y : I → A p l}
variable {E D H : ℕ → I → ℚ} {J : ℕ → I → A p l} {F : SigmaJets.System (K p l)}
variable {C : ℕ → I → I → ℚ} {W : ℕ → (Cube I → ℚ) → Prop}
variable {B : I → I → U u} {R : Type} [CommRing R]
open SigmaPad hiding Guard certify protect universal

theorem protect (w : LinearIndependent (K p l) (line Y))
    (v : Rules u N (tensor (row Y) (row Y) (row Y)) W)
    (g : Anchor p u N (sample (row Y)) E) (d : Anchor p u N (sample (row Y)) D) :
    ∃ G : ℕ → I → ℚ,Small u N plain G ∧
      ∀ᶠ i in u,Guard p (W i) (sample (row Y) i) (E i) (D i) (G i) := by
  obtain ⟨c,r,y⟩ := anchor w g
  obtain ⟨a,u₁,z⟩ := anchor w d
  obtain ⟨k,x,f⟩ := issue w v (r.add u₁)
  obtain ⟨G,q,m⟩ := round_all Y x
  refine ⟨G,q,?_⟩
  filter_upwards [f,m,y,z,g.2,d.2] with i F M A B α β
  exact certify F M (larger A (by simp)) (larger B (by simp)) α β

theorem universal (l : Tendsto N u atTop) (p : ℕ) [Fact p.Prime]
    (v : LinearIndependent (Tables l) Z)
    (b : ∀ᶠ i in u,SigmaMinor.Bounded (N i^5) (sample Z i))
    (s : Relations u N (tensor Z Z Z) W)
    (o : Anchor p u N (sample Z) E) (a : Anchor p u N (sample Z) D) :
    ∃ G : ℕ → I → ℚ,Small u N plain G ∧
      ∀ᶠ i in u,Guard p (W i) (sample Z i) (E i) (D i) (G i) := by
  obtain ⟨Y,w,m⟩ := SigmaShift.can p l I Z v b
  obtain ⟨B,c,t⟩ := SigmaShift.exchange v w m
  let C i k := sample (B k) i
  have r : Small u N plain C :=
    SigmaLookup.tuple fun k => SigmaLookup.tuple fun j => c k j
  have h (k) : form (Rows u C k) (row Y)=Z k := by
    change form (lift u (sample (B k))) (row Y)=_
    rw [lift_sample,t]
  have e : ∀ᶠ i in u,evaluate (C i) (sample (row Y) i)=sample Z i := by
    have f (k : I) : ∀ᶠ i in u,form (C i k) (sample (row Y) i)=sample Z i k := by
      apply mk_eq_mk.mp
      rw [←form_lift,lift_sample (row Y)]
      exact (h k).trans (mk_rep _).symm
    exact (eventually_all.mpr f).mono fun _ y => funext y
  obtain ⟨G,d,f⟩ := protect w (cube_move s r h) (o.move r e) (a.move r e)
  refine ⟨_,(r.pair d).map (fun z => evaluate z.1 z.2),?_⟩
  filter_upwards [e,f] with i z u
  rw [←z]
  exact u.back

#print axioms protect
#print axioms universal
end
end SigmaSwan
