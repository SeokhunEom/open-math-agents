import SigmaShearwaterCore
import SigmaWillowListPaper

/-! Residues, size and changes combined into a single signed-difference test. -/

/- Return conditions on the common segment, for each possible starting row of a quartic match. -/

namespace SigmaShearwater
noncomputable section
open Polynomial Filter Finset
open SigmaTurning (Walk Frame total Run Record)
open SigmaRigidPaths (Matches OnAny charts points Nonlinear)
open SigmaShapeBounds (Big High Sizes Full Quartic Quintic Hit Marked)
open SigmaMoss (switches shifts)
open scoped Classical
variable {Z : ℕ → Frame} {U W T : ℕ → ℕ} {N i j m k d : ℕ}
variable {L : Finset (ℕ → Frame)} {D : Finset (Polynomial (ℤ[X]))}

def AtFour (N m d : ℕ) (U W : ℕ → ℕ) :=
  Quartic N m d (fun t => U (3+t)) (fun t => W (3+t)) ∧
  shifts U W 2 (m+7)≤4 ∧ ∀ j≤ m, Returns U W (3+j)

def AtFive (N m d : ℕ) (U W : ℕ → ℕ) :=
  Quintic N m d (fun t => U (3+t)) (fun t => W (3+t)) ∧
  shifts U W 2 (m+7)≤7

theorem matched (v : Matches N k Z U W) (e : total (Z 0)=4) (n : 2≤ N)
    (p : ∀ t≤ k,U t%3=2) (c : ∀ t< k,W t%12=1)
    (l : 0< i) (h : i+5< k) : Returns U W i := by
  have s := v.2.1.nonlinear
  have z : total (charts Z 0)=4 := (s 0 (Nat.zero_le _)).chart_degree.trans e
  exact rows n v.2.2 z v.1.run (fun t j => (s t j).record (v.1.fits t j)) p c l h

lemma four (u : 5≤ N) (l : 32≤ d) (g : i≤2)
    (w : Run N (m+11) U W) (p : ∀ t≤ m+11,U t%3=2) (c : ∀ t< m+11,W t%12=1)
    (v : Matches N (m+9) Z (fun t => U (i+t)) (fun t => W (i+t)))
    (r : Sizes N (m+9) d Z (fun t => U (i+t)) (fun t => W (i+t)))
    (e : total (Z 0)=4) : AtFour N m d U W := by
  have b := SigmaShapeBounds.four v r e (by omega) (fun j h => by
    have := c (i+j) (by omega)
    omega)
  have z (t) : i+(3-i+t)=3+t := by omega
  refine ⟨?_,(SigmaMoss.inner (B:=U) (A:=W) (k:=m+7) (L:=m+9) g (by omega)).trans
    (SigmaMoss.quad v e u),?_⟩
  · intro j h
    have a := b.1 (3-i+j) (by omega)
    have f := b.2 (3-i+0) (3-i+j) (by omega) (by omega) (by omega)
    simp only [z] at a f
    exact ⟨a,SigmaShapeBounds.large_a (by omega) l (w.row _ (by omega)) le_rfl a,f.symm⟩
  intro j h
  have f := matched (i:=3-i+j) v e (by omega) (fun t _ => p _ (by omega))
    (fun t _ => c _ (by omega)) (by omega) (by omega)
  simpa only [Returns,z,show i+(3-i+j+2)=3+j+2 by omega] using f

#print axioms matched
#print axioms four
end
end SigmaShearwater

/- The quintic alternative keeps the size conditions and the bound on changes modulo five. -/

namespace SigmaShearwater
noncomputable section
open Polynomial Filter Finset
open SigmaTurning (Walk Frame total Run Record)
open SigmaRigidPaths (Matches OnAny charts points Nonlinear)
open SigmaShapeBounds (Big High Sizes Full Quartic Quintic Hit Marked)
open SigmaMoss (switches shifts)
open scoped Classical
variable {Z : ℕ → Frame} {U W T : ℕ → ℕ} {N i j m k d : ℕ}
variable {L : Finset (ℕ → Frame)} {D : Finset (Polynomial (ℤ[X]))}

lemma five (u : 5≤ N) (l : 32≤ d) (g : i≤2)
    (w : Run N (m+11) U W)
    (v : Matches N (m+9) Z (fun t => U (i+t)) (fun t => W (i+t)))
    (r : Sizes N (m+9) d Z (fun t => U (i+t)) (fun t => W (i+t)))
    (e : total (Z 0)=5)
    (s : ∀ t< m+9,SigmaTurning.Cubic (charts Z t) ∨ SigmaTurning.Cubic (charts Z (t+1))) :
    AtFive N m d U W := by
  have z (t) : i+(3-i+t)=3+t := by omega
  refine ⟨⟨?_,?_⟩,(SigmaMoss.inner (B:=U) (A:=W) (k:=m+7) (L:=m+9) g (by omega)).trans
    (SigmaWillow.rigid u v)⟩
  · intro j h
    have b : Big N d 3 (W (3+j)) ∨ Big N d 2 (U (3+j)) := by
      let t := 3-i+j
      have p : t≤ m+9 := by unfold t;omega
      have f := (v.1.degrees t p).trans e
      have a := v.2.1.nonlinear t p
      unfold Nonlinear at a
      unfold total at f
      have c : (Z t).2.natDegree=3 ∨ (Z t).1.natDegree=2 := by omega
      have k : i+t=3+j := z j
      rw [←k]
      rcases c with c|c
      · rw [←c];exact .inl (r t p).2
      rw [←c];exact .inr (r t p).1
    exact ⟨b.elim (SigmaShapeBounds.large_a (by omega) l (w.row _ (by omega)) (by decide : 2≤3))
      (SigmaShapeBounds.large_q (by omega) l (w.row _ (by omega))),b⟩
  intro j h
  have a := (s (3-i+j) (by omega)).imp (SigmaShapeBounds.large_cubic v r (by omega))
    (SigmaShapeBounds.large_cubic v r (by omega))
  simp only [z,show i+(3-i+j+1)=3+(j+1) by omega] at a
  exact a.imp (fun b => ⟨b,SigmaShapeBounds.slow_pair l (w.row _ (by omega)) b⟩)
    (fun b => ⟨b,SigmaShapeBounds.slow_pair l (w.row _ (by omega)) b⟩)

#print axioms five
end
end SigmaShearwater

/- One set of signed differences, uniform over all starts in every prime run. -/

namespace SigmaShearwater
noncomputable section
open Polynomial Filter Finset
open SigmaTurning (Walk Frame total Run Record)
open SigmaRigidPaths (Matches OnAny charts points Nonlinear)
open SigmaShapeBounds (Big High Sizes Full Quartic Quintic Hit Marked)
open SigmaMoss (switches shifts)
open scoped Classical
variable {Z : ℕ → Frame} {U W T : ℕ → ℕ} {N i j m k d : ℕ}
variable {L : Finset (ℕ → Frame)} {D : Finset (Polynomial (ℤ[X]))}

def Test (N m d : ℕ) (U W : ℕ → ℕ) (j : ℕ) :=
  AtFour N m d (fun t => U (j+t)) (fun t => W (j+t)) ∨
  AtFive N m d (fun t => U (j+t)) (fun t => W (j+t))

def Covers (N m d : ℕ) (D : Finset (Polynomial (ℤ[X]))) (E : Finset (ℤ × ℤ)) :=
  ∀ k U W,Run N k U W → ∀ j,j+(m+11)≤ k →
    (∀ t≤ m+11,U (j+t)%3=2) → (∀ t< m+11,W (j+t)%12=1) →
    Marked D U W j → Hit E U W j ∨ Test N m d U W j

theorem signed (m d n : ℕ) (u : 32≤ d) :
    ∀ᶠ N : ℕ in atTop,∀ D : Finset (Polynomial (ℤ[X])),
      D.card^(12*d)≤ N → (∀ Y∈D,SigmaAtlas.Bidegree n Y) →
      ∃ E : Finset (ℤ × ℤ),E.card^(6*d)≤ N^(6*d-1) ∧ Covers N m d D E := by
  filter_upwards [SigmaShapeBounds.list (m+9) d n (by omega) u,eventually_ge_atTop 5]
    with N s v
  intro D b a
  obtain ⟨J,L,g,_,r⟩ := s D b a
  obtain ⟨E,t,y⟩ := SigmaAtlas.exceptional J
  refine ⟨E,(Nat.pow_le_pow_left t _).trans g,?_⟩
  intro k U W w j l x z f
  have e := w.part l
  obtain ⟨i,p,h⟩ := r _ _ e ⟨x 1 (by omega),x 2 (by omega)⟩ f
  rcases h with h|⟨Z,_,a,r⟩
  · have q := w.row (j+i+1) (by omega)
    exact .inl ⟨j+i,by omega,by omega,y _ _ _ _ h q.primeQ q.primeA (w.step (j+i) (by omega))⟩
  right
  rcases a.2.1.types with ⟨b,_⟩|⟨b,q⟩
  · exact .inl (four v u p e x z a r b)
  exact .inr (five v u p e a r b q)

#print axioms signed
end
end SigmaShearwater

/- A sufficient concentration hypothesis for the signed-difference target. Either profile must be excluded on the same marked window. -/

namespace SigmaShearwater
noncomputable section
open Polynomial Filter Finset
open SigmaTurning (Walk Frame total Run Record)
open SigmaRigidPaths (Matches OnAny charts points Nonlinear)
open SigmaShapeBounds (Big High Sizes Full Quartic Quintic Hit Marked)
open SigmaMoss (switches shifts)
open scoped Classical
variable {Z : ℕ → Frame} {U W T : ℕ → ℕ} {N i j m k d : ℕ}
variable {L : Finset (ℕ → Frame)} {D : Finset (Polynomial (ℤ[X]))}

def Concentration : Prop :=
  ∃ n m d K M : ℕ,32≤ d ∧ 0< K ∧
    ∀ N≥ M,∃ D : Finset (Polynomial (ℤ[X])),D.card^(12*d)≤ N ∧
    (∀ Y∈D,SigmaAtlas.Bidegree n Y) ∧
    ∀ a r : ℕ → ℕ,
      (∀ i ≤ K, (a i).Prime ∧ (r i).Prime ∧ a i ≠ r i ∧
        a i % 12 = 1 ∧ r i % 3 = 2 ∧ N < a i ∧ N < r i ∧ a i * r i^2 ≤ N^5) →
      (∀ i < K, a (i+1) * r (i+1)^2 + 1 = (a i+1) * (r i^2+r i+1)) →
      ∃ j,j+(m+11)≤ K ∧ Marked D r a j ∧ ¬Test N m d r a j

theorem of_concentration (w : Concentration) : SigmaAtlas.H2 := by
  obtain ⟨n,m,d,K,M,u,p,f⟩ := w
  obtain ⟨T,y⟩ := eventually_atTop.mp (signed m d n u)
  refine ⟨K,6*d-1,max T M,p,by omega,?_⟩
  intro N z
  obtain ⟨D,g,b,s⟩ := f N (by omega)
  obtain ⟨E,t,e⟩ := y N (by omega) D g b
  refine ⟨E,by rwa [show 6*d-1+1=6*d by omega],?_⟩
  intro A Q a h
  obtain ⟨j,l,c,o⟩ := s A Q a h
  have v : Run N K Q A := by
    refine ⟨?_,h⟩
    intro i k
    obtain ⟨r,b,_,_,_,x,y,z⟩ := a i k
    exact ⟨b,r,y,x,z⟩
  have r (i) (k : i≤ m+11) := (a (j+i) (by omega)).2.2.2.2.1
  have h' (i) (k : i< m+11) := (a (j+i) (by omega)).2.2.2.1
  obtain ⟨i,_,x,y⟩ := (e K Q A v j l r h' c).resolve_right o
  exact ⟨i,by omega,y⟩

#print axioms of_concentration
end
end SigmaShearwater
