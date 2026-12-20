import SigmaMossPaper
import SigmaShapeBoundsAll

/-! A signed hitting theorem from three marked inputs and a congruence on the inner interval. -/

/-! A subinterval of any longer segment of the same prime path inherits the bound on changes. -/

namespace SigmaMoss
noncomputable section
open Polynomial Filter Finset
open SigmaDyadic (Transfer)
open SigmaTurning (Walk Frame total Run Record)
open scoped Classical
local notation "K" => ZMod 5
attribute [local instance] five
variable {A B T : ℕ → ℕ} {L i k j N : ℕ} {F : ℕ → ℚ[X]} {G : ℕ → ℚ}
variable {Z : ℕ → Frame}
open SigmaRigidPaths (OnAny Matches points charts)
open SigmaShapeBounds (High Big Sizes)
variable {m d n : ℕ} {U : Finset (ℕ → Frame)} {C : Finset (Polynomial (ℤ[X]))}

def shifts (B A : ℕ → ℕ) (i k : ℕ) :=
  switches (fun t => B (i+t)) (fun t => A (i+t)) k

lemma inner (h : i≤ j) (g : j+k≤ i+L) : shifts B A j k≤ shifts B A i L := by
  unfold shifts switches
  apply card_le_card_of_injOn (fun t => j-i+t)
  · intro t e
    obtain ⟨p,q⟩ := mem_filter.mp e
    apply mem_filter.mpr
    rw [mem_range] at p
    refine ⟨mem_range.mpr (by change j-i+t<L;omega),?_⟩
    unfold stateAt at q ⊢
    dsimp only at q ⊢
    rwa [show i+(j-i+t)=j+t by omega,show i+(j-i+t+1)=j+(t+1) by omega]
  exact fun a _ b _ t => Nat.add_left_cancel t

lemma quad (v : Matches N L Z B A) (e : total (Z 0)=4) (n : 5≤ N) :
    switches B A L≤4 := by
  have p := v.2.1.nonlinear
  have d : total (charts Z 0)=4 := (p 0 (Nat.zero_le _)).chart_degree.trans e
  exact quartic n v.2.2 d v.1.run (fun i j => (p i j).record (v.1.fits i j))

#print axioms inner
#print axioms quad
end
end SigmaMoss

/-! After five changes, every surviving match has the large fifth-power profile on the entire common interval. -/

namespace SigmaMoss
noncomputable section
open Polynomial Filter Finset
open SigmaDyadic (Transfer)
open SigmaTurning (Walk Frame total Run Record)
open scoped Classical
local notation "K" => ZMod 5
attribute [local instance] five
variable {A B T : ℕ → ℕ} {L i k j N : ℕ} {F : ℕ → ℚ[X]} {G : ℕ → ℚ}
variable {Z : ℕ → Frame}
open SigmaRigidPaths (OnAny Matches points charts)
open SigmaShapeBounds (High Big Sizes)
variable {m d n : ℕ} {U : Finset (ℕ → Frame)} {C : Finset (Polynomial (ℤ[X]))}

lemma either (k : 5≤ N) (p : 32≤ d) (v : Matches N L Z B A) (u : Sizes N L d Z B A) :
    switches B A L≤4 ∨ ∀ i≤ L,High N d 5 (stateAt B A i) := by
  rcases v.2.1.types with ⟨e,_⟩|⟨e,_⟩
  · exact Or.inl (quad v e k)
  right
  intro i j
  have z := (v.1.degrees i j).trans e
  have t := v.2.1.nonlinear i j
  unfold SigmaRigidPaths.Nonlinear at t
  unfold total at z
  have s := v.1.run.row _ j
  have b : (Z i).2.natDegree=3 ∨ (Z i).1.natDegree=2 := by omega
  rcases b with b|b
  · have y := (u _ j).2
    rw [b] at y
    exact SigmaShapeBounds.large_a (by omega) p s (by decide : 2≤3) y
  have y := (u _ j).1
  rw [b] at y
  exact SigmaShapeBounds.large_q (by omega) p s y

lemma common (k : 5≤ N) (p : 32≤ d) (g : i≤2)
    (v : SigmaShapeBounds.Full N (m+2) d U (fun t => B (i+t)) (fun t => A (i+t)))
    (h : 5≤ shifts B A 2 m) :
    ∀ j,2≤ j → j≤ m+2 → N^(5*d-8) < (A j*B j^2)^d := by
  obtain ⟨Z,_,a,s⟩ := v
  rcases either k p a s with e|e
  · have b := inner (B:=B) (A:=A) (k:=m) (L:=m+2) g (by omega)
    exact (not_lt_of_ge (b.trans e) h).elim
  intro j l u
  have z := e (j-i) (by omega)
  unfold stateAt at z
  simpa only [High,show i+(j-i)=j by omega] using z

#print axioms either
#print axioms common
end
end SigmaMoss

/-! Three curve observations and five changes of the actual state residue force a signed hit away from the quintic boundary. -/

namespace SigmaMoss
noncomputable section
open Polynomial Filter Finset
open SigmaDyadic (Transfer)
open SigmaTurning (Walk Frame total Run Record)
open scoped Classical
local notation "K" => ZMod 5
attribute [local instance] five
variable {A B T : ℕ → ℕ} {L i k j N : ℕ} {F : ℕ → ℚ[X]} {G : ℕ → ℚ}
variable {Z : ℕ → Frame}
open SigmaRigidPaths (OnAny Matches points charts)
open SigmaShapeBounds (High Big Sizes)
variable {m d n : ℕ} {U : Finset (ℕ → Frame)} {C : Finset (Polynomial (ℤ[X]))}

theorem signed (m d n : ℕ) (h₀ : 1≤ m) (h₁ : 32≤ d) :
    ∀ᶠ N : ℕ in atTop,∀ C : Finset (Polynomial (ℤ[X])),
      C.card^(12*d)≤ N → (∀ Y∈C,SigmaAtlas.Bidegree n Y) →
      ∃ E : Finset (ℤ × ℤ),E.card^(6*d)≤ N^(6*d-1) ∧
      ∀ B A,Run N (m+4) B A → B 1%3=2 → B 2%3=2 →
        (∀ i≤2,OnAny C (B i) (A i)) →
        5≤ shifts B A 2 m →
        (∃ j,2≤ j ∧ j≤ m+2 ∧ (A j*B j^2)^d≤ N^(5*d-8)) →
        ∃ i≤2,((B (i+1):ℤ)-B i,(A (i+1):ℤ)-A i)∈E := by
  filter_upwards [SigmaShapeBounds.list (m+2) d n (by omega) h₁,
    eventually_ge_atTop 5] with N w p
  intro C b z
  obtain ⟨J,U,t,_,f⟩ := w C b z
  obtain ⟨E,r,s⟩ := SigmaAtlas.exceptional J
  refine ⟨E,(Nat.pow_le_pow_left r _).trans t,?_⟩
  rintro B A g v l k e ⟨j,q,y,a⟩
  obtain ⟨i,o,x⟩ := f B A g ⟨v,l⟩ k
  rcases x with x|x
  · have n := g.row (i+1) (by omega)
    exact ⟨i,o,s _ _ _ _ x n.primeQ n.primeA (g.step i (by omega))⟩
  exact (not_lt_of_ge a (common p h₁ o x e j q y)).elim

#print axioms signed
end
end SigmaMoss
