import SigmaSkylarkPaper
import SigmaPloverPaper

/-! A graph obstruction on bounded tails of the ratio to the radical. -/

/-! Factor complexity can only decrease when projecting the ratio word onto a shifted cofactor word. -/

namespace SigmaStarling
noncomputable section
open Finset Filter SigmaExtension SigmaBlocks SigmaWarbler SigmaTurnstone
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaFantail (den)
variable {I E : Type} [Fintype E] [Fintype I]
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x : ℕ → ℕ} {f : ℕ → E}
variable {D : E → ℕ} {X Y : E → I}
open SigmaSkylark SigmaPlover SigmaWagtail
variable {b : ℕ}

lemma project_le (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (n b : ℕ) :
    factors (chunks x (a+b)) n ≤ factors (repeats x a) n := by
  let F : Word → Word := fun w t => block (w t)
  have e : Set.range (key (chunks x (a+b)) n) ⊆ F '' Set.range (key (repeats x a) n) := by
    rintro _ ⟨i,rfl⟩
    refine ⟨_,⟨b+i,rfl⟩,?_⟩
    funext j
    by_cases p : j < n
    · simp only [F,key,cut,p,↓reduceIte,project o]
      simp only [repeats,Nat.add_assoc]
    · simp [F,key,cut,p,block]
  have q := SigmaWarbler.finite h n
  exact (Set.ncard_le_ncard e (q.image F)).trans (Set.ncard_image_le q)

lemma project_low (o : Orbit x) (h : ∀ i,repeats x a i ≤ B)
    (z : ¬Superlinear (repeats x a)) (b : ℕ) : ¬Superlinear (chunks x (a+b)) := by
  intro u
  apply z
  exact tendsto_atTop_mono (fun n => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (project_le o h n b)) (Nat.cast_nonneg n)) u

#print axioms project_le
#print axioms project_low
end
end SigmaStarling

/-! Every sufficiently late shift of a low-complexity bounded-ratio counterexample has slow reduced denominators. -/

namespace SigmaStarling
noncomputable section
open Finset Filter SigmaExtension SigmaBlocks SigmaWarbler SigmaTurnstone
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaFantail (den)
variable {I E : Type} [Fintype E] [Fintype I]
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x : ℕ → ℕ} {f : ℕ → E}
variable {D : E → ℕ} {X Y : E → I}
open SigmaSkylark SigmaPlover SigmaWagtail
variable {b : ℕ}

theorem necessary (o : Orbit x) (h : ∀ i,repeats x a i ≤ B)
    (z : ¬Superlinear (repeats x a)) (y : B^4 < x (a+b)) :
    Large (chunks x (a+b)) ∧ Bounded (chunks x (a+b)) (B^2) ∧
    (∀ i,IsSquare (chunks x (a+b) i)) ∧ Slow (chunks x (a+b)) := by
  have w (i : ℕ) : repeats x (a+b) i ≤ B := by
    simpa only [repeats,Nat.add_assoc] using h (b+i)
  have e := SigmaPlover.tail o w y
  have p : Large (chunks x (a+b)) := fun i => (e i).1
  have r : Bounded (chunks x (a+b)) (B^2) :=
    fun i => ⟨Nat.zero_lt_of_lt (p i),(e i).2.1⟩
  refine ⟨p,r,fun i => (e i).2.2.1,?_⟩
  exact SigmaSkylark.slow (x:=fun i => x (a+b+i)) p r (fun _ i _ => (e i).2.2.2.2)
    (Nat.zero_lt_of_lt (o.pos _)) (project_low o h z b)

theorem balance (X Y : E → I) (d : ∀ i,0 < D i) (u : ∀ i,D i ≤ M) :
    ∃ K,∀ {x : ℕ → ℕ} {a B b : ℕ} {f : ℕ → E},
      Orbit x → (∀ i,repeats x a i ≤ B) → ¬Superlinear (repeats x a) → B^4 < x (a+b) →
      (∀ i,D (f i)=chunks x (a+b) i) → (∀ i,Y (f i)=X (f (i+1))) → Packed X Y D f K := by
  obtain ⟨K,r⟩ := SigmaSkylark.balance X Y d u
  refine ⟨K,fun {_ _ _ _ _} o h z y e w => ?_⟩
  obtain ⟨p,_,_,v⟩ := necessary o h z y
  exact r p e w v

#print axioms necessary
#print axioms balance
end
end SigmaStarling

/-! The graph obstruction at the exact iterate and residue assumptions of R2.H2. -/

namespace SigmaStarling
noncomputable section
open Finset Filter SigmaExtension SigmaBlocks SigmaWarbler SigmaTurnstone
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaFantail (den)
variable {I E : Type} [Fintype E] [Fintype I]
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x : ℕ → ℕ} {f : ℕ → E}
variable {D : E → ℕ} {X Y : E → I}
open SigmaSkylark SigmaPlover SigmaWagtail
variable {b : ℕ}

theorem direct (X Y : E → I) (d : ∀ i,0 < D i) :
    ∃ K,∀ (z : ℕ),1 < z →
      (∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] z=a*b → a.Coprime b →
        a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
      let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] z
      (∃ i,Squarefree (x i)) ∨ (∀ a B : ℕ,(∀ i,repeats x a i ≤ B) →
        Superlinear (repeats x a) ∨ ∀ b : ℕ,B^4 < x (a+b) →
          Slow (chunks x (a+b)) ∧
          ∀ f : ℕ → E,(∀ i,D (f i)=chunks x (a+b) i) →
            (∀ i,Y (f i)=X (f (i+1))) → Packed X Y D f K) := by
  obtain ⟨K,h⟩ := balance X Y d (M:=∑ i,D i)
    (fun i => Finset.single_le_sum (f:=D) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  refine ⟨K,fun z hz ok => ?_⟩
  intro x
  by_cases done : ∃ i,Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hz
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  refine Or.inr fun a B p => or_iff_not_imp_left.mpr fun v b u => ?_
  exact ⟨(necessary o p v u).2.2.2,fun _ e w => h o p v u e w⟩

#print axioms direct
end
end SigmaStarling
