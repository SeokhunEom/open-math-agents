import SigmaFoamProgram

/-! The same original seed field contains all divisors even at varying positions in a permitted subpower window. -/

namespace SigmaFoam
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaGale (Axis AtMost evaluates)
open SigmaDenominators (regular mem_regular nat_mem)
open SigmaHeavy (Rough)
open SigmaIntegralPaths (Whole Models)
open Polynomial
variable {u : Ultrafilter ℕ} {V a q r x b m y z : ℕ → ℕ} {l : Tendsto V u atTop}
variable {P : Derivation ℚ (U u) (U u)}
variable {f : Polynomial (constantField l)} {W : U u} {k n d : ℕ}
variable {F G H : ℕ → ℚ[X]} {J : ℕ → ℤ[X]}
open SigmaSail (Row Possible)
open SigmaTide (input output part geom Safe Actual step)
variable {A B D : ℕ → ℤ[X]} {c : ℕ → ℕ}
variable {I J₀ U₀ Q R : ℤ[X]} {L t n₀ c₀ b₀ q₀ r₀ y₀ z₀ : ℕ}
variable {w : ℤ} {ρ : ℝ}
open SigmaRange (Dash)
variable {Y : ℕ → ℕ → ℕ} {C₀ : ℕ → ℤ} {R₀ : ℕ → ℝ}
variable {E : ℕ → ℤ} {v : ℤ}
open SigmaIntegralPaths (within within_deg within_eval within_whole)
open SigmaDenominators (product product_pos product_small scaled)
variable {M p : ℕ → ℕ}

theorem recover (s : Seed l a) (z : N u (fun i => Y i 0)∈base l a)
    (d : AtMost l k (N u (fun i => Y i 0))) (j : Dash u V m)
    (h : ∀ᶠ i in u,Segment (V i) (m i) (Y i)) :
    SigmaSail.All u (base l a) (fun i => Y i (m i)) ∧
    N u (fun i => Y i (m i+1))∈base l a := by
  obtain ⟨D,g,o,J,v⟩ := normalize s z d
  obtain ⟨C,c,w⟩ := project v.seed j v.small v.deg v.value h j
  have u₀ := family_int (path_small l v.small c j)
    (w.mono fun i g => (g.state (m i) (by omega)).small)
    (w.mono fun i g => (g.state (m i) (by omega)).value)
  have r : ∀ᶠ i in u,Possible (V i) (Y i (m i)) (Y i (m i+1)) :=
    h.mono fun i t => (t (m i) le_rfl).2
  obtain ⟨n,p⟩ := u₀.degree
  have y := listed v.seed u₀.small p u₀.point (r.mono fun _ q => q.size)
  have t : N u (fun i => a i/D i)∈base l a := by
    have a₁ : N u D∈base l a := SigmaQuota.lower (constantField l) (variableAt u a)
      (SigmaTableFactor.constant l ⟨g.small l,1,by simpa using g 1⟩)
    have ga := g.mono (b:=fun i => a i%D i) (.of_forall fun i => (Nat.mod_lt _ (o i)).le)
    have a₂ : N u (fun i => a i%D i)∈base l a := SigmaQuota.lower (constantField l) (variableAt u a)
      (SigmaTableFactor.constant l ⟨ga.small l,1,by simpa using ga 1⟩)
    have eq : N u a=N u D*N u (fun i => a i/D i)+N u (fun i => a i%D i) := by
      rw [←N_mul,←N_add]
      exact N_eq (.of_forall fun i => (Nat.div_add_mod _ _).symm)
    have c := div_mem (sub_mem (show N u a∈base l a from SigmaQuota.enters _ _) a₂) a₁
    have nz : N u D≠0 := mk_ne_zero.mpr (.of_forall fun i => Nat.cast_ne_zero.mpr (o i).ne')
    rw [eq,add_sub_cancel_right,mul_div_cancel_left₀ _ nz] at c
    exact c
  exact SigmaGale.forward s r (SigmaDune.line_le (acl_acl _) (SigmaQuota.lower _ _) t y)

#print axioms recover
end
end SigmaFoam
