import SigmaCargoPattern

/-! Every sufficiently broad pattern yields equal-scale copies and a finite set of coefficient labels. -/

namespace SigmaCargo
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset
open SigmaTall (Step Slot Rows items array start independent reindex history triangular transfer
  Sample Samples Choice Accounts index exists_rows)
variable {width w : ℕ}
open SigmaTri (cl prior contained zero shared)

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a d y b : ℕ → (Step width) → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}

theorem Pattern.prohibit [Fintype A] {W : ℕ → ℕ} {C : ℝ}
    (h : Pattern w u V L r x a d y b) (l₀ : Tendsto W v atTop)
    (big : 2*(C+1) ≤ m) (lower : ∀ᶠ n in v,W n ≤ L (W n)^2)
    (sp : ∀ᶠ n in v,∀ j,0< s n j)
    (sm : ∀ᶠ n in v,log ((∏ j,s n j:ℕ):ℝ) ≤ C*rate W n)
    (q : ∀ j,Sum.elim (Z v (start p s r)) (Z v (array p x)) j ∈ small (rate_top l₀))
    (proj : ∀ j,Tendsto (p j) v u) (eq : ∀ j n,V (p j n)=W n)
    (e₀ : ∀ j,∀ c∈T,pull (proj j) c ∈ Hull (Z v s))
    (t : triangular T (SigmaUltralog.N u r) (Z u x) (Z u a))
    (td : earlier T (SigmaUltralog.N u r) (Z u x) (Z u d))
    (ai : independent v p s (items r x)) : False := by
  refine amplify (M:=L ∘ W) (y:=y) (b:=b) (d:=d) l₀ big lower sp sm ?_ ?_ (bundle (W:=W) (L:=L) h proj eq) ?_ q proj e₀ t td ai
  · exact eventually_all.mpr fun j => (proj j).eventually h.pos
  · apply eventually_all.mpr
    intro j
    filter_upwards [(proj j).eventually h.cap] with n hn
    rwa [Function.comp_apply,←eq j]
  apply eventually_all.mpr
  rintro i
  obtain ⟨⟨k,i⟩,rfl⟩ := toLex.surjective i
  filter_upwards [(proj k).eventually h.cell] with n hn
  rw [Function.comp_apply,←eq k]
  exact hn i
end

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a d y b : ℕ → (Step width) → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
open SigmaTables (constantField constants)
open SigmaBracketBound (base_iff finite_mem)
open SigmaTables (Broad plain coords)
open SigmaLookup (Small lookup read_mk)
open SigmaPaint (Sparse)
variable {J : Type} {c : ℕ → J} {f : ℕ → (Slot width) → ℕ} {t : ℕ → Sample}
variable {e : Samples u v V f T t}

lemma bounded_items {e : Samples u v V (items r x) T t} (z : Accounts e l s)
    (h : Pattern w u V L r x a d y b) (g : Fin m → Choice t) :
    ∀ j,Sum.elim (Z v (start (fun i => index t (g i)) s r))
      (Z v (array (fun i => index t (g i)) x)) j∈small (rate_top (e.top l)) := by
  have k (i : Fin m) (j : (Slot width)) :
      SigmaUltralog.N v (fun n => items r x (index t (g i) n) j)∈small (rate_top (e.top l)) := by
    apply SigmaDouble.nat_small (k:=width) (e.top l)
    filter_upwards [(e.projects (g i)).eventually h.bound] with n hn
    rw [←e.scale (g i)]
    exact hn j
  rintro ((j|i)|w)
  · exact z.bounded j
  · exact k i none
  exact k (ofLex w).1 (some (ofLex w).2)
end

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a d y b : ℕ → (Step width) → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
open SigmaTables (constantField constants)
open SigmaBracketBound (base_iff finite_mem)

theorem finite_base {r : U u} {x a : (Step width) → U u} (l : Tendsto V u atTop)
    (h : ∀ i,IsAlgebraic (adjoin (constants l) (insert r (x '' Set.Iio i))) (a i)) :
    ∃ T : Set (U u), T.Finite ∧ T ⊆ constants l ∧ earlier T r x a := by
  choose B b uB t using fun i => finite_mem
    ((base_iff (K:=constantField l) (A:=insert r (x '' Set.Iio i)) (x:=a i)).mp (h i))
  let T := (⋃ i,B i) ∩ (constants l : Set (U u))
  refine ⟨T,(Set.finite_iUnion b).inter_of_left _,Set.inter_subset_right,?_⟩
  intro i
  have s : B i ⊆ history T r x i := by
    intro c e
    rcases uB i e with g|g
    · exact .inl ⟨Set.mem_iUnion_of_mem i e,g⟩
    exact .inr g
  exact acl_mono (adjoin.mono ℚ _ _ s) (mem_acl.mpr (t i))
end

#print axioms Pattern.prohibit
#print axioms bounded_items
#print axioms finite_base
end
end SigmaCargo
