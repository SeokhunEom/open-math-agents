import SigmaPinePaper
import SigmaCrossIndependent

/-! The independent first pair and the rank of every continuation after one small cofactor product. -/

/-! The product on just the first edge bounds both cofactors in the cubic chart test. -/

namespace SigmaAspen
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Next Chain)
open SigmaTall (limit limit_spec high high_spec high_le)
variable {e d m n N M i j a q r b B x z h : ℕ}
variable {A Q : ℕ → ℕ} {S T : Finset ℕ}
open Polynomial
open SigmaRigidPaths (Seen Matches charts)
open SigmaTurning (Frame total)
variable {P : ℚ[X]} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
open SigmaAtlas (Bidegree)
open SigmaRigidPaths (OnAny)
variable {D : Finset (Polynomial (ℤ[X]))}
open SigmaCross (Edge cubic cubic_spec ceiling pool pool_bound minima charts_bound graph)

lemma other (h : Edge d e N q a r b) (w : d< e) : b ≤ SigmaCross.cubic e N := by
  have p := h.1.src.scale
  rw [cubic_spec (by omega)]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos p e)
  rw [←pow_add]
  have t := Nat.mul_le_mul_left (b^e) (Nat.pow_le_pow_left h.1.src.la.le e)
  rw [←mul_pow b a,mul_comm b a] at t
  exact t.trans (h.2.trans (Nat.pow_le_pow_right p (by omega)))

lemma chart_choice (w : d< e) (t : Matches N 3 Z Q A)
    (c : Edge d e N (Q 0) (A 0) (Q 1) (A 1)) :
    ∃ i≤1,SigmaCofactor.Direct (charts Z i) ∧
      A i ≤ ceiling e N (charts Z i).2.natDegree := by
  have u (i : ℕ) (b : i≤1) : A i ≤ cubic e N := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact c.cubic w
    exact other c w
  have s := t.2.1
  rcases s.types with ⟨g,_⟩|⟨_,f⟩
  · obtain ⟨i,b,k⟩ : ∃ i≤1,A i ≤ high e N := by
      rcases c.choose w with h|h
      · exact ⟨0,by decide,h⟩
      exact ⟨1,by decide,h⟩
    have a := s.nonlinear i (by omega)
    have j := a.chart_degree.trans ((t.1.degrees i (by omega)).trans g)
    change total (charts Z i)=4 at j
    rcases (show SigmaTurning.Model (charts Z i) from a.model) with ⟨p,_⟩|⟨p,h⟩
    · rw [total,p,natDegree_X] at j
      have y : (charts Z i).2.natDegree=2 := by omega
      exact ⟨i,b,⟨p,.inl y⟩,by rw [y];exact k⟩
    rw [total,p,h,natDegree_X] at j
    omega
  rcases f 0 (by decide) with ⟨p,h⟩|⟨p,h⟩
  · exact ⟨0,by decide,⟨p,.inr h⟩,by rw [h];exact u _ (by decide)⟩
  exact ⟨0+1,by decide,⟨p,.inr h⟩,by rw [h];exact u _ (by decide)⟩

#print axioms other
#print axioms chart_choice
end
end SigmaAspen

/-! A first-edge cofactor margin suffices for the moving-curve exclusion lists. -/

namespace SigmaAspen
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Next Chain)
open SigmaTall (limit limit_spec high high_spec high_le)
variable {e d m n N M i j a q r b B x z h : ℕ}
variable {A Q : ℕ → ℕ} {S T : Finset ℕ}
open Polynomial
open SigmaRigidPaths (Seen Matches charts)
open SigmaTurning (Frame total)
variable {P : ℚ[X]} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
open SigmaAtlas (Bidegree)
open SigmaRigidPaths (OnAny)
variable {D : Finset (Polynomial (ℤ[X]))}
open SigmaCross (Edge cubic cubic_spec ceiling pool pool_bound minima charts_bound graph)

lemma pool_mem (w : d< e) (m : Seen N 3 L Q A)
    (c : Edge d e N (Q 0) (A 0) (Q 1) (A 1)) :
    ∃ i≤1,(Q i,A i)∈pool e N L := by
  obtain ⟨Z,l,t⟩ := m
  obtain ⟨i,b,g,k⟩ := chart_choice w t c
  have u : SigmaThreeMin.Row N (Q i) (A i) := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact c.1.src
    exact c.1.dst
  have f : (Q i,A i)∈graph e N (charts Z i).2 :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le u.base),
      mem_range.mpr (Nat.lt_succ_of_le u.other)⟩,g.2,SigmaCofactor.evaluate t b g,k⟩
  refine ⟨i,b,mem_biUnion.mpr ⟨Z,l,?_⟩⟩
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact mem_union_left _ f
  exact mem_union_right _ f

lemma lists (v : 24≤ e) (w : d< e) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ D : Finset (Polynomial (ℤ[X])),
      D.card^(384*e) ≤ N → (∀ Y∈D,Bidegree n Y) →
      ∃ J E W : Finset (ℕ × ℕ),J.card^48≤ N^47 ∧ E.card^(32*e)≤ N^(32*e-1) ∧
        W.card^(32*e)≤ N^(32*e-1) ∧
        ∀ a q,Chain N 3 a q → Edge d e N (q 0) (a 0) (q 1) (a 1) → OnAny D (q 0) (a 0) →
          (q 0,a 0)∈J ∨ (q 0,a 0)∈E ∨ ∃ i≤1,(q i,a i)∈W := by
  filter_upwards [SigmaRigidPaths.family 3 (32*e) n (by decide) (by omega),
    minima v w n,charts_bound (by omega : 0< e) (by decide : 2≤2) (by decide),
    charts_bound (by omega : 0< e) (by decide : 2≤3) (by decide),
    eventually_ge_atTop (4^(32*e)),eventually_gt_atTop 0] with N t u a b r p
  intro D c l
  have s : D.card^(32*e) ≤ N := by
    rcases D.card.eq_zero_or_pos with h|h
    · rw [h,Nat.zero_pow (by omega)];omega
    exact (Nat.pow_le_pow_right h (by omega : 32*e≤384*e)).trans c
  rw [show 384*e=12*(32*e) by omega] at c
  obtain ⟨V,J,L,m,j,k,h,_⟩ := t D c l
  obtain ⟨E,f,g⟩ := u V _ s m
  have z : L.card^(32*e) ≤ N := by
    rcases L.card.eq_zero_or_pos with y|y
    · rw [y,Nat.zero_pow (by omega)];omega
    exact (Nat.pow_le_pow_right y (by omega : 32*e≤3*(32*e))).trans k
  refine ⟨J,E,pool e N L,j,f,pool_bound v p a b r z,?_⟩
  intro A Q c x o
  have y : SigmaTurning.Run N 3 Q A := by
    refine ⟨?_,c.2⟩
    intro i d
    obtain ⟨a,q,_,_,_,na,nq,w⟩ := c.1 i d
    exact ⟨q,a,nq,na,w⟩
  rcases h _ _ y o with i|i|i
  · exact .inl i
  · exact .inr (.inl (g _ _ _ _ x i))
  exact .inr (.inr (pool_mem w i x))

#print axioms pool_mem
#print axioms lists
end
end SigmaAspen

/-! A broad state at one marked edge supplies an independent pair over subpower lists. -/

namespace SigmaAspen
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
open SigmaTables (exps expansion witness)
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)
open SigmaLocalization (chart chart_mem)
open SigmaPackBox (Low Fit)
open SigmaCross (scope Edge budget)

structure Mark (d e N : ℕ) (a q : ℕ → ℕ) : Prop where
  chain : Chain N 3 a q
  first : Edge d e N (q 0) (a 0) (q 1) (a 1)

lemma Mark.enlarge {N : ℕ} (s : Mark d e N a q) :
    Mark (24*d) (24*e) N a q := by
  refine ⟨s.chain,s.first.1,?_⟩
  have f := Nat.pow_le_pow_left s.first.2 24
  rw [←pow_mul,←pow_mul,mul_comm e 24,
    show 2*(e+d)*24=2*(24*e+24*d) by omega] at f
  exact f

lemma away (l : Tendsto N u atTop) (v : 24≤ e) (w : d< e)
    (s : ∀ᶠ i in u,Mark d e (N i) (A i) (T i))
    (x : SigmaTables.Broad u N (start T A 0)) :
    SigmaCofactor.Away u N (atIndex T 0) (atIndex A 0) (384*e) := by
  intro n D k g
  obtain ⟨B,t⟩ := eventually_atTop.1 ((lists v w n).and k)
  choose! J E W j a b r using fun m (hm : B ≤ m) => (t m hm).1 (D m) (t m hm).2 (g m)
  have h : ∀ᶠ m in atTop,(J m).card^48 ≤ m^47 := eventually_atTop.2 ⟨B,j⟩
  have y : ∀ᶠ m in atTop,(E m).card^(32*e-1+1) ≤ m^(32*e-1) := by
    rw [show 32*e-1+1=32*e by omega]
    exact eventually_atTop.2 ⟨B,a⟩
  have z : ∀ᶠ m in atTop,(W m).card^(32*e-1+1) ≤ m^(32*e-1) := by
    rw [show 32*e-1+1=32*e by omega]
    exact eventually_atTop.2 ⟨B,b⟩
  have f : ∀ᶠ i in u,∀ j : Fin 2,start T A j i∉W (N i) :=
    eventually_all.mpr fun j => SigmaCofactor.forward (s.mono fun _ p => p.chain) x
      j (by omega) _ _ z
  filter_upwards [s,l.eventually (eventually_ge_atTop B),x 47 _ h,x _ _ y,f]
    with i c u₀ p q a₀
  intro o
  rcases r (N i) u₀ (A i) (T i) c.chain c.first o with m|m|⟨j,b,t⟩
  · exact p m
  · exact q m
  exact a₀ ⟨j,by omega⟩ t

lemma independent (l : Tendsto N u atTop) (k : d< e)
    (s : ∀ᶠ i in u,Mark d e (N i) (A i) (T i))
    (b : SigmaTables.Broad u N (start T A 0)) :
    Generic l (budget e) (pair u (atIndex A 0) (atIndex T 0)) :=
  SigmaCofactor.flipped (SigmaCofactor.generic l (away l (by omega : 24≤24*e)
    (by omega : 24*d<24*e) (s.mono fun _ p => p.enlarge) b))

#print axioms Mark.enlarge
#print axioms away
#print axioms independent
end
end SigmaAspen

/-! Independence over tables forces the initial square base to add to the state dimension. -/

namespace SigmaAspen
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
open SigmaSaving
open SigmaUltralog (N Z)
variable {u v : Ultrafilter ℕ} {I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (start obs view front base take Sample Entry witness modulus offset slope deg
  Offers Ready Row Paths bundle)
open SigmaLabels (scalars exactField)
open SigmaTables (Broad plain coords)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {T : Set (U u)} {A : Type} {s : ℕ → A → ℕ}

open SigmaLime (Tables)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCross (scope)
variable {d e r : ℕ}
local notation "A₀" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)

abbrev genes (u : Ultrafilter ℕ) (q a : ℕ → ℕ → ℕ) :=
  pair u (atIndex a 0) (atIndex q 0)

lemma strong (l : Tendsto lvl u atTop) (k : d< e)
    (m : ∀ᶠ n in u,Mark d e (lvl n) (a n) (q n))
    (b : Broad u lvl (start q a)) :
    AlgebraicIndependent (Tables l) (genes u q a) := by
  have a₁ : Broad u lvl (SigmaCofactor.start q a 0) :=
    b.map (fun p => p.2*p.1^2) (.of_forall fun _ => rfl)
  apply independent l k m a₁ plain
  refine ⟨fun _ => {()},?_,by simp⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa using hn

lemma first_axis (w : Paths u lvl q a) (p : AlgebraicIndependent (Tables w.top) (genes u q a)) :
    Y 0∉(adjoin (scalars w.top plain) {X}).acl := by
  intro z
  let G := Tables w.top
  let v := fun _ : Unit => X
  let K := (adjoin G (Set.range v)).acl
  have b : Y 0∈K := by
    have g : scalars w.top plain ≤ G := fun _ h => (SigmaLabels.le_tables
      (SigmaLookup.table u lvl plain (fun _ _ => ())) h).2
    refine SigmaMaple.enlarge g ?_
    rwa [show Set.range v={X} by simp [v]]
  have a₁ : A₀ 0∈K := by
    have s : X∈K := le_acl _ (subset_adjoin G _ ⟨(),rfl⟩)
    rw [SigmaCedar.initial_eq] at s
    have t := div_mem s (pow_mem b 2)
    rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ (w.prime 0))] at t
  have h : ∀ j,genes u q a j ∈ K := by
    rintro (_|_)
    · exact b
    exact a₁
  have v₀ := (SigmaCedar.compare (p:=v) p h).1
  simp at v₀

#print axioms strong
#print axioms first_axis
end
end SigmaAspen

/-! One cofactor product pays for the first square base and any later independent one. -/

namespace SigmaAspen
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
open SigmaSaving
open SigmaUltralog (N Z)
variable {u v : Ultrafilter ℕ} {I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (start obs view front base take Sample Entry witness modulus offset slope deg
  Offers Ready Row Paths bundle)
open SigmaLabels (scalars exactField)
open SigmaTables (Broad plain coords)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {T : Set (U u)} {A : Type} {s : ℕ → A → ℕ}

open SigmaLime (Tables)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCross (scope)
variable {d e r : ℕ}
local notation "A₀" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)

lemma margin {N : ℕ} {a q : ℕ → ℕ} {g : Fin 2 → ℕ}
    (k : d< e) (s : Mark d e N a q) (b : 256 ≤ N)
    (z : g 0=0) (l : N < q (g 1+1)) :
    (a 0*q 0^2)^e*N ≤ (N*q 0*∏ j,q (g j+1))^e := by
  rw [Fin.prod_univ_two,z,Nat.zero_add]
  calc
    _ = ((a 0*q 0)^e*N)*q 0^e := by rw [mul_right_comm,←mul_pow];congr 2;ring
    _ ≤ ((N^(e+d)*q 1^e)*N)*q 0^e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s.first.cost)
    _ = (N^(e+d+1))*(q 1^e*q 0^e) := by rw [pow_succ];ring
    _ ≤ (N^(e+e))*(q 1^e*q 0^e) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ = (N*q 0*(q 1*N))^e := by rw [pow_add,mul_pow,mul_pow,mul_pow];ring
    _ ≤ _ := by gcongr

lemma profit (w : Paths u lvl q a)
    (k : d< e) (m : ∀ᶠ n in u,Mark d e (lvl n) (a n) (q n))
    (g : Fin 2 → ℕ) (z : g 0=0) :
    ∀ᶠ n in u,Row g e (lvl n) (q n) (a n) := by
  filter_upwards [w.top.eventually (eventually_ge_atTop 256),w.run (univ.sup g+1),m] with n u₀ y p
  have v := chain_run (Nat.succ_pos _) u₀ y
  have c := fun j => v.row (g j) (Nat.lt_succ_of_le (le_sup (f:=g) (mem_univ j)))
  exact ⟨v.init,c,margin k p u₀ z (c 1).high⟩

#print axioms margin
#print axioms profit
end
end SigmaAspen

/-! The first step of a chronological basis is forced at a marked edge. -/

namespace SigmaAspen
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
open SigmaSaving
open SigmaUltralog (N Z)
variable {u v : Ultrafilter ℕ} {I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (start obs view front base take Sample Entry witness modulus offset slope deg
  Offers Ready Row Paths bundle)
open SigmaLabels (scalars exactField)
open SigmaTables (Broad plain coords)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {T : Set (U u)} {A : Type} {s : ℕ → A → ℕ}

open SigmaLime (Tables)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCross (scope)
variable {d e r : ℕ}
local notation "A₀" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)

lemma selected (w : Paths u lvl q a)
    (p : AlgebraicIndependent (Tables w.top) (genes u q a))
    {g : Fin m → ℕ} (o : StrictMono g) (y : ∀ j,g j< r)
    (f : ∀ t≤ r,∀ i< t,Y i∈
      (adjoin (scalars w.top plain) (insert X ((Y ∘ g) '' {j | g j< t}))).acl)
    (j : Fin m) (a₁ : j.val=0) : g j=0 := by
  by_contra n
  have r₁ : 1≤ r := (Nat.succ_le_of_lt (y j)).trans' (Nat.succ_le_succ (Nat.zero_le _))
  have v : {i | g i<1}=∅ := by
    ext i
    have h := o.monotone (show j≤ i from Fin.le_def.mpr (by omega))
    simp only [Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
    omega
  have x := f 1 r₁ 0 (by decide)
  rw [v,Set.image_empty,show insert X (∅ : Set (U u))={X} by ext; simp] at x
  exact first_axis w p x

#print axioms selected
end
end SigmaAspen

/-! One marked edge bounds the whole field of future observations by two generators. -/

namespace SigmaAspen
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
open SigmaSaving
open SigmaUltralog (N Z)
variable {u v : Ultrafilter ℕ} {I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (start obs view front base take Sample Entry witness modulus offset slope deg
  Offers Ready Row Paths bundle)
open SigmaLabels (scalars exactField)
open SigmaTables (Broad plain coords)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {T : Set (U u)} {A : Type} {s : ℕ → A → ℕ}

open SigmaLime (Tables)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCross (scope)
variable {d e r : ℕ}
local notation "A₀" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)

open SigmaMaple (chronology begin_at contains truncate_selection prior dependence enlarge)
variable (w : Paths u lvl q a)
include w

theorem short (b : Broad u lvl (start q a)) (k : d< e)
    (t : ∀ᶠ n in u,Mark d e (lvl n) (a n) (q n)) (r : ℕ) :
    ∃ (s : ℕ) (g : Fin s → ℕ),s<2 ∧
      ∀ i< r, Y i∈(adjoin (scalars w.top plain) (Set.range (bundle X Y g))).acl ∧
        A₀ i∈(adjoin (scalars w.top plain) (Set.range (bundle X Y g))).acl := by
  have v : Small u lvl plain plain := SigmaLookup.table u lvl plain (fun _ _ => ())
  obtain ⟨s,g,o,y,i,f⟩ := chronology (scalars w.top plain) r Y (begin_at w.top b v)
  refine ⟨s,g,?_,fun _ l => contains w f l⟩
  by_contra! bad
  obtain ⟨h,eq,p,u₀⟩ := truncate_selection bad (prior w o y f) i
  have z : h 0=0 := (eq 0).trans (selected w (strong w.top k t b) o y f _ rfl)
  have m := profit w k t h z
  refine dependence (by decide) (by omega : 0< e) w.top b v m p (SigmaLabels.arbitrary u₀ ?_)
  intro i
  refine SigmaDouble.nat_small w.top (a:=fun n => obs h q a n i) (k:=5) ?_
  filter_upwards [m] with n row
  cases i with
  | none => exact row.init.cap
  | some j => exact (row.cell j).x_cap

#print axioms short
end
end SigmaAspen

/-! Every three observations in the entire suffix satisfy an exact equation. -/

namespace SigmaAspen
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
open SigmaSaving
open SigmaUltralog (N Z)
variable {u v : Ultrafilter ℕ} {I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (start obs view front base take Sample Entry witness modulus offset slope deg
  Offers Ready Row Paths bundle)
open SigmaLabels (scalars exactField)
open SigmaTables (Broad plain coords)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {T : Set (U u)} {A : Type} {s : ℕ → A → ℕ}

open SigmaLime (Tables)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCross (scope)
variable {d e r : ℕ}
local notation "A₀" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)

theorem rank (w : Paths u lvl q a) (b : Broad u lvl (start q a))
    (k : d< e) (m : ∀ᶠ n in u,Mark d e (lvl n) (a n) (q n))
    (r : ℕ) (z : Fin 3 → U u)
    (y : ∀ j,z j ∈ (adjoin (exactField u lvl plain) ((Y '' Set.Iio r) ∪ (A₀ '' Set.Iio r))).acl) :
    ¬ AlgebraicIndependent (exactField u lvl plain) z := by
  intro v
  obtain ⟨s,g,t,j⟩ := short w b k m r
  let G := exactField u lvl plain
  have inc : scalars w.top plain ≤ G := inf_le_right
  have a₁ : (adjoin G ((Y '' Set.Iio r) ∪ (A₀ '' Set.Iio r))).acl ≤
      (adjoin G (Set.range (bundle X Y g))).acl := by
    apply acl_le_acl.mpr
    apply adjoin_le_iff.mpr
    rintro _ (⟨i,y,rfl⟩|⟨i,y,rfl⟩)
    · exact SigmaMaple.enlarge inc (j i y).1
    exact SigmaMaple.enlarge inc (j i y).2
  have p := (SigmaCedar.compare (p:=bundle X Y g) v (fun i => a₁ (y i))).1
  rw [Fintype.card_fin,Fintype.card_option,Fintype.card_fin] at p
  omega

#print axioms rank
end
end SigmaAspen
