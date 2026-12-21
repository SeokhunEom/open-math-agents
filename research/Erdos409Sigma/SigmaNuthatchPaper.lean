import SigmaMagpiePaper

/-! A subsequence suffices at the finite place in the sparse comparison theorem. -/

/-! Vanishing along a subsequence already suffices in the locally finite case. -/

namespace SigmaNuthatch
noncomputable section
open Filter Finset Module SigmaPlume
open scoped NNReal Classical
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {I : Type} {j : ℕ → I} {c : I → K} {Z f : ℕ → K}

def Near {A : Type} (u : A → ℝ≥0) (x : ℕ → A) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∀ m : ℕ, ∃ n ≥ m, u (x n) < ε

def Return (w : Valuation K ℝ≥0) (Z : ℕ → K) (j : ℕ → I) (c : I → K) : Prop :=
  Near w (sums (fun n => Z n*c (j n)))

theorem series (s : Separates D F v) (g : Flat v F)
    (k : Flat w F) (b : ∀ a, w (D a) ≤ w a)
    (r : ∀ n, Local D F (f n)) (small : Vanish v f)
    (h : Near w (sums f)) : Vanish v (sums f) := by
  intro δ d
  obtain ⟨m,p⟩ := eventually_atTop.1 (small δ d)
  have low : v (sums f m) < δ := by
    by_contra! high
    obtain ⟨ε,u,e⟩ := separate s g k b (sums_local r m)
    obtain ⟨n,mn,dn⟩ := h ε u m
    obtain ⟨L,l⟩ := tail r d p mn
    have a := e _ L (l.trans_le high)
    rw [add_sub_cancel] at a
    exact dn.not_ge a
  filter_upwards [eventually_ge_atTop m] with n mn
  have a := (v.map_add _ _).trans_lt (max_lt low (tail r d p mn).2)
  rwa [add_sub_cancel] at a

lemma Near.bound {A : Type} {u : A → ℝ≥0} {x y : ℕ → A}
    (s : Near u x) (R : ℝ≥0) (p : ∀ n, u (y n) ≤ R*u (x n)) : Near u y := by
  intro δ d m
  obtain ⟨n,mn,b⟩ := s _ (div_pos d (show 0 < R+1 by positivity)) m
  refine ⟨n,mn,(p n).trans_lt ?_⟩
  rw [mul_comm]
  exact (mul_le_mul' le_rfl (show R ≤ R+1 by simp)).trans_lt
    ((lt_div_iff₀ (by positivity : 0 < R+1)).mp b)

omit [CharZero K] in
lemma Return.scale (s : Return w Z j c) (a : K) :
    Return w Z j (fun i => a*c i) := by
  apply Near.bound s (w a)
  intro n
  simp only [sums,mul_left_comm _ a,← Finset.mul_sum,map_mul,le_refl]

#print axioms Near
#print axioms Return
#print axioms series
#print axioms Near.bound
#print axioms Return.scale
end
end SigmaNuthatch

/-! A derivative and any one fixed linear combination stay small on the original subsequence. -/

namespace SigmaNuthatch
noncomputable section
open Filter Finset Module SigmaPlume
open scoped NNReal Classical
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {I : Type} {j : ℕ → I} {c : I → K} {Z f : ℕ → K}

lemma Return.derive (s : Return w Z j c) (k : ∀ i, D (Z i) = 0)
    (b : ∃ R : ℝ≥0, ∀ y, w (D y) ≤ R*w y) :
    Return w Z j (fun i => D (c i)) ∧
    ∀ a : K, Return w Z j (fun i => c i-a*D (c i)) := by
  obtain ⟨R,h⟩ := b
  let f := sums (fun i => Z i*c (j i))
  have e (n : ℕ) : sums (fun i => Z i*D (c (j i))) n = D (f n) := by
    simp only [f,sums,map_sum,D.leibniz,k,smul_eq_mul,mul_zero,add_zero]
  constructor
  · apply Near.bound s R
    intro n
    rw [e]
    exact h _
  intro a
  apply Near.bound s (max 1 (w a*R))
  intro n
  change w (sums _ n) ≤ _ * w (f n)
  have l : sums (fun i => Z i*(c (j i)-a*D (c (j i)))) n = f n-a*D (f n) := by
    rw [← e]
    simp only [f,sums,mul_sub,sum_sub_distrib,mul_left_comm _ a,← Finset.mul_sum]
  rw [l,sub_eq_add_neg]
  apply (w.map_add _ _).trans
  rw [w.map_neg,map_mul,max_mul_of_nonneg _ _ zero_le,one_mul,mul_assoc]
  exact max_le_max le_rfl (mul_le_mul' le_rfl (h _))

theorem core [Finite I] (s : Separates D F v) (g : Flat v F)
    (k : Flat w F) (b : ∀ a, w (D a) ≤ w a)
    (z : ∀ i, Eigen D F (Z i)) (f : Fixed D F) (p : Vanish v Z)
    (c₀ : ∃ y : K, y ≠ 0 ∧ ∀ i, Local D F (y*c i))
    (h : Return w Z j c) : Test v Z j c := by
  obtain ⟨y,hy,m⟩ := c₀
  apply Test.unscale hy
  exact series s g k b (fun i => (m (j i)).mul_eigen (z i) f)
    (p.tag j (fun i => y*c i)) (h.scale y)

#print axioms Return.derive
#print axioms core
end
end SigmaNuthatch

/-! Eliminate transcendental coefficients without combining two different subsequences. -/

namespace SigmaNuthatch
noncomputable section
open Filter Finset Module SigmaPlume
open scoped NNReal Classical
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {I : Type} {j₀ : ℕ → I} {c : I → K} {Z f : ℕ → K}

theorem descend (A : K → Prop) (detect : ∀ x, ¬ A x →
      ∃ P : Derivation ℚ K K, P x ≠ 0 ∧ (∀ j, P (Z j)=0) ∧
        ∃ R : ℝ≥0, ∀ y, w (P y) ≤ R*w y)
    (closed : ∀ b : I → K, (∀ i, A (b i)) → Return w Z j₀ b → Test v Z j₀ b)
    (S : Finset I) (cover : ∀ i, c i ≠ 0 → i ∈ S) (h : Return w Z j₀ c) :
    Test v Z j₀ c := by
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    by_cases z : ∀ i, c i = 0
    · rw [show c=(fun _ => 0) by exact funext z]
      exact Test.zero v Z j₀
    push Not at z
    obtain ⟨i,hi⟩ := z
    let b := fun j => (c i)⁻¹*c j
    have bw : Return w Z j₀ b := h.scale _
    apply Test.unscale (inv_ne_zero hi)
    change Test v Z j₀ b
    by_cases e : ∀ j, A (b j)
    · exact closed b e bw
    push Not at e
    obtain ⟨j,hj⟩ := e
    obtain ⟨P,p,k,r⟩ := detect _ hj
    let d := fun l => P (b l)
    obtain ⟨dw,dx⟩ := bw.derive k r
    have ne (t : I) (ht : d t ≠ 0) : c t ≠ 0 := by
      intro a
      apply ht
      simp [d,b,a]
    have dv : Test v Z j₀ d := by
      apply ih _ (erase_ssubset (cover i hi)) _ dw
      intro t ht
      refine mem_erase.mpr ⟨?_,cover _ (ne t ht)⟩
      intro u;subst t
      have idb : b i = 1 := inv_mul_cancel₀ hi
      exact ht (by rw [idb,P.map_one_eq_zero])
    let a := b j/d j
    apply Test.recover _ (dv.scale a)
    apply ih _ (erase_ssubset (cover j (ne j p))) _ (dx a)
    intro t ht
    refine mem_erase.mpr ⟨?_,cover _ ?_⟩
    · intro u;subst t
      apply ht
      rw [show a*d j=b j by exact div_mul_cancel₀ _ p,sub_self]
    · intro l
      apply ht
      simp [b,l]

#print axioms descend
end
end SigmaNuthatch

/-! The diagonal action detects returns at any fixed finite place in a countable sparse model. -/

namespace SigmaNuthatch
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}
open KaehlerDifferential SigmaOriole
variable {a : I → E} {b : Basis I E Ω[E⁄ℚ]}
open SigmaSparrow
variable {C F : IntermediateField ℚ K} {z r : I → K} {P : Derivation ℚ K K}
open SigmaMagpie

omit [CharZero K] in
lemma transport {T : Type} [Field T] {w₀ : T → ℝ≥0}
    {v₀ : Valuation K ℝ≥0} (ψ : K →+* T) (e : ∀ y,v₀ y=w₀ (ψ y))
    {Z' : ℕ → T} {c' : I → T} (a : ∀ n,ψ (Z n)=Z' n) (d : ∀ i,ψ (c i)=c' i) :
    Return v₀ Z j c ↔ Near w₀ (sums (fun i => Z' i*c' (j i))) := by
  simp only [Return,Near,sums,e,map_sum,map_mul,a,d]

set_option maxHeartbeats 700000 in
theorem horizontal [Finite I] (M : Model (rate V) φ)
    (f : S.Countable) (s : S ⊆ Pool (rate V) φ) (r : S ⊆ (ringOf l φ : Set K))
    (ht : t ∈ M.L) (tr : Transcendental ℚ t)
    (alg : ∀ x : K, IsAlgebraic (adjoin ℚ S) x) (gen : adjoin ℚ (S ∪ Set.range c)=⊤)
    (z : ∀ n,Z n ∈ Pool (rate V) φ) (g : Vanish (arch l M) Z)
    (h : Return (padic p l M) Z j c) : Test (arch l M) Z j c := by
  let _ := Fintype.ofFinite I
  have b : dSpan ℚ S=⊤ := dSpan_eq_top.mpr (top_unique fun x _ => mem_acl.mpr (alg x))
  obtain ⟨P,G,q,m,k,w,u⟩ := motion l M f s b ht tr
  have a (x : K) := transfer p l M q w (u x)
  let C := adjoin ℚ (neutral l M)
  have i := small_neutral l M
  have A := saturated (pool M) i (neutral_flat l M) m (fun x => (a x).1)
    (fun _ n e => subset_adjoin _ _ ⟨n,e⟩) (fun x => (a x).2.2.2) k
  have : FiniteDimensional (Ground C.toSubfield (saturate C (Pool (rate V) φ))) K :=
    dimension (s.trans (into C)) alg gen
  have o := SigmaSparrow.separates A (fun _ => SigmaSparrow.identity A _)
  refine SigmaNuthatch.core o (little_flat l M) (SigmaOriole.trivial p M)
    (fun x => (a x).2.1) (fun n => (a _).2.2.2 (z n))
    (fun x hx => m x (i hx)) g ?_ h
  obtain ⟨d,_,nd,e⟩ := scale_many (c:=c) (fun j₀ =>
    scale_one (alg (c j₀)) (fun _ => adjoined M r) (fun _ => closed M r)) univ
  refine ⟨d,nd,fun j₀ => local_action A (fun _ => little_whole l M)
    (fun x => (a x).2.2.1) (fun _ => positive M) (e j₀ (mem_univ _))⟩

#print axioms transport
#print axioms horizontal
end
end SigmaNuthatch

/-! Compare the two places by separating transverse derivatives from the algebraic case. -/

namespace SigmaNuthatch
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}
open KaehlerDifferential SigmaOriole
variable {a : I → E} {b : Basis I E Ω[E⁄ℚ]}
open SigmaSparrow
variable {C F : IntermediateField ℚ K} {z r : I → K} {P : Derivation ℚ K K}
open SigmaMagpie

set_option maxHeartbeats 650000 in
theorem lift_algebraic [Finite I] (M : Model (rate V) φ)
    (f : S.Countable) (hs : S ⊆ Pool (rate V) φ) (r : S ⊆ (ringOf l φ : Set K))
    (st : t ∈ S) (ht : t ∈ M.L) (tr : Transcendental ℚ t)
    (z : ∀ n, Z n ∈ adjoin ℚ S) (q : ∀ n,Z n ∈ Pool (rate V) φ)
    (g : Vanish (arch l M) Z) (a : ∀ i,IsAlgebraic (adjoin ℚ S) (c i))
    (h : Return (padic p l M) Z j c) : Test (arch l M) Z j c := by
  let E := adjoin ℚ (S ∪ Set.range c)
  have u : S ⊆ (E : Set K) := Set.subset_union_left.trans (subset_adjoin _ _)
  have w : adjoin ℚ S ≤ E := adjoin_le_iff.mpr u
  let b : I → E := fun i => ⟨c i,subset_adjoin _ _ (Or.inr ⟨i,rfl⟩)⟩
  let d : ℕ → E := fun n => ⟨Z n,w (z n)⟩
  let t' : E := ⟨t,u st⟩
  let ψ := φ.comp E.val.toRingHom
  have N : Model (rate V) ψ := ⟨M.lim,fun y => M.ht y.val⟩
  have e : pull E S ⊆ (ringOf l ψ : Set E) := fun _ hy => r hy
  have k : Transcendental ℚ t' := fun m => tr (m.algHom E.val)
  have l₁ : Return (padic p l N) d j b ↔ Return (padic p l M) Z j c :=
    transport E.val.toRingHom (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have l₂ : Test (arch l N) d j b ↔ Test (arch l M) Z j c :=
    restrict_test E.val.toRingHom (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  apply l₂.mp
  exact SigmaNuthatch.horizontal N (f.preimage E.val.injective)
    (fun _ hy => pool_pull E (hs hy)) e (t:=t') ht k (algebraic u (which S c a))
    (covering (S:=S) (c:=c) (u:=b) rfl (fun _ => rfl))
    (fun n => pool_pull E (q n)) g (l₁.mpr h)

open OAI.NumberTheory.Transcendence.FieldDerivation

theorem compare [Finite I] (M : Model (rate V) φ)
    (f : S.Countable) (hs : S ⊆ Pool (rate V) φ) (r : S ⊆ (ringOf l φ : Set K))
    (st : t ∈ S) (ht : t ∈ M.L) (tr : Transcendental ℚ t)
    (z : ∀ n, Z n ∈ adjoin ℚ S) (q : ∀ n,Z n ∈ Pool (rate V) φ)
    (g : Vanish (arch l M) Z)
    (gen : adjoin ℚ (S ∪ Set.range c)=⊤)
    (h : Return (padic p l M) Z j c) : Test (arch l M) Z j c := by
  let _ := Fintype.ofFinite I
  let E := adjoin ℚ S
  refine SigmaNuthatch.descend (fun x => IsAlgebraic E x) ?_
    (fun b => SigmaNuthatch.lift_algebraic M f hs r st ht tr z q g) univ (fun i _ => mem_univ i) h
  intro x hx
  obtain ⟨P,a⟩ := not_forall.mp fun u => hx (isAlgebraic_iff_deriv_zero.mpr u)
  let s := (Set.finite_range c).toFinset
  have u (y : K) : IsAlgebraic (adjoin ℚ (S ∪ ↑s)) y := by
    rw [←mem_acl,show (s : Set K)=Set.range c from Set.Finite.coe_toFinset _,gen]
    exact (⊤:IntermediateField ℚ K).le_acl mem_top
  exact ⟨P.restrictScalars ℚ,a,fun i => P.map_algebraMap ⟨Z i,z i⟩,
    vertical p l M s u hs _ (fun y hy => P.map_algebraMap ⟨y,subset_adjoin _ _ hy⟩)⟩

#print axioms lift_algebraic
#print axioms compare
end
end SigmaNuthatch

/-! Transport returns from the rational ultrapower to the sparse subfield. -/

namespace SigmaNuthatch
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
open SigmaNightjar
open SigmaMagpie

set_option maxHeartbeats 550000 in
lemma attach [Finite I] (l : Tendsto V u atTop)
    (f : S.Countable) (s : ∀ x ∈ S, Block l x) (r : t ∈ S)
    (ht : t ∈ Base l) (tr : Transcendental ℚ t)
    (q : ∀ n,Z n ∈ adjoin ℚ S) (z : ∀ n,Z n ≠ 0 ∧ Sparse u (rate V) (Z n))
    (a : ∀ i,c i ∈ small (rate_top l)) (g : Falls (value V) Z)
    (h : Near (SigmaOriole.norm p V) (sums (fun i => Z i*c (j i)))) :
    Falls (value V) (sums (fun i => Z i*c (j i))) := by
  let K := adjoin ℚ (S ∪ Set.range c)
  have k : S ⊆ (K:Set (U u)) := Set.subset_union_left.trans (subset_adjoin _ _)
  have M : Model (rate V) K.val.toRingHom := by
    apply model l
    rintro x (b|⟨i,rfl⟩)
    · exact (s _ b).1
    exact a _
  let t' : K := ⟨t,k r⟩
  let b : I → K := fun i => ⟨c i,subset_adjoin _ _ (Or.inr ⟨i,rfl⟩)⟩
  let d : ℕ → K := fun n => ⟨Z n,adjoin_le_iff.mpr k (q n)⟩
  have l₁ : Return (padic p l M) d j b ↔
      Near (SigmaOriole.norm p V) (sums (fun i => Z i*c (j i))) :=
    transport K.val.toRingHom (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have l₂ : Test (arch l M) d j b ↔ Falls (value V) (sums (fun i => Z i*c (j i))) :=
    restrict_sum K.val.toRingHom (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  apply l₂.mp
  have ff : (SigmaOriole.pull K S).Countable := f.preimage K.val.injective
  refine SigmaNuthatch.compare M ff ?_ ?_ (t:=t') r ht (fun h => tr (h.algHom K.val))
    (fun n => belongs k (q n)) ?_ g
    (covering (S:=S) (c:=c) (u:=b) rfl (fun _ => rfl)) (l₁.mpr h)
  · intro y hy
    have w := s y.val hy
    exact ⟨fun e => w.2.1 (congrArg Subtype.val e),w.2.2.1⟩
  · exact fun y hy => (s y.val hy).2.2.2
  · exact fun n => ⟨fun e => (z n).1 (congrArg Subtype.val e),(z n).2⟩

theorem countable [Finite I] (l : Tendsto V u atTop)
    (f : S.Countable) (s : ∀ x ∈ S, Block l x)
    (q : ∀ n,Z n ∈ adjoin ℚ S) (z : ∀ n,Z n ≠ 0 ∧ Sparse u (rate V) (Z n))
    (a : ∀ i,c i ∈ small (rate_top l)) (g : Falls (value V) Z)
    (h : Near (SigmaOriole.norm p V) (sums (fun i => Z i*c (j i)))) :
    Falls (value V) (sums (fun i => Z i*c (j i))) := by
  obtain ⟨t,m,w⟩ := parameter l
  have e : t ≠ 0 := fun u => w (u.symm ▸ isAlgebraic_zero)
  refine SigmaNuthatch.attach l (f.insert t) ?_ (Set.mem_insert _ _) m w
    (fun n => adjoin.mono ℚ _ _ (Set.subset_insert _ _) (q n)) z a g h
  rintro x (rfl|b)
  · exact ⟨little_le _ m,e,sparse_of_little _ m e,
      (SigmaOriole.whole_iff (l:=l)).mpr (whole_little _ m)⟩
  exact s _ b

#print axioms attach
#print axioms countable
end
end SigmaNuthatch

/-! A return along any subsequence at one finite place implies full vanishing at the real place. -/

namespace SigmaNuthatch
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
open SigmaNightjar
open SigmaMagpie

theorem arbitrary [Finite I] (l : Tendsto V u atTop)
    (z : ∀ n,Light l (Z n)) (a : ∀ i,c i ∈ small (rate_top l))
    (g : Falls (value V) Z)
    (h : Near (SigmaOriole.norm p V) (sums (fun i => Z i*c (j i)))) :
    Falls (value V) (sums (fun i => Z i*c (j i))) := by
  let S := Set.range (fun n => denom (Z n)) ∪ Set.range (fun n => denom (Z n)*Z n)
  have f : S.Countable := (Set.countable_range _).union (Set.countable_range _)
  refine SigmaNuthatch.countable l f ?_ ?_ (fun n => (z n).2) a g h
  · rintro _ (⟨n,rfl⟩|⟨n,rfl⟩)
    · exact (pair (z n)).1
    exact (pair (z n)).2
  intro n
  have w : denom (Z n) ∈ adjoin ℚ S := subset_adjoin _ _ (Or.inl ⟨n,rfl⟩)
  have e : denom (Z n)*Z n ∈ adjoin ℚ S := subset_adjoin _ _ (Or.inr ⟨n,rfl⟩)
  simpa only [inv_mul_cancel_left₀ (pair (z n)).1.2.1] using mul_mem (inv_mem w) e

#print axioms arbitrary
end
end SigmaNuthatch
