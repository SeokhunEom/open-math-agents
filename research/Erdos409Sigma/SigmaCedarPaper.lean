import SigmaBirchPaper
import SigmaDoubleAlgebraic
import SigmaDoubleFiberPacket
import SigmaDoublePick
import SigmaFlatCoverEvaluation
import SigmaLabelsRelation
import SigmaSavingConcentration
import SigmaWidePathSelect

/-! A bound on algebraic dimension over exact labels for arbitrary finite windows. -/

/-! An independent tuple avoids bounded lists indexed by its level and one shared label. -/

namespace SigmaCedar
noncomputable section
open Filter Finset Module MvPolynomial
open scoped Classical
open SigmaPaint (Sparse point)
open SigmaTables (Broad plain points coords)
open SigmaLabels (exactField Known)
open SigmaFlatCover (threshold limit cut Uncovered)
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ} {c : ℕ → J} {f : ℕ → H → ℕ}

abbrev Space (H : Type) (d : ℕ) := ↥(restrictDegree H ℚ d)

def test (d : ℕ) (x : H → ℕ) : Space H d →ₗ[ℚ] ℚ :=
  (aeval (point x)).toLinearMap.comp (Submodule.subtype _)

lemma avoid (g : AlgebraicIndependent (exactField u N c) (coords u f))
    (W : ℕ → J → Finset (Space H d)) (r : ∀ᶠ i in u,(W (N i) (c i)).card≤ L) :
    ∀ᶠ i in u,∀ p∈W (N i) (c i),p≠0 → test d (f i) p≠0 := by
  choose! A e using fun n j (b : (W n j).card≤ L) => SigmaWidePath.list (W n j) b
  have y : ∀ᶠ i in u,∀ t : Fin L,A (N i) (c i) t≠0 →
      test d (f i) (A (N i) (c i) t)≠0 := by
    rw [eventually_all]
    intro t
    by_contra no
    refine SigmaLabels.no_relation (d:=d) (P:=fun i => (A (N i) (c i) t).val)
      g ⟨fun n j => (A n j t).val,.of_forall fun _ => rfl⟩ ?_
    filter_upwards [Ultrafilter.eventually_not.mpr no] with i h
    push Not at h
    exact ⟨(A _ _ _).property,fun w => h.1 (Subtype.ext w),h.2⟩
  filter_upwards [r,y] with i b h
  intro p hp
  obtain ⟨t,rfl⟩ := e _ _ b _ hp
  exact h t

#print axioms avoid
end
end SigmaCedar

/-! A bounded list after applying the finite dimensional trimming estimate. -/

namespace SigmaCedar
noncomputable section
open Filter Finset Module MvPolynomial
open scoped Classical
open SigmaPaint (Sparse point)
open SigmaTables (Broad plain points coords)
open SigmaLabels (exactField Known)
open SigmaFlatCover (threshold limit cut Uncovered)
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ} {c : ℕ → J} {f : ℕ → H → ℕ}

lemma trim (S : Finset (H → ℕ)) {n : ℕ}
    (h : ∀ T ⊆ S,n^K ≤ T.card^(K+1) → ¬ Sparse (fun t : ↥T => t.val) d L) :
    ∃ W : Finset (Space H d),W.card ≤ 2^(limit (L+1) (finrank ℚ (Space H d))+1) ∧ 0 ∉ W ∧
      (Uncovered (test d) S W).card < threshold n K*(2*(L+1))^finrank ℚ (Space H d) := by
  apply SigmaFlatCover.cover (Nat.succ_pos _) (Nat.succ_pos _)
  intro T s w
  have e := h T s (SigmaFlatCover.trigger w)
  unfold SigmaPaint.Sparse at e
  push Not at e
  obtain ⟨p,t,v,b⟩ := e
  rw [Fintype.card_coe] at b
  refine ⟨⟨p,t⟩,fun z => v (congrArg Subtype.val z),b.trans_le (Nat.mul_le_mul (Nat.le_succ _) ?_)⟩
  have eq : cut (test d) T ⟨p,t⟩=T.filter (SigmaTables.vanishes p) := by
    ext i
    simp only [cut,mem_filter]
    rfl
  rw [eq]
  apply le_trans _ (SigmaSaving.filter_restrict T (SigmaTables.vanishes p))
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩

#print axioms trim
end
end SigmaCedar

/-! Algebraic independence over the exact label field suffices for arbitrarily sparse large packets. -/

namespace SigmaCedar
noncomputable section
open Filter Finset Module MvPolynomial
open scoped Classical
open SigmaPaint (Sparse point)
open SigmaTables (Broad plain points coords)
open SigmaLabels (exactField Known)
open SigmaFlatCover (threshold limit cut Uncovered)
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ} {c : ℕ → J} {f : ℕ → H → ℕ}

lemma sparse_fiber (l : Tendsto N u atTop) (g : AlgebraicIndependent (exactField u N c) (coords u f))
    (a : Broad u N f) (s : Small u N plain c) (b : ∀ᶠ i in u,∀ j,f i j< N i^m)
    {X : Set ℕ} (w : X∈u) (K d L B : ℕ) :
    ∃ n ≥ B,∃ j,∃ T ⊆ points f N {i | i∈X ∧ c i=j} m n,
      n^K ≤ T.card^(K+1) ∧ Sparse (fun t : ↥T => t.val) d L := by
  by_contra! h
  choose! W r z t using fun n j (p : B≤ n) =>
    trim (points f N {i | i∈X ∧ c i=j} m n) (n:=n) (h n p j)
  let R := fun n j => Uncovered (test d) (points f N {i | i∈X ∧ c i=j} m n) (W n j)
  have y := avoid g W ((l.eventually (eventually_ge_atTop B)).mono fun i e => r _ _ e)
  have x := SigmaDouble.broad_fiber (k:=2*K+1) a s R (by
    filter_upwards [eventually_ge_atTop B,SigmaFlatCover.allowance K
      ((2*(L+1))^finrank ℚ (Space H d))] with n hn rn
    exact fun j => (Nat.pow_le_pow_left (t n j hn).le _).trans rn.le)
  obtain ⟨i,hi,hb,hx,hy,hB⟩ :=
    ((show ∀ᶠ i in u, i∈X from Ultrafilter.mem_coe.mpr w).and
      (b.and (x.and (y.and (l.eventually (eventually_ge_atTop B)))))).exists
  apply hx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => mem_range.mpr (hb j),
    i,⟨hi,rfl⟩,rfl,rfl⟩,fun p hp => hy p hp (fun e => z _ _ hB (e ▸ hp))⟩

lemma packet (l : Tendsto N u atTop) (g : AlgebraicIndependent (exactField u N c) (coords u f))
    (a : Broad u N f) (s : Small u N plain c) (b : ∀ᶠ i in u,∀ j,f i j< N i^m)
    {X : Set ℕ} (w : X∈u) (K d L B : ℕ) :
    ∃ n ≥ B,∃ (j : J) (R : Type) (_ : Fintype R) (v : R → ℕ),
      (∀ t,(v t∈X ∧ c (v t)=j) ∧ N (v t)=n) ∧ Function.Injective (f ∘ v) ∧
      n^K ≤ (Fintype.card R)^(K+1) ∧ Sparse (f ∘ v) d L := by
  obtain ⟨n,k,j,T,p,vv,h⟩ := sparse_fiber l g a s b w K d L B
  choose v x y z using fun i : T => (mem_filter.mp (p i.property)).2
  have e : f ∘ v=Subtype.val := funext z
  refine ⟨n,k,j,T,inferInstance,v,fun t => ⟨x t,y t⟩,?_⟩
  rw [e,Fintype.card_coe]
  exact ⟨Subtype.val_injective,vv,h⟩

#print axioms sparse_fiber
#print axioms packet
end
end SigmaCedar

/-! A common affine congruence for any fixed number of observations. -/

namespace SigmaCedar
noncomputable section
open Filter Finset Module MvPolynomial
open scoped Classical
open SigmaPaint (Sparse point)
open SigmaTables (Broad plain points coords)
open SigmaLabels (exactField Known)
open SigmaFlatCover (threshold limit cut Uncovered)
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ} {c : ℕ → J} {f : ℕ → H → ℕ}
open SigmaDouble (Band relabel)
variable {a : ℕ → Option (Fin m) → ℕ}

def Rule (m : ℕ) (k K : ℕ) :=
  0 < K ∧ ∀ d c : ℕ,0< c → ∃ D L,∀ᶠ n : ℕ in atTop,
    ∀ {I : Type} [Fintype I] (f : I → Option (Fin m) → ℕ),
    Function.Injective f → (∀ i j,f i j ≤ n^6) →
    n^K ≤ (Fintype.card I)^(K+1) → SigmaPaint.Sparse f D L →
    SigmaSieveHash.Hashed f none n k K d c

abbrev Sample (m : ℕ) := ℕ × ℕ × ℕ × (Fin m → ℕ) × (Σ r : ℕ,Fin (r+1) → ℕ)
abbrev deg (t : Sample m) := t.1
abbrev modulus (t : Sample m) := t.2.1
abbrev offset (t : Sample m) := t.2.2.1
abbrev slope (t : Sample m) := t.2.2.2.1
abbrev Entry (t : Sample m) := Fin (t.2.2.2.2.1+1)
abbrev witness (t : Sample m) : Entry t → ℕ := t.2.2.2.2.2

def line (B : ℕ) (k : Fin m → ℕ) (x : Option (Fin m) → ℕ) :=
  B + x none + ∑ j,k j*x (some j)

structure Uniform (N : ℕ → ℕ) (a : ℕ → Option (Fin m) → ℕ) (c : ℕ → J)
    (k K : ℕ) (t : Sample m) : Prop where
  common : ∀ i j,N (witness t i)=N (witness t j)
  label : ∀ i j,c (witness t i)=c (witness t j)
  band : ∀ i,Band (N (witness t i)) k K (modulus t)
  off : offset t < modulus t
  small : ∀ j,slope t j < modulus t
  div : ∀ i,modulus t ∣ line (offset t) (slope t) (a (witness t i))
  sparse : Sparse (a ∘ witness t) (deg t) 2

set_option maxHeartbeats 800000 in
lemma samples (l : Tendsto N u atTop) (g : AlgebraicIndependent (exactField u N c) (coords u (a)))
    (a' : Broad u N (a)) (s : Small u N plain c)
    (b : ∀ᶠ i in u,∀ j,a i j< N i^6) (h : Rule m k K)
    {X : Set ℕ} (w : X∈u) (d : ℕ) :
    ∃ t,Uniform N a c k K t ∧ d=deg t ∧ ∀ i,witness t i∈X := by
  obtain ⟨D,L,p⟩ := h.2 d 2 (by decide)
  obtain ⟨B,bh⟩ := eventually_atTop.1 (p.and (eventually_ge_atTop 1))
  obtain ⟨n,y,j,I,ii,f,z,v,r,t⟩ := packet l g a' s b
    (show X ∩ {i | ∀ j,a i j< N i^6}∈u from inter_mem w (Ultrafilter.mem_coe.mp b))
    K D L B
  have bn (i : I) (j : Option (Fin m)) : (a ∘ f) i j ≤ n^6 := by
    rw [← (z i).2]
    exact ((z i).1.1.2 j).le
  obtain ⟨M,R,rr,e,mp,_,ml,mu,mf,_,size,sp,o,C,ob,ct,cs,hc⟩ := (bh n y).1 (a ∘ f) v bn r t
  have pos : 0< Fintype.card R := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,zero_pow (by omega : K+2≠0)] at size
    exact (not_lt.mpr size) (bh n y).2
  obtain ⟨m,em⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let E : Fin (m+1) ≃ R := (Fintype.equivFinOfCardEq em).symm
  let F := fun i => f (e (E i))
  have level (i) : N (F i)=n := (z (e (E i))).2
  have same (i) : c (F i)=j := (z (e (E i))).1.2
  refine ⟨(d,M,o,(fun j => C (some j)),⟨m,F⟩),⟨fun i j => (level i).trans (level j).symm,
    fun i j => (same i).trans (same j).symm,?_,ob,(fun j => cs (some j)),?_,relabel E ((a ∘ f) ∘ e) sp⟩,
    rfl,fun i => (z (e (E i))).1.1.1⟩
  · intro i
    change Band (N (F i)) k K M
    rw [level]
    exact ⟨mp,ml,mu,mf⟩
  intro i
  have w' := hc (E i)
  rw [Fintype.sum_option,ct,one_mul,←add_assoc] at w'
  exact w'

#print axioms samples
end
end SigmaCedar

/-! Every individual choice of a row projects to the original ultrafilter. -/

namespace SigmaCedar
noncomputable section
open Filter Finset Module MvPolynomial
open scoped Classical
open SigmaPaint (Sparse point)
open SigmaTables (Broad plain points coords)
open SigmaLabels (exactField Known)
open SigmaFlatCover (threshold limit cut Uncovered)
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ} {c : ℕ → J} {f : ℕ → H → ℕ}
open SigmaDouble (Band relabel)
variable {a : ℕ → Option (Fin m) → ℕ}

def refineRows (u : Ultrafilter ℕ) (t : ℕ → Sample m) : Filter ℕ where
  sets := {Y | ∃ X∈u,∃ D,∀ i,D ≤ deg (t i) → (∀ j,witness (t i) j∈X) → i∈Y}
  univ_sets := ⟨Set.univ,Filter.univ_mem,0,fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro A B ⟨X,hx,D,h⟩ s
    exact ⟨X,hx,D,fun i b v => s (h i b v)⟩
  inter_sets := by
    rintro A B ⟨X,hx,D,h⟩ ⟨Y,hy,E,g⟩
    exact ⟨X ∩ Y,inter_mem hx hy,max D E,fun i b v => ⟨h i (le_of_max_le_left b)
      (fun j => (v j).1),g i (le_of_max_le_right b) (fun j => (v j).2)⟩⟩

theorem selectRows (l : Tendsto N u atTop) {Y : Set ℕ} (hy : Y∈u)
    (g : AlgebraicIndependent (exactField u N c) (coords u (a)))
    (a' : Broad u N (a)) (s : Small u N plain c)
    (b : ∀ᶠ i in u,∀ j,a i j< N i^6) (h : Rule m k K) :
    ∃ (v : Ultrafilter ℕ) (t : ℕ → Sample m),(∀ i,Uniform N a c k K (t i) ∧ ∀ j,witness (t i) j∈Y) ∧
      Tendsto (fun i => deg (t i)) v atTop ∧
      ∀ f : ∀ i,Entry (t i),Tendsto (fun i => witness (t i) (f i)) v u := by
  let T := {t : Sample m // Uniform N a c k K t ∧ ∀ j,witness t j∈Y}
  obtain ⟨t₀,u₀,_,y₀⟩ := samples l g a' s b h hy 0
  let : Nonempty T := ⟨⟨t₀,u₀,y₀⟩⟩
  obtain ⟨r,e⟩ := exists_surjective_nat T
  let t := fun i => (r i).val
  have : (refineRows u t).NeBot := by
    rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    rintro ⟨X,hx,D,m⟩
    obtain ⟨z,p,q,w⟩ := samples l g a' s b h (X:=X ∩ Y) (inter_mem hx hy) D
    obtain ⟨i,hi⟩ := e ⟨z,p,fun i => (w i).2⟩
    have q' : t i=z := congrArg Subtype.val hi
    apply m i
    · rw [q']
      exact q.le
    rw [q']
    exact fun i => (w i).1
  refine ⟨Ultrafilter.of (refineRows u t),t,fun i => (r i).property,?_,?_⟩
  · apply tendsto_atTop.2
    intro D
    exact Ultrafilter.of_le _ (show {i | D ≤ deg (t i)}∈refineRows u t from
      ⟨Set.univ,Filter.univ_mem,D,fun _ v _ => v⟩)
  intro f X hx
  exact Ultrafilter.of_le _ (show {i | witness (t i) (f i)∈X}∈refineRows u t from
    ⟨X,Ultrafilter.mem_coe.mp hx,0,fun i _ v => v (f i)⟩)

#print axioms selectRows
end
end SigmaCedar

/-! A selected state may be algebraic in all starting states and strictly earlier selected primes. -/

namespace SigmaCedar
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
variable {A I J K R : Type} [Field K] [CharZero K]
variable {s : A → K} {X z : I → K} {q a : J → K} {Q B : K} {c : R → K}
variable {d : Axis A I J → Derivation ℚ K K} {π : I → R → J}
variable [LinearOrder J]

structure Early (X : I → K) (q a : J → K) : Prop where
  qnz : ∀ j,q j≠0
  prior : ∀ j,a j*q j^2∈(adjoin ℚ (Set.range X ∪ q '' Set.Iio j)).acl

lemma Early.mem (e : Early X q a) (s : A → K) (j : J) :
    a j ∈ Hull (join s X q) := by
  have g := axis (join s X q)
  rw [← mul_div_cancel_right₀ (a j) (pow_ne_zero 2 (e.qnz j))]
  apply div_mem _ (pow_mem (g (.inr (.inr j))) _)
  refine acl_mono (adjoin.mono ℚ _ _ ?_) (e.prior j)
  rintro _ (⟨i,rfl⟩|⟨i,_,rfl⟩)
  · exact ⟨.inr (.inl i),rfl⟩
  exact ⟨.inr (.inr i),rfl⟩

lemma Early.fixed (e : Early X q a) (h : Coordinates (join s X q) d)
    (i j : J) (l : j ≤ i) : d (.inr (.inr i)) (a j * q j^2) = 0 := by
  apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp (e.prior j))
  rintro _ (⟨t,rfl⟩|⟨k,r,rfl⟩)
  · simpa only [SigmaSaving.join,Sum.elim_inr,Sum.elim_inl,Sum.inr.injEq,reduceCtorEq,↓reduceIte]
      using h.dual (.inr (.inr i)) (.inr (.inl t))
  have neq : i≠k := ((show k< j from r).trans_le l).ne'
  simpa only [SigmaSaving.join,Sum.elim_inr,Sum.inr.injEq,neq,↓reduceIte]
    using h.dual (.inr (.inr i)) (.inr (.inr k))

#print axioms Early.mem
#print axioms Early.fixed
end
end SigmaCedar

/-! The same logarithmic estimate applies to a chronological algebraic selection. -/

namespace SigmaCedar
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
open ArithmeticJacobian
open SigmaUltralog (Z N)
variable {A I J : Type} {u : Ultrafilter ℕ}
variable {s : ℕ → A → ℕ} {X r z : ℕ → I → ℕ} {q a y b : ℕ → J → ℕ}
variable {Q lvl : ℕ → ℕ} {H : ℕ → ℝ}
variable [Fintype A] [Fintype I] [Fintype J]
variable [LinearOrder J] {R : Type} [Fintype R]

theorem saving (e : ∀ n, Box (lvl n) (Q n) (s n) (X n) (r n) (z n) (q n)
      (a n) (y n) (b n))
    (l : Tendsto lvl u atTop) (sp : ∀ n i, s n i ≤ lvl n)
    (xp : ∀ n i, X n i ≤ lvl n^5)
    (v : AlgebraicIndependent ℚ (roots u s X q))
    (t : Early (Z u X) (Z u q) (Z u a))
    {B : U u} {c : R → U u} {π : I → R → J}
    (g : Quotients (Z u s) (N u Q) B c (Z u X) (Z u z) (Z u q) π)
    (w : ∀ n,rate lvl n ≤ balance (Q n) (s n) (X n) (r n) (y n)) : False := by
  have f : Boxes u lvl Q s X r z q a y b := .of_forall e
  have k : ∀ i,roots u s X q i ∈ small (rate_top l) := by
    rintro (i|i|j)
    · exact SigmaSieve.moderate (U₀:=lvl) (m:=1) (rate_top l) (z:=fun n => s n i)
        (fun n => (e n).par i) (fun n => by rw [pow_one]; exact sp n i)
    · exact SigmaSieve.moderate (U₀:=lvl) (m:=5) (rate_top l) (z:=fun n => X n i)
        (fun n => (e n).state i) (fun n => xp n i)
    exact SigmaSieve.moderate (U₀:=lvl) (m:=5) (rate_top l) (z:=fun n => q n j)
      (fun n => ((e n).step j).xp) (fun n => ((e n).step j).x_cap)
  obtain ⟨d,h⟩ := coordinates v
  have p := f.bound (rate_top l) k d h (t.mem _) g.mem (g.dual h) (t.fixed h)
    (ε:=1/2) (by norm_num)
  obtain ⟨n,bn,ln⟩ := (p.and ((rate_top l).eventually
    (eventually_gt_atTop (2*charge ℚ ℚ)))).exists
  linarith [w n]

#print axioms saving
end
end SigmaCedar

/-! Congruence data at any selected input positions, with their own successors. -/

namespace SigmaCedar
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
open SigmaRank (Cell)
variable {u : Ultrafilter ℕ} {A I : Type} {m : ℕ} {h : Fin m → ℕ}
variable {M D Q B : ℕ} {c : Fin m → ℕ} {q a : I → ℕ → ℕ}

def record (h : Fin m → ℕ) (q a : ℕ → ℕ) : Option (Fin m) → ℕ
  | none => initial q a
  | some j => q (h j)

structure Row (h : Fin m → ℕ) (D M : ℕ) (q a : ℕ → ℕ) : Prop where
  init : Cell M (q 0) (a 0) (q 1) (a 1)
  cell : ∀ j,Cell M (q (h j)) (a (h j)) (q (h j+1)) (a (h j+1))
  margin : initial q a^D*M ≤ (M*q 0*∏ j,q (h j+1))^D

lemma Row.pos {q a : ℕ → ℕ} (r : Row h D M q a) : 0< initial q a :=
  Nat.mul_pos r.init.ap (pow_pos r.init.xp _)

structure Family (h : Fin m → ℕ) (D M Q B : ℕ) (c : Fin m → ℕ)
    (q a : I → ℕ → ℕ) : Prop where
  pos : 0 < Q
  le : Q ≤ M
  gain : ∀ i,log (M:ℝ) ≤ (2*(D:ℝ))*(log (Q:ℝ)+log (q i 0:ℝ)-log (initial (q i) (a i):ℝ)+
    ∑ j, log (q i (h j+1):ℝ))
  intercept : B < Q
  coef : ∀ i,c i < Q
  row : ∀ i,Row h D M (q i) (a i)
  div : ∀ i,Q ∣ line B c (record h (q i) (a i))

variable (p : Family h D M Q B c q a)
include p

lemma Family.bounds (j : Params m) : 0 < params Q B c j ∧ params Q B c j ≤ M := by
  rcases j with _|_|i
  · exact ⟨p.pos,p.le⟩
  · exact ⟨Nat.succ_pos _,p.intercept.trans_le p.le⟩
  exact ⟨Nat.succ_pos _,(p.coef i).trans_le p.le⟩

lemma Family.box (s : A → ℕ) (sp : ∀ i,0 < s i) :
    Box M Q s (fun i => initial (q i) (a i)) (fun i => q i 0)
      (fun i => line B c (record h (q i) (a i)) / Q)
      (fun j : Steps I m => q (ofLex j).1 (h (ofLex j).2))
      (fun j => a (ofLex j).1 (h (ofLex j).2))
      (fun j => q (ofLex j).1 (h (ofLex j).2+1))
      (fun j => a (ofLex j).1 (h (ofLex j).2+1)) := by
  refine ⟨p.pos,p.le,sp,fun i => (p.row i).init.px,fun i => (p.row i).init.low,
    fun i => ⟨_,(p.row i).init.ap,rfl⟩,?_,fun j => (p.row (ofLex j).1).cell _⟩
  intro i
  have t := Nat.mul_div_cancel' (p.div i)
  by_contra! w
  rw [Nat.eq_zero_of_le_zero w,mul_zero] at t
  have e := (p.row i).pos
  simp only [line,record] at t
  omega

#print axioms Family.bounds
#print axioms Family.box
end
end SigmaCedar

/-! Selected rows are independent in chronological order and have the required integral coordinates. -/

namespace SigmaCedar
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
variable {u : Ultrafilter ℕ} {A I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl Q B : ℕ → ℕ} {s : ℕ → A → ℕ} {q a : ℕ → I → ℕ → ℕ} {c : ℕ → Fin m → ℕ}

abbrev front (h : Fin m → ℕ) (q : ℕ → I → ℕ → ℕ) (n : ℕ) (j : Steps I m) :=
  q n (ofLex j).1 (h (ofLex j).2)
abbrev back (h : Fin m → ℕ) (q : ℕ → I → ℕ → ℕ) (n : ℕ) (j : Steps I m) :=
  q n (ofLex j).1 (h (ofLex j).2 + 1)
abbrev shares (h : Fin m → ℕ) (Q B : ℕ → ℕ) (c : ℕ → Fin m → ℕ)
    (q a : ℕ → I → ℕ → ℕ) (n : ℕ) (i : I) :=
  line (B n) (c n) (record h (q n i) (a n i)) / Q n

lemma independent (v : AlgebraicIndependent ℚ (Z u (fun n =>
    Sum.elim (fun p : I × Option (Fin m) => record h (q n p.1) (a n p.1) p.2) (s n)))) :
    AlgebraicIndependent ℚ (roots u s (starts q a) (front h q)) := by
  convert! v.comp (address m) (address_injective m) using 1
  funext j
  rcases j with i|i|i <;> rfl

lemma quot (e : ∀ n,Family h D (lvl n) (Q n) (B n) (c n) (q n) (a n))
    (t : ∀ i,Z u (data Q B c) i ∈ Hull (Z u s)) :
    Quotients (Z u s) (N u Q) (N u B) (Z u c) (Z u (starts q a))
      (Z u (shares h Q B c q a)) (Z u (front h q)) atStep := by
  refine ⟨N_ne u (fun n => (e n).pos),t none,shift_back (B:=B) (t (some none)),?_,?_⟩
  · intro i
    exact shift_back (B:=fun n => c n i) (t (some (some i)))
  intro i
  exact lift_affine u (Q:=Q) (B:=B) (X:=fun n => starts q a n i)
    (z:=fun n => shares h Q B c q a n i) (c:=c) (q:=fun n j => q n i (h j))
    (fun n => Nat.mul_div_cancel' ((e n).div i))

#print axioms independent
#print axioms quot
end
end SigmaCedar

/-! Enough independent rows contradict the margin even when selected positions are not consecutive. -/

namespace SigmaCedar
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
variable {u : Ultrafilter ℕ} {A I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl Q B : ℕ → ℕ} {s : ℕ → A → ℕ} {q a : ℕ → I → ℕ → ℕ} {c : ℕ → Fin m → ℕ}
variable [Fintype A] [Fintype I] [LinearOrder I]

theorem conflict (dp : 0 < D) (l : Tendsto lvl u atTop)
    (e : ∀ n,Family h D (lvl n) (Q n) (B n) (c n) (q n) (a n))
    (sp : ∀ n i,0 < s n i ∧ s n i ≤ lvl n)
    (g : ∀ i,Z u (data Q B c) i ∈ Hull (Z u s))
    (p : Early (Z u (starts q a)) (Z u (front h q)) (Z u (front h a)))
    (count : 2*D*(Fintype.card A+1) ≤ Fintype.card I)
    (v : AlgebraicIndependent ℚ (Z u (fun n =>
      Sum.elim (fun p : I × Option (Fin m) => record h (q n p.1) (a n p.1) p.2) (s n)))) :
    False := by
  apply saving (Q:=Q) (s:=s) (X:=starts q a) (r:=first q) (z:=shares h Q B c q a)
    (q:=front h q) (a:=front h a) (y:=back h q) (b:=back h a)
    (fun n => (e n).box (s n) (fun i => (sp n i).1)) l (fun n i => (sp n i).2)
    (fun n i => ((e n).row i).init.cap) (independent v) p (quot e g)
  intro n
  exact total (m:=m) (y:=back h q n) (X:=starts q a n) (r:=first q n)
    (s:=s n) (Q:=Q n) dp ((e n).pos.trans_le (e n).le)
    (fun i => (sp n i).1) (fun i => (sp n i).2) count (e n).gain

#print axioms conflict
end
end SigmaCedar

/-! Algebraicity at the original sample transfers to every family of rows projected to it. -/

namespace SigmaCedar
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

abbrev start (q a : ℕ → ℕ → ℕ) (n : ℕ) := initial (q n) (a n)
abbrev obs (h : Fin m → ℕ) (q a : ℕ → ℕ → ℕ) (n : ℕ) := record h (q n) (a n)
abbrev view (q : ℕ → ℕ → ℕ) (f : I → ℕ → ℕ) (n : ℕ) (i : I) := q (f i n)

def Prior (u : Ultrafilter ℕ) (h : Fin m → ℕ) (q a : ℕ → ℕ → ℕ) :=
  ∀ j,Z u a (h j)*Z u q (h j)^2 ∈
    (adjoin ℚ (insert (N u (start q a)) ((Z u q ∘ h) '' Set.Iio j))).acl

lemma prior_rows [LinearOrder I] (p : Prior u h q a)
    (f : I → ℕ → ℕ) (g : ∀ i,Tendsto (f i) v u)
    (r : ∀ n i,Row h D (lvl n) (q (f i n)) (a (f i n))) :
    Early (Z v (starts (view q f) (view a f))) (Z v (front h (view q f)))
      (Z v (front h (view a f))) := by
  constructor
  · intro j
    exact N_ne v (y:=fun n => front h (view q f) n j)
      (fun n => ((r n (ofLex j).1).cell (ofLex j).2).xp)
  intro w
  obtain ⟨⟨i,j⟩,rfl⟩ := toLex.surjective w
  have z := SigmaDouble.mapped (pull (g i)) (p j)
  have ev (x : ℕ → ℕ → ℕ) : pull (g i) (Z u x (h j)) =
      Z v (front h (view x f)) (toLex (i,j)) := pull_at (g i) (fun n => x n (h j))
  rw [map_mul,map_pow,ev,ev] at z
  refine acl_mono (adjoin.mono ℚ _ _ ?_) z
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with (rfl|⟨k,l,rfl⟩)
  · exact .inl ⟨i,(pull_at (g i) (start q a)).symm⟩
  exact .inr ⟨atStep i k,Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,l⟩),
    (pull_at (g i) (fun n => q n (h k))).symm⟩

#print axioms prior_rows
end
end SigmaCedar

/-! Take rows from a common congruence without losing their level or margins. -/

namespace SigmaCedar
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
open SigmaTables (Broad plain coords)
open SigmaLabels (exactField)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}

abbrev take (t : ℕ → Sample m) (f : I → ∀ n,Entry (t n)) (i : I) (n : ℕ) :=
  witness (t n) (f i n)
abbrev base (t : ℕ → Sample m) (n : ℕ) := witness (t n) 0

def Ready (lvl : ℕ → ℕ) (h : Fin m → ℕ) (D : ℕ) (q a : ℕ → ℕ → ℕ) :=
  {i | Row h D (lvl i) (q i) (a i)}

def Offers (lvl : ℕ → ℕ) (h : Fin m → ℕ) (D K : ℕ) (q a : ℕ → ℕ → ℕ)
    (c : ℕ → J) (t : ℕ → Sample m) :=
  ∀ n,Uniform lvl (obs h q a) c (2*D) K (t n) ∧
    ∀ j,witness (t n) j∈Ready lvl h D q a

theorem Offers.family (e : Offers lvl h D K q a c t) (f : I → ∀ n,Entry (t n)) (n) :
    Family h D ((lvl ∘ base t) n) (modulus (t n)) (offset (t n)) (slope (t n))
      (view q (take t f) n) (view a (take t f) n) := by
  have b := (e n).1
  have p := b.band 0
  refine ⟨Nat.zero_lt_one.trans p.pos,p.upper,?_,b.off,b.small,?_,fun i => b.div _⟩
  · intro i
    have w : Row h D (lvl (witness (t n) 0)) (q (take t f i n)) (a (take t f i n)) := by
      rw [←b.common (f i n) 0]
      exact (e n).2 _
    exact SigmaSaving.gain (y:=fun j => q (take t f i n) (h j+1)) (Nat.zero_lt_one.trans p.pos)
      p.upper w.pos w.init.xp (fun j => (w.cell j).yp) p.lower w.margin
  intro i
  change Row h D (lvl (witness (t n) 0)) _ _
  rw [←b.common (f i n) 0]
  exact (e n).2 _

theorem Offers.bounds (e : Offers lvl h D K q a c t) (n) (i : Params m) :
    0< data (modulus ∘ t) (offset ∘ t) (slope ∘ t) n i ∧
    data (modulus ∘ t) (offset ∘ t) (slope ∘ t) n i≤(lvl ∘ base t) n :=
  (e.family (fun (_ : Unit) _ => 0) n).bounds i

#print axioms Offers.family
#print axioms Offers.bounds
end
end SigmaCedar

/-! Take enough algebraically independent copies to pay for all common parameters. -/

namespace SigmaCedar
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
open SigmaTables (Broad plain coords)
open SigmaLabels (exactField)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}

theorem Offers.contra (e : Offers lvl h D K q a c t)
    (dp : 0< D) (l : Tendsto lvl u atTop) (p : Prior u h q a)
    (d : Tendsto (deg ∘ t) v atTop)
    (w : ∀ f : ∀ n,Entry (t n),Tendsto (fun n => witness (t n) (f n)) v u) : False := by
  have top : Tendsto (lvl ∘ base t) v atTop := l.comp (w (fun _ => 0))
  let y := data (modulus ∘ t) (offset ∘ t) (slope ∘ t)
  obtain ⟨S,b,g⟩ := SigmaPick.subset (Z v y)
  let s : ℕ → S → ℕ := fun n i => y n i
  let r := 2*D*(Fintype.card S+1)
  obtain ⟨f,z⟩ := SigmaDouble.copiesAt (T:=fun n => Entry (t n)) d s
    (fun n => obs h q a ∘ witness (t n)) b (fun n => (e n).1.sparse) r
  have a₀ := e.family f
  have w₀ : ∀ i,Tendsto (take t f i) v u := fun i => w (f i)
  have b₀ := prior_rows p (take t f) w₀ (lvl:=lvl ∘ base t) (D:=D) (fun n i => (a₀ n).row i)
  exact conflict (s:=s) dp top a₀ (fun n i => e.bounds n i) g b₀
    (by rw [Fintype.card_fin]) z

#print axioms Offers.contra
end
end SigmaCedar

/-! Selected transitions with a strict margin force dependence over the field of a shared label. -/

namespace SigmaCedar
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
open SigmaTables (Broad plain coords)
open SigmaLabels (exactField)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}

theorem dependence (mp : 0< m) (dp : 0< D) (l : Tendsto lvl u atTop)
    (b : Broad u lvl (start q a)) (s : Small u lvl plain c)
    (e : ∀ᶠ n in u,Row h D (lvl n) (q n) (a n)) (p : Prior u h q a) :
    ¬ AlgebraicIndependent (exactField u lvl c) (coords u (obs h q a)) := by
  intro g
  have w := b.map (y:=obs h q a) (fun y => y none) (.of_forall fun _ => rfl)
  have j : ∀ᶠ i in u,∀ t,obs h q a i t< lvl i^6 := by
    filter_upwards [e] with i r
    have z : lvl i^5< lvl i^6 :=
      Nat.pow_lt_pow_right (by have := r.init.level;omega) (by decide)
    rintro (_|t)
    · exact r.init.cap.trans_lt z
    exact (r.cell t).x_cap.trans_lt z
  have dim : 2≤ Fintype.card (Option (Fin m)) := by simp;omega
  obtain ⟨K,bk,sk⟩ := SigmaSieveHash.affine_selection none dim 6 (2*D)
  obtain ⟨v,t,y,d,f⟩ := selectRows (Y:=Ready lvl h D q a) (K:=K) (k:=2*D)
    l (Ultrafilter.mem_coe.mp e) g w s j ⟨bk,sk⟩
  exact Offers.contra y dp l p d f

#print axioms dependence
end
end SigmaCedar

/-! Compare the size of an independent family with any finite tuple generating it algebraically. -/

namespace SigmaCedar
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaVojta IntermediateField KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
variable {I J K E : Type} [Field K] [Field E] [CharZero E] [Algebra K E]
variable {m r : ℕ} {x : E} {q : ℕ → E}

lemma compare [Fintype I] [Fintype J] {p : I → E} {z : J → E}
    (a : AlgebraicIndependent K z) (h : ∀ j,z j∈(adjoin K (Set.range p)).acl) :
    Fintype.card J ≤ Fintype.card I ∧
    (Fintype.card I ≤ Fintype.card J → AlgebraicIndependent K p) := by
  have t := ai_iff_li_differential.mp a
  rw [linearIndependent_iff_card_eq_finrank_span] at t
  have w : dSpan K (Set.range z) ≤ dSpan K (Set.range p) := by
    apply dSpan_le.mpr
    rintro _ ⟨j,rfl⟩
    exact mem_dSpan.mpr (h j)
  rw [dSpan_range,dSpan_range] at w
  have := Module.Finite.span_of_finite E (Set.finite_range (D K E ∘ p))
  have g := Submodule.finrank_mono w
  have e := finrank_range_le_card (R:=E) (D K E ∘ p)
  have l := t.le.trans g
  refine ⟨l.trans e,fun b => ai_iff_li_differential.mpr ?_⟩
  exact linearIndependent_iff_card_eq_finrank_span.mpr ((b.trans l).antisymm e)

lemma enlarge (F : Subfield E) {T : Set E} (h : x∈(adjoin ℚ T).acl) :
    x∈(adjoin F T).acl := by
  let G : IntermediateField ℚ E := F.toIntermediateField (fun s => by
    rw [show algebraMap ℚ E s=(s:E) by simp]
    exact SubfieldClass.ratCast_mem F s)
  change x∈(adjoin G T).acl
  apply mem_acl.mpr
  apply (SigmaBracketBound.base_iff (K:=G) (A:=T)).mpr
  apply mem_acl.mp
  exact acl_mono (adjoin.mono ℚ _ _ Set.subset_union_right) h

#print axioms compare
#print axioms enlarge
end
end SigmaCedar

/-! Order any finite family of independent prime coordinates with the starting state first. -/

namespace SigmaCedar
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaVojta IntermediateField KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
variable {I J K E : Type} [Field K] [Field E] [CharZero E] [Algebra K E]
variable {m r : ℕ} {x : E} {q : ℕ → E}

def bundle (x : E) (q : ℕ → E) (h : Fin m → ℕ) (i : Option (Fin m)) :=
  i.elim x (fun j => q (h j))

theorem chronology (r : ℕ) (q : ℕ → E) (e : D ℚ E x≠0) :
    ∃ (m : ℕ) (h : Fin m → ℕ), StrictMono h ∧ (∀ i,h i< r) ∧
      AlgebraicIndependent ℚ (bundle x q h) ∧
      ∀ t≤ r,∀ i< t,q i ∈
        (adjoin ℚ (insert x ((q ∘ h) '' {j | h j< t}))).acl := by
  let y := fun i : Fin r => D ℚ E (q i.val)
  let F := SigmaRank.free E (D ℚ E x) y
  let g := Fintype.orderIsoFinOfCardEq (↥F) rfl
  let h := fun j => (g j).val.val
  refine ⟨_,h,fun _ _ w => g.strictMono w,fun j => (g j).val.isLt,?_,?_⟩
  · apply ai_iff_li_differential.mpr
    have li := SigmaRank.picked_li E (D ℚ E x) y e
    convert! li.comp (Equiv.optionCongr g.toEquiv) (Equiv.optionCongr g.toEquiv).injective using 1
    funext j
    cases j <;> rfl
  intro t b i w
  rw [←mem_dSpan]
  let S := insert x ((q ∘ h) '' {j | h j< t})
  have s : D ℚ E x ∈ dSpan ℚ S := D_mem_dSpan (Set.mem_insert _ _)
  have a : ∀ j : F,j.val.val< t → y j.val∈dSpan ℚ S := by
    intro j l
    obtain ⟨k,rfl⟩ := g.surjective j
    exact D_mem_dSpan (Set.mem_insert_of_mem _ ⟨k,l,rfl⟩)
  apply SigmaRank.to_span E (D ℚ E x) y _ s t a
  exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨⟨i,w.trans_le b⟩,w,rfl⟩)

#print axioms chronology
end
end SigmaCedar

/-! States along an arbitrarily long sampled chain. -/

namespace SigmaCedar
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
open SigmaTables (Broad plain coords)
open SigmaLabels (exactField)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {i j r : ℕ}
local notation "A" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)

structure Paths (u : Ultrafilter ℕ) (lvl : ℕ → ℕ) (q a : ℕ → ℕ → ℕ) : Prop where
  top : Tendsto lvl u atTop
  run : ∀ k,∀ᶠ n in u,SigmaSieve.Chain (lvl n) k (a n) (q n)

lemma initial_eq :
    X=A 0*Y 0^2 :=
  SigmaRank.eval_state (q:=fun n => q n 0) (a:=fun n => a n 0) u

variable (e : Paths u lvl q a)
include e

lemma Paths.initial : KaehlerDifferential.D ℚ (U u) X≠0 := by
  intro w
  obtain ⟨z,h⟩ := SigmaKey.rational (D_eq_zero.mp w)
  obtain ⟨B,b⟩ := exists_nat_gt z
  have g : ∀ᶠ i in u,z=(start q a i:ℚ) :=
    mk_eq_mk.mp ((SigmaKey.constant u z).trans h)
  obtain ⟨n,t,v,k⟩ := (g.and ((e.top.eventually (eventually_ge_atTop B)).and (e.run 0))).exists
  obtain ⟨pa,_,_,_,_,_,f,_⟩ := k.1 0 le_rfl
  have l : B≤ start q a n := (v.trans f.le).trans ((Nat.le_self_pow (by decide : 2≠0) _).trans
    (Nat.le_mul_of_pos_left _ pa.pos))
  rw [t] at b
  exact (not_lt_of_ge l) (by exact_mod_cast b)

lemma Paths.prime (i : ℕ) : Y i≠0 :=
  mk_ne_zero.mpr ((e.run i).mono fun _ t => Nat.cast_ne_zero.mpr (t.1 i le_rfl).2.1.ne_zero)

lemma Paths.move (j : ℕ) :
    A (j+1)*Y (j+1)^2+1=(A j+1)*(Y j^2+Y j+1) := by
  apply SigmaBracketBound.step (N:=lvl) (q:=fun n => q n j) (a:=fun n => a n j)
    (r:=fun n => q n (j+1)) (b:=fun n => a n (j+1))
  filter_upwards [e.run (j+1)] with n w
  obtain ⟨pa,pq,_,_,_,la,lq,f⟩ := w.1 j (by omega)
  obtain ⟨pb,pr,_,_,_,lb,lr,g⟩ := w.1 (j+1) le_rfl
  exact ⟨⟨pq,pa,lq,la,f⟩,⟨pr,pb,lr,lb,g⟩,w.2 _ (by omega)⟩

#print axioms initial_eq
#print axioms Paths.initial
#print axioms Paths.prime
#print axioms Paths.move
end
end SigmaCedar

/-! The previous selected inputs algebraically determine the next selected state. -/

namespace SigmaCedar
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
open SigmaTables (Broad plain coords)
open SigmaLabels (exactField)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {i j r : ℕ}
local notation "A" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)
variable (e : Paths u lvl q a)
include e

lemma Paths.state {F : IntermediateField ℚ (U u)} (x : X∈F)
    (g : ∀ i< j,Y i∈F) : A j*Y j^2∈F := by
  induction j with
  | zero => exact initial_eq ▸ x
  | succ j ih =>
    have t := ih (fun i w => g _ (by omega))
    have f := g j (by omega)
    have a₀ : A j∈F := by
      have d := div_mem t (pow_mem f 2)
      rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ (e.prime j))] at d
    rw [eq_sub_of_add_eq (e.move j)]
    exact sub_mem (mul_mem (add_mem a₀ (one_mem _))
      (add_mem (add_mem (pow_mem f _) f) (one_mem _))) (one_mem _)

lemma Paths.prior (o : StrictMono h) (b : ∀ j,h j< r)
    (t : ∀ s≤ r,∀ i< s,Y i∈(adjoin ℚ (insert X ((Y ∘ h) '' {j | h j< s}))).acl) :
    Prior u h q a := by
  intro j
  apply e.state (le_acl _ (subset_adjoin ℚ _ (Set.mem_insert _ _)))
  have g : {i | h i< h j}=Set.Iio j := Set.ext fun _ => o.lt_iff_lt
  simpa only [g] using t (h j) (b j).le

lemma Paths.contains
    (t : ∀ s≤ r,∀ i< s,Y i∈(adjoin ℚ (insert X ((Y ∘ h) '' {j | h j< s}))).acl)
    {j : ℕ} (v : j< r) : Y j ∈ Hull (bundle X Y h) ∧ A j ∈ Hull (bundle X Y h) := by
  have w (i) (k : i< r) : Y i∈Hull (bundle X Y h) := by
    refine acl_mono (adjoin.mono ℚ _ _ ?_) (t r le_rfl i k)
    rintro _ (rfl|⟨p,_,rfl⟩)
    · exact ⟨none,rfl⟩
    exact ⟨some p,rfl⟩
  have z := e.state (j:=j) (F:=Hull (bundle X Y h))
    (axis (bundle X Y h) none) (fun i l => w i (l.trans v))
  have p := div_mem z (pow_mem (w j v) 2)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (e.prime j))] at p
  exact ⟨w j v,p⟩

#print axioms Paths.state
#print axioms Paths.prior
#print axioms Paths.contains
end
end SigmaCedar

/-! The chronological list can contain at most four free primes. -/

namespace SigmaCedar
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
open SigmaTables (Broad plain coords)
open SigmaLabels (exactField)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {i j r : ℕ}
local notation "A" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)
variable (e : Paths u lvl q a)
include e

lemma Paths.upper (b : ∀ j,h j< r) (w : AlgebraicIndependent ℚ (bundle X Y h)) : m≤4 := by
  by_contra! t
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin 6) (β:=Option (Fin m))
    (by rw [Fintype.card_option,Fintype.card_fin,Fintype.card_fin];omega)
  have u₀ : bundle X Y h=coords u (obs h q a) := by
    funext j
    cases j <;> rfl
  rw [u₀] at w
  obtain ⟨P,p,v⟩ := SigmaRank.polynomial r
  refine SigmaKey.vanish (u:=u) (f:=fun n j => obs h q a n (s j)) p ?_ (w.comp s s.injective)
  filter_upwards [e.top.eventually (eventually_ge_atTop 256),e.run (r+1)] with n k y
  have f (i) : SigmaRank.Available r (q n) (a n) (obs h q a n i) := by
    cases i with
    | none => exact .inr ⟨0,Nat.zero_le _,.inr (.inr rfl)⟩
    | some i => exact .inr ⟨_,(b i).le,.inl rfl⟩
  simpa only [Nat.cast_zero,sub_zero] using v k y.1 y.2
    (fun j => obs h q a n (s j)) (fun _ => 0) (fun _ => f _) (fun _ => .inl rfl)

lemma Paths.rows (h : Fin 4 → ℕ) :
    ∀ᶠ n in u,Row h 1 (lvl n) (q n) (a n) := by
  filter_upwards [e.top.eventually (eventually_ge_atTop 256),e.run (univ.sup h+1)] with n k y
  have v := chain_run (Nat.succ_pos _) k y
  have c := fun j => v.row (h j) (Nat.lt_succ_of_le (le_sup (f:=h) (mem_univ j)))
  refine ⟨v.init,c,?_⟩
  have p : lvl n^4 ≤ ∏ j : Fin 4,q n (h j+1) := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (prod_le_prod (s:=univ) (fun (j : Fin 4) _ => (c j).high.le))
  rw [pow_one,pow_one]
  have f : SigmaSaving.initial (q n) (a n)*lvl n≤ lvl n^6 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ v.init.cap
  exact f.trans ((show lvl n^6=lvl n*lvl n*lvl n^4 by ring).le.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ v.init.low.le) p))

#print axioms Paths.upper
#print axioms Paths.rows
end
end SigmaCedar

/-! At quintic height each finite prefix has transcendence degree at most four over the exact field. -/

namespace SigmaCedar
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
open SigmaTables (Broad plain coords)
open SigmaLabels (exactField)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {i j r : ℕ}
local notation "A" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)
variable (e : Paths u lvl q a)
include e

theorem Paths.five (b : Broad u lvl (start q a)) (s : Small u lvl plain c)
    (r : ℕ) (z : Fin 5 → U u)
    (w : ∀ j,z j ∈ (adjoin (exactField u lvl c) ((Y '' Set.Iio r) ∪ (A '' Set.Iio r))).acl) :
    ¬ AlgebraicIndependent (exactField u lvl c) z := by
  intro g
  obtain ⟨m,h,o,t,d,f⟩ := chronology r Y e.initial
  let F := exactField u lvl c
  let T := Set.range (bundle X Y h)
  have k : (adjoin F ((Y '' Set.Iio r) ∪ (A '' Set.Iio r))).acl ≤ (adjoin F T).acl := by
    apply acl_le_acl.mpr
    apply adjoin_le_iff.mpr
    rintro _ (⟨i,v,rfl⟩|⟨i,v,rfl⟩)
    · exact enlarge F (e.contains f v).1
    exact enlarge F (e.contains f v).2
  obtain ⟨p,l⟩ := compare (p:=bundle X Y h) g (fun j => k (w j))
  rw [Fintype.card_fin,Fintype.card_option,Fintype.card_fin] at p
  have a₀ := e.upper t d
  have eq : m=4 := by omega
  subst m
  have u₀ : bundle X Y h=coords u (obs h q a) := by
    funext j
    cases j <;> rfl
  have ai := l (by simp)
  rw [u₀] at ai
  exact dependence (by decide) (by decide) e.top b s (e.rows h) (e.prior o t f) ai

#print axioms Paths.five
end
end SigmaCedar
