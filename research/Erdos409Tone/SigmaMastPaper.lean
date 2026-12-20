import SigmaPipePaper

/-! A finite selection of the rows reads every entry simultaneously on one large set. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
variable {F : J → ℕ → K} {V : Submodule K (ℕ → K)}

def val (u : Ultrafilter ℕ) (F : J → ℕ → K) (j : J) := (F j:U u K)

structure Frame (u : Ultrafilter ℕ) (F : J → ℕ → K) (b : I → J) : Prop where
  free : LinearIndependent K (val u F ∘ b)
  spans : Submodule.span K (Set.range (val u F ∘ b))=Submodule.span K (Set.range (val u F))

lemma frame (u : Ultrafilter ℕ) (V : Submodule K (ℕ → K)) [FiniteDimensional K V]
    (t : ∀ j,F j∈V) : ∃ (I : Type) (_ : Fintype I) (b : I → J),Frame u F b := by
  obtain ⟨I,b,_,e,w⟩ := exists_linearIndependent' K (val u F)
  let W := V.map (SigmaReed.quotient u)
  let x : I → W := fun i => ⟨_,F (b i),t _,rfl⟩
  have a : LinearIndependent K x := LinearIndependent.of_comp W.subtype w
  exact ⟨I,@Fintype.ofFinite I a.finite,b,w,e⟩

lemma simultaneous (u : Ultrafilter ℕ) (V : Submodule K (ℕ → K)) [FiniteDimensional K V] :
    ∀ᶠ n in u,∀ f∈V,(f:U u K)=0 → f n=0 := by
  obtain ⟨L,l⟩ := SigmaReed.lift (K:=K) u
  filter_upwards [SigmaReed.simultaneous V L l] with n t f h e
  rw [←t f h,e,map_zero]

end
end SigmaMast

/-! Expansion in the germ basis specializes correctly on a common large set. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
variable {F : J → ℕ → K} {V : Submodule K (ℕ → K)}
variable {b : I → J} [Fintype I]

lemma Frame.expand (h : Frame u F b) (V : Submodule K (ℕ → K)) [FiniteDimensional K V]
    (t : ∀ j,F j∈V) :
    ∃ C : J → I → K,∀ᶠ n in u,∀ j,F j n=∑ i,C j i*F (b i) n := by
  have l (j : J) : val u F j∈Submodule.span K (Set.range (val u F ∘ b)) := by
    rw [h.spans]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose C p using fun j => (Submodule.mem_span_range_iff_exists_fun K).mp (l j)
  refine ⟨C,?_⟩
  filter_upwards [simultaneous u V] with n e j
  have a := e (F j-∑ i,C j i • F (b i))
    (V.sub_mem (t j) (V.sum_mem fun i _ => V.smul_mem _ (t _))) (by
      rw [Germ.coe_sub,Germ.coe_sum,sub_eq_zero]
      simpa only [Germ.coe_smul,val,Function.comp_apply] using (p j).symm)
  simpa only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero] using a

end
end SigmaMast

/-! An invertible evaluation matrix can be sampled where any prescribed finite list of rows is correct. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
variable {F : J → ℕ → K} {V : Submodule K (ℕ → K)}
variable {b : I → J} [Fintype I]

def grid (F : J → ℕ → K) (b : I → J) (p : I → ℕ) : Matrix I I K :=
  Matrix.of fun i j => F (b i) (p j)

lemma Frame.sites (h : Frame u F b) {S : ℕ → Prop} (e : ∀ᶠ n in u,S n) :
    ∃ p : I → ℕ,(∀ i,S (p i)) ∧ (grid F b p).det≠0 := by
  let t (i : I) (n : Subtype S) := F (b i) n.val
  have a : LinearIndependent K t := by
    apply Fintype.linearIndependent_iff.mpr
    intro g w
    apply Fintype.linearIndependent_iff.mp h.free g
    have z : ((∑ i,g i • F (b i) : ℕ → K):U u K)=0 := by
      rw [←Germ.coe_zero]
      apply Germ.coe_eq.mpr
      filter_upwards [e] with n l
      simpa only [Finset.sum_apply,Pi.smul_apply,t,Pi.zero_apply] using congrFun w ⟨n,l⟩
    simpa only [Germ.coe_sum,Germ.coe_smul,Function.comp_apply,val] using z
  obtain ⟨r,f⟩ := SigmaTone.pick (Pi.basisFun K I) _
    (span_flip_eq_top_iff_linearIndependent.mpr a)
  choose p o using f
  refine ⟨fun i => (p i).val,fun i => (p i).property,?_⟩
  rw [←Matrix.det_transpose]
  refine ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp ?_)).ne_zero
  have d : (grid F b (fun i => (p i).val)).transpose.row=r := funext o
  rw [d]
  exact r.linearIndependent

end
end SigmaMast

/-! Any finite collection of coordinate minors admits a simultaneous evaluation by bounded determinants. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
variable {F : J → ℕ → K} {V : Submodule K (ℕ → K)}
variable {b : I → J} [Fintype I]
variable {C : J → I → K} {a : I → J}

def block (C : J → I → K) (a : I → J) : Matrix I I K := Matrix.of fun i j => C (a j) i

def readAt (F : J → ℕ → K) (b : I → J) (C : J → I → K) (n : ℕ) :=
  ∀ j,F j n=∑ i,C j i*F (b i) n

lemma test {T : Type} [Finite T] {S : K → Prop} (z : T → I → J)
    (h : Frame u F b) (r : ∀ᶠ n in u,readAt F b C n) (e : ∀ j,∀ᶠ n in u,S (F j n)) :
    ∃ B : Matrix I I K,B.det≠0 ∧ (∀ i k,S (B i k)) ∧
      ∀ t,∀ i k,S (((block C (z t)).transpose*B) i k) := by
  have v : ∀ᶠ n in u,∀ i,S (F (b i) n) := eventually_all.mpr fun i => e _
  have y : ∀ᶠ n in u,∀ t,∀ i,S (F (z t i) n) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => e _
  obtain ⟨p,x,d⟩ := h.sites (r.and (v.and y))
  refine ⟨grid F b p,d,fun i k => (x k).2.1 i,?_⟩
  intro t i k
  have m : ((block C (z t)).transpose*grid F b p) i k=F (z t i) (p k) := by
    rw [Matrix.mul_apply]
    exact ((x k).1 _).symm
  rw [m]
  exact (x k).2.2 _ _

end
end SigmaMast

/-! Cramer interpolation at any column using row replacements. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
variable {F : J → ℕ → K} {V : Submodule K (ℕ → K)}
variable {b : I → J} [Fintype I]
variable {C : J → I → K} {a : I → J}

lemma replacement (C : J → I → K) (a : I → J) (j : J) (i : I) :
    (block C a).cramer (C j) i=(block C (Function.update a i j)).det := by
  rw [Matrix.cramer_apply]
  congr 1
  ext s k
  by_cases y : k=i
  · subst k
    simp [block]
  simp [block,y]

lemma rule (r : readAt F b C n) (a : I → J) (j : J) :
    (block C a).det*F j n =
      ∑ i,(block C (Function.update a i j)).det*F (a i) n := by
  have k (i : I) : (block C a).det*C j i =
      ∑ l,C (a l) i*(block C (Function.update a l j)).det := by
    have e := congrFun ((block C a).mulVec_cramer (C j)).symm i
    simp only [Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,replacement] at e
    exact e
  rw [r,mul_sum]
  simp_rw [←mul_assoc,k,sum_mul]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [r,mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end
end SigmaMast

/-! Bounded entries give a common small integral multiple for every finite family of minors. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
open SigmaTone (level ne_of_germ)
variable {F : J → ℕ → R v} {V : Submodule (R v) (ℕ → R v)}
variable {b : I → J} [Fintype I]
variable {C : J → I → R v} {a : I → J} {X Y : R v}

def Covers (v : Ultrafilter ℕ) (N : ℕ → ℕ) (k : ℕ) (C : J → I → R v) :=
  ∀ ⦃T : Type⦄ [Finite T] (z : T → I → J),∃ D : R v,D≠0 ∧ D∈level v N k ∧
    ∀ t,(block C (z t)).det*D∈level v N k

lemma cover (l : Tendsto N v atTop)
    (h : Frame u F b) (r : ∀ᶠ n in u,readAt F b C n)
    (e : ∀ j,∀ᶠ n in u,F j n∈level v N d) : Covers v N (Fintype.card I*d) C := by
  intro T _ z
  obtain ⟨B,x,p,t⟩ := test z h r e
  refine ⟨B.det,x,(SigmaTone.scale l).det (d:=d) B p,?_⟩
  intro s
  have a := (SigmaTone.scale l).det (d:=d) _ (t s)
  rw [Matrix.det_mul,Matrix.det_transpose] at a
  exact a

end
end SigmaMast

/-! The frame minor equals one by linear independence of the germs. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
variable {F : J → ℕ → K} {V : Submodule K (ℕ → K)}
variable {b : I → J} [Fintype I]
variable {C : J → I → K} {a : I → J}

lemma unit (h : Frame u F b) (r : ∀ᶠ n in u,readAt F b C n) :
    (block C b).det=1 := by
  have y : block C b=1 := by
    ext i j
    rw [Matrix.one_apply]
    have z : (↑(∑ k,C (b j) k • F (b k) : ℕ → K):U u K)=(F (b j):U u K) := by
      apply Germ.coe_eq.mpr
      filter_upwards [r] with n t
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using (t (b j)).symm
    apply Fintype.linearIndependent_iffₛ.mp h.free (C (b j)) (fun k => if k=j then 1 else 0) _ i
    simpa only [Function.comp_apply,val,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_univ,
      ite_true,Germ.coe_sum,Germ.coe_smul] using z
  rw [y,Matrix.det_one]

end
end SigmaMast

/-! Ordinary absolute value estimates for every nonzero entry in a fixed level. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
open SigmaTone (level ne_of_germ ofNat seq)
variable {F : J → ℕ → R v} {V : Submodule (R v) (ℕ → R v)}
variable {b : I → J} [Fintype I]
variable {C : J → I → R v} {a : I → J} {X Y : R v}

lemma abs_coe (f : ℕ → ℚ) : |(f:R v)|=((fun n => |f n|) : R v) := by
  rcases le_total 0 (f:R v) with t|t
  · rw [abs_of_nonneg t]
    apply Germ.coe_eq.mpr
    exact (Germ.coe_le.mp t).mono fun n s => (abs_of_nonneg s).symm
  rw [abs_of_nonpos t,←Germ.coe_neg]
  apply Germ.coe_eq.mpr
  exact (Germ.coe_le.mp t).mono fun n s => (abs_of_nonpos s).symm

lemma lower (e : X∈level v N k) (a : X≠0) : 1≤|X| := by
  obtain ⟨f,rfl,_,h⟩ := e
  rw [abs_coe,←Germ.coe_one]
  apply Germ.coe_le.mpr
  filter_upwards [h,ne_of_germ a] with n p t
  obtain ⟨z,g,_⟩ := p
  rw [g,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  have b : 1≤ z.natAbs := Int.natAbs_pos.mpr fun x => t (by rw [g,x,Int.cast_zero])
  rw [Pi.one_apply]
  exact_mod_cast b

lemma upper (l : Tendsto N v atTop) (e : X∈level v N k) : |X|≤ ofNat v N^(k+1) := by
  obtain ⟨f,rfl,c,h⟩ := e
  rw [abs_coe,SigmaTone.ofNat,←Germ.coe_pow]
  apply Germ.coe_le.mpr
  filter_upwards [h,l.eventually (eventually_ge_atTop c)] with n p t
  obtain ⟨z,g,b⟩ := p
  rw [g,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast,Pi.pow_apply,pow_succ']
  exact_mod_cast b.trans (Nat.mul_le_mul_right _ t)

end
end SigmaMast

/-! A bounded function which can always be improved by a large factor reaches the requested predicate. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
open SigmaTone (level ne_of_germ ofNat seq)
variable {F : J → ℕ → R v} {V : Submodule (R v) (ℕ → R v)}
variable {b : I → J} [Fintype I]
variable {C : J → I → R v} {a : I → J} {X Y : R v}

lemma improve {M : R v} {T : Type} (t : T → R v) (b : T) (P : T → Prop)
    (s : 1< M) (u : t b=1) (w : ∀ a,t a≤ M^k)
    (e : ∀ a,1≤ t a → ¬P a → ∃ x,t a*M≤ t x) : ∃ a,1≤ t a ∧ P a := by
  by_contra! h
  have g (j : ℕ) : ∃ a,M^j≤ t a := by
    induction j with
    | zero => exact ⟨b,by rw [pow_zero,u]⟩
    | succ j ih =>
      obtain ⟨a,l⟩ := ih
      have p := (one_le_pow₀ s.le).trans l
      obtain ⟨x,y⟩ := e a p (h a p)
      rw [pow_succ]
      exact ⟨x,(mul_le_mul_of_nonneg_right l (zero_le_one.trans s.le)).trans y⟩
  obtain ⟨a,p⟩ := g (k+1)
  exact (pow_lt_pow_right₀ s (Nat.lt_succ_self k)).not_ge (p.trans (w a))

lemma large (l : Tendsto N v atTop) (m : ℕ) : (m:R v)< ofNat v N := by
  have y : (m:R v)=((fun _ : ℕ => (m:ℚ)):R v) := by
    induction m with
    | zero => simp only [Nat.cast_zero]; rfl
    | succ m ih =>
      simp only [Nat.cast_succ,ih]
      rfl
  rw [y,SigmaTone.ofNat,Germ.coe_lt]
  exact (l.eventually (eventually_gt_atTop m)).mono fun i t => Nat.cast_lt.mpr t

lemma grows (l : Tendsto N v atTop) : 1< ofNat v N := by simpa using large l 1

end
end SigmaMast

/-! All minors have a polynomial bound, so a nearly maximal minor exists. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
open SigmaTone (level ne_of_germ ofNat seq)
variable {F : J → ℕ → R v} {V : Submodule (R v) (ℕ → R v)}
variable {b : I → J} [Fintype I]
variable {C : J → I → R v} {a : I → J} {X Y : R v}

lemma Covers.single (w : Covers v N k C) (a : I → J) :
    ∃ D : R v,D≠0 ∧ D∈level v N k ∧ (block C a).det*D∈level v N k := by
  obtain ⟨D,y,t,p⟩ := w (fun _ : Unit => a)
  exact ⟨D,y,t,p ()⟩

lemma peak (l : Tendsto N v atTop) (w : Covers v N k C) (e : (block C b).det=1) :
    ∃ a,1≤|(block C a).det| ∧ ∀ j,|(block C j).det|≤|(block C a).det| * ofNat v N := by
  refine improve (fun a => |(block C a).det|) b _ (k:=k+1) (grows l) ?_ ?_ ?_
  · rw [e,abs_one]
  · intro z
    obtain ⟨D,t,p,r⟩ := w.single z
    refine le_trans (le_mul_of_one_le_right (abs_nonneg _) (lower p t)) ?_
    rw [←abs_mul]
    exact upper l r
  intro a _ y
  obtain ⟨j,g⟩ := not_forall.mp y
  exact ⟨j,(lt_of_not_ge g).le⟩

end
end SigmaMast

/-! Every row inherits a uniform archimedean bound from the selected rows. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
open SigmaTone (level ne_of_germ ofNat seq)
variable {F : J → ℕ → R v} {V : Submodule (R v) (ℕ → R v)}
variable {b : I → J} [Fintype I]
variable {C : J → I → R v} {a : I → J} {X Y : R v}

lemma transfer (l : Tendsto N v atTop) (r : readAt F b C n)
    (s : 1≤|(block C a).det|) (p : ∀ j,|(block C j).det|≤|(block C a).det| * ofNat v N)
    (z : 0< X) (m : ∀ i,|F (a i) n| * ofNat v N^2≤2*X) (j : J) :
    |F j n| < X := by
  let D := |(block C a).det|
  let M := ofNat v N
  let k := Fintype.card I
  have u : 0< D := zero_lt_one.trans_le s
  have g : 0< M := zero_lt_one.trans (grows l)
  have y : 2*(k:R v)< M := by
    have t := large l (2*k)
    push_cast at t
    exact t
  apply lt_of_mul_lt_mul_left _ u.le
  apply lt_of_mul_lt_mul_right _ (sq_nonneg M)
  rw [←abs_mul,rule r]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (sq_nonneg M)) ?_
  rw [Finset.sum_mul]
  refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ (D*M*(2*X)) ?_) ?_
  · intro i _
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (p _) (m i) (mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (mul_nonneg u.le g.le)
  rw [Finset.card_univ,nsmul_eq_mul]
  change (k:R v)*(D*M*(2*X)) < D*X*M^2
  calc
    _ = 2*(k:R v)*(D*M*X) := by ring
    _ < M*(D*M*X) := mul_lt_mul_of_pos_right y (by positivity)
    _ = _ := by ring

end
end SigmaMast

/-! Polynomially bounded integral rows of finite rank admit a simultaneous strict bound. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
open SigmaTone (level ne_of_germ ofNat seq)
variable {F : J → ℕ → R v} {V : Submodule (R v) (ℕ → R v)}
variable {b : I → J} [Fintype I]
variable {C : J → I → R v} {a : I → J} {X Y : R v}

theorem uniform (l : Tendsto N v atTop) (V : Submodule (R v) (ℕ → R v))
    [FiniteDimensional (R v) V] (t : ∀ j,F j∈V)
    (e : ∀ j,∀ᶠ n in u,F j n∈level v N d) (z : 0< X)
    (m : ∀ j,∀ᶠ n in u,|F j n| * ofNat v N^2≤2*X) :
    ∀ᶠ n in u,∀ j,|F j n|< X := by
  obtain ⟨I,_,b,h⟩ := frame u V t
  obtain ⟨C,r⟩ := h.expand V t
  obtain ⟨a,s,p⟩ := peak l (cover l h r e) (unit h r)
  have g : ∀ᶠ n in u,∀ i,|F (a i) n| * ofNat v N^2≤2*X := eventually_all.mpr fun i => m _
  filter_upwards [r,g] with n x y
  exact transfer l x s p z y

end
end SigmaMast

/-! At each fixed time the state is within a factor two of the initial state. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
open SigmaTone (level ne_of_germ ofNat seq)
open SigmaChord (Chain X view Slot)
open SigmaPipe (tail Slice)
variable {a q h τ : ℕ → ℕ} {A Q : ℕ → R v} {c b : ℕ → Slot r → R v}
variable {F G : ℕ → ℕ → R v} {V : Submodule (R v) (ℕ → R v)}

lemma slow_step {a q b t : ℕ} (e : b+1=(a+1)*(q^2+q+1)) (x : 8*t≤ a) (y : 8*t≤ q)
    (p : 0< q) : 2*t*b≤(2*t+1)*(a*q^2) := by
  have i : 8*t*(a*q)≤ a*q^2 := by
    convert Nat.mul_le_mul_right (a*q) y using 1
    ring
  have j : 8*t*a≤ a*q^2 :=
    (Nat.mul_le_mul_left _ (show a≤ a*q from Nat.le_mul_of_pos_right a p)).trans
      (by rw [←mul_assoc] at i; rwa [←mul_assoc])
  have r := Nat.mul_le_mul_right (q^2) x
  have s : 8*t*q≤ a*q^2 := (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) q)).trans r
  have z : b=a*q^2+a*q+a+q^2+q := by nlinarith
  rw [z]
  linarith only [i,j,r,s]

lemma slow (w : Chain v N τ a q d) (i t : ℕ) :
    ∀ᶠ n in v,t*X τ a q n i≤(t+1)*X τ a q n 0 := by
  induction i generalizing t with
  | zero => exact .of_forall fun _ => Nat.mul_le_mul_right _ (Nat.le_succ t)
  | succ i ih =>
    filter_upwards [ih (2*t+1),w.left i,w.right i,w.step i,
      w.tend.eventually (eventually_ge_atTop (8*t))] with n z l r s u
    have y := slow_step (b:=X τ a q n (i+1)) s (u.trans l.2.1.le) (u.trans r.2.1.le) r.1.pos
    have g := y.trans z
    linarith only [g]

end
end SigmaMast

/-! A single bound at the starting state suffices for the whole predicted sequence. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
open SigmaTone (level ne_of_germ ofNat seq)
open SigmaChord (Chain X view Slot)
open SigmaPipe (tail Slice)
variable {a q h τ : ℕ → ℕ} {A Q : ℕ → R v} {c b : ℕ → Slot r → R v}
variable {F G : ℕ → ℕ → R v} {V : Submodule (R v) (ℕ → R v)}

lemma cap (w : Chain v N τ a q d) (i : ℕ) :
    |seq v (view τ a) i| * ofNat v N^2≤2*seq v (X τ a q) 0 := by
  unfold SigmaTone.seq ofNat
  rw [abs_coe,←Germ.coe_pow,←Germ.coe_mul]
  apply (Germ.coe_le (g:=fun n => (2:ℚ)*(X τ a q n 0:ℚ))).mpr
  filter_upwards [SigmaPipe.margin w (le_refl i),slow w i 1] with n l t
  rw [Pi.mul_apply,Pi.pow_apply,abs_of_nonneg (Nat.cast_nonneg _),mul_comm]
  rw [one_mul] at t
  exact_mod_cast l.1.trans t

lemma ready {Z : ℕ → ℕ → ℕ} (w : SigmaTone.Track v N d Z)
    (e : ∀ i,∀ᶠ n in u,F i n=tail (seq v Z) (h n) i) (i : ℕ) :
    ∀ᶠ n in u,F i n∈level v N d := by
  filter_upwards [e i] with n t
  rw [t,SigmaPipe.tail]
  exact SigmaTone.seq_level ((w _).mono fun _ z => z.2.2)

lemma whole (w : Chain v N τ a q d) [FiniteDimensional (R v) V]
    (s : Slice u h c b (seq v (view τ a)) (seq v (view τ q)) V F G) :
    ∀ᶠ n in u,∀ i,|F i n| < seq v (X τ a q) (i+h n) := by
  have g : 0< seq v (X τ a q) 0 := by
    apply Germ.coe_pos.mpr
    filter_upwards [w.left 0,w.right 0] with n y t
    exact Nat.cast_pos.mpr (Nat.mul_pos y.1.pos (pow_pos t.1.pos _))
  have e := ready (h:=h) (F:=F) w.left fun i => (s.matchAt i).mono fun _ y => y.1
  have t := uniform w.tend V (fun i => (s.span i).1) e g fun i =>
    (s.matchAt i).mono fun n l => by rw [l.1,SigmaPipe.tail];exact cap w _
  filter_upwards [t] with n p i
  exact (p i).trans_le (Germ.coe_le.mpr ((w.monotone (Nat.zero_le _)).mono fun _ x =>
    Nat.cast_le.mpr x))

end
end SigmaMast

/-! The least common denominator divides every integral clearing factor, including zero. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
open SigmaTone (level ne_of_germ ofNat seq)
variable {F : J → ℕ → R v} {V : Submodule (R v) (ℕ → R v)}
variable {b : I → J} [Fintype I]
variable {C : J → I → R v} {a : I → J} {X Y : R v}

lemma clear_iff {z : ℤ} {x : ℚ} :
    (x.den:ℤ)∣z ↔ ∃ y : ℤ,(z:ℚ)*x=(y:ℚ) := by
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨m*x.num,by
      rw [Int.cast_mul,Int.cast_natCast,mul_comm _ (m:ℚ),mul_assoc,Rat.den_mul_eq_num,
        Int.cast_mul]⟩
  rintro ⟨y,h⟩
  by_cases e : z=0
  · rw [e];exact dvd_zero _
  have m : Rat.divInt y z=x := by
    rw [Rat.divInt_eq_div]
    exact (div_eq_iff (by exact_mod_cast e)).mpr (by rw [mul_comm,h])
  rw [←m]
  exact Rat.den_dvd _ _

lemma least {s : Finset J} {f : J → ℚ} {z : ℤ} (e : ∀ i∈s,∃ y : ℤ,(z:ℚ)*f i=(y:ℚ)) :
    ∃ y : ℤ,(z:ℚ)/(s.lcm fun i => (f i).den : ℕ)=(y:ℚ) := by
  have a : (↑(s.lcm fun i => (f i).den):ℤ)∣z :=
    Int.natCast_dvd.mpr (lcm_dvd fun i t => Int.natCast_dvd.mp (clear_iff.mpr (e i t)))
  have n : (s.lcm fun i => (f i).den)≠0 := lcm_ne_zero_iff.mpr fun i _ => Rat.den_ne_zero _
  obtain ⟨y,rfl⟩ := a
  exact ⟨y,by rw [Int.cast_mul,Int.cast_natCast,mul_comm,mul_div_cancel_right₀ _ (by exact_mod_cast n)]⟩

end
end SigmaMast

/-! The hyperintegers form a subring containing all levels of the filtration. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place point point_mk)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
open SigmaTone (level ne_of_germ ofNat seq)
variable {F : J → ℕ → R v} {V : Submodule (R v) (ℕ → R v)}
variable {b : I → J} [Fintype I]
variable {C : J → I → R v} {a : I → J} {X Y : R v}

def integers (v : Ultrafilter ℕ) : Subring (R v) where
  carrier := {x | ∃ f : ℕ → ℚ,(f:R v)=x ∧ ∀ᶠ n in v,∃ z : ℤ,f n=(z:ℚ)}
  zero_mem' := ⟨0,rfl,.of_forall fun _ => ⟨0,by simp⟩⟩
  one_mem' := ⟨1,rfl,.of_forall fun _ => ⟨1,by simp⟩⟩
  neg_mem' := by
    rintro _ ⟨f,rfl,h⟩
    refine ⟨-f,rfl,?_⟩
    filter_upwards [h] with n t
    obtain ⟨z,e⟩ := t
    exact ⟨-z,by rw [Pi.neg_apply,e,Int.cast_neg]⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl,h⟩ ⟨g,rfl,k⟩
    refine ⟨f+g,rfl,?_⟩
    filter_upwards [h,k] with n t r
    obtain ⟨z,e⟩ := t
    obtain ⟨b,y⟩ := r
    exact ⟨z+b,by rw [Pi.add_apply,e,y,Int.cast_add]⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl,h⟩ ⟨g,rfl,k⟩
    refine ⟨f*g,rfl,?_⟩
    filter_upwards [h,k] with n t r
    obtain ⟨z,e⟩ := t
    obtain ⟨b,y⟩ := r
    exact ⟨z*b,by rw [Pi.mul_apply,e,y,Int.cast_mul]⟩

lemma int_iff {f : ℕ → ℚ} :
    (f:R v)∈integers v ↔ ∀ᶠ n in v,∃ z : ℤ,f n=(z:ℚ) := by
  refine ⟨?_,fun h => ⟨_,rfl,h⟩⟩
  rintro ⟨g,e,t⟩
  filter_upwards [Germ.coe_eq.mp e,t] with n l p
  rwa [←l]

lemma int_mem (w : X∈level v N k) : X∈integers v := by
  obtain ⟨f,rfl,_,h⟩ := w
  exact int_iff.mpr (h.mono fun _ t => t.imp fun _ z => z.1)

end
end SigmaMast

/-! The common denominator in the rational ultrapower satisfies exact divisibility. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place point point_mk)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
open SigmaTone (level ne_of_germ ofNat seq)
variable {F : J → ℕ → R v} {V : Submodule (R v) (ℕ → R v)}
variable {b : I → J} [Fintype I]
variable {C : J → I → R v} {a : I → J} {X Y : R v}
variable {T : Type} {f : T → R v} {s t : Finset T}

def common (f : T → R v) (s : Finset T) :=
  ofNat v (fun n => s.lcm (fun i => (point (f i) n).den))

lemma common_one (f : T → R v) (s : Finset T) : 1≤ common f s := by
  rw [common,SigmaTone.ofNat,←Germ.coe_one]
  apply Germ.coe_le.mpr
  exact .of_forall fun n => by
    rw [Pi.one_apply,Nat.one_le_cast]
    exact Nat.one_le_iff_ne_zero.mpr (lcm_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _)

lemma common_int (f : T → R v) (s : Finset T) : common f s∈integers v :=
  int_iff.mpr (.of_forall fun _ => ⟨_,(Int.cast_natCast _).symm⟩)

lemma clear (f : T → R v) {i : T} (e : i∈s) :
    common f s*f i∈integers v := by
  rw [common,SigmaTone.ofNat]
  rw [←point_mk (f i)]
  rw [←Germ.coe_mul]
  apply int_iff.mpr
  refine .of_forall fun n => ?_
  rw [Pi.mul_apply,←Int.cast_natCast]
  exact clear_iff.mp (Int.natCast_dvd_natCast.mpr (dvd_lcm e))

lemma divides (a : X∈integers v) (h : ∀ i∈s,X*f i∈integers v) :
    X/common f s∈integers v := by
  obtain ⟨g,rfl,t⟩ := a
  have y : ∀ᶠ n in v,∀ i∈s,∃ b : ℤ,g n*point (f i) n=(b:ℚ) := by
    apply (eventually_all_finset _).mpr
    intro i l
    have u := h i l
    rw [←point_mk (f i),←Germ.coe_mul] at u
    exact int_iff.mp u
  rw [common,SigmaTone.ofNat,←Germ.coe_div]
  apply int_iff.mpr
  filter_upwards [y,t] with n e x
  obtain ⟨z,p⟩ := x
  rw [Pi.div_apply,p]
  rw [p] at e
  exact least (f:=fun i => point (f i) n) e

end
end SigmaMast

/-! Finite collections of coordinate minors have uniformly bounded common denominators. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place point point_mk)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
open SigmaTone (level ne_of_germ ofNat seq)
variable {F : J → ℕ → R v} {V : Submodule (R v) (ℕ → R v)}
variable {b : I → J} [Fintype I]
variable {C : J → I → R v} {a : I → J} {X Y : R v}
variable {T : Type} {f : T → R v} {s t : Finset T}

lemma int_lower (e : X∈integers v) (a : X≠0) : 1≤|X| := by
  obtain ⟨f,rfl,h⟩ := e
  rw [abs_coe,←Germ.coe_one]
  apply Germ.coe_le.mpr
  filter_upwards [h,ne_of_germ a] with n p t
  obtain ⟨z,g⟩ := p
  rw [g,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast,Pi.one_apply]
  have b : 1≤ z.natAbs := Int.natAbs_pos.mpr fun x => t (by rw [g,x,Int.cast_zero])
  exact_mod_cast b

def minor (C : J → I → R v) (a : I → J) := (block C a).det

lemma Covers.cost (l : Tendsto N v atTop) (w : Covers v N k C) (s : Finset (I → J)) :
    common (minor C) s≤ ofNat v N^(k+1) := by
  obtain ⟨D,h,g,t⟩ := w (fun i : s => i.val)
  have y := divides (s:=s) (f:=minor C) (int_mem g)
    (fun i e => by rw [mul_comm];exact int_mem (t ⟨i,e⟩))
  have p : 0< common (minor C) s := zero_lt_one.trans_le (common_one _ _)
  have z := int_lower y (div_ne_zero h p.ne')
  rw [abs_div,abs_of_pos p,le_div_iff₀ p,one_mul] at z
  exact z.trans (upper l g)

lemma common_empty (f : T → R v) : common f ∅=1 := by
  simp only [common,SigmaTone.ofNat,lcm_empty,Nat.cast_one]
  rfl

end
end SigmaMast

/-! Choose finitely many minors leaving an arbitrarily small power budget for any further denominators. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place point point_mk)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
open SigmaTone (level ne_of_germ ofNat seq)
variable {F : J → ℕ → R v} {V : Submodule (R v) (ℕ → R v)}
variable {b : I → J} [Fintype I]
variable {C : J → I → R v} {a : I → J} {X Y : R v}

theorem Covers.optimize (l : Tendsto N v atTop) (w : Covers v N k C) (r : ℕ) :
    ∃ s : Finset (I → J),∀ t : Finset (I → J),
      (common (minor C) t/common (minor C) s)^r< ofNat v N := by
  let f := minor C
  let P (s : Finset (I → J)) :=
    ∀ t : Finset (I → J),(common f t/common f s)^r< ofNat v N
  have y := improve (fun t => (common f t)^r) ∅ P (k:=(k+1)*r) (grows l)
  have b (t : Finset (I → J)) : common f t^r≤ ofNat v N^((k+1)*r) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans (common_one _ _)) (w.cost l t) r
  have h : common f ∅^r=1 := by rw [common_empty,one_pow]
  obtain ⟨s,_,g⟩ := y h b (by
    intro s _ e
    obtain ⟨t,a⟩ := not_forall.mp e
    rw [div_pow,not_lt,le_div_iff₀ (pow_pos (zero_lt_one.trans_le (common_one f s)) r),
      mul_comm] at a
    exact ⟨t,a⟩)
  exact ⟨s,g⟩

end
end SigmaMast

/-! Cramer expansions propagate divisibility from the chosen rows to arbitrary finite sets of rows. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place point point_mk)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
open SigmaTone (level ne_of_germ ofNat seq)
variable {F : J → ℕ → R v} {V : Submodule (R v) (ℕ → R v)}
variable {b : I → J} [Fintype I]
variable {C : J → I → R v} {a : I → J} {X Y : R v}

def rows (s : Finset (I → J)) (t : Finset J) : Finset (I → J) :=
  s ∪ s.biUnion (fun a => t.biUnion (fun j => univ.image fun i : I => Function.update a i j))

lemma cleared {s : Finset (I → J)} {t : Finset J} {j : J} (e : j∈t)
    (r : readAt F b C n) (x : ∀ a∈s,∀ i,F (a i) n∈integers v) (a : I → J) (y : a∈s) :
    common (minor C) (rows s t)*F j n*minor C a∈integers v := by
  rw [mul_assoc,mul_comm (F j n),minor,rule r,mul_sum]
  refine (integers v).sum_mem fun i _ => ?_
  rw [←mul_assoc]
  have h : Function.update a i j∈rows s t :=
    mem_union_right _ (mem_biUnion.mpr ⟨a,y,mem_biUnion.mpr ⟨j,e,mem_image_of_mem _ (mem_univ i)⟩⟩)
  exact (integers v).mul_mem (clear (minor C) h) (x a y i)

end
end SigmaMast

/-! Any finite part of an entire specialized column admits a common denominator below every prescribed positive power. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place point point_mk)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d i j k m n : ℕ} {N P : ℕ → ℕ}
open SigmaTone (level ne_of_germ ofNat seq)
variable {F : J → ℕ → R v} {V : Submodule (R v) (ℕ → R v)}
variable {b : I → J} [Fintype I]
variable {C : J → I → R v} {a : I → J} {X Y : R v}

lemma residual {s : Finset (I → J)} (e : (block C b).det=1) (y : b∈s)
    (r : readAt F b C n) (x : ∀ a∈s,∀ i,F (a i) n∈integers v) (t : Finset J) :
    let D := common (minor C) (rows s t)/common (minor C) s
    0< D ∧ D∈integers v ∧ ∀ j∈t,D*F j n∈integers v := by
  have h := common_int (minor C) (rows s t)
  refine ⟨div_pos (zero_lt_one.trans_le (common_one _ _)) (zero_lt_one.trans_le (common_one _ _)),
    divides h (fun a l => clear _ (mem_union_left _ l)),?_⟩
  intro j g
  have u := cleared g r x b y
  rw [minor,e,mul_one] at u
  rw [div_mul_eq_mul_div]
  exact divides u (cleared g r x)

def Light (N : ℕ → ℕ) (r : ℕ) (F : J → R v) :=
  ∀ t : Finset J,∃ D : R v,0< D ∧ D∈integers v ∧ D^r< ofNat v N ∧ ∀ j∈t,D*F j∈integers v

theorem light (l : Tendsto N v atTop) (V : Submodule (R v) (ℕ → R v))
    [FiniteDimensional (R v) V] (w : ∀ j,F j∈V)
    (e : ∀ j,∀ᶠ n in u,F j n∈level v N d) (r : ℕ) :
    ∀ᶠ n in u,Light N r (fun j => F j n) := by
  obtain ⟨I,_,b,h⟩ := frame u V w
  obtain ⟨C,z⟩ := h.expand V w
  obtain ⟨s,p⟩ := (cover l h z e).optimize l r
  have g : ∀ᶠ n in u,∀ a∈insert b s,∀ i,F (a i) n∈integers v :=
    (eventually_all_finset _).mpr fun _ _ => eventually_all.mpr fun _ =>
      (e _).mono fun _ t => int_mem t
  filter_upwards [z,g] with n a t m
  obtain ⟨f,d,j⟩ := residual (unit h z) (mem_insert_self ..) a t m
  refine ⟨_,f,d,?_,j⟩
  apply lt_of_le_of_lt _ (p (rows (insert b s) m))
  apply pow_le_pow_left₀ f.le
  apply div_le_div_of_nonneg_left (zero_le_one.trans (common_one _ _))
    (zero_lt_one.trans_le (common_one _ _))
  have u := divides (common_int (minor C) (insert b s)) (s:=s) (f:=minor C)
    fun _ y => clear _ (mem_insert_of_mem y)
  have j₁ := zero_lt_one.trans_le (common_one (minor C) (insert b s))
  have j₂ := zero_lt_one.trans_le (common_one (minor C) s)
  have k := int_lower u (div_pos j₁ j₂).ne'
  rwa [abs_of_pos (div_pos j₁ j₂),le_div_iff₀ j₂,one_mul] at k

end
end SigmaMast

/-! At one specialization the remaining denominators can be tested against a chosen power of the scale. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaReed (R U Price place point point_mk)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ}
variable {r d e i j k m n : ℕ} {N P : ℕ → ℕ}
open SigmaTone (level ne_of_germ ofNat seq)
variable {F : J → ℕ → R v} {V : Submodule (R v) (ℕ → R v)}
variable {b : I → J} [Fintype I]
variable {C : J → I → R v} {a : I → J} {X Y : R v}

def Near (N : ℕ → ℕ) (e : ℕ) (X : R v) :=
  ∃ D : R v,0< D ∧ D∈integers v ∧ D^e< ofNat v N ∧ D*X∈integers v

lemma Light.near {F : J → R v} (h : Light N e F) (j : J) : Near N e (F j) := by
  obtain ⟨D,s,t,g,x⟩ := h {j}
  exact ⟨D,s,t,g,x j (mem_singleton_self _)⟩

def Short (M e : ℕ) (x : ℚ) :=
  ∃ z : ℤ,z≠0 ∧ z.natAbs^e< M ∧ ∃ y : ℤ,(z:ℚ)*x=(y:ℚ)

lemma Near.short {f : ℕ → ℚ} (h : Near N e (f:R v)) : ∀ᶠ n in v,Short (N n) e (f n) := by
  obtain ⟨D,p,w,t,x⟩ := h
  obtain ⟨g,rfl,k⟩ := w
  rw [←Germ.coe_pow,SigmaTone.ofNat,Germ.coe_lt] at t
  rw [←Germ.coe_mul,int_iff] at x
  filter_upwards [Germ.coe_pos.mp p,k,t,x] with n y h u i
  obtain ⟨z,b⟩ := h
  rw [b,Int.cast_pos] at y
  rw [Pi.mul_apply,b] at i
  refine ⟨z,y.ne',?_,i⟩
  rw [Pi.pow_apply,b] at u
  rw [←Nat.cast_lt (α:=ℚ),Nat.cast_pow,←Int.cast_natCast,Int.natCast_natAbs,abs_of_pos y]
  exact u

end
end SigmaMast

/-! Only the denominator primes below one chosen power of the scale require simultaneous local tests. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot source X)
open SigmaPipe
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m ℓ : ℕ}
variable {N τ a q h P : ℕ → ℕ}

def SupportedSmall (D : Fin k → ℕ) (M ℓ : ℕ) (c : I → ℚ) :=
  ∀ p : ℕ,p.Prime → p^ℓ< M → p∉Set.range D → ∀ j,padicNorm p (c j) ≤ 1

lemma Short.safe {M p : ℕ} [Fact p.Prime] {x : ℚ} (s : Short M ℓ x) (g : M≤ p^ℓ) :
    padicNorm p x≤1 := by
  obtain ⟨z,n,b,a,y⟩ := s
  have h : ¬(p:ℤ)∣z := by
    intro t
    exact (not_le.mpr (b.trans_le g)) (Nat.pow_le_pow_left (Nat.le_of_dvd
      (Int.natAbs_pos.mpr n) (Int.natCast_dvd.mp t)) _)
  have l := padicNorm.of_int (p:=p) a
  rwa [←y,padicNorm.mul,(padicNorm.int_eq_one_iff _).mpr h,one_mul] at l

lemma SupportedSmall.integer [Fintype I] {M : ℕ} {D : Fin k → ℕ} {c : I → ℚ}
    (s : SupportedSmall D M ℓ c) (w : I → ℕ) (l : Short M ℓ (value c w))
    (e : ∀ j,padicNorm (D j) (value c w) ≤ 1) :
    ∃ z : ℤ,(z:ℚ)=value c w := by
  apply SigmaHarp.integer
  intro p hp
  rw [Padic.eq_padicNorm]
  have h : padicNorm p (value c w) ≤ 1 := by
    by_cases y : p^ℓ< M
    · by_cases t : p∈Set.range D
      · obtain ⟨j,rfl⟩ := t
        exact e j
      refine padicNorm.sum_le' (fun i _ => ?_) zero_le_one
      rw [padicNorm.mul]
      exact (mul_le_of_le_one_left (padicNorm.nonneg _) (s p hp.out y t i)).trans
        (padicNorm.of_nat _)
    exact l.safe (le_of_not_gt y)
  exact_mod_cast h

end
end SigmaMast

/-! The new local test and the size estimate identify the actual prime factorization. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot source X)
open SigmaPipe
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m ℓ : ℕ}
variable {N τ a q h P : ℕ → ℕ}
variable {M : ℕ} {D : Fin k → ℕ}

lemma restore [Fintype I] {c b : I → ℚ} {l y : ℕ}
    (s : SupportedSmall D M ℓ c) (t : SupportedSmall D M ℓ b)
    (w : I → ℕ) (v : |value c w| < (l:ℚ)*y^2)
    (u : Short M ℓ (value c w)) (o : Short M ℓ (value b w))
    (pl : l.Prime) (py : y.Prime) (r : y%3=2)
    (e : value c w*(value b w)^2=(l:ℚ)*y^2)
    (g : ∀ j,padicNorm (D j) (value c w)≤1 ∧ padicNorm (D j) (value b w)≤1)
    (h : padicNorm 3 (value b w+1)<1) :
    value c w=(l:ℚ) ∧ value b w=(y:ℚ) := by
  obtain ⟨f,hf⟩ := s.integer w u fun j => (g j).1
  obtain ⟨m,hm⟩ := t.integer w o fun j => (g j).2
  change (f:ℚ)=value c w at hf
  change (m:ℚ)=value b w at hm
  rw [←hf,←hm] at e ⊢
  rw [←hf] at v
  rw [←hm,show (m:ℚ)+1=((m+1:ℤ):ℚ) by push_cast;rfl] at h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have j := (padicNorm.int_lt_one_iff (p:=3) _).mp h
  have f' : m%3=2 := by norm_num at j;omega
  obtain ⟨x,u⟩ := SigmaChord.recover pl py r e f' v
  exact ⟨by exact_mod_cast x,by exact_mod_cast u⟩

end
end SigmaMast

/-! Identify a rule prediction using the full set of tests. -/

namespace SigmaMast
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot source X)
open SigmaPipe
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m ℓ : ℕ}
variable {N τ a q h P : ℕ → ℕ}
variable {D : Fin k → ℕ → ℕ} {c b : ℕ → Slot r → ℚ}

def Allowed (D : Fin k → ℕ) (M ℓ : ℕ) (c b : Slot r → ℚ) :=
  SupportedSmall D M ℓ c ∧ SupportedSmall D M ℓ b

def Admissible (v : Ultrafilter ℕ) (N : ℕ → ℕ) (ℓ : ℕ) (D : Fin k → ℕ → ℕ)
    (c b : ℕ → Slot r → ℚ) :=
  ∀ᶠ n in v,Allowed (fun j => D j n) (N n) ℓ (c n) (b n)

lemma identify (w : Chain v N τ a q d) (s : Admissible v N ℓ D c b) {x y : R v}
    (e : x=row (coeff v c) (seq v (view τ a)) (seq v (view τ q)) i)
    (f : y=row (coeff v b) (seq v (view τ a)) (seq v (view τ q)) i)
    (p : x*y^2=seq v (view τ a) (i+r)*seq v (view τ q) (i+r)^2) (t : Tested D x y)
    (d₁ : Near N ℓ x) (d₂ : Near N ℓ y) (v₁ : |x| < seq v (X τ a q) (i+r)) :
    x=seq v (view τ a) (i+r) ∧ y=seq v (view τ q) (i+r) := by
  rw [row_read] at e f
  subst x y
  have l := (Germ.coe_eq (f:=fun n => read τ a q c i n * read τ a q b i n ^ 2)
    (g:=fun n => (view τ a n (i+r):ℚ) * (view τ q n (i+r):ℚ)^2)).mp p
  rw [abs_coe] at v₁
  have y := (Germ.coe_lt (g:=fun n => ((X τ a q n (i+r)):ℚ))).mp v₁
  have u : ∀ᶠ n in v, read τ a q c i n=(view τ a n (i+r):ℚ) ∧
      read τ a q b i n=(view τ q n (i+r):ℚ) := by
    filter_upwards [s,l,tested t,d₁.short,d₂.short,y,w.left (i+r),
      w.right (i+r),w.rem (i+r)] with n o h z x₁ x₂ x₃ a' q' r'
    rw [X,Nat.cast_mul,Nat.cast_pow] at x₃
    exact restore o.1 o.2 (source (view τ a n) (view τ q n) i) x₃ x₁ x₂ a'.1 q'.1 r' h z.1 z.2
  exact ⟨Germ.coe_eq.mpr (u.mono fun _ e => e.1),Germ.coe_eq.mpr (u.mono fun _ e => e.2)⟩

end
end SigmaMast

/-! One initial frame and the simultaneous valuation tests recover an entire shifted chain. -/

namespace SigmaMast
open SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m ℓ : ℕ}
variable {N τ a q h P : ℕ → ℕ}
variable {D : Fin k → ℕ → ℕ} {c b : ℕ → ℕ → Slot r → ℚ}

local notation "leftSeq" => seq v (view τ a)
local notation "rightSeq" => seq v (view τ q)

theorem exact_rows (w : Chain v N τ a q d) (s : ∀ i,Admissible v N ℓ D (c i) (b i))
    {F G : ℕ → R v} (e : Cubic F G) (g : Follows (coeff v ∘ c) (coeff v ∘ b) F G)
    (l : ∀ i≤ r,F i=leftSeq (i+m) ∧ G i=rightSeq (i+m)) (z : ∀ j,Tested D (F j) (G j))
    (p : Light N ℓ F) (q₁ : Light N ℓ G) (t₁ : ∀ j,|F j| < seq v (SigmaChord.X τ a q) (j+m)) :
    ∀ j,F j=leftSeq (j+m) ∧ G j=rightSeq (j+m) := by
  have u : Cubic leftSeq rightSeq := SigmaTone.link w.step
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases t : j≤ r
    · exact l _ t
    obtain ⟨i,f⟩ := Nat.exists_eq_add_of_le (le_of_not_ge t)
    rw [add_comm r i] at f
    subst j
    have x := product u e (show 0< i+r by omega) ih
    have t₂ := t₁ (i+r)
    rw [add_right_comm i r m] at x t₂ ⊢
    exact SigmaMast.identify w (s i)
      ((g i).1.trans (row_shift i m _ ih)) ((g i).2.trans (row_shift i m _ ih)) x (z _) (p.near _) (q₁.near _) t₂

end
end SigmaMast

/-! The predictions agree with every translated observation on one large set. -/

namespace SigmaMast
open SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m ℓ : ℕ}
variable {N τ a q h P : ℕ → ℕ}
variable {D : Fin k → ℕ → ℕ} {c b : ℕ → ℕ → Slot r → ℚ}

local notation "leftSeq" => seq v (view τ a)
local notation "rightSeq" => seq v (view τ q)
variable {F G : ℕ → ℕ → R v} {V : Submodule (R v) (ℕ → R v)} [FiniteDimensional (R v) V]

theorem realize (s : Slice u h (coeff v ∘ c) (coeff v ∘ b) leftSeq rightSeq V F G)
    (w : Chain v N τ a q d) (t : ∀ j,Below v N (D j)) (o : ∀ i,Admissible v N ℓ D (c i) (b i)) :
    ∀ᶠ n in u,∀ i,F i n=leftSeq (i+h n) ∧ G i n=rightSeq (i+h n) := by
  have l : Cubic leftSeq rightSeq := SigmaTone.link w.step
  have a' := cubic V F G s.one s.span (s.cubes l)
  have d' : ∀ᶠ n in u,∀ i : Fin (r+1),F i.val n=leftSeq (i.val+h n) ∧ G i.val n=rightSeq (i.val+h n) :=
    eventually_all.mpr fun i => s.matchAt i.val
  have x := light w.tend V (fun i => (s.span i).1)
    (ready (h:=h) w.left fun i => (s.matchAt i).mono fun _ a => a.1) ℓ
  have y := light w.tend V (fun i => (s.span i).2)
    (ready (h:=h) w.right fun i => (s.matchAt i).mono fun _ a => a.2) ℓ
  filter_upwards [s.pass w t,a',d',x,y,whole w s] with n z g y p r₁ r₂
  exact SigmaMast.exact_rows w o g (s.rule n) (fun i l => y ⟨i,Nat.lt_succ_of_le l⟩) z p r₁ r₂

end
end SigmaMast

/-! Repeated affine instructions with arbitrary long matches would contradict the recurrence obstruction. -/

namespace SigmaMast
open SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m ℓ : ℕ}
variable {N τ a q h P : ℕ → ℕ}
variable {D : Fin k → ℕ → ℕ} {c b : ℕ → ℕ → Slot r → ℚ}

local notation "leftSeq" => seq v (view τ a)
local notation "rightSeq" => seq v (view τ q)

theorem no_echo (w : Chain v N τ a q d) (t : ∀ j,Below v N (D j))
    (o : ∀ i,Admissible v N ℓ D (c i) (b i)) (y : ∀ m,m< h m)
    (g : Echo h (coeff v ∘ c) (coeff v ∘ b) leftSeq rightSeq) : False := by
  let u := hyperfilter ℕ
  have m : Tendsto (fun n : ℕ => n) u atTop := tendsto_id.mono_left Nat.hyperfilter_le_atTop
  have l : Tendsto h u atTop := tendsto_atTop.2 fun j =>
    (m.eventually (eventually_ge_atTop j)).mono fun n e => le_trans e (y n).le
  obtain ⟨V,F,G,v',s⟩ := slice g m
  have e := realize s w t o
  have : FiniteDimensional (R v) (hull leftSeq) :=
    sampled V _ h l (fun i => (s.span i).1) (e.mono fun _ z i => (z i).1)
  have : FiniteDimensional (R v) (hull rightSeq) :=
    sampled V _ h l (fun i => (s.span i).2) (e.mono fun _ z i => (z i).2)
  exact SigmaTone.impossible w.tend w.left w.right w.step

end
end SigmaMast

/-! Finite choices of rules that stay fixed within each individual chain are impossible on a recurrent sample. -/

namespace SigmaMast
open SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m ℓ : ℕ}
variable {N τ a q h P : ℕ → ℕ}
open SigmaChord (Returns source add_view)
variable {D : Fin k → ℕ → ℕ} {c b : ℕ → ℕ → Slot r → ℚ}
variable {Z Y : Fin j → ℕ → Slot r → ℚ}

theorem obstruct (w : Chain v N τ a q d) (g : Returns v τ)
    (t : ∀ i,Below v N (D i)) (s : ∀ i,Admissible v N ℓ D (Z i) (Y i))
    (l : ∀ i n,Z i (τ n)=Z i n ∧ Y i (τ n)=Y i n)
    (e : ∀ i,∀ᶠ n in v,∃ z : Fin j,
      Hit (view τ a n) (view τ q n) (Z z n) (Y z n) i) : False := by
  have r (i : ℕ) : ∃ z : Fin j,∀ᶠ n in v,
      Hit (view τ a n) (view τ q n) (Z z n) (Y z n) i := by
    obtain ⟨z,_,h⟩ := SigmaChord.select (s:=univ)
      (P:=fun n z => Hit (view τ a n) (view τ q n) (Z z n) (Y z n) i)
      (by simpa only [mem_univ,true_and] using e i)
    exact ⟨z,h⟩
  choose z h using r
  obtain ⟨f,y,o⟩ := repeats (c:=Z ∘ z) (b:=Y ∘ z) g (fun i => l (z i)) h
  exact SigmaMast.no_echo (c:=Z ∘ z) (b:=Y ∘ z) w t (fun i => s (z i)) y o

end
end SigmaMast

/-! Specifications on finite prime chains are inherited on subintervals. -/

namespace SigmaMast
open SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m ℓ : ℕ}
variable {N τ a q h P : ℕ → ℕ}
open SigmaChord (source shift sample advance level pos read_sample)
variable {M L : ℕ} {D : Fin k → ℕ} {Z Y : Fin j → Slot r → ℚ}

structure Fits (d ℓ M L : ℕ) (a q : ℕ → ℕ) (D : Fin k → ℕ) (Z Y : Fin j → Slot r → ℚ) : Prop where
  left : SigmaTone.PrimeBox d M L a
  right : SigmaTone.PrimeBox d M L q
  step : ∀ i< L,SigmaTone.Pair a q i
  rem : ∀ i≤ L,q i%3=2
  primes : ∀ t,(D t).Prime ∧ D t≤ M
  rules : ∀ z,Allowed D M ℓ (Z z) (Y z)
  apply : ∀ i,i+r≤ L → ∃ z,Hit a q (Z z) (Y z) i

lemma Fits.cut (w : Fits d ℓ M L a q D Z Y) (e : m≤ L) : Fits d ℓ M m a q D Z Y :=
  ⟨fun _ t => w.left _ (t.trans e),fun _ t => w.right _ (t.trans e),
   fun _ t => w.step _ (t.trans_le e),fun _ t => w.rem _ (t.trans e),
   w.primes,w.rules,fun _ t => w.apply _ (t.trans e)⟩

lemma Fits.shifted (w : Fits d ℓ M L a q D Z Y) (e : m+i+r≤ L) :
    ∃ z,Hit (shift a m) (shift q m) (Z z) (Y z) i := by
  obtain ⟨z,h⟩ := w.apply _ e
  have s : (source (shift a m) (shift q m) i : Slot r → ℕ)=source a q (m+i) := by
    funext x
    rcases x with _|⟨t,_|_⟩ <;> simp only [source,shift,add_assoc]
  refine ⟨z,?_⟩
  rw [Hit,s]
  simpa only [Hit,shift,add_assoc] using h

end
end SigmaMast

/-! Unbounded lengths would give recurrent samples with unchanged menus and prime supports. -/

namespace SigmaMast
open SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m ℓ : ℕ}
variable {N τ a q h P : ℕ → ℕ}
open SigmaChord (source shift sample advance level pos read_sample)
variable {M L : ℕ} {D : Fin k → ℕ} {Z Y : Fin j → Slot r → ℚ}

def Cover (d r j k ℓ M L : ℕ) :=
  ∃ (a q : ℕ → ℕ) (D : Fin k → ℕ) (Z Y : Fin j → Slot r → ℚ),Fits d ℓ M L a q D Z Y

lemma threshold (d r j k ℓ : ℕ) : ∃ L,∀ M≥ L,¬ Cover d r j k ℓ M L := by
  by_contra! h
  unfold Cover at h
  choose M z x y D Z Y w using h
  obtain ⟨u,s,e⟩ := SigmaChord.positions
  have t : Tendsto (M ∘ level) u atTop :=
    tendsto_atTop.2 fun l => (e l).mono fun n v =>
      (le_trans (Nat.le_add_left l (pos n)) v.le).trans (z _)
  have c : Chain u (M ∘ level) advance (sample x) (sample y) d := by
    refine ⟨t,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
    · filter_upwards [e i] with n l
      rw [read_sample]
      exact (w (level n)).left _ l.le
    · filter_upwards [e i] with n l
      rw [read_sample]
      exact (w (level n)).right _ l.le
    · filter_upwards [e i] with n l
      rw [read_sample,read_sample]
      exact (w (level n)).step _ l
    · filter_upwards [e i] with n l
      rw [read_sample]
      exact (w (level n)).rem _ l.le
  refine SigmaMast.obstruct (D:=fun i n => D (level n) i) (Z:=fun i n => Z (level n) i)
    (Y:=fun i n => Y (level n) i) c s (fun i => .of_forall fun n => (w (level n)).primes i)
    (fun i => .of_forall fun n => (w (level n)).rules i) (fun i n => ?_) (fun i => ?_)
  · simp only [advance,level,Nat.unpair_pair,and_self]
  filter_upwards [e (i+r)] with n l
  rw [read_sample,read_sample]
  exact (w (level n)).shifted (by omega)

end
end SigmaMast

/-! Uniform finite length with unrestricted coefficient sizes and unrestricted denominators above a chosen power. -/

namespace SigmaMast
open SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m ℓ : ℕ}
variable {N τ a q h P : ℕ → ℕ}
open SigmaChord (source shift sample advance level pos read_sample)
variable {M L : ℕ} {D : Fin k → ℕ} {Z Y : Fin j → Slot r → ℚ}

theorem switching (d r j k ℓ : ℕ) :
    ∃ B,∀ M L,Cover d r j k ℓ M L → L ≤ B := by
  obtain ⟨t,s⟩ := SigmaMast.threshold d r j k ℓ
  refine ⟨max t (t^d*(t^d)^2),fun M L h => ?_⟩
  obtain ⟨a,q,D,Z,Y,w⟩ := h
  rcases le_total M t with y|y
  · have m := Nat.pow_le_pow_left y d
    exact (SigmaTone.short_box w.left w.right w.step).trans
      ((Nat.mul_le_mul m (Nat.pow_le_pow_left m 2)).trans (le_max_right _ _))
  rcases le_total L t with z|z
  · exact z.trans (le_max_left _ _)
  exact (s M y ⟨a,q,D,Z,Y,w.cut z⟩).elim

end
end SigmaMast

#print axioms SigmaMast.uniform
#print axioms SigmaMast.light
#print axioms SigmaMast.realize
#print axioms SigmaMast.obstruct
#print axioms SigmaMast.switching
