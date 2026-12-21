import SigmaNuthatchPaper
import SigmaSwiftPaper

/-! Reduced denominators on integral affine paths with finitely many centers. -/

/-! One fixed prime sees arbitrarily small values whenever the reduced denominators have unbounded growth. -/

namespace SigmaRedstart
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
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
open SigmaMagpie (arbitrary Light)
variable {D A : ℕ → ℕ → ℕ} {B J L n m : ℕ} {d a : ℕ → ℕ}
variable {X : ℕ → U u} {y : U u}
open SigmaNuthatch (Near)
open SigmaSwift

lemma price (s : ∀ n,Block l (N u (D n)))
    (f : ∀ p : FinPlace ℚ, ¬Near (SigmaOriole.norm p V) (fun n => N u (D n)))
    (v : Place ℚ) : ∃ c : ℝ,∀ᶠ n in atTop,∀ᶠ i in u,localDen ((D n i:ℚ)⁻¹) v ≤ c*rate V i := by
  cases v with
  | inf v => exact ⟨0,.of_forall fun _ => .of_forall fun i => by rw [localDen,zero_mul]⟩
  | fin p =>
    have a := f p
    unfold Near at a
    push Not at a
    obtain ⟨δ,d,m,g⟩ := a
    have pos : 0 < (δ:ℝ) := NNReal.coe_pos.mpr d
    refine ⟨max 0 (1-log δ),?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    have t := g n hn
    rw [←NNReal.coe_le_coe,SigmaOriole.eval _ _ (s n).2.1,←Real.log_le_iff_le_exp pos] at t
    have lt : -(max 0 (1-log δ)) < SigmaOriole.order p V (N u (D n)) :=
      lt_of_lt_of_le (by linarith [le_max_right (0:ℝ) (1-log δ)]) t
    filter_upwards [(SigmaOriole.limit p (l:=l) (s n).1).eventually (lt_mem_nhds lt),
      (rate_top l).eventually (eventually_gt_atTop 0),rep_nat u (D n)] with i a r he
    rw [SigmaOriole.loc,he] at a
    rw [localDen,map_inv₀,Real.log_inv]
    exact max_le (mul_nonneg (le_max_left ..) r.le) (by linarith only [(lt_div_iff₀ r).mp a])

theorem select (l : Tendsto V u atTop) (s : ∀ n,Block l (N u (D n)))
    (r : ∀ n,∀ᶠ i in u,rad (D n i) ≤ B)
    (b : ∀ k : ℕ,∀ m,∃ n ≥ m,∀ᶠ i in u,V i^k ≤ D n i) :
    ∃ p : FinPlace ℚ,Near (SigmaOriole.norm p V) (fun n => N u (D n)) := by
  by_contra! h
  choose c g using SigmaRedstart.price s h
  obtain ⟨k,a⟩ := exists_nat_gt (∑ v ∈ places B,c v)
  have all₀ : ∀ᶠ n in atTop,∀ v ∈ places B,∀ᶠ i in u,localDen ((D n i:ℚ)⁻¹) v ≤ c v*rate V i :=
    (eventually_all_finset (places B)).mpr fun v _ => g v
  obtain ⟨m,q⟩ := eventually_atTop.mp all₀
  obtain ⟨n,mn,e⟩ := b k m
  have t : ∀ᶠ i in u,∀ v ∈ places B,localDen ((D n i:ℚ)⁻¹) v ≤ c v*rate V i :=
    (eventually_all_finset (places B)).mpr (q n mn)
  obtain ⟨i,y,w,q,p,z⟩ := (t.and (e.and ((r n).and
    ((l.eventually (eventually_gt_atTop 0)).and
    ((rate_top l).eventually (eventually_gt_atTop 0)))))).exists
  have lt := log_le_nat (pow_pos p k) w
  rw [Nat.cast_pow,Real.log_pow] at lt
  have u := (supported q ((pow_pos p k).trans_le w)).trans (sum_le_sum y)
  rw [←sum_mul] at u
  exact (mul_lt_mul_of_pos_right a z).not_ge (lt.trans u)

#print axioms price
#print axioms select
end
end SigmaRedstart

/-! Only coprimality at each individual cut is used to pass a return to the centered affine series. -/

namespace SigmaRedstart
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
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
open SigmaMagpie (arbitrary Light)
variable {D A : ℕ → ℕ → ℕ} {B J L n m : ℕ} {d a : ℕ → ℕ}
variable {X : ℕ → U u} {y : U u}
open SigmaNuthatch (Near)
open SigmaSwift

lemma fall_prime (s : ∀ n,Block l (N u (D n))) (a : ∀ n,Block l (N u (A n)))
    (r : ∀ n,∀ᶠ i in u,rad (D n i) ≤ B)
    (b : ∀ k : ℕ,∀ m,∃ n ≥ m,∀ᶠ i in u,V i^k ≤ D n i)
    (h : ∀ n,∀ᶠ i in u,0 < D n i ∧ 0 < A n i ∧ (D n i).Coprime (A n i)) :
    ∃ p : FinPlace ℚ,Near (SigmaOriole.norm p V) (fun n => N u (D n)/N u (A n)) := by
  obtain ⟨p,v⟩ := SigmaRedstart.select l s r b
  refine ⟨p,?_⟩
  intro δ d m
  obtain ⟨n,e,g⟩ := v (min δ 1) (lt_min d zero_lt_one) m
  refine ⟨n,e,?_⟩
  rw [cancel l (s n) (a n) (coprime l (s n).1 (a n).1 (lt_min_iff.mp g).2 (h n))]
  exact (lt_min_iff.mp g).1

lemma endpoint [Finite I] (z : ∀ n,Light l (Z n)) (b : ∀ i,c i ∈ small (rate_top l))
    (s : X 0 ∈ small (rate_top l)) (m : ∀ n,X n ∈ regular l) (h : link Z X j c)
    (f : Near (SigmaOriole.norm p V) Z) :
    Near (SigmaOriole.norm p V) (sums (fun k => Z k * jump X j c (tag j k))) := by
  let _ := Fintype.ofFinite I
  intro δ d n
  let w : U u → ℝ≥0 := SigmaOriole.norm p V
  let R := (∑ i, w (c i))+1
  have rp : 0 < R := by unfold R; positivity
  obtain ⟨k,hk,t⟩ := f _ (div_pos d rp) n
  refine ⟨k+1,by omega,?_⟩
  have a := path_small z b s h k
  rw [series h,SigmaOriole.mul p (l:=l) (z k).1 (add_mem a (b _))]
  apply lt_of_le_of_lt _ ((lt_div_iff₀ rp).mp t)
  refine mul_le_mul' le_rfl ((SigmaOriole.add p (l:=l) a (b _)).trans ?_)
  exact max_le ((regular_le l p a (m k)).trans (le_add_of_nonneg_left zero_le))
    ((single_le_sum (f:=fun i => w (c i)) (fun _ _ => zero_le) (mem_univ (j k))).trans
      (le_add_of_nonneg_right zero_le))

#print axioms fall_prime
#print axioms endpoint
end
end SigmaRedstart

/-! Along any infinite expanding path of this kind, all reduced denominators have a common normalized height bound. -/

namespace SigmaRedstart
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
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
open SigmaMagpie (arbitrary Light)
variable {D A : ℕ → ℕ → ℕ} {B J L n m : ℕ} {d a : ℕ → ℕ}
variable {X : ℕ → U u} {y : U u}
open SigmaNuthatch (Near)
open SigmaSwift

theorem affine [Finite I] (z : ∀ n,Light l (Z n)) (b : ∀ i,c i ∈ small (rate_top l))
    (s : X 0 ∈ small (rate_top l)) (m : ∀ n,X n ∈ regular l) (h : link Z X j c)
    (k : ∀ n, Big (Z n*X n)) (y : ∀ n,Pos (Z n)) (d : ∀ i,Pos (c i))
    (f : Near (SigmaOriole.norm p V) Z) (g : Falls (value V) Z) : False := by
  have a : ∀ i,jump X j c i ∈ small (rate_top l) := by
    rintro (_|⟨i,t⟩)
    · exact add_mem s (b _)
    exact sub_mem (b _) (b _)
  have w := SigmaNuthatch.arbitrary l z a g (SigmaRedstart.endpoint z b s m h f)
  obtain ⟨n,t⟩ := eventually_atTop.mp (w 1 zero_lt_one)
  have v := t (n+1) (Nat.le_succ _)
  rw [series h,mul_add] at v
  exact v.not_ge (real_pos (l:=l) (add_mem (mul_mem (z n).1 (path_small z b s h n))
    (mul_mem (z n).1 (b _))) ((k n).add ((y n).mul (d _))))

#print axioms affine
end
end SigmaRedstart

/-! Keep the reduced ratio independently at each cut, without any monotonicity assumption. -/

namespace SigmaRedstart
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
open SigmaNightjar (Block Big Pos block int_ne rep_nat Falls)
open Real (log)
variable {B J L n m : ℕ}
variable {F : ℕ → SigmaSwift.Data I}
open SigmaSwift

structure Track (F : SigmaSwift.Data I) (B J L m : ℕ) : Prop where
  start : F.X 0 ≤ F.scale^J
  center : ∀ i,0 ≤ F.c i ∧ height (F.c i) ≤ J*log F.scale
  den : ∀ n ≤ m,0 < F.D n ∧ F.D n ≤ F.scale^(J*n) ∧ rad (F.D n) ≤ B
  num : ∀ n ≤ m,0 < F.A n ∧ F.A n ≤ F.scale^(J*n) ∧ rad (F.A n) ≤ B
  clean : ∀ n ≤ m, (F.D n).Coprime (F.A n)
  stretch : ∀ t n,t*L ≤ n → n ≤ m →
    F.scale^t*F.D n^J ≤ F.A n^J
  large : ∀ n ≤ m,F.A n ≤ F.D n*F.X n
  row : ∀ n < m,F.ratio (n+1)*(F.X (n+1)+F.c (F.j n))=F.ratio n*(F.X n+F.c (F.j n))

lemma row (g : ∀ n, Track (F n) B J L n) (t : (u:Filter ℕ) ≤ atTop)
    (h : ∀ k,∀ᶠ n in u,(F n).j k=j k) :
    link (weightAt u F) (col u (fun n => (F n).X)) j (coeff u F) := by
  intro k
  rw [weight_rep,weight_rep]
  unfold col N coeff
  rw [←map_add,←map_mul,←map_add,←map_mul]
  apply mk_eq_mk.mpr
  filter_upwards [h k,(eventually_gt_atTop k).filter_mono t] with n r s
  have e := (g n).row k s
  rw [r] at e
  exact e

lemma table (g : ∀ n,Track (F n) B J L n)
    (l : Tendsto (fun n => (F n).scale) u atTop) (i : I) :
    coeff u F i ∈ small (rate_top l) ∧ Pos (coeff u F i) := by
  refine ⟨mk_mem_bddHeight.mpr ⟨J,.of_forall fun n => ((g n).center i).2⟩,?_⟩
  filter_upwards [eventually_rep_mk u (fun n => (F n).c i)] with n h
  exact ((g n).center i).1.trans_eq h.symm

#print axioms row
#print axioms table
end
end SigmaRedstart

/-! An unbounded subsequence of reduced denominators is impossible even if all later numerators change their prime factors. -/

namespace SigmaRedstart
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
open SigmaNightjar (Block Big Pos block int_ne rep_nat Falls)
open Real (log)
variable {B J L n m : ℕ}
variable {F : ℕ → SigmaSwift.Data I}
open SigmaSwift

set_option maxHeartbeats 700000 in
lemma obstruction [Finite I] (g : ∀ n,Track (F n) B J L n)
    (t : (u:Filter ℕ) ≤ atTop) (l : Tendsto (fun n => (F n).scale) u atTop)
    (h : ∀ r m : ℕ, ∃ n ≥ m, ∀ᶠ i in u, (F i).scale^r ≤ (F i).D n) : False := by
  let D := fun k i => (F i).D k
  let A := fun k i => (F i).A k
  have w (n) : ∀ᶠ i in u,n ≤ i := (eventually_ge_atTop n).filter_mono t
  have d (n) : Block l (N u (D n)) :=
    block (B:=B) (J:=J*n) l ((w n).mono fun i e => (g i).den n e)
  have a (n) : Block l (N u (A n)) :=
    block (B:=B) (J:=J*n) l ((w n).mono fun i e => (g i).num n e)
  have y (n) : ∀ᶠ i in u,0 < D n i ∧ 0 < A n i ∧ (D n i).Coprime (A n i) :=
    (w n).mono fun i e => ⟨((g i).den n e).1,((g i).num n e).1,(g i).clean _ e⟩
  obtain ⟨p,f⟩ := SigmaRedstart.fall_prime (B:=B) d a
    (fun n => (w n).mono fun i e => ((g i).den _ e).2.2) h y
  obtain ⟨j,h⟩ := letters u F
  refine SigmaRedstart.affine (fun n => quotient l (d n) (a n)) (fun i => (SigmaRedstart.table g l i).1)
    (SigmaDouble.nat_small (k:=J) l (.of_forall fun i => (g i).start))
    (fun _ => SigmaDenominators.nat_mem l _) (SigmaRedstart.row g t h) ?_
    (fun n => (Pos.nat _).div (Pos.nat _)) (fun i => (SigmaRedstart.table g l i).2) f ?_
  · exact fun n => ratio_big ((w n).mono fun i e =>
      ⟨((g i).num _ e).1,(g i).large n e⟩)
  exact fall_real (J:=J) (L:=L) d a (fun r n b => (w n).mono fun i e =>
    ⟨((g i).den _ e).1,(g i).stretch r _ b e⟩)

#print axioms obstruction
end
end SigmaRedstart

/-! An arbitrary test horizon can be controlled by one finite exponent among a bounded list. -/

namespace SigmaRedstart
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
open SigmaNightjar (Block Big Pos block int_ne rep_nat Falls)
open Real (log)
variable {B J L n m : ℕ}
variable {F : ℕ → SigmaSwift.Data I}
open SigmaSwift

theorem uniform (I : Type) [Finite I] (B J L M : ℕ) (g : ℕ → ℕ) :
    ∃ R : ℕ,∀ F : SigmaSwift.Data I,R ≤ F.scale → Track F B J L R →
      ∃ k, M ≤ k ∧ k ≤ R ∧ g k ≤ R ∧ ∀ n ≤ g k, F.D n ≤ F.scale^k := by
  by_contra! h
  choose F w v bad using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have t : (u:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have l : Tendsto (fun i => (F i).scale) u atTop :=
    tendsto_atTop.2 fun b => ((eventually_ge_atTop b).filter_mono t).mono
      fun n e => e.trans (w n)
  apply SigmaRedstart.obstruction v t l
  intro r m
  let k := M+r+J*m
  have y : ∀ᶠ i in u,∃ n ∈ range (g k+1),m ≤ n ∧ (F i).scale^r ≤ (F i).D n := by
    filter_upwards [(eventually_ge_atTop k).filter_mono t,
      (eventually_ge_atTop (g k)).filter_mono t,l.eventually (eventually_gt_atTop 0)]
      with i hi gi pi
    obtain ⟨n,e,b⟩ := bad i k (by unfold k;omega) hi gi
    refine ⟨n,mem_range.mpr (by omega),?_,(pow_le_pow_right₀ pi (show r ≤ k by unfold k;omega)).trans b.le⟩
    by_contra! nm
    apply b.not_ge
    exact ((v i).den _ (e.trans gi)).2.1.trans
      (pow_le_pow_right₀ pi ((Nat.mul_le_mul_left J nm.le).trans (by unfold k;omega)))
  obtain ⟨n,_,a⟩ := (Ultrafilter.eventually_exists_mem_iff
    (range (g k+1)).finite_toSet).mp y
  exact ⟨n,a.exists.choose_spec.1,a.mono fun _ e => e.2⟩

#print axioms uniform
end
end SigmaRedstart
