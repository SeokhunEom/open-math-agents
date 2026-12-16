import SigmaRunBases

/-! A count for triples of consecutive transitions covered by arbitrary affine templates. The templates, the run length and the positions may depend on the level. -/

namespace SigmaLong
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
open SigmaTurning (Run)
variable {N H B x y z i j k : ℕ} {Q A : ℕ → ℕ} {S : Finset ℕ}
variable {P : Finset Cell} {V : Finset ℕ}

def Used (P : Finset Cell) (B : ℕ) (Q A : ℕ → ℕ) (i : ℕ) :=
  ∃ p∈P,MatchAt B Q A p i

def Three (P : Finset Cell) (B H : ℕ) (Q A : ℕ → ℕ) (i : ℕ) :=
  i+3≤H ∧ ∀ d≤2,Used P B Q A (i+d)

lemma split (w : Run N H Q A) (r : Residues H Q) (p : ∀ i∈S,Three P B H Q A i) :
    ∃ T : Finset ℕ,(∀ i∈T,Tagged (2*B^2) N H Q A i) ∧
      S.card≤(2*P.card)^3+3*T.card := by
  let Z := Tagged (2*B^2) N H Q A
  let T := (range H).filter Z
  let W := (range 3).biUnion fun d => T.image (fun i => i-d)
  let G := (range H).filter fun i => Used P B Q A i ∧ ¬Z i
  let V := G.image (out Q)
  have v : V.card≤2*P.card := outputs w (S:=G) (B:=B) fun i e =>
    ⟨mem_range.mp (mem_filter.mp e).1,(mem_filter.mp e).2⟩
  have c : W.card≤3*T.card := by
    unfold W
    conv_rhs => rw [←card_range 3]
    apply card_biUnion_le_card_mul
    exact fun _ _ => card_image_le
  refine ⟨T,fun _ a => (mem_filter.mp a).2,?_⟩
  have g : (S\W).card≤V.card^3 := by
    apply triples w r
    intro i e
    obtain ⟨hi,ni⟩ := mem_sdiff.mp e
    obtain ⟨l,f⟩ := p _ hi
    refine ⟨l,?_⟩
    intro d hd
    have y : i+d∈range H := mem_range.mpr (by omega)
    refine mem_image.mpr ⟨i+d,mem_filter.mpr ⟨y,f d hd,fun h => ni ?_⟩,rfl⟩
    exact mem_biUnion.mpr ⟨d,mem_range.mpr (by omega),mem_image.mpr
      ⟨i+d,mem_filter.mpr ⟨y,h⟩,Nat.add_sub_cancel i d⟩⟩
  have y : S ⊆ (S\W)∪W := by
    intro i hi
    by_cases e : i∈W
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,e⟩)
  exact (card_le_card y).trans ((card_union_le _ _).trans
    (Nat.add_le_add (g.trans (Nat.pow_le_pow_left v _)) c))

set_option exponentiation.threshold 200641 in
theorem templates : ∃ d M : ℕ,0<d ∧
    ∀ N≥M,∀ B : ℕ,(2*B^2)^d≤N → 0<B →
    ∀ H Q A, Run N H Q A → Residues H Q → ∀ P : Finset Cell,∀ S : Finset ℕ,
    (∀ i∈S,Three P B H Q A i) →
      ∃ t : ℕ,t^(threshold+1)<N^threshold ∧ S.card≤(2*P.card)^3+3*t := by
  obtain ⟨d,M,q,h⟩ := uniform
  refine ⟨d,M,q,?_⟩
  intro N n B e b H Q A w r P S g
  obtain ⟨T,t,y⟩ := split w r g
  exact ⟨T.card,h N n _ (by positivity) e _ _ _ w T t,y⟩

#print axioms split
#print axioms templates
end
end SigmaLong
