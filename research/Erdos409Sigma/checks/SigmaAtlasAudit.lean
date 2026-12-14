import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3
import SigmaAtlasAll

/-! Check the conditional application against the merged reduction, including the exact quantifier order. -/

theorem SigmaAtlas.exact_target : SigmaAtlas.H2 = OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3.H2 := rfl

theorem SigmaAtlas.merged_target (h : SigmaAtlas.Concentration) : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3.H2 :=
  SigmaAtlas.of_concentration h

#print axioms SigmaAtlas.exact_target
#print axioms SigmaAtlas.merged_target
