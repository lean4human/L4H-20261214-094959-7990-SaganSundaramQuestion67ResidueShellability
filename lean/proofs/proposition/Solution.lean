-- trureturing-ref: 2e5364ac04902f849b037b8fbfacb407b4783c81
import Target
import ResidueShellingProof

theorem wishpool_solution : wishpool_target_prop :=
  fun _ _ _ hr hrd => ResidueShelling.residue_shellable (by omega) hrd
