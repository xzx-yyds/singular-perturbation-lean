import SingularPerturbation.FirstOrder.A1Fterm2
import SingularPerturbation.FirstOrder.A1G2Zero
import SingularPerturbation.FirstOrder.A1RightTime
import SingularPerturbation.FirstOrder.A1UxiLimit
import SingularPerturbation.FirstOrder.R10Gap
import SingularPerturbation.FirstOrder.R10Scalar
import SingularPerturbation.FirstOrder.R13Tail
import SingularPerturbation.FirstOrder.R15Kernel
import SingularPerturbation.FirstOrder.R19Conv
import SingularPerturbation.FirstOrder.R22Both
import SingularPerturbation.FirstOrder.R24A2ii
import SingularPerturbation.FirstOrder.R28Branches
import SingularPerturbation.FirstOrder.R29SlopeBound
import SingularPerturbation.FirstOrder.R30JumpKiller
import SingularPerturbation.FirstOrder.R31CorrDiff
import SingularPerturbation.FirstOrder.R32Slopes
import SingularPerturbation.FirstOrder.R4Fix
import SingularPerturbation.FirstOrder.R4Move
import SingularPerturbation.FirstOrder.R68Sign
import SingularPerturbation.FirstOrder.R9Mass
import SingularPerturbation.FirstOrder.R9Phys
import SingularPerturbation.FirstOrder.Rev15AllT
import SingularPerturbation.FirstOrder.Rev15Sync2
import SingularPerturbation.FirstOrder.Rev15Tail
import SingularPerturbation.FirstOrder.Rev15UniformMargin

#check @DiplomPhysical.Pullback.ProtoR10.exists_neg_gap
#print axioms DiplomPhysical.Pullback.ProtoR10.exists_neg_gap
#check @DiplomPhysical.Pullback.ProtoR4Fix.frozen_endpoint_hasDerivAt
#print axioms DiplomPhysical.Pullback.ProtoR4Fix.frozen_endpoint_hasDerivAt
#check @DiplomPhysical.Pullback.ProtoR4Move.moving_endpoint_hasDerivAt
#print axioms DiplomPhysical.Pullback.ProtoR4Move.moving_endpoint_hasDerivAt
#check @DiplomPhysical.Pullback.ProtoR9.massM_hasDerivAt
#print axioms DiplomPhysical.Pullback.ProtoR9.massM_hasDerivAt
#check @DiplomPhysical.Pullback.ProtoR9.massP_hasDerivAt
#print axioms DiplomPhysical.Pullback.ProtoR9.massP_hasDerivAt
#check @DiplomPhysical.Pullback.ProtoR9.mass_deriv_aestronglyMeasurable
#print axioms DiplomPhysical.Pullback.ProtoR9.mass_deriv_aestronglyMeasurable
#check @DiplomPhysical.Pullback.ProtoR13.tailFlux_hasDerivAt
#print axioms DiplomPhysical.Pullback.ProtoR13.tailFlux_hasDerivAt
#check @DiplomPhysical.Pullback.ProtoR13.tailFlux_deriv_bound
#print axioms DiplomPhysical.Pullback.ProtoR13.tailFlux_deriv_bound
#check @DiplomPhysical.Pullback.ProtoR15.segment_integral_hasDerivAt
#print axioms DiplomPhysical.Pullback.ProtoR15.segment_integral_hasDerivAt
#check @DiplomPhysical.Pullback.ProtoR15.kernel_hasDerivAt
#print axioms DiplomPhysical.Pullback.ProtoR15.kernel_hasDerivAt
#check @DiplomPhysical.Pullback.ProtoR15.kernel_deriv_bound
#print axioms DiplomPhysical.Pullback.ProtoR15.kernel_deriv_bound
#check @DiplomPhysical.Pullback.ProtoR19.convolution_majorant
#print axioms DiplomPhysical.Pullback.ProtoR19.convolution_majorant
#check @DiplomPhysical.Pullback.ProtoR10Gap.r10_physical
#print axioms DiplomPhysical.Pullback.ProtoR10Gap.r10_physical
#check @DiplomPhysical.Pullback.ProtoR9Phys.r9_physical
#print axioms DiplomPhysical.Pullback.ProtoR9Phys.r9_physical
#check @DiplomPhysical.Pullback.ProtoR22.a1_half_axes_prototype
#print axioms DiplomPhysical.Pullback.ProtoR22.a1_half_axes_prototype
#check @DiplomPhysical.Pullback.ProtoR24.Un2_end_tails
#print axioms DiplomPhysical.Pullback.ProtoR24.Un2_end_tails
#check @DiplomPhysical.Pullback.ProtoR28.beyond_eps_only
#print axioms DiplomPhysical.Pullback.ProtoR28.beyond_eps_only
#check @DiplomPhysical.Pullback.ProtoR29.jump_bound
#print axioms DiplomPhysical.Pullback.ProtoR29.jump_bound
#check @DiplomPhysical.Pullback.ProtoR30.Un2corr_interface
#print axioms DiplomPhysical.Pullback.ProtoR30.Un2corr_interface
#check @DiplomPhysical.Pullback.ProtoR30.Un2corr_hasDerivWithinAt_left
#print axioms DiplomPhysical.Pullback.ProtoR30.Un2corr_hasDerivWithinAt_left
#check @DiplomPhysical.Pullback.ProtoR30.Un2corr_hasDerivWithinAt_right
#print axioms DiplomPhysical.Pullback.ProtoR30.Un2corr_hasDerivWithinAt_right
#check @DiplomPhysical.Pullback.ProtoR31.Un2corr_sub_le
#print axioms DiplomPhysical.Pullback.ProtoR31.Un2corr_sub_le
#check @DiplomPhysical.Pullback.ProtoR31.Un2corr_end_tails
#print axioms DiplomPhysical.Pullback.ProtoR31.Un2corr_end_tails
#check @DiplomPhysical.Pullback.ProtoR32.Jc_hasDerivAt
#print axioms DiplomPhysical.Pullback.ProtoR32.Jc_hasDerivAt
#check @DiplomPhysical.Pullback.ProtoR32.Jc_deriv_bound
#print axioms DiplomPhysical.Pullback.ProtoR32.Jc_deriv_bound
#check @DiplomPhysical.Pullback.A1Fterm2.hasDerivWithinAt_mul_of_continuousWithinAt
#print axioms DiplomPhysical.Pullback.A1Fterm2.hasDerivWithinAt_mul_of_continuousWithinAt
#check @DiplomPhysical.Pullback.A1UxiLimit.hasDerivWithinAt_Icc_zero_of_tendsto
#print axioms DiplomPhysical.Pullback.A1UxiLimit.hasDerivWithinAt_Icc_zero_of_tendsto
#check @DiplomPhysical.Pullback.A1G2Zero.nhdsWithin_Ioi_eq_Ioc
#print axioms DiplomPhysical.Pullback.A1G2Zero.nhdsWithin_Ioi_eq_Ioc
#check @DiplomPhysical.Pullback.A1G2Zero.G2_div_tendsto_left
#print axioms DiplomPhysical.Pullback.A1G2Zero.G2_div_tendsto_left
#check @DiplomPhysical.Pullback.A1G2Zero.G2_div_tendsto_right
#print axioms DiplomPhysical.Pullback.A1G2Zero.G2_div_tendsto_right
#check @DiplomPhysical.Pullback.A1RightTime.sqUt2_right_closed
#print axioms DiplomPhysical.Pullback.A1RightTime.sqUt2_right_closed
#check @DiplomPhysical.Pullback.Rev15.Q0_tail_uniform
#print axioms DiplomPhysical.Pullback.Rev15.Q0_tail_uniform
#check @DiplomPhysical.Pullback.Rev15.phi_variation_transport_left
#print axioms DiplomPhysical.Pullback.Rev15.phi_variation_transport_left
#check @DiplomPhysical.Pullback.Rev15.uniform_margin_traces
#print axioms DiplomPhysical.Pullback.Rev15.uniform_margin_traces
#check @DiplomPhysical.Pullback.Rev15.un2_window_all_t_both
#print axioms DiplomPhysical.Pullback.Rev15.un2_window_all_t_both
#check @DiplomPhysical.Pullback.ProtoR68.no_common_window
#print axioms DiplomPhysical.Pullback.ProtoR68.no_common_window
