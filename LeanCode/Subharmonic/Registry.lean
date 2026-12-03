import Subharmonic.RegistryGeometry
import Subharmonic.RegistryCapped
import Subharmonic.RegistryS2Tree
import Subharmonic.RegistryS2Sound

namespace Subharmonic

set_option maxRecDepth 100000 in
theorem RegistryS2.cappedPositive : RegistryS2.CappedPositive :=
  RegistryS2.prefix_positive RegistryS2.repriced (RegistryS2.repriced.pat 0) RegistryS2.prefixParams
    RegistryS2.sizes_checked RegistryS2.rootH_checked
    RegistryS2.rootG_checked RegistryS2.branch

/-- On the capped support, all 80 ordinary cells of the harmonic cover have
strictly greater excess than the threshold used by the 46 Riesz modes. -/
theorem ordinaryMargin {X : Cloud} (hx : UnitCloud X) (hc : Capped X) (ho : OrdinaryCell X) :
    9/20000 < H X :=
  ordinaryMargin_of_s2 (fun _ => s2_margin_of_capped RegistryS2.cappedPositive) hx hc ho

end Subharmonic

#print axioms Subharmonic.ordinaryMargin
