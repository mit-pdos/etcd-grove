/- The package-initialization instance of `net/netip` (fact `True`; etcd-grove#94 pinC boot, 2026-12-16: `net/url`
imports it). Its two initialized variables, `z4` and `z6noz`, are `[[skip]]`ped (`Code/net/netip.toml`), so its initializer does nothing. -/
module
public import GeneratedProof.net.netip

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace net.netip
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.net.netip :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.net.netip :=
  build_get_is_pkg_init_wf

end net.netip
end Perennial
