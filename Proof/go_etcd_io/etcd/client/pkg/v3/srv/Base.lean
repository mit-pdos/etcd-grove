/- The package-initialization instance of `go_etcd_io.etcd.client.pkg.v3.srv` (`srvInit`: its two function
variables hold `net`'s functions for good; `True` until 2026-12-28). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). Lean-first. -/
module
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.srv
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.strings.Base
public import Net.Proof.net.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.PkgInit
public import Proof.net.url.PkgInit

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace go_etcd_io.etcd.client.pkg.v3.srv
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

/-- **`lookupSRV` and `resolveTCPAddr` hold `net.LookupSRV` and `net.ResolveTCPAddr`** (`srv.go:28-32`: "indirection for
testing"; nothing but `srv`'s tests assigns them). -/
def srvInit : IProp GF :=
  iprop(globalAddr lookupSRV ↦□ (functions _root_.Perennial.net.LookupSRV []) ∗
    globalAddr resolveTCPAddr ↦□ (functions _root_.Perennial.net.ResolveTCPAddr []))

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.srv :=
  define_is_pkg_init srvInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.srv :=
  build_get_is_pkg_init_wf

theorem srvInit_of_isPkgInit : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.srv ⊢ srvInit := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.srv

end go_etcd_io.etcd.client.pkg.v3.srv
end Perennial
