/-
The package-initialization instance of `pkg/v3/netutil`: fact `True` (its translated functions read no package
variable; the variables it has are skipped, `Code/go_etcd_io/etcd/pkg/v3/netutil.toml`). m1-adv, 2026-12-11:
`config` imports it since `ServerConfig.advertiseMatchesCluster` is translated (`netutil.URLStringsEqual`).
-/
module

public import GeneratedProof.go_etcd_io.etcd.pkg.v3.netutil
public import Perennial.Proof.ProofPrelude
public import Proof.net.url.PkgInit
public import Perennial.Proof.context.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.sort.Base
public import Perennial.Proof.strings.Base
public import Net.Proof.net.Base
public import Proof.go_uber_org.zap.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.PkgInit

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace go_etcd_io.etcd.pkg.v3.netutil

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.pkg.v3.netutil

end init

end Perennial
