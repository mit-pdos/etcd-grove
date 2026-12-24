/-
The package fact of etcd's `client/pkg/tlsutil` (TLS versions only: `Code/go_etcd_io/etcd/client/pkg/v3/tlsutil.toml`):
`True`. Its functions read no package variable. (real start-up, 2026-12-24)
-/
module

public import Proof.crypto.tls.PkgInit
public import Perennial.Proof.fmt.Base
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.tlsutil

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace go_etcd_io.etcd.client.pkg.v3.tlsutil

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.tlsutil :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.tlsutil :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.client.pkg.v3.tlsutil

end init

end Perennial
