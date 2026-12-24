/-
The package fact of `go.etcd.io/etcd/client/pkg/v3/transport` (`transportInit`; real start-up, 2026-12-24, `True` until
then, in `etcdserver/apply/Base.lean`): `ErrNotTCP` (`limit_listen.go:26`) holds its `errors.New` error, which
`limitListenerConn`'s keep-alive methods return.
-/
module

public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.transport
public import Perennial.Proof.context
public import Perennial.Proof.errors
public import Perennial.Proof.fmt
public import Perennial.Proof.strings
public import Perennial.Proof.sync
public import Perennial.Proof.time
public import Proof.errors.NewVar
public import Proof.crypto.tls.PkgInit
public import Proof.go_uber_org.zap.PkgInit
public import Net.Proof.net.Base

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

namespace go_etcd_io.etcd.client.pkg.v3.transport

/-- `ErrNotTCP` holds its error, for good. -/
def transportInit : IProp GF :=
  EtcdGrove.errorsNewVar ErrNotTCP go!"only tcp connections have keepalive"

instance transportInit_persistent : Persistent (transportInit (GF := GF)) := by
  unfold transportInit; infer_instance

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport :=
  define_is_pkg_init transportInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport :=
  build_get_is_pkg_init_wf

/-- The package's fact. -/
theorem errNotTCP_of_isPkgInit :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ⊢ transportInit := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport

end go_etcd_io.etcd.client.pkg.v3.transport

end init

end Perennial
