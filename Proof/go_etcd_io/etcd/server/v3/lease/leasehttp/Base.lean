/-
Package initialization instance for etcd's `server/v3/lease/leasehttp` (names only; the
lease-renew plan, 2026-11-01): `EtcdServer.LeaseRenew` forwards a renewal to the leader at
`url + LeasePrefix` (`RenewHTTP`, a contract). Its fact: `LeasePrefix` holds some string, read-only
(`http.go`: `"/leases"`; the value is not stated, as no spec needs it). Proved from `initialize'`
(`InitLinked.lean`). (#85, 2026-12-04) The peer lease handler (`leaseHandler.ServeHTTP`, translated)
reads `LeaseInternalPrefix` and `applyTimeout` (some value each, read-only) and answers with
`ErrLeaseHTTPTimeout.Error()`: `ErrLeaseHTTPTimeout` holds its `errors.New` error (`errorsNewVar`).
`LeasePrefix`'s fact stays first, so `LeaseRenew`'s proof takes it by position.
-/
module

public import Code.go_etcd_io.etcd.server.v3.lease.leasehttp
public import GeneratedProof.go_etcd_io.etcd.server.v3.lease.leasehttp
public import Proof.go_etcd_io.etcd.server.v3.lease.Base
public import Proof.errors.NewVar
public import Proof.net.http.Base
public import Proof.go_etcd_io.etcd.pkg.v3.httputil.PkgInit
public import Perennial.Proof.bytes.Base
public import Perennial.Proof.context.Base
public import Proof.google_golang_org.protobuf.PkgInit
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.io.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace go_etcd_io.etcd.server.v3.lease.leasehttp

/-- `leasehttp`'s package facts (see the file header). (#89 Q1, 2026-12-04) The two prefixes at their values,
`"/leases"` and `"/leases/internal"` (was: some strings), which the handler's `switch` on the path tells apart. -/
abbrev leasehttpInit : IProp GF :=
  iprop(globalAddr LeasePrefix ↦□ go!"/leases" ∗
    globalAddr LeaseInternalPrefix ↦□ go!"/leases/internal" ∗ (∃ d : w64, globalAddr applyTimeout ↦□ d) ∗
    EtcdGrove.errorsNewVar ErrLeaseHTTPTimeout
      go!"waiting for node to catch up its applied index has timed out" ∗
    -- (T5(b), 2026-12-05, ledger) its message cell, so it is apart from `lease.ErrLeaseNotFound`
    EtcdGrove.errVarCell ErrLeaseHTTPTimeout
      go!"waiting for node to catch up its applied index has timed out")

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasehttp :=
  define_is_pkg_init leasehttpInit
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasehttp :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.server.v3.lease.leasehttp

end init

end Perennial
