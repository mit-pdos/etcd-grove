/-
Package initialization instances for `go.etcd.io/etcd/client/v3/leasing` (the counterpart of
`Proof/go_etcd_io/etcd/client/v3/concurrency/Base.lean`, whose instances, and the cache's
`Base.lean`'s for `clientv3`, the protobuf packages, grpc and zap, it reuses). Its standard-library
imports (`bytes`, `context`, `errors`, `strings`, `sync`, `time`) are Perennial's.

The package's fact (`leasingInit`): the global `closedCh` holds a fixed channel, which `init` made
and closed: anyone may receive on it (`closedChInit`, `InvLeaseCache.lean`, follows:
`closedChInit_of_init`). Proved of the translated initializer in `InitLinked.lean`.
-/
module

public import Code.go_etcd_io.etcd.client.v3.leasing
public import GeneratedProof.go_etcd_io.etcd.client.v3.leasing
public import Proof.go_etcd_io.etcd.client.v3.concurrency.Base
public import Perennial.Proof.bytes
public import Perennial.Proof.strings

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace go_etcd_io.etcd.client.v3.leasing

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The package's fact: the global `closedCh` holds, for good, a channel anyone may receive on. -/
abbrev leasingInit : IProp GF :=
  iprop(∃ (ch : GoChan) (γ : ChanNames), globalAddr closedCh ↦□ ch ∗
    ownBroadcastChan ch γ iprop(True) .Unknown)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing :=
  define_is_pkg_init leasingInit
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing :=
  build_get_is_pkg_init_wf

theorem isInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ⊢ leasingInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing

end init

end go_etcd_io.etcd.client.v3.leasing

end Perennial
