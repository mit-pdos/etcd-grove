/-
`schema.ReadLeasePrimaryClaim(tx)` (the fork's `server/storage/schema/lease.go` at etcd `102a12b5d8`;
translated with its body, proved in `Proof/go_etcd_io/etcd/server/v3/storage/schema/ReadLeasePrimaryClaim.lean`
over `UnsafeReadLeasePrimaryClaim`'s spec; a trust-boundary axiom 2026-12-06, names only, until 2026-12-07: ledger
2026-12-07). Lease timing S5 stage B (#90); `EtcdServer.loadLeaseClaim`'s call. Lean-first.

The Go (etcd fork):
    func ReadLeasePrimaryClaim(tx backend.ReadTx) (index uint64, member uint64, ok bool) {
      tx.RLock(); defer tx.RUnlock()
      return UnsafeReadLeasePrimaryClaim(tx)
    }
    func UnsafeReadLeasePrimaryClaim(tx backend.UnsafeReader) (index uint64, member uint64, ok bool) {
      _, vs := tx.UnsafeRange(Meta, MetaLeasePrimaryClaimName, nil, 0)
      if len(vs) == 0 || len(vs[0]) != 16 { return 0, 0, false }
      return binary.BigEndian.Uint64(vs[0][:8]), binary.BigEndian.Uint64(vs[0][8:]), true
    }
It decodes only a 16-byte value, so it cannot panic on what it reads; it reads under the read lock, as
`DetectSchemaVersion` does (`metaReadTxAny`, whose locked reader reads the claim key by `claimRangeSpec`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindexAny

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- `schema.ReadLeasePrimaryClaim(rt)` on a `ReadTx` `rt` for the reader's token `RT` (`metaReadTxAny`):
some claim (index, member) and flag, the token given back (what the values mean, the backend's claim record, is the
next slice's). -/
abbrev schema.ReadLeasePrimaryClaim.spec : Prop :=
  ∀ (rt : GoInterfaceOk) (RT : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      metaReadTxAny rt RT ∗ RT }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.ReadLeasePrimaryClaim))
      (Val #(GoInterface.ok rt)))
  {{ (index member : w64) (ok : Bool), RET (PairV (PairV #index #member) #ok); RT }}

end spec

end EtcdGrove
end Perennial
