/-
`schema.UnsafeReadLeasePrimaryClaim(tx)` (the fork's `server/storage/schema/lease.go` at etcd `102a12b5d8`,
translated with its body; lease timing S5 stage B, #90, 2026-12-07). Lean-first.

The Go (etcd fork):
    func UnsafeReadLeasePrimaryClaim(tx backend.UnsafeReader) (index uint64, member uint64, ok bool) {
      _, vs := tx.UnsafeRange(Meta, MetaLeasePrimaryClaimName, nil, 0)
      if len(vs) == 0 || len(vs[0]) != 16 { return 0, 0, false }
      return binary.BigEndian.Uint64(vs[0][:8]), binary.BigEndian.Uint64(vs[0][8:]), true
    }
It decodes only a 16-byte value, so it cannot panic on what it reads (`claimRangeSpec`: any bytes).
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
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- `schema.UnsafeReadLeasePrimaryClaim(r)` on an `UnsafeReader` `r` whose read of the claim key, holding the
reader's token `Tok`, is `claimRangeSpec`'s: some claim (index, member) and flag, the token given back. -/
abbrev schema.UnsafeReadLeasePrimaryClaim.spec : Prop :=
  ∀ (r : GoInterfaceOk) (Tok : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      □ claimRangeSpec r Tok ∗ Tok }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadLeasePrimaryClaim))
      (Val #(GoInterface.ok r)))
  {{ (index member : w64) (ok : Bool), RET (PairV (PairV #index #member) #ok); Tok }}

end spec

end EtcdGrove
end Perennial
