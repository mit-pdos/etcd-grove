/-
`txn.WarnOfExpensiveRequest` (`server/etcdserver/txn/util.go`), proved over the translated body since 2026-12-23 (as-warnof,
#102; until then the trust boundary). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Base
public import Spec.go_uber_org.zap.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvWarn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI 

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

/-- `WarnOfExpensiveRequest(lg, d, now, req, resp, err)` logs if the request took longer than
`d`: it returns. The logger is not nil and `req` is the uber-applier's stringer, a fresh
`*pb.InternalRaftStringer` of a non-nil request (it calls `lg.Warn` and `req.String()`, which reads
`Request`'s fields: a nil logger, stringer or request panics; the premises since audit B4b,
2026-10-18), the request decoded and read-only (`apply.internalRaftRequestFullIs`, every exported field
`String()` formats, kvscw-r1a 2026-12-06: until then `internalRaftRequestIs`, which owns neither
`CompactionRequest.Physical` nor `DowngradeVersionTestRequest.Ver`, and a torn write of `Ver` faulted it,
`notes/axiom-review/warn-torn-ver.md`; `String()` walks its
nested messages, dereferencing each element and oneof payload, and stores their message info; a
crafted request with a nil element panics, F5, #81 2026-12-05, `nonissues/etcd-internal-raft-stringer-nil-nested.md`),
its unknown fields at every level read-only and well-formed, as the decoder leaves them (`apply.irrUfIs`: `String()`
formats the request and its nested messages with prototext, which reads each level's unknown fields and panics on
malformed bytes; F7, #81 2026-12-05, the same file; and the transaction's nesting within the decoder's depth bound,
since formatting recurses once per level and an unbounded nesting overflows the goroutine stack: F7 follow-up).
The reply: `isNil(resp)` (`util.go`: the nil interface, or `reflect.ValueOf(resp).IsNil()`, which
panics on a non-pointer kind), then, if not nil, `proto.Size(resp)`, which reads the fields of every
level it walks and writes their size caches and message state: so `resp` is the nil interface or a
`*T`, and a non-nil one comes with a `Size` triple (`txn.sizeOk resp P`) lending `P` (what its type's
`Size` triple takes: the levels' protobuf witnesses and read access to their fields), given back
(F1, #81 2026-12-05, `notes/axiom-review/warn-request-size-frame.md`; the shape of the proved
`WarnOfExpensiveReadOnlyRangeRequest`). -/
abbrev txn.WarnOfExpensiveRequest.spec : Prop :=
  ∀ (lg : Loc) (d : time.Duration) (now : time.Time) (req resp err : GoInterface) (P : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn ∗ zapLoggerOk lg ∗
      (∃ (sp p : Loc), ⌜req = interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer.ty) #sp ∧ p ≠ null⌝ ∗
        sp ↦ (go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer.mk p) ∗
        ∃ rq : apply.IRRModel, apply.internalRaftRequestFullIs p rq ∗ apply.irrUfIs p rq) ∗
      P ∗
      (⌜resp = GoInterface.nil⌝ ∨ ∃ (T : go.GoType) (l : Loc),
        ⌜resp = interface.mkOk (go.GoType.PointerType T) #l⌝ ∗ (⌜l = null⌝ ∨ txn.sizeOk resp P)) }}
    (App (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfExpensiveRequest)) (Val #lg)) (Val #d))
      (Val #now)) (Val #req)) (Val #resp)) (Val #err))
  {{ RET #(); P }}

end spec

end EtcdGrove
end Perennial
