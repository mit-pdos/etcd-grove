/-
`etcdserverpb.InternalRaftStringer.String`: the trust boundary (`api/etcdserverpb/raft_internal_stringer.go`
formats the request with the generated messages' `String()`, protobuf's text format, which nothing here
models). Lean-first (no Rocq counterpart). Until smallax (2026-12-10, #92) this triple was a conjunct of the
axioms `txn.WarnOfExpensiveRequest.wp_proof` and `txn.WarnOfFailedRequest.wp_proof`, which are now proved over it.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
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

/-- `sp.String()` on a `*InternalRaftStringer` returns some string, reading `*sp` and the request.
The stringer's `Request` `p` is not nil (`as.Request.LeaseGrant` dereferences it: a nil request
panics, audit B4b, 2026-10-18), the request decoded and read-only with every exported field
`String()` formats (`apply.internalRaftRequestFullIs`, kvscw-r1a 2026-12-06,
`notes/axiom-review/warn-torn-ver.md`; a nil element of a nested repeated field or oneof payload
panics, F5, #81 2026-12-05, `nonissues/etcd-internal-raft-stringer-nil-nested.md`), and its unknown
fields at every level read-only and well-formed, its nesting within the decoder's depth bound
(`apply.irrUfIs`: prototext reads each level's unknown fields and panics on malformed bytes, and
recurses once per level, F7, #81 2026-12-05). These are the premises the two warnings' axioms took
on their stringer, word for word (smallax, 2026-12-10, #92 7591084506); the fraction `dq` of `*sp` is
any (the method only reads `as.Request`). -/
abbrev etcdserverpb.InternalRaftStringer.String.spec : Prop :=
  ∀ (sp p : Loc) (dq : DFrac) (rq : apply.IRRModel),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ ⌜p ≠ null⌝ ∗
      sp ↦{dq} (go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer.mk p) ∗
      apply.internalRaftRequestFullIs p rq ∗ apply.irrUfIs p rq }}
    (App (Val (sp @!! go.GoType.PointerType
        go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s;
      sp ↦{dq} (go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer.mk p) }}

end spec

end EtcdGrove
end Perennial
