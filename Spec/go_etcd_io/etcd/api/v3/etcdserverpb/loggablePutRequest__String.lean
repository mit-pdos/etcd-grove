/-
`etcdserverpb.loggablePutRequest.String()`: the trust boundary (`api/etcdserverpb/raft_internal_stringer.go`:
golang/protobuf's `proto.CompactTextString(m)`). Lean-first (no Rocq counterpart); 2026-12-22, for
v3rpc's `logUnaryRequestStats`.

It reads the redacted put `NewLoggablePutRequest` makes (a plain struct of six fields: the key, the value's size and the
scalars), read-only, its key's bytes read-only, and returns some string.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Init
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `p.String()` of the redacted put `p`: some string. -/
abbrev loggablePutRequest.String.spec : Prop :=
  ∀ (p : Loc) (v : etcdserverpb.loggablePutRequest) (k : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ p ↦□ v ∗ v.Key' ↦*□ k }}
    (App (Val (p @!! go.GoType.PointerType etcdserverpb.loggablePutRequest.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; True }}

end spec

end EtcdGrove
end Perennial
