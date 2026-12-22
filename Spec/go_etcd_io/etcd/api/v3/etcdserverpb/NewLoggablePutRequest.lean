/-
`etcdserverpb.NewLoggablePutRequest` (`api/etcdserverpb/raft_internal_stringer.go:173-182`), for v3rpc's
`logUnaryRequestStats` (2026-12-22). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Init
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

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

/-- `NewLoggablePutRequest(r)` of a frozen put request `r`: a new `*loggablePutRequest` (as a `proto.Message`),
read-only from then on, holding the request's key, the size of its value (the value itself redacted) and its
scalars; the key's bytes are the request's. -/
abbrev NewLoggablePutRequest.spec : Prop :=
  ∀ (r : Loc) (c : EtcdPb.PutReqC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ EtcdPb.putReqRoC r c }}
    (App (Val (@! etcdserverpb.NewLoggablePutRequest)) (Val #r))
  {{ (p : Loc) (ks : GoSlice) (n : w64),
      RET #(interface.mkOk (go.GoType.PointerType etcdserverpb.loggablePutRequest.ty) #p);
      p ↦□ etcdserverpb.loggablePutRequest.mk ks n c.lease c.prevKv c.ignoreValue c.ignoreLease ∗
      ⌜sint.Z n = c.value.length⌝ ∗ ks ↦*□ c.key }}

end spec

end EtcdGrove
end Perennial
