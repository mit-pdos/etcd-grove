/-
`(*raftpb.ConfState).String()` (raftpb's generated `String`, names-only in the translation: `raftpb.toml`'s
`"!*.String"`), for `recoverSnapshot`'s log line (`zap.String("confState",
snapshot.Metadata.ConfState.String())`): **a PROPOSED hypothesis** of `recoverSnapshot`'s proof (bootstrap
restart S4-A, 2026-12-02), not proved here and not an axiom, pending review. The generated method is
`protoimpl.X.MessageStringOf(x)`, which only reads the message and prints a nil `*ConfState` as an empty one
(protobuf-go v1.36.12, `internal/impl/api_export.go`, `MessageStringOf`); the caller logs the string only, so
the spec says nothing of it. Over raft's snapshot conf state (`csOptA`: `nil`, owned, or frozen), given back.
Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.InvPb

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev raftpb.ConfState.String.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (c : ConfStateM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ csOptA p dq c }}
    (App (Val (p @!! go.GoType.PointerType raftpb.ConfState.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; csOptA p dq c }}

end spec

end EtcdGrove
end Perennial
