/-
`json.Marshal(v)` (the encoding/json model's) of the one shape the verified k8s code passes,
`storage.EncodeContinue`'s `&continueToken{APIVersion: "meta.k8s.io/v1", ResourceVersion: rv,
StartKey: start}`: no error, fresh bytes `tokJson rv start` (`Proof/encoding/json/Token.lean`), the
token unchanged. Proved over the token's generated same-package method (`JSONModelMarshalPtr`,
`etc/goose.py`'s `jsonmodel_roots`). Until 2026-12-23 a trust-boundary axiom, stated over the model
without that method, whose `Marshal` is then stuck on every token.

At the pinned toolchain (go1.27.3) the JSONv2 experiment is on by default (`internal/buildcfg/exp.go`),
so the real `json.Marshal` is `v2_encode.go`'s; the generated method is tested against it
(`examples/models/jsonetcd/jsonmodel_forks.py --module examples/k8s/etcd3`; `TestMarshalToken`).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.Token
public import Proof.k8s_io.apiserver.pkg.storage.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [storage_sem : k8s_io.apiserver.pkg.storage.Assumptions]

/-- See the file header. -/
abbrev encoding.json.Marshal.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (t : k8s_io.apiserver.pkg.storage.continueToken),
  t.APIVersion' = go!"meta.k8s.io/v1" →
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ l ↦{dq} t }}
    (App (Val (@! _root_.Perennial.encoding.json.Marshal))
      (Val #(interface.mkOk (go.GoType.PointerType k8s_io.apiserver.pkg.storage.continueToken.ty) #l)))
  {{ (sl : GoSlice), RET (PairV #sl #GoInterface.nil); l ↦{dq} t ∗
      sl ↦* (_root_.Perennial.encoding.json.tokJson t.ResourceVersion' t.StartKey') }}

end spec

end EtcdGrove
end Perennial
