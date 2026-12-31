/-
`buffer.GetBuffer()` returns an empty line buffer nobody else has, from the pool or new.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base

@[expose] public section


noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev klog.GetBuffer.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2.internal.buffer }}
    (App (Val (@! k8s_io.klog.v2.internal.buffer.GetBuffer)) (Val #()))
  {{ (b : Loc), RET #b; k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn b [] }}

end spec

end EtcdGrove
end Perennial
