/-
`(*loggingT).header(s, depth)` of klog's `logging`, with its default settings: a line buffer holding a header, not empty,
and the caller's file and line, any (`runtime.Caller`).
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
abbrev klog.loggingT.header.spec : Prop :=
  ∀ (s : w32) (depth : w64),
  0 ≤ sint.Z s →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2 }}
    (App (App (Val ((globalAddr k8s_io.klog.v2.logging) @!! go.GoType.PointerType k8s_io.klog.v2.loggingT.ty @!! go!"header")) (Val #s)) (Val #depth))
  {{ (b : Loc) (h : List w8) (file : GoString) (line : w64), RET (PairV (PairV #b #file) #line);
      ⌜h ≠ []⌝ ∗ k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn b h }}

end spec

end EtcdGrove
end Perennial
