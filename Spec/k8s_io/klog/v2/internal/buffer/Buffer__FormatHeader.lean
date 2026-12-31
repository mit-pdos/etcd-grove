/-
`(*Buffer).FormatHeader(s, file, line, now)` appends some header, not empty, to the line buffer. `s` is not negative (Go
indexes `"IWEF"` with it) and `now` is a time as `time.Now` returns it (its location is `time.Local`'s, which Go reads).
The trust boundary: `klog.Buffer.FormatHeader.implOk` (`Proof/k8s_io/klog/v2/ImplOk.lean`).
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
abbrev klog.Buffer.FormatHeader.spec : Prop :=
  ∀ (b : Loc) (bs : List w8) (s : w32) (file : GoString) (line : w64) (now : time.Time) (loc : Loc),
  0 ≤ sint.Z s → now.loc' = loc →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2.internal.buffer ∗ globalAddr time.Local ↦□ loc ∗ k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn b bs }}
    (App (App (App (App (Val (b @!! go.GoType.PointerType k8s_io.klog.v2.internal.buffer.Buffer.ty @!! go!"FormatHeader")) (Val #s)) (Val #file)) (Val #line)) (Val #now))
  {{ (h : List w8), RET #(); ⌜h ≠ []⌝ ∗ k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn b (bs ++ h) }}

end spec

end EtcdGrove
end Perennial
