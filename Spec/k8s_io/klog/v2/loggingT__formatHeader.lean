/-
`(*loggingT).formatHeader(s, file, line, now)` of klog's `logging`, with its default settings (`klogInit`: no
`-skip_headers`), returns a line buffer holding a header, which is not empty. `now` is a time `time.Now` returns: its
location is `time.Local`'s.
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
abbrev klog.loggingT.formatHeader.spec : Prop :=
  ∀ (s : w32) (file : GoString) (line : w64) (now : time.Time) (loc : Loc),
  0 ≤ sint.Z s → now.loc' = loc →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2 ∗ globalAddr time.Local ↦□ loc }}
    (App (App (App (App (Val ((globalAddr k8s_io.klog.v2.logging) @!! go.GoType.PointerType k8s_io.klog.v2.loggingT.ty @!! go!"formatHeader")) (Val #s)) (Val #file)) (Val #line)) (Val #now))
  {{ (b : Loc) (h : List w8), RET #b; ⌜h ≠ []⌝ ∗ k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn b h }}

end spec

end EtcdGrove
end Perennial
