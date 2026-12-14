/-
`types.URLs.Len` (`urls.go:75`; rafthttp stage 6e, 2026-10-24: translated with its body; m1-adv, 2026-12-11:
specified, `sort.Sort`'s `Len` of a `URLs`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.types
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base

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

/-- `us.Len()` of a `URLs`: its length. -/
abbrev types.URLs.Len.spec : Prop :=
  ∀ (sl : GoSlice) (us : List _root_.Perennial.net.url.URL) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types ∗ sl ↦*{dq} us }}
    (App (Val (sl @!! go_etcd_io.etcd.client.pkg.v3.types.URLs.ty @!! go!"Len")) (Val #()))
  {{ RET #(W64 us.length); sl ↦*{dq} us }}

end spec

end EtcdGrove
end Perennial
