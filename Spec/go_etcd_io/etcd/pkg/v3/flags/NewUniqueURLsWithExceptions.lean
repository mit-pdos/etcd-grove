/-
`NewUniqueURLsWithExceptions(s, exceptions...)`, `s` empty, one of the exceptions, or one plain URL: a new value with
those exceptions: empty when `s` is, otherwise what `Set(s)` makes of the empty one (`flags.urlsSet`).
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.flags.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev flags.NewUniqueURLsWithExceptions.spec : Prop :=
  ∀ (s : GoString) (sl : GoSlice) (dq : DFrac) (ex : List GoString),
  s = [] ∨ s ∈ ex ∨ types.plainPeerURL s →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ sl ↦*{dq} ex }}
    (App (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.NewUniqueURLsWithExceptions)) (Val #s)) (Val #sl))
  {{ (p : Loc) (st : flags.URLsSt), RET #p;
      ⌜if s = [] then st = { allowed := ex } else flags.urlsSet { allowed := ex } s st⌝ ∗ flags.ownUniqueURLs p st }}

end spec

end EtcdGrove
end Perennial
