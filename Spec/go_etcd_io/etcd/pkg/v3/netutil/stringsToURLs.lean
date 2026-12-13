/-
`netutil.stringsToURLs(us)` (`pkg/netutil/netutil.go:207-217`) on plain peer URL strings. Lean-first (m1-adv,
2026-12-11).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.netutil.PkgInit
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.ParsePeerURL

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI _root_.Perennial.go_etcd_io.etcd.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`stringsToURLs(ss)` of plain peer URL strings** (`http://host:port`, `types.plainPeerURL`): no error, and a new
slice holding, in order, the parse of each string (`netutil.peerURLOf`: scheme `http`, that host, nothing else, so
`types.parsedPeerURL`); `ss` only read. Go: `url.Parse` of each (`url.Parse.spec`), its result appended. -/
abbrev netutil.stringsToURLs.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (ss : List GoString),
  (∀ s ∈ ss, types.plainPeerURL s) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil ∗ sl ↦*{dq} ss }}
    (App (Val (@! netutil.stringsToURLs)) (Val #sl))
  {{ (us : GoSlice), RET (PairV #us #GoInterface.nil);
      sl ↦*{dq} ss ∗ us ↦* ss.map netutil.peerURLOf }}

end spec

end EtcdGrove
end Perennial
