/-
`netutil.URLStringsEqual(ctx, lg, a, b)` (`pkg/netutil/netutil.go:184-197`) on two equal lists of at most one plain
peer URL string: `advertiseMatchesCluster`'s comparison (`server/config/config.go:267`). Lean-first (m1-adv,
2026-12-11).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.netutil.PkgInit
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostDefs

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

/-- **`URLStringsEqual(ctx, lg, a, b)` of two slices holding the same list of at most one plain peer URL string**
(`http://host:port`, `types.plainPeerURL`), its host a canonical dotted-IPv4 `host:port` (`netutil.ipv4HostPort`, `normalizeHost`'s
premise): `(true, nil)`, the slices only read, nothing resolved. Go: the lengths
agree, `stringsToURLs` parses both into fresh slices of the same URLs, and `urlsEqual` finds them equal before any
resolution (`ctx` and `lg` are passed on, unused on this path). -/
abbrev netutil.URLStringsEqual.spec : Prop :=
  ∀ (ctx : GoInterface) (lg : Loc) (sa sb : GoSlice) (dqa dqb : DFrac) (ss : List GoString),
  ss.length ≤ 1 → (∀ s ∈ ss, types.plainPeerURL s) → (∀ s ∈ ss, netutil.ipv4HostPort (s.drop 7)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil ∗ sa ↦*{dqa} ss ∗ sb ↦*{dqb} ss }}
    (App (App (App (App (Val (@! netutil.URLStringsEqual)) (Val #ctx)) (Val #lg)) (Val #sa)) (Val #sb))
  {{ RET (PairV #true #GoInterface.nil); sa ↦*{dqa} ss ∗ sb ↦*{dqb} ss }}

end spec

end EtcdGrove
end Perennial
