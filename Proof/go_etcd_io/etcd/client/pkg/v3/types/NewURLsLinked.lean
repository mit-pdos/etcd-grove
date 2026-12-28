/-
`types.NewURLs`, linked to its callees' proofs (2026-12-23, #102 item 12): for the server's and v3rpc's `Link` and
the snapshot restore's linked proofs, which would otherwise each link the callees. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.types.NewURLs
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs__Len
public import Proof.net.url.Results
public import Proof.sort.SortAnyLessLinked
public import Net.Proof.net.SplitHostPortLinked
public import Perennial.Proof.strings.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.types.Assumptions]

theorem types.NewURLs.wp_linked : types.NewURLs.spec (GF := GF) (hG := hG) :=
  types.NewURLs.wp_proof _root_.Perennial.strings.wp_TrimSpace _root_.Perennial.net.url.Parse.wp
    _root_.Perennial.net.SplitHostPort.wp_linked sort.«Sort».wp_gapLess types.URLs.Len.wp_proof _root_.Perennial.net.url.URL.String.wp

end link

end EtcdGrove
end Perennial
