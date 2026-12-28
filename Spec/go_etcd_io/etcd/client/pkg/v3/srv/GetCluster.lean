/-
`srv.GetCluster(serviceScheme, service, name, dns, apurls)` (`client/pkg/srv/srv.go:35`), over an arbitrary DNS.

Either an error, or a list of entries (`srv.clusterEntry`) `types.NewURLsMap` can parse. **The list may leave out records**: one
whose host does not resolve is dropped, and the error returned only if none is left (`srv.go:56-86`), so a nil error does
not say that the list is DNS's whole answer (`issues/etcd-dns-discovery-unresolved-member-dropped.md`). The spec claims
nothing of how the list relates to the answer, nor that it holds the caller. (discovery, 2026-12-28) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.srv.Defs
public import Spec.errors.ErrReadable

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
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.srv.Assumptions]

/-- See the file header. -/
abbrev srv.GetCluster.spec : Prop :=
  ∀ (scheme service name dns : GoString) (apurls : GoSlice) (us : List _root_.Perennial.net.url.URL) (dq : DFrac),
  (∀ u ∈ us, srv.urlShown u) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.srv ∗ apurls ↦*{dq} us }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.srv.GetCluster)) (Val #scheme)) (Val #service)) (Val #name)) (Val #dns))
      (Val #apurls))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); apurls ↦*{dq} us ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ ss : List GoString, sl ↦* ss ∗ ownSliceCap GoString sl (DFrac.own 1) ∗
          ⌜∀ s ∈ ss, srv.clusterEntry scheme name s⌝) ∨
        (⌜sl = slice.nil⌝ ∗ errReadable err)) }}

end spec

end EtcdGrove
end Perennial
