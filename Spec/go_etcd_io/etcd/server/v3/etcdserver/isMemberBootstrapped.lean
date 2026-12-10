/-
`isMemberBootstrapped(lg, cl, member, rt, timeout)` (`cluster_util.go:41-55` at the etcd pin; translated with its
body since #85 P4, 2026-12-04) over a network contract (`notes/bootstrap-imb-leg.md` §4). Proved
(`isMemberBootstrapped.wp_proof`) over `getClusterFromRemotePeers.spec`. Lean-first. (hNS H7, N5, 2026-12-08, the
ledger's entry of that date: until then `isMemberBootstrapped.specNet`, beside a plain `isMemberBootstrapped.spec` over a
bare `roundTripperOk H prt`, false with two or more members and a pending hypothesis of the server's `Link.lean`;
that one is deleted and this is the one spec.)
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.getClusterFromRemotePeers

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`isMemberBootstrapped(lg, cl, name, rt, timeout)` over a network contract** (#85, 2026-12-04; hNS H7, N5: the one spec; `§4` of
`notes/bootstrap-imb-leg.md`): of a cluster not yet shared (its mutex owned and unlocked, its members at some
fraction, no two of one name, `name` a member's, at most `2^62` members and remote peer URLs: `getRemotePeerURLs`'),
a zap logger and the round tripper etcd passes (`rafthttp.NewRoundTripper.spec`'s: `roundTripperOk H prt`, a
`*http.Transport`), every other member's peer URL `http://a` of a host `url.Parse` keeps, registered with its
protocol (`httpProtoAt`) whose `GET /members` answers have no `null` member and elements the model decodes without getting stuck (`membersOk`: every address of
`rafthttp.raftHttpNet`'s, `raftHttpNet_membersOk`, the network `bootstrap` runs on): some boolean, the cluster's
fields given back. Go: `getRemotePeerURLs(cl, name)`, `getClusterFromRemotePeers(..., false, rt)` (a `GET /members`
to each peer, its answer decoded into a fresh cluster), then `cl.MemberByName(name).ID` and the remote cluster's
member of that id, whose client URLs say whether this member has already been started. -/
abbrev isMemberBootstrapped.spec : Prop :=
  ∀ (lg cl : Loc) (name : GoString) (H : http.HttpNet GF) (prt : GoInterface) (ti : GoInterfaceOk) (tmo : w64)
    (q : Qp) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM),
  membership.memNamesUniq mem → (∃ k mm, mem !! k = some mm ∧ mm.name = name) →
  prt = GoInterface.ok ti → ti.ty = go.GoType.PointerType _root_.Perennial.net.http.Transport.ty →
  GMap.size ms ≤ 2 ^ 62 →
  (∀ vs, membership.memVals mem vs → (remotePeerURLsOf vs name).length ≤ 2 ^ 62) →
  (∀ k mm u, mem !! k = some mm → mm.name ≠ name → u ∈ mm.peerURLs →
    ∃ a, u = go!"http://" ++ a ∧ http.urlHostOk a ∧ (H.proto a).membersOk) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk lg ∗
      http.roundTripperOk H prt ∗
      (□ ∀ a, ⌜∃ k mm, mem !! k = some mm ∧ mm.name ≠ name ∧ go!"http://" ++ a ∈ mm.peerURLs⌝ -∗
        http.httpProtoAt a (H.proto a)) ∗
      membership.rcMutexAddr cl ↦ (zero_val _root_.Perennial.sync.Mutex) ∗ membership.memAt cl q ms mem }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.isMemberBootstrapped))
      (Val #lg)) (Val #cl)) (Val #name)) (Val #prt)) (Val #tmo))
  {{ (b : Bool), RET #b; membership.rcMutexAddr cl ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
      membership.memAt cl q ms mem }}

end spec

end EtcdGrove
end Perennial
