/-
`getClusterFromRemotePeers(lg, urls, timeout, logerr, rt)` (`cluster_util.go:68-130` at the etcd pin; translated
with its body since #85 P4, 2026-12-04, `notes/bootstrap-imb-leg.md`), as `isMemberBootstrapped` calls it
(`logerr = false`). Proved (`Proof/.../getClusterFromRemotePeers.lean`) over two PENDING callee specs, neither
proved nor assumed, so not linked: the JSON decode of a `*[]*membership.Member`
(`encoding.json.UnmarshalMembers.spec`) and `io.ReadAll` of a response body with what it read a prefix of a handler's
answer (`http.ReadAll_respPfx_spec`, `RemoteCluster.lean`). Lean-first.
-/
module

public import Proof.net.http.Boundary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Build
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RemoteCluster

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

/-- (#85 P4, 2026-12-04) **`getClusterFromRemotePeers(lg, urls, timeout, false, rt)`**, as
`isMemberBootstrapped` calls it: every URL `http://a` of a host `url.Parse` keeps whose protocol is registered and
answers `GET /members` with no `null` member and elements the encoding/json model decodes without getting stuck (`membersOk`), `rt` the round tripper etcd passes
(`rafthttp.NewRoundTripper.spec`'s: `roundTripperOk H rt`, a `*http.Transport`). It builds the client `T1`'s
`http.ClientGet_spec` takes (`clientAt`, with etcd's `CheckRedirect`: `redirLastOk`, from `isPkgInit pkg_id.net.http`,
T0), `Get`s each `u + "/members"` in turn, reads the body (`ReadAll_respPfx_spec`: a prefix of an answer, so with no `null`
member), decodes it (`UnmarshalMembers.spec`), parses the cluster id (`types.IDFromString.spec`) and returns the first list decoded (an error if it is empty) as
a fresh cluster (`membership.NewClusterFromMembers`, no option: `maxLearners = 0`). So an error, or a fresh owned
cluster (`clusterOwned`) of some members and id. -/
abbrev getClusterFromRemotePeers.spec : Prop :=
  ∀ (H : http.HttpNet GF) (lg : Loc) (urls : GoSlice) (us : List GoString) (tmo : w64) (rt : GoInterface)
    (ti : GoInterfaceOk),
  rt = GoInterface.ok ti → ti.ty = go.GoType.PointerType _root_.Perennial.net.http.Transport.ty →
  (∀ u ∈ us, ∃ a, u = go!"http://" ++ a ∧ http.urlHostOk a ∧ (H.proto a).membersOk) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk lg ∗
      urls ↦*□ us ∗ http.roundTripperOk H rt ∗
      (□ ∀ a, ⌜go!"http://" ++ a ∈ us⌝ -∗ http.httpProtoAt a (H.proto a)) }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.getClusterFromRemotePeers))
      (Val #lg)) (Val #urls)) (Val #tmo)) (Val #false)) (Val #rt))
  {{ (rcl : Loc) (err : GoInterface), RET (PairV #rcl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨
      ⌜err = GoInterface.nil ∧ rcl ≠ null⌝ ∗ ∃ (cid : w64) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM),
        membership.clusterOwned rcl (W64 0) ms mem cid }}

end spec

end EtcdGrove
end Perennial
