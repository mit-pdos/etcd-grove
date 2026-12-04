/-
`getClusterFromRemotePeers(lg, urls, timeout, logerr, rt)` (`cluster_util.go:68-130` at the etcd pin; names only
until #85's leg is translated): a DRAFT spec (#85, 2026-12-04, `notes/bootstrap-imb-leg.md` §1, P4), not proved,
imported by nothing. It takes the JSON decode of a `*[]*membership.Member` as a callee spec
(`encoding.json.UnmarshalMembers.spec`), which nothing proves yet: the encoding/json model dispatches an unnamed
`*[]*Member` to the registered codec (`notes/bootstrap-imb-leg.md` §2, T2/T3). Lean-first.
-/
module

public import Proof.net.http.Boundary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Build
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Stream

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

/-- DRAFT (callee spec, unproved). **`json.Unmarshal(b, &membs)` into a nil `[]*membership.Member`** of a body
with no `null` element (`rafthttp.membersBodyOk`, what `raftProto`'s members clause gives of any answer since T4):
an error (`*p` some slice), or `nil` and `*p` a slice of owned, non-nil members (`membership.memberAt _ 1`, what
`membership.NewClusterFromMembers` takes). -/
abbrev encoding.json.UnmarshalMembers.spec : Prop :=
  ∀ (sl : GoSlice) (bs : List w8) (dq : DFrac) (p : Loc),
  membersBodyOk bs →
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ sl ↦*{dq} bs ∗ p ↦ (slice.nil : GoSlice) }}
    (App (App (Val (@! _root_.Perennial.encoding.json.Unmarshal)) (Val #sl))
      (Val #(interface.mkOk (go.GoType.PointerType (go.GoType.SliceType (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member.ty))) #p)))
  {{ (err : GoInterface), RET #err; sl ↦*{dq} bs ∗
      (⌜err ≠ GoInterface.nil⌝ ∗ ∃ s : GoSlice, p ↦ s ∨
       ⌜err = GoInterface.nil⌝ ∗ ∃ (s : GoSlice) (ls : List Loc) (mms : List apply.MemberM),
         p ↦ s ∗ s ↦* ls ∗ [∗list] l; mm ∈ ls; mms, membership.memberAt l 1 mm) }}

/-- DRAFT. **A protocol whose answers to a `GET /members` have no `null` member** (`raftProto`'s, by
`rafthttp.raftProto_resp_members`, of any status since #85 T4). -/
def http.Proto.membersOk (P : http.Proto GF) : Prop :=
  ∀ R γk st w, R.meth = go!"GET" → R.path = membersPath →
    (P.resp R γk st w ⊢ ⌜membersBodyOk w⌝)

/-- DRAFT (#85, 2026-12-04; not proved). **`getClusterFromRemotePeers(lg, urls, timeout, false, rt)`**, as
`isMemberBootstrapped` calls it: every URL `http://a` of a host `url.Parse` keeps whose protocol is registered and
answers `GET /members` with no `null` member (`membersOk`), `rt` the round tripper etcd passes
(`rafthttp.NewRoundTripper.spec`'s: `roundTripperOk H rt`, a `*http.Transport`). It builds the client `T1`'s
`http.ClientGet_spec` takes (`clientAt`, with etcd's `CheckRedirect`: `redirLastOk`, from `isPkgInit pkg_id.net.http`,
T0), `Get`s each `u + "/members"` in turn, reads the body (`ReadAll_resp_spec`), decodes it
(`UnmarshalMembers.spec`), parses the cluster id (`types.IDFromString.spec`) and returns the first non-empty list as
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
