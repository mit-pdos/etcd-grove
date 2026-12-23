/-
**The `/version` handler's vocabulary** (#85, 2026-12-04; `versionHandler(s, serveVersion)`,
`server/etcdserver/api/etcdhttp/version.go`): the path, what its answers need of the address's
protocol, and the server's fields it reads. No trusted text: definitions and proved lemmas.
* `verPath`: `versionPath`'s value, `"/version"`; `verPath_of_muxRoute`: a request the mux routes to
  it is to it (an exact pattern).
* `verProtoOk P`: `P` admits, at `/version`, `405` (`allowMethod`, `Allow`) and `200` (the versions'
  JSON, `Content-Type`), with a `version.versionsBodyOk` body (#102 item 11, 2026-12-22; was: any).
* `verSrvOk sp`: the server `sp`'s cluster field and its `Version()` (what `ClusterVersion()` reads).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerHandlerDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll
public import Proof.go_etcd_io.etcd.api.v3.version.Json

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The `/version` handler's path (`versionPath`'s value, `version.go:26`). -/
def etcdhttp.verPath : GoString := go!"/version"

/-- **What the `/version` handler writes** at its path: `405` with `Allow` (not a `GET`), `200` (the
versions' JSON, `Content-Type`), each at a `version.versionsBodyOk` body (#102 item 11, 2026-12-22; was: at any body,
which raft's `/version` clause refutes): the `405`'s text starts with `M`, the `200`'s is `serveVersion`'s JSON
(`etcdhttp.versionsBodyOk_versionsOf`). -/
def etcdhttp.verProtoOk (P : http.Proto GF) : Prop :=
  (∀ (R : http.HReq) (γk : GName) (st : w64) (w : List w8), R.path = etcdhttp.verPath →
    st ∈ [W64 405, W64 200] → version.versionsBodyOk w → ⊢ P.resp R γk st w) ∧
  ∀ (R : http.HReq) (hs : List (GoString × GoString)), R.path = etcdhttp.verPath →
    (∀ kv ∈ hs, kv.1 ∈ [go!"Allow", go!"Content-Type"].map http.canonKey) → P.rhdr R hs

/-- The versions `serveVersion` writes: this build's `version.Version` and the two arguments. -/
def etcdhttp.versionsOf (cv sv : GoString) : go_etcd_io.etcd.api.v3.version.Versions :=
  ⟨go!"3.8.0-alpha.0", cv, sv⟩

/-- What `serveVersion` writes is what a member may answer at `/version`. -/
theorem etcdhttp.versionsBodyOk_versionsOf (cv sv : GoString) :
    version.versionsBodyOk (version.versionsJson (etcdhttp.versionsOf cv sv)) :=
  Or.inr ⟨etcdhttp.versionsOf cv sv, rfl, List.prefix_refl _⟩

/-- **The server `sp`'s fields the `/version` handler reads** (persistent): its cluster `cl`, whose
`Version()` is `ClusterVersion()`'s (`clusterVersionMono`). -/
def etcdhttp.verSrvOk (sp : Loc) : IProp GF :=
  iprop(∃ cl : Loc, srvClusterAddr sp ↦□ cl ∗ clusterVersionMono cl)

instance etcdhttp.verSrvOk_persistent (sp : Loc) :
    Persistent (etcdhttp.verSrvOk (GF := GF) sp) := by
  unfold etcdhttp.verSrvOk; infer_instance

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A request the mux routes to `verPath` is to `verPath`** (an exact pattern: no trailing `/`). -/
theorem etcdhttp.verPath_of_muxRoute (pats : List GoString) (R : http.HReq)
    (h : http.muxRoute pats R = some etcdhttp.verPath) : R.path = etcdhttp.verPath := by
  have hm := route_matches pats R.path etcdhttp.verPath (http.route_of_muxRoute h)
  unfold http.patMatches at hm
  have hl : etcdhttp.verPath.getLast? ≠ some (W8 47) := by unfold etcdhttp.verPath; decide
  simp only [hl, ite_false] at hm
  exact (beq_iff_eq.1 hm).symm

end lemmas

end EtcdGrove
end Perennial
