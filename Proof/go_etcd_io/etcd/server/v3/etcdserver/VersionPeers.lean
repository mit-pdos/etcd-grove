/-
**The members' `/version` answers, as the version monitor reads them** (#102 item 11, 2026-12-22): `getVersion`
(`server/etcdserver/cluster_util.go`) asks a member's peer URLs for `/version` and decodes the body without reading
the status. Lean-first (no Rocq counterpart).

A member answers with its build's version (`version.versionsBodyOk`), so a decoded server version is this build's, or
empty: one the cluster may move to (`version.serverStrOk`).
-/
module

public import Proof.net.http.Boundary
public import Proof.go_etcd_io.etcd.api.v3.version.Json
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.MonitorDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section pure
variable [GooseExts]

/-- This build's server version, and no version, are ones the cluster may move to. -/
theorem version.serverStrOk_of_decoded {s : GoString} (h : s = go!"3.8.0-alpha.0" ∨ s = go!"") :
    version.serverStrOk s := by
  intro x hx
  rcases h with rfl | rfl
  · rw [show strings.trimPrefix go!"3.8.0-alpha.0" go!"v" = apply.serverVersionStr by decide] at hx
    unfold semver.parseStrict at hx
    rw [if_pos (by decide)] at hx
    have h2 : semver.parse apply.serverVersionStr =
        some ⟨W64 3, W64 8, W64 0, go!"alpha.0", go!"", apply.serverVersionStr⟩ := by
      unfold semver.parse
      rw [show semver.parseFields apply.serverVersionStr = some (W64 3, W64 8, W64 0, go!"alpha.0", go!"") by decide]
      rfl
    obtain rfl := Option.some.inj (h2.symm.trans hx)
    refine ⟨_, h2, fun o => ?_⟩
    simp only [semver.lessThan, semver.compare, version.mm0]
    decide
  · unfold semver.parseStrict at hx
    rw [if_neg (by decide)] at hx
    exact absurd hx (by simp)

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A protocol's answers to `GET /version`**, of any status: a member's (`version.versionsBodyOk`). -/
def verProtoAns (P : http.Proto GF) : Prop :=
  ∀ (a : GoString) (γk : GName) (st : w64) (w : List w8),
    P.resp (http.getReq a go!"/version") γk st w ⊢ ⌜version.versionsBodyOk w⌝

/-- **A peer URL that answers `/version`** (persistent): `http://host`, of a protocol whose answers are a member's. -/
def verPeerOk (u : GoString) : IProp GF :=
  iprop(∃ (host : GoString) (P : http.Proto GF),
    ⌜u = go!"http://" ++ host ∧ http.urlHostOk host ∧ verProtoAns P⌝ ∗ http.httpProtoAt host P)

instance verPeerOk_persistent (u : GoString) : Persistent (verPeerOk (GF := GF) u) := by
  unfold verPeerOk; infer_instance

/-- **Every peer URL of the cluster's URL map `U` answers `/version`** (persistent). -/
def verPeersOk (U : w64 → Option (List GoString)) : IProp GF :=
  iprop(□ ∀ (k : w64) (us : List GoString) (u : GoString), ⌜U k = some us ∧ u ∈ us⌝ -∗ verPeerOk u)

instance verPeersOk_persistent (U : w64 → Option (List GoString)) : Persistent (verPeersOk (GF := GF) U) := by
  unfold verPeersOk; infer_instance

/-- **A member's versions, as `getVersion` returns them**: `nil`, or a fresh `Versions` whose server version is one
the cluster may move to. -/
def verAnswer (p : Loc) : IProp GF :=
  iprop(⌜p = null⌝ ∨ ∃ v : go_etcd_io.etcd.api.v3.version.Versions, p ↦ v ∗ ⌜version.serverStrOk v.Server'⌝)

/-- **The members' versions, as `getMembersVersions` returns them**: a map to `nil`, of a member that did not answer, or
to read-only versions whose server version is one the cluster may move to. -/
def verMembers (m : Loc) : IProp GF :=
  iprop(∃ M : GMap GoString Loc, m ↦$ M ∗
    [∗map] _k ↦ p ∈ M, ⌜p = null⌝ ∨
      ∃ ver : go_etcd_io.etcd.api.v3.version.Versions, p ↦□ ver ∗ ⌜version.serverStrOk ver.Server'⌝)

end defs

end EtcdGrove
end Perennial
