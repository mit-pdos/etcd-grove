/-
**The transport's record of its peers' versions** (`Transport.peerVersions`, a `sync.Map` from a
peer's id to its last known `*semver.Version`; etcd-io/etcd#20915, pr-nocrash 2026-11-27).
Lean-first.

`peerVersionsOk tr` (persistent): the transport `tr`'s map, each value an interface of type
`*semver.Version` holding `nil` or a version anyone may read (`semverPtrOk`): what
`getPeerVersion`'s type assertion and `version.VersionForPeer`'s `LessThan` need. `Start` makes it
from the literal's zero map (`sync.mapOk_alloc`); `setPeerVersion` stores the version `dial` read
from the peer's response (`serverVersion`'s, read-only).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Stream
public import Proof.sync.MapDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A peer's version as the transport keeps it** (persistent): `nil`, or a version anyone may
read. -/
def semverPtrOk (p : Loc) : IProp GF :=
  iprop(⌜p = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version, p ↦□ x)

instance semverPtrOk_persistent (p : Loc) : Persistent (semverPtrOk (GF := GF) p) := by
  unfold semverPtrOk; infer_instance

/-- **An entry of `peerVersions`**: its value an interface of type `*semver.Version` holding a
`semverPtrOk` pointer (whatever the key). -/
def peerVerP (_k v : GoInterface) : IProp GF :=
  iprop(∃ p : Loc,
    ⌜v = interface.mkOk (go.GoType.PointerType github_com.Masterminds.semver.v3.Version.ty) #p⌝ ∗
    semverPtrOk p)

/-- **The transport `tr`'s `peerVersions`** (persistent; see the file header). -/
def peerVersionsOk (tr : Loc) : IProp GF :=
  sync.mapOk (tr.[rafthttp.Transport, go!"peerVersions"]) (peerVerP (GF := GF))

instance peerVersionsOk_persistent (tr : Loc) : Persistent (peerVersionsOk (GF := GF) tr) := by
  unfold peerVersionsOk; infer_instance

end defs

end EtcdGrove
end Perennial
