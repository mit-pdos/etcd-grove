/-
**The transport's peer versions** (etcd-io/etcd#22261, pr-nocrash 2026-11-27). Lean-first.

The PR adds `Transport.peerVersions`, a `sync.Map` from a peer's `types.ID` to its last known
`*semver.Version` (`setPeerVersion`: the stream reader's `dial`, from the peer's response header;
`getPeerVersion`: the pipeline's `post`, the snapshot sender's `send` and `dial`, for the
`X-Server-Version` they send, `version.VersionForPeer`; `removePeer` deletes). The transport's
predicate keeps only what `VersionForPeer` reads of a value: a `*semver.Version` (the type assertion
of `getPeerVersion` does not panic), nil or pointing to a version, read-only.

* `peerVerOk p` (persistent): `p` nil or pointing to a version, read-only.
* `peerVerVal v` (persistent): `v` an interface holding such a `*semver.Version`.
* `trPeerVers t` (persistent): the transport `t`'s `peerVersions` a `sync.Map` of such values
  (`sync.isMap`), from `Start` on (`sync.Map.init` of the zero map of the transport's literal).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Defs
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
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A peer version** (persistent): nil, or pointing to a version, read-only. -/
def peerVerOk (p : Loc) : IProp GF :=
  iprop(⌜p = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version, p ↦□ x)

instance peerVerOk_persistent (p : Loc) : Persistent (peerVerOk (GF := GF) p) := by
  unfold peerVerOk; infer_instance

/-- **A stored peer version** (persistent): an interface holding a `*semver.Version` that is a
peer version (`peerVerOk`). -/
def peerVerVal (v : GoInterface) : IProp GF :=
  iprop(∃ p : Loc, ⌜v = interface.mkOk
      (go.GoType.PointerType github_com.Masterminds.semver.v3.Version.ty) #p⌝ ∗ peerVerOk p)

instance peerVerVal_persistent (v : GoInterface) : Persistent (peerVerVal (GF := GF) v) := by
  unfold peerVerVal; infer_instance

/-- **The transport `t`'s peer versions** (persistent): its `peerVersions` a `sync.Map` of stored
peer versions. -/
def trPeerVers (t : Loc) : IProp GF :=
  sync.isMap (t.[rafthttp.Transport, go!"peerVersions"]) peerVerVal

instance trPeerVers_persistent (t : Loc) : Persistent (trPeerVers (GF := GF) t) := by
  unfold trPeerVers; infer_instance

end defs

end EtcdGrove
end Perennial
