/-
**The corruption checker's hasher in the dist members** (#99, 2026-12-19): the vocabulary
(`CorruptionCheckerDefs.lean`'s `CheckerVocab`) the cluster instantiates for a member, and the laws that
the member's hasher, `hasherAdapter{s, h}` (`newCorruptionChecker`), meets its three contracts. Statements
only: each law is proved in a linking module from the linked results it names (`hasherAdapter`'s methods,
`EtcdServer.getPeerHashKVs`, `EtcdServer.LinearizableReadNotify`, `EtcdServer.MemberID`), and passed to the
proofs that use it as a callee (`notes/decisions.md`, "Import tiers: a proof takes a linked lemma as a law").

**The member's vocabulary** (`memberVocab γ γk γr T`): a hash answer is `hashAnswerOk γ γk` (one history for
every member: `maintHashAgree_holds`); a peer's report a committed prefix bounding its header and compaction
revision (`peerSeen`, the third conjunct of `hkvMemberAns`); the local floor an applied prefix bounding them
(`localFloor`, `peer_bounds_after_read`); a failed request's error `hkvErrOk` (`hkvPeerEntry`: `Error()`, and `errors.Is` at an `EtcdError` target); and the
thread's resources `T`.

**Resources**, by goroutine (`T` is uniform in a vocabulary; each law frames what its methods do not use):
* `InitialCheck` (at restart, after `NewServer`, before `Start`): `T = srvLgReader s ∗ Th ∗ emp`; it needs
  `hasherHashOk` and `hasherPeerOk` only, so no read-loop resource;
* `PeriodicCheck` (`monitorKVHash`): `T = srvLgReader s ∗ Th ∗ readReader r γr`, all three contracts;
* `CompactHashCheck` (`monitorCompactHash`): `T = srvLgReader s ∗ Th ∗ Tr`, hash and peer contracts, and a
  reader token of the checker's `mux` (`checkerReader`, `newCorruptionChecker`'s post).
`Th` is what the hash storage `h`'s `HashByRev(0)` and `Hashes()` take (`storageHashOk`): mvcc's reader slot
and level token, and whatever lets the sample be compared with the applied log (open on the mvcc side:
codex-1's `hashStoreAnswer`, unlanded, and the server's apply invariant).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CorruptionCheckerDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HashKVPeerAns
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AppliedPrefix
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.HashByRev

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The hasher `newCorruptionChecker(lg, s, h)` stores: `hasherAdapter{s, h}`. -/
abbrev hasherOf (s : Loc) (h : GoInterface) : GoInterface :=
  interface.mkOk hasherAdapter.ty #(hasherAdapter.mk s h)

/-- **A member's report** (persistent): current revision `hdr` and compaction revision `c` of a committed
prefix (`hkvMemberAns`' last conjunct). -/
def peerSeen (γ : ServerRaftNames) (γk : KVNames) (hdr c : w64) : IProp GF :=
  iprop(∃ A : List EntryModel, srvRLogLb γ A ∗
    ⌜sint.Z hdr < (kvModel γk A).length ∧ sint.Z c ≤ crevOf γk A⌝)

/-- **The local floor** (persistent): an applied prefix of the member `γr` bounds `hdr` and `c`. -/
def localFloor (γr : ReadNames) (hdr c : w64) : IProp GF :=
  iprop(∃ P : List EntryModel, appliedPrefixLb γr P ∗
    ⌜sint.Z hdr < (kvModel γr.kv P).length ∧ sint.Z c ≤ crevOf γr.kv P⌝)

/-- **A member's vocabulary** (see the file header). -/
def memberVocab (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames) (T : IProp GF) :
    CheckerVocab GF where
  H := hashAnswerOk γ γk
  Seen := peerSeen γ γk
  Floor := localFloor γr
  PErr := hkvErrOk
  Tok := T

/-- **What the hash storage `h` gives the checker** (persistent): `h` is an interface value whose
`HashByRev(0)`, given floors, returns the hash of its current revision (`1 ≤ cur`) at its compaction
revision, bounding every floor, and whose `Hashes()` returns hash answers; each with `Th`, given back.
`hasherHashOk`'s two storage clauses, on `h` itself. Its producer: the mvcc hash storage of the member's
store (codex-1's `hashStoreAnswer`, `storedFresh.law`) with the server's apply invariant. -/
def storageHashOk (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames) (Th : IProp GF)
    (h : GoInterface) : IProp GF :=
  iprop(∃ (ty : go.GoType) (v : val), ⌜h = interface.mkOk ty v⌝ ∗
    (□ ∀ (obs : List (w64 × w64)),
      {{ Th ∗ [∗list] o ∈ obs, □ localFloor γr o.1 o.2 }}
        (App (Val #(methods ty go!"HashByRev" v)) (Val #(W64 0)))
      {{ (kh : go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash) (cur : w64) (err : GoInterface),
          RET (PairV (PairV #kh #cur) #err);
          Th ∗ ⌜err = GoInterface.nil⌝ ∗ ⌜kh.Revision' = cur ∧ 1 ≤ sint.Z cur⌝ ∗
          □ hashAnswerOk γ γk kh.Revision' kh.CompactRevision' kh.Hash' ∗
          ⌜∀ o ∈ obs, sint.Z o.1 ≤ sint.Z cur ∧ sint.Z o.2 ≤ sint.Z kh.CompactRevision'⌝ }}) ∗
    (□ {{ Th }}
        (App (Val #(methods ty go!"Hashes" v)) (Val #()))
      {{ (sl : GoSlice), RET #sl; Th ∗
          ∃ hs : List go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash, sl ↦* hs ∗
            [∗list] kh ∈ hs, □ hashAnswerOk γ γk kh.Revision' kh.CompactRevision' kh.Hash' }}))

instance storageHashOk_persistent (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames) (Th : IProp GF)
    (h : GoInterface) : Persistent (storageHashOk γ γk γr Th h) := by
  unfold storageHashOk; infer_instance

instance peerSeen_persistent (γ : ServerRaftNames) (γk : KVNames) (hdr c : w64) :
    Persistent (peerSeen (GF := GF) γ γk hdr c) := by
  unfold peerSeen; infer_instance

instance localFloor_persistent (γr : ReadNames) (hdr c : w64) :
    Persistent (localFloor (GF := GF) γr hdr c) := by
  unfold localFloor; infer_instance

/-- **The adapter's local hash methods** (`hasherHashOk`): from the server's member id and configuration
fields (`MemberID`, `ReqTimeout`) and the storage's clauses (`storageHashOk`), for any thread resources
around `Th`. -/
abbrev adapterHash.law : Prop :=
  ∀ (s : Loc) (h : GoInterface) (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (me et tm : w64) (Th Tl Tr : IProp GF),
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
    srvMemberIDAddr s ↦□ me -∗
    srvCfgFieldAddr s go!"ElectionTicks" ↦□ et -∗ srvCfgFieldAddr s go!"TickMs" ↦□ tm -∗
    storageHashOk γ γk γr Th h -∗
    hasherHashOk (memberVocab γ γk γr iprop(Tl ∗ Th ∗ Tr)) (hasherOf s h)

/-- **The adapter's peer requests** (`hasherPeerOk`): `EtcdServer.getPeerHashKVs.spec`'s server facts, every
other member's peer URLs serving `hkvMemberAns γ γk` (`hkvPeersOk`), and the logger's reader slot
(`srvLgReader s`) in the thread's resources. -/
abbrev adapterPeer.law : Prop :=
  ∀ (s cl lg : Loc) (U : w64 → Option (List GoString)) (cid me et tm : w64) (rt : GoInterface)
    (h : GoInterface) (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames) (Th Tr : IProp GF),
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
    context.isClosedchanInit -∗
    srvClusterAddr s ↦□ cl -∗ membership.isRaftClusterU cl U -∗ membership.clusterCid cl cid -∗
    srvMemberIDAddr s ↦□ me -∗ srvLgAddr s ↦□ lg -∗ zapLoggerOk lg -∗
    structFieldRef EtcdServer go!"peerRt" s ↦□ rt -∗ transport.peerRtOk rt -∗
    srvCfgFieldAddr s go!"ElectionTicks" ↦□ et -∗ srvCfgFieldAddr s go!"TickMs" ↦□ tm -∗
    hkvPeersOk U me (fun _ => hkvMemberAns γ γk) -∗
    hasherPeerOk (memberVocab γ γk γr iprop(srvLgReader s ∗ Th ∗ Tr)) (hasherOf s h)

/-- **The adapter's read barrier** (`hasherReadOk`): the server's read loop `r` (`isReadNotify`), a reader
slot of it in the thread's resources, for a member `γr` of the history `γ`, `γk` (`memberOf`). The reports'
committed prefixes give the read's committed index (`appliedPrefixLb_of_reads`); a successful read makes them
applied (`localFloor`). -/
abbrev adapterRead.law : Prop :=
  ∀ (s r : Loc) (h : GoInterface) (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (Tl Th : IProp GF),
  v3rpc.memberOf γ γk γr →
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
    srvReadAddr s ↦□ r -∗ isReadNotify r γr -∗
    hasherReadOk (memberVocab γ γk γr iprop(Tl ∗ Th ∗ readReader r γr)) (hasherOf s h)

end Perennial.EtcdGrove.CorruptionCheck

end
